import Omegyu.Evm.Resource.Step

/-!
# Computing bounds from verified instruction summaries

An abstract state describes any number of concrete states. The transfer
function can reject a state it cannot handle. A successful answer covers
every reachable successor, including all possible replies to a call.
The recursion limit belongs to the analysis, never to the theorem.
-/

namespace Omegyu.Evm.Gas

variable {fork : Fork} {oracle : Oracle fork} {σ : Type}

/-- A step which closes the frame can produce only its declared
outcome. An instruction that continues need not declare one. -/
def Classifies (fork : Fork) (f : Frame) (declared : Option Ending) : Prop :=
  ∀ {o warm n} {result : Exit n}, step f limits fork.isa.decode fork.isa.plan = .halt o →
    Fork.Closed fork f o warm result → declared = some result.ending

/-- A model can opt into sharing at selected control points. The key
locates a candidate entry. Only decidable equality authorizes a hit. -/
structure Analysis.Index (σ : Type) where
  key : σ → Option UInt64
  same : DecidableEq σ

structure Analysis (σ : Type) (oracle : Oracle fork) where
  index : Option (Analysis.Index σ) := none
  holds : σ → World → Nat → Journal → Frame → Prop
  inspect : σ → Option (Estimate × List σ)
  terminal : σ → Option Ending
  sound : ∀ {s w d j f a next}, holds s w d j f → Height f → inspect s = some (a, next) →
    Classifies fork f (terminal s) ∧ Priced oracle w j f a ∧
    ∀ {j' t}, Follows oracle w d j f j' t → ∃ x ∈ next, holds x w d j' t

namespace Analysis

/-- Combine complete successor summaries before charging their common
prefix. The same traversal computes aggregate and per-outcome bounds. -/
structure Algebra (σ α : Type) where
  empty : α
  join : α → α → α
  prepend : σ → Option Ending → Estimate → α → α

def Algebra.collect {α : Type} (alg : Algebra σ α) (solve : σ → Option α) : List σ → Option α
  | [] => some alg.empty
  | x :: xs => do
    let a ← solve x
    let b ← alg.collect solve xs
    return alg.join a b

def aggregate : Algebra σ Estimate := ⟨{}, Estimate.join, fun _ _ => Estimate.seq⟩

/-- A missing successor estimate invalidates the entire branch. -/
abbrev branches (solve : σ → Option Estimate) := aggregate.collect solve

variable {s : σ} {a : Estimate} {w : World} {d : Nat} {j : Journal} {f : Frame}

/-- A branch is covered when the chosen successor is covered. -/
theorem member {solve : σ → Option Estimate} {xs : List σ}
    (ok : ∀ {b}, solve s = some b → Safe oracle w d j f b)
    (result : branches solve xs = some a) (mem : s ∈ xs) :
    Safe oracle w d j f a := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    simp only [branches, Algebra.collect, bind, Option.bind, pure] at result
    split at result <;> try contradiction
    rename_i l left
    dsimp only at result
    split at result <;> try contradiction
    rename_i r right
    cases result
    intro g h out done
    rcases List.mem_cons.mp mem with rfl | later
    · exact (ok left done).join_left _
    · exact (ih right later done).join_right _

variable (model : Analysis σ oracle)

def fold {α : Type} (alg : Algebra σ α) : Nat → σ → Option α
  | 0, _ => none
  | fuel + 1, x => do
    let (head, next) ← model.inspect x
    let tail ← alg.collect (fold alg fuel) next
    return alg.prepend x (model.terminal x) head tail

namespace Memo

variable {α : Type} (alg : Algebra σ α)

/-- A hit can be reused by another path with a different prefix length.
The height counts instructions along a longest suffix. -/
structure Entry where
  start : σ
  height : Nat
  value : α
  stable : ∀ k ≥ height, model.fold alg k start = some value

abbrev Table := Std.HashMap UInt64 (Entry model alg)

/-- A miss proves failure only for this budget. Never cache a miss. -/
inductive Result (meaning : Nat → Option α) (fuel : Nat) where
  | unknown (miss : meaning fuel = none)
  | known (height : Nat) (value : α) (fits : height ≤ fuel)
      (stable : ∀ k ≥ height, meaning k = some value)

abbrev Node (fuel : Nat) (s : σ) :=
  Result (fun k => model.fold alg k s) fuel

/-- Load only after checking both the state and the depth. The hash
function, collision policy and eviction order are immaterial. -/
def lookup (s : σ) (fuel : Nat) (table : Table model alg)
    (index : Index σ) (hash : UInt64) : Option (Node model alg fuel s) := do
  let entry ← table[hash]?
  letI := index.same
  if h : entry.start = s then
    if fits : entry.height ≤ fuel then
      return .known entry.height entry.value fits (by rw [← h]; exact entry.stable)
    else none
  else none

private abbrev tree (x : σ) := fun k => model.fold alg k x
private abbrev forest (xs : List σ) := fun k => alg.collect (model.fold alg k) xs

/-- The index selects a candidate. A miss can still select a slot for
the completed result. -/
private def probe (s : σ) (fuel : Nat) (table : Table model alg) :
    Option UInt64 × Option (Node model alg fuel s) :=
  match model.index with
  | none => (none, none)
  | some index =>
    match index.key s with
    | none => (none, none)
    | some hash => (some hash, lookup model alg s fuel table index hash)

/-- A pending continuation is indexed by the precise answer it accepts.
A node waits for all its successors. A list waits for its head, then
its tail, keeping the head's depth and stability evidence. -/
private inductive Pending (goal : Nat → Option α) (limit : Nat) :
    (Nat → Option α) → Nat → Type where
  | done : Pending goal limit goal limit
  | node {n : Nat} (x : σ) (slot : Option UInt64) (cost : Estimate) (next : List σ)
      (step : model.inspect x = some (cost, next))
      (up : Pending goal limit (tree model alg x) (n + 1)) :
      Pending goal limit (forest model alg next) n
  | head {n : Nat} (x : σ) (xs : List σ)
      (up : Pending goal limit (forest model alg (x :: xs)) n) :
      Pending goal limit (tree model alg x) n
  | tail {n : Nat} (x : σ) (xs : List σ) (height : Nat) (left : α)
      (fits : height ≤ n) (stable : ∀ k ≥ height, model.fold alg k x = some left)
      (up : Pending goal limit (forest model alg (x :: xs)) n) :
      Pending goal limit (forest model alg xs) n

private inductive Work (goal : Nat → Option α) (limit : Nat) where
  | visit (n : Nat) (x : σ) (up : Pending model alg goal limit (tree model alg x) n)
  | gather (n : Nat) (xs : List σ) (up : Pending model alg goal limit (forest model alg xs) n)
  | resume {f : Nat → Option α} {n : Nat} (up : Pending model alg goal limit f n)
      (answer : Result f n)

/- Count the remaining transitions on a traversal with no cache hits
or early exits. This measure occurs only in termination proofs. -/
private def width (size : σ → Nat) : List σ → Nat
  | [] => 1
  | x :: xs => size x + width size xs + 3

private def weight : Nat → σ → Nat
  | 0, _ => 1
  | n + 1, x =>
    (match model.inspect x with
     | none => 0
     | some (_, next) => width (weight n) next) + 2

variable {goal : Nat → Option α} {limit : Nat}

private def Pending.rank {f : Nat → Option α} {n : Nat} : Pending model alg goal limit f n → Nat
  | .done => 0
  | .node _ _ _ _ _ up => up.rank + 1
  | .head (n := k) _ xs up => up.rank + width (weight model k) xs + 2
  | .tail _ _ _ _ _ _ up => up.rank + 1

private def Work.rank : Work model alg goal limit → Nat
  | .visit k x up => up.rank + weight model k x
  | .gather k xs up => up.rank + width (weight model k) xs
  | .resume up _ => up.rank

/-- One tail call per transition. The evaluator stack is independent of
path length and branching. Only completed suffixes enter the table. -/
private def run (table : Table model alg) (work : Work model alg goal limit) :
    Table model alg × Result goal limit :=
  match work with
  | .visit 0 _ up => run table (.resume up (.unknown rfl))
  | .visit (n + 1) x up =>
    let (slot, hit) := probe model alg x (n + 1) table
    match hit with
    | some answer => run table (.resume up answer)
    | none =>
      match h : model.inspect x with
      | none => run table (.resume up (.unknown (by simp [tree, fold, h])))
      | some (cost, next) => run table (.gather n next (.node x slot cost next h up))
  | .gather _ [] up => run table (.resume up (.known 0 alg.empty (Nat.zero_le _) (by intros; rfl)))
  | .gather n (x :: xs) up => run table (.visit n x (.head x xs up))
  | .resume .done answer => (table, answer)
  | .resume (.node x slot cost _ step up) answer =>
    match answer with
    | .unknown miss => run table (.resume up (.unknown (by
        simp only [forest] at miss
        simp [tree, fold, step, miss])))
    | .known height tail fits stable =>
      let value := alg.prepend x (model.terminal x) cost tail
      have valid : ∀ k ≥ height + 1, model.fold alg k x = some value := by
        rintro (_ | k) enough
        · contradiction
        · simp only [forest] at stable
          simp [fold, step, stable k (Nat.le_of_succ_le_succ enough), value]
      let table := match slot with
        | none => table
        | some hash => table.insert hash ⟨x, height + 1, value, valid⟩
      run table (.resume up (.known (height + 1) value (Nat.succ_le_succ fits) valid))
  | .resume (.head x xs up) answer =>
    match answer with
    | .unknown miss => run table (.resume up (.unknown (by
        simp only [tree] at miss
        simp [forest, Algebra.collect, miss])))
    | .known height left fits stable =>
      run table (.gather _ xs (.tail x xs height left fits stable up))
  | .resume (.tail _ _ a left le ha up) answer =>
    match answer with
    | .unknown miss => run table (.resume up (.unknown (by
        simp only [forest] at miss
        simp [forest, Algebra.collect, ha _ le, miss])))
    | .known b right lb hb =>
      run table (.resume up (.known (max a b) (alg.join left right) (by omega) (by
        intro k enough
        simp only [forest] at hb
        simp [forest, Algebra.collect, ha k (by omega), hb k (by omega)])))
termination_by work.rank
decreasing_by
  all_goals simp only [Work.rank, Pending.rank, weight, width, *] <;> omega

/-- Compute the same depth-limited result for a single root. -/
def visit (fuel : Nat) (s : σ) (table : Table model alg) :
    Table model alg × Node model alg fuel s :=
  run model alg table (.visit fuel s .done)

end Memo

/-- Kernel reduction uses the small structural fold. Compiled evaluation
shares suffixes using the very same transfer function and algebra. -/
def shared {α : Type} (alg : Algebra σ α) (fuel : Nat) (s : σ) : Option α :=
  match (Memo.visit model alg fuel s {}).2 with
  | .unknown _ => none
  | .known _ value _ _ => some value

@[csimp] theorem fold_eq_shared : @fold = @shared := by
  funext fork oracle σ model α alg fuel s
  unfold shared
  split
  · assumption
  · rename_i height value fits stable _
    exact stable _ fits

/-- Traversal depends only on the executable decisions. The evidence
justifying those decisions may cover different execution environments. -/
theorem fold_eq {other : Oracle fork} (right : Analysis σ other)
    (step : model.inspect = right.inspect) (stop : model.terminal = right.terminal)
    {α : Type} (alg : Algebra σ α) (fuel : Nat) :
    model.fold alg fuel = right.fold alg fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [fold, fold, step, stop, ih]

abbrev solve := model.fold aggregate

/-- All successors have a certificate if the branch join succeeds. -/
theorem solved {check : σ → Option Estimate} {xs : List σ}
    (all : branches check xs = some a) (mem : s ∈ xs) : ∃ b, check s = some b ∧ (b.invokes → a.invokes) := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨b, head, rest⟩ := Option.bind_eq_some_iff.mp all
    obtain ⟨c, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, head, fun hit => by simp [aggregate, Estimate.join, hit]⟩
    · obtain ⟨v, found, calls⟩ := ih tail later
      exact ⟨_, found, fun hit => by simp [aggregate, Estimate.join, calls hit]⟩

theorem decompose {fuel : Nat} (result : model.solve (fuel + 1) s = some a) :
    ∃ head next tail, model.inspect s = some (head, next) ∧
      branches (model.solve fuel) next = some tail ∧ a = head.seq tail := by
  rw [solve, fold] at result
  obtain ⟨⟨head, next⟩, choice, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨tail, joined, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨_, _, _, choice, joined, rfl⟩

theorem safe {fuel : Nat} (represents : model.holds s w d j f)
    (result : model.solve fuel s = some a) : Safe oracle w d j f a := by
  induction fuel generalizing s j f a with
  | zero => contradiction
  | succ n ih =>
    intro g h out done
    obtain ⟨_, _, _, choice, rest, rfl⟩ := model.decompose result
    obtain ⟨_, price, successors⟩ := model.sound represents h choice
    refine price.cons ?_ done
    intro j' t reached
    obtain ⟨x, mem, nextState⟩ := successors reached
    exact member (fun solved => ih nextState solved) rest mem

/-- An accepted estimate funds every execution in the abstract state
when initial memory is empty. A source REVERT remains possible. -/
theorem funded {fuel g : Nat} (represents : model.holds s w d j f)
    (result : model.solve fuel s = some a) {h : Height f}
    {out : Answer g (active f)} (empty : active f = 0)
    (runOk : run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out)
    (enough : a.localGas + (out.ledger.events.children d).gross ≤ g) :
    Fork.failed out.result = false := by
  have cov := model.safe represents result runOk
  clear runOk
  generalize active f = n at empty out cov enough ⊢
  subst n
  exact Estimate.funded cov enough

end Analysis

end Omegyu.Evm.Gas
