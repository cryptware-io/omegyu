import Omegyu.Std.Storage.Packing.Indexed.Capacity
import Omegyu.Std.Storage.Packing.Sequence.Law
import Omegyu.Std.Storage.Packing.Convert.Law

/-!
# Correctness of bulk writes to shared words

The active word contains the uncommitted suffix of the prefix. Earlier
words already have their final values. Every loop iteration preserves
that observation, including on the last element of a partial word.
-/

namespace Omegyu.Std.Packing

variable {ι : Operand} {t ρ : Ty} {c : Context} {s : State}

namespace Lane

open Sequence

variable (l : Lane t) {p : Base} {xs : Ref Ty.denote (.list (.value .u256))}
    {count : Expr Ty.denote .u256} {n : U256}
    {e : Expr Ty.denote t} {x : t.denote}

theorem push_refused (i word : U256) (invalid : ¬l.format.Fits x) (input : e.eval c = .ok x)
    (k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ) :
    (l.pushWord xs count (.var i) (.var word) e ρ k).run c s = .error (.panic 0x11) := by
  obtain ⟨b, ok, iff⟩ := l.format.check.predicate_eval (c := c) (x := x) (e := .var x) rfl
  rw [Bool.eq_false_iff.mpr (mt iff.mp invalid)] at ok
  simp only [pushWord, evm_simp, input, ok, Bool.false_eq_true, ↓reduceIte]

def advance (p : Base) (n i : Nat) (x : t.denote) (word : U256) (s : State) :
    U256 × State :=
  let w := l.put i word x
  if i + 1 = n ∨ i / l.perWord < (i + 1) / l.perWord then
    (0, s.set (bucket l p i) w)
  else (w, s)

theorem push_run (place : xs.eval c = .ok p) (size : count.eval c = .ok n)
    (i word : U256) (below : i.toNat < n.toNat) (fits : l.format.Fits x)
    (input : e.eval c = .ok x) (k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ) :
    (l.pushWord xs count (.var i) (.var word) e ρ k).run c s =
      let result := l.advance p n.toNat i.toNat x word s
      (k (.var result.1)).run c result.2 := by
  obtain ⟨b, ok, iff⟩ := l.format.check.predicate_eval (c := c) (x := x) (e := .var x) rfl
  rw [iff.mpr fits] at ok
  have put := l.replace_eval (c := c) (e := .var x) (i := .var i) (w := .var word)
    (j := i) (word := word) rfl rfl rfl fits
  have pos (j : U256) := l.index_eval (c := c) (i := .var j) (j := j) rfl
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
  have small := Nat.lt_of_le_of_lt below n.isLt
  simp only [pushWord, evm_simp, input, ok, pos, put, size, resolved, ↓reduceIte, advance]
  have one : (1 : U256).toNat = 1 := rfl
  have succ : (i + 1).toNat = i.toNat + 1 := BitVec.toNat_add_of_lt small
  have last : i + 1 = n ↔ i.toNat + 1 = n.toNat :=
    ⟨fun h => succ.symm.trans (congrArg BitVec.toNat h), fun h => BitVec.eq_of_toNat_eq (succ.trans h)⟩
  have quotient (j : U256) : (BitVec.ofNat 256 (j.toNat / l.perWord)).toNat = j.toNat / l.perWord :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) j.isLt))
  simp only [one, show i.toNat + 1 < 2 ^ 256 from small, ite_true, Except.ok_bind,
    decide_eq_true_eq, last, BitVec.lt_def, quotient, succ, bucket]
  split <;> simp_all only [true_or, false_or, ite_true, Except.ok_bind, decide_eq_true_eq]
  · rfl
  split <;> rfl

/-- Observe the initialized prefix, including the pending word. -/
def pending (p : Base) (n i : Nat) (a : U256 × State) (j : Nat) : U256 :=
  if i < n ∧ j / l.perWord = i / l.perWord then a.1 else a.2.get (bucket l p j)

private theorem pending_advance {i j n : Nat} (before : j ≤ i) (below : i < n)
    (bound : n < 2 ^ 256) (word : U256) (x : t.denote) :
    l.pending p n (i + 1) (l.advance p n i x word s) j =
      if j / l.perWord = i / l.perWord then l.put i word x else s.get (bucket l p j) := by
  have prior := Nat.div_le_div_right before (c := l.perWord)
  have after := Nat.div_le_div_right (Nat.le_succ i) (c := l.perWord)
  rw [Nat.succ_eq_add_one] at after
  unfold advance
  dsimp only
  split
  · next done =>
    have closed : ¬(i + 1 < n ∧ j / l.perWord = (i + 1) / l.perWord) := by omega
    rw [pending, ite_eq_right closed]
    dsimp only
    split
    · next same =>
      have eq : bucket l p j = bucket l p i := by simp [bucket, same]
      rw [eq]
      exact State.read_write_same _ _ _ _ _ _ trivial
    · next different =>
      exact State.get_set_of_path_ne _ _ (bucket_path_ne l p (by omega) (by omega) different)
  · next more =>
    have eq : (i + 1) / l.perWord = i / l.perWord := by omega
    have inside : i + 1 < n := by omega
    simp only [pending, eq, inside, true_and]

theorem prefix_step {i n : Nat} (below : i < n) (bound : n < 2 ^ 256)
    (a : U256 × State) (values : Nat → t.denote) (fits : l.format.Fits (values i))
    (prior : ∀ j, j < i → l.read j (l.pending p n i a j) = values j) :
    ∀ j, j < i + 1 →
      l.read j (l.pending p n (i + 1) (l.advance p n i (values i) a.1 a.2) j) = values j := by
  intro j hj
  rw [l.pending_advance (Nat.le_of_lt_succ hj) below bound]
  by_cases same : j = i
  · subst j
    rw [ite_eq_left rfl, l.read_put _ _ _ fits]
  specialize prior j (by omega)
  simp only [pending, below, true_and] at prior
  split
  · next eq =>
    rw [ite_eq_left eq] at prior
    rw [l.read_other _ _ _, prior]
    intro rem
    have here := Nat.mod_add_div i l.perWord
    have there := Nat.mod_add_div j l.perWord
    rw [eq, ← rem] at there
    exact same (there.symm.trans here)
  · next diff => rw [ite_eq_right diff] at prior; exact prior

end Lane

namespace Indexed

open Std.List

abbrev Base (f : Indexed t) := Place (.list f.storage)
abbrev Stage (f : Indexed t) := f.buffer.denote × State

/-- The logical value of a visited element, including a possible pending word. -/
def observe : (f : Indexed t) → f.Base → Nat → Nat → f.Stage → Nat → t.denote
  | .shared l, p, n, i, a, j => l.read j (l.pending p n i a j)
  | .whole r, p, _, _, a, j => r.decode (a.2.view (p.item (BitVec.ofNat 256 j)))

def Correct : Indexed t → Prop
  | .shared _ => True
  | .whole r => r.Correct

variable (f : Indexed t) {p : f.Base} {xs : Ref Ty.denote (.list f.storage)}
    {count : Expr Ty.denote .u256} {n : U256}
    {e : Expr Ty.denote t} {x : t.denote}

theorem items_apart {σ : Shape} (q : Place (.list σ)) {j i : U256} (ne : j ≠ i) :
    State.Separate (q.item i) (q.item j) := by
  intro τ r a b
  exact ne (Step.item.inj (Place.step_eq_of_within (p := q) (sx := .item j)
    (sz := .item i) rfl rfl a b))

/-- Each successful step preserves the entire logical prefix, including
all descendants of preceding items in separate storage subtrees. -/
theorem step_run (law : f.Correct) (place : xs.eval c = .ok p) (size : count.eval c = .ok n)
    (i : Nat) (a : f.Stage) (below : i < n.toNat) (v : Nat → t.denote)
    (fits : f.Fits (v i)) (sized : f.Sized (v i)) :
    ∃ b, (f.step (ι := ι) xs count (.var (BitVec.ofNat 256 i)) (.var a.1)
      (.var (v i))).toStmt.run c a.2 =
      .ok b ∧ State.Kept p a.2 b.2 ∧ b.2.get p.count = a.2.get p.count ∧
      ((∀ j, j < i → f.observe p n.toNat i a j = v j) →
        ∀ j, j < i + 1 → f.observe p n.toNat (i + 1) b j = v j) := by
  have small := Nat.lt_trans below n.isLt
  have idx : (BitVec.ofNat 256 i).toNat = i :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt small)
  cases f with
  | shared l =>
    have run := l.push_run (s := a.2) place size (BitVec.ofNat 256 i) a.1 (by omega)
      fits (e := .var (v i)) rfl (ι := ι) (ρ := .u256) Stmt.ret
    rw [idx] at run
    refine ⟨l.advance p n.toNat i (v i) a.1 a.2, run, ?_, ?_, l.prefix_step below n.isLt a v fits⟩
    · simp only [Lane.advance]
      split
      · exact State.kept_write p a.2 (List.prefix_append _ _) _ _
      · exact State.Kept.refl _ _
    · simp only [Lane.advance]
      split
      · exact State.get_set_of_path_ne _ _ (by simp [Sequence.bucket, Place.item, Place.count])
      · rfl
  | whole r =>
    change r.Correct at law
    obtain ⟨u, run, read, keep⟩ := law.write (item_eval place
      (i := .var (BitVec.ofNat 256 i)) rfl) (e := .var (v i)) rfl sized fits a.2 ι
    refine ⟨((), u), ?_, keep.lift (p.within_item _), ?_, ?_⟩
    · simp only [step, block, Code.toStmt, Code.bind_apply]
      rw [run]
      rfl
    · apply keep.places
      intro h
      have := List.IsPrefix.length_le h.2.2
      simp [Place.item, Place.count] at this
      omega
    · intro prior j hj
      by_cases same : j = i
      · subst j
        exact read
      · simp only [observe]
        have diff : BitVec.ofNat 256 j ≠ BitVec.ofNat 256 i := by
          intro eq
          have eq := congrArg BitVec.toNat eq
          rw [idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
          exact same eq
        rw [keep.view _ (items_apart p diff)]
        exact prior j (by omega)

theorem step_refused (law : f.Correct) (place : xs.eval c = .ok p) (i : U256)
    (a : f.Stage) (invalid : ¬f.Fits x) (sized : f.Sized x) (input : e.eval c = .ok x)
    (k : Expr Ty.denote f.buffer → Stmt Ty.denote ι ρ) :
    (f.step xs count (.var i) (.var a.1) e ρ k).run c a.2 = .error (.panic 0x11) := by
  cases f with
  | shared l => exact l.push_refused i a.1 invalid input k
  | whole r =>
    change r.Correct at law
    simp only [step, block, Code.bind_apply]
    exact law.refused (item_eval place (i := .var i) rfl) input sized invalid _ _

/-- After the last element, every logical position reads its final value. -/
theorem decode_committed (p : f.Base) (a : f.Stage) (n : U256) (count : a.2.get p.count = n) :
    f.decode (a.2.view p) = (List.range n.toNat).map (f.observe p n.toNat n.toNat a) := by
  cases f with
  | shared l =>
    simp only [decode, Sequence.decode_view, Sequence.contents, count]
    apply List.map_congr_left
    intro i _
    simp only [observe, Lane.pending, Nat.lt_irrefl, false_and, ite_false, Sequence.value]
  | whole r =>
    simp only [decode, State.view, count, List.map_map]
    rfl

theorem read_run (law : f.Correct) (place : xs.eval c = .ok p)
    {i : Expr Ty.denote .u256} {j : U256} (idx : i.eval c = .ok j)
    (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (f.read xs i ρ k).run c s =
      (k (.var (f.observe p 0 0 (f.buffer.zero, s) j.toNat))).run c s := by
  cases f with
  | shared l =>
    obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
    have get (word : U256) := l.extract_eval (w := .var word) (word := word) idx rfl
    simp only [read, block, observe, Lane.pending, Nat.lt_irrefl, false_and, ite_false,
      Sequence.bucket, evm_simp, resolved, l.index_eval idx, get]
  | whole r =>
    change r.Correct at law
    simp only [read, block, observe, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact law.read (item_eval place idx) _ _

theorem decoded_length (p : f.Base) (s : State) :
    (f.decode (s.view p)).length = (s.get p.count).toNat := by
  cases f with
  | shared l => rw [decode, Sequence.decode_view, Sequence.length_contents]
  | whole r => simp only [decode, State.view, List.length_map, List.length_range]

/-- A random access agrees with decoding the entire list. -/
theorem read_at (law : f.Correct) (place : xs.eval c = .ok p)
    {i : Expr Ty.denote .u256} {j : U256} (idx : i.eval c = .ok j)
    (below : j.toNat < (f.decode (s.view p)).length)
    (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (f.read xs i ρ k).run c s = (k (.var (f.decode (s.view p))[j.toNat])).run c s := by
  rw [f.read_run law place idx]
  suffices f.observe p 0 0 (f.buffer.zero, s) j.toNat = (f.decode (s.view p))[j.toNat] by rw [this]
  cases f with
  | shared l =>
    simp only [decode, Sequence.decode_view, Sequence.get_contents, observe,
      Lane.pending, Nat.lt_irrefl, false_and, ite_false, Sequence.value]
  | whole r =>
    simp only [decode, State.view, List.getElem_map, List.getElem_range, observe]

private theorem visit {body : Nat → f.Stage → Except Failure f.Stage}
    (v : Nat → t.denote)
    (step : ∀ i, i < n.toNat → ∀ a, ∃ b, body i a = .ok b ∧ State.Kept p a.2 b.2 ∧ b.2.get p.count = a.2.get p.count ∧
      ((∀ j, j < i → f.observe p n.toNat i a j = v j) →
        ∀ j, j < i + 1 → f.observe p n.toNat (i + 1) b j = v j))
    (m i : Nat) (sum : i + m = n.toNat) (a : f.Stage)
    (init : ∀ j, j < i → f.observe p n.toNat i a j = v j) :
    ∃ b, iterate body m i a = .ok b ∧ State.Kept p a.2 b.2 ∧ b.2.get p.count = a.2.get p.count ∧
      ∀ j, j < n.toNat → f.observe p n.toNat n.toNat b j = v j := by
  induction m generalizing i a with
  | zero =>
    rw [Nat.add_zero] at sum
    subst i
    exact ⟨a, rfl, State.Kept.refl _ _, rfl, init⟩
  | succ m ih =>
    have lt : i < n.toNat := by omega
    obtain ⟨next, ran, frame, preserved, extend⟩ := step i lt a
    obtain ⟨b, done, kept, after, obs⟩ := ih (i + 1) (by omega) next (extend init)
    rw [iterate, ran, Except.ok_bind]
    exact ⟨b, done, frame.trans kept, after.trans preserved, obs⟩

private def runStep (xs : Ref Ty.denote (.list f.storage)) (count : Expr Ty.denote .u256)
    (get : Expr Ty.denote .u256 → Code Ty.denote ι (Expr Ty.denote t)) (c : Context)
    (i : Nat) (a : f.Stage) : Except Failure f.Stage :=
  ((do
    let index := Expr.var (V := Ty.denote) (τ := .u256) (BitVec.ofNat 256 i)
    f.step xs count index (.var a.1) (← get index) :
      Code Ty.denote ι (Expr Ty.denote f.buffer)).toStmt.run c a.2)

/-- An arbitrary logical sequence, including checked fields and dynamic
components. The producer computes each validated input without a state
change. The codec's range and EVM length premises hold elementwise. -/
theorem install_run (law : f.Correct) (place : xs.eval c = .ok p) (size : count.eval c = .ok n)
    (get : Expr Ty.denote .u256 → Code Ty.denote ι (Expr Ty.denote t))
    (v : Nat → t.denote)
    (produce : ∀ i, i < n.toNat → ∀ st (next : Expr Ty.denote t → Stmt Ty.denote ι f.buffer),
      (get (.var (BitVec.ofNat 256 i)) f.buffer next).run c st = (next (.var (v i))).run c st)
    (valid : ∀ i, i < n.toNat → f.Fits (v i) ∧ f.Sized (v i))
    (s : State) :
    ∃ s', (∀ (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ),
      (f.install xs count get ρ k).run c s = (k ()).run c s') ∧
      f.decode (s'.view p) = (List.range n.toNat).map v ∧ State.Kept p s s' := by
  let body := f.runStep xs count get c
  have step (i : Nat) (lt : i < n.toNat) (a : f.Stage) :
      ∃ b, body i a = .ok b ∧ State.Kept p a.2 b.2 ∧ b.2.get p.count = a.2.get p.count ∧
        ((∀ j, j < i → f.observe p n.toNat i a j = v j) →
          ∀ j, j < i + 1 → f.observe p n.toNat (i + 1) b j = v j) := by
    simp only [body, runStep, Code.toStmt, Code.bind_apply, produce i lt]
    exact f.step_run law place size i a lt v (valid i lt).1 (valid i lt).2
  obtain ⟨a, done, kept, after, obs⟩ := f.visit v step n.toNat 0 (by omega) (f.buffer.zero, s.set p.count n)
    (by intro j h; omega)
  refine ⟨a.2, ?_, ?_, (State.kept_write p _ (List.prefix_refl _) .u256 n).trans kept⟩
  · intro ρ k
    obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
    simp only [install, Code.bind_apply, forRange, Expression.exact, Code.stmt, Ref.set, Ref.count, Code.exec,
      Stmt.run, size, resolved, Path.eval, Expr.eval, Except.pure_eq, Except.ok_bind]
    erw [done]
    rfl
  · have count : a.2.get p.count = n := after.trans (State.read_write_same _ _ _ _ _ _ trivial)
    rw [f.decode_committed _ a n count]
    exact List.map_congr_left (fun j hj => obs j (List.mem_range.mp hj))

/-- Failure of the first unrepresentable element ends the entire write,
even after one or more complete words have been emitted. -/
theorem install_refused (law : f.Correct) (place : xs.eval c = .ok p) (size : count.eval c = .ok n)
    (get : Expr Ty.denote .u256 → Code Ty.denote ι (Expr Ty.denote t))
    (v : Nat → t.denote) (bad : Nat) (inside : bad < n.toNat)
    (produce : ∀ i, i ≤ bad → ∀ st (next : Expr Ty.denote t → Stmt Ty.denote ι f.buffer),
      (get (.var (BitVec.ofNat 256 i)) f.buffer next).run c st = (next (.var (v i))).run c st)
    (sizes : ∀ i, i ≤ bad → f.Sized (v i)) (previous : ∀ i, i < bad → f.Fits (v i))
    (invalid : ¬f.Fits (v bad)) (k : Unit → Stmt Ty.denote ι ρ) :
    (f.install xs count get ρ k).run c s = .error (.panic 0x11) := by
  let body := f.runStep xs count get c
  have stops (m i : Nat) (sum : i + m = n.toNat) (le : i ≤ bad) (a : f.Stage) :
      iterate body m i a = .error (.panic 0x11) := by
    induction m generalizing i a with
    | zero => omega
    | succ m ih =>
      rw [iterate]
      have extract : body i a =
          (f.step (ι := ι) xs count (.var (BitVec.ofNat 256 i)) (.var a.1)
            (.var (v i))).toStmt.run c a.2 := by
        simp only [body, runStep, Code.toStmt, Code.bind_apply, produce i le]
      rw [extract]
      by_cases last : i = bad
      · subst i
        rw [Code.toStmt, f.step_refused law place _ a invalid (sizes _ le) (e := .var (v bad)) rfl]
        rfl
      obtain ⟨b, success, _⟩ := f.step_run law place size i a (by omega) v
        (previous _ (by omega)) (sizes _ le)
      rw [success, Except.ok_bind]
      exact ih _ (by omega) (by omega) b
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
  simp only [install, Code.bind_apply, forRange, Expression.exact, Code.stmt, Ref.set, Ref.count, Code.exec,
    Stmt.run, size, resolved, Path.eval, Expr.eval, Except.pure_eq, Except.ok_bind]
  erw [stops n.toNat 0 (by omega) (by omega) (f.buffer.zero, _)]
  rfl

private def item (items : List t.denote) (i : Nat) : t.denote :=
  items[i]?.getD t.zero

private theorem item_eq {items : List t.denote} {i : Nat} (h : i < items.length) :
    item items i = items[i] := by simp [item, h]

private theorem enumerate (items : List t.denote) :
    (List.range items.length).map (item items) = items := by
  apply List.ext_getElem
  · simp
  · intro i _ h
    simp [item_eq h]

private theorem array_read (law : f.Correct) (place : xs.eval c = .ok p)
    (s : State) (k : Expr Ty.denote (.array t) → Stmt Ty.denote ι ρ) :
    (f.array.read xs ρ k).run c s = (k (.var (f.decode (s.view p)))).run c s := by
  let items := f.decode (s.view p)
  have len : items.length = (s.get p.count).toNat := f.decoded_length p s
  let body := fun (i : Expr Ty.denote .u256) (acc : Expr Ty.denote (.array t)) => do
    return Expr.bin .snoc acc (← f.read (ι := ι) xs i)
  have step (i : Nat) (acc : List t.denote) (below : i < (s.get p.count).toNat) :
      (body (.var (BitVec.ofNat 256 i)) (.var acc)).toStmt.run c s =
        .ok (acc ++ [item items i], s) := by
    have eq : (BitVec.ofNat 256 i).toNat = i := (BitVec.toNat_ofNat _ _).trans
      (Nat.mod_eq_of_lt (Nat.lt_trans below (s.get p.count).isLt))
    have lt : i < items.length := by omega
    simp only [body, Code.toStmt, Code.bind_apply]
    rw [f.read_at law place (j := BitVec.ofNat 256 i) rfl (eq.symm ▸ lt)]
    simp only [evm_simp, eq, item_eq lt]
    rfl
  have loop := iterate_fold (s := s) (g := fun acc i => acc ++ [item items i])
    (f := fun i a => (body (.var (BitVec.ofNat 256 i)) (.var a.1)).toStmt.run c a.2)
    (stop := (s.get p.count).toNat) step (s.get p.count).toNat 0 [] (by omega)
  rw [← List.range_eq_range', ← len, foldl_snoc, List.nil_append, enumerate] at loop
  rw [len] at loop
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
  simp only [array, Code.bind_apply, Ref.load, Code.stmt, Stmt.run, evm_simp, resolved]
  erw [loop]
  rfl

private def source (items : List t.denote) (i : Expr Ty.denote .u256) :
    Code Ty.denote ι (Expr Ty.denote t) :=
  val (.bin .item (.var items) i)

private theorem source_run {items : List t.denote} (small : items.length < 2 ^ 256)
    (i : Nat) (below : i < items.length) (s : State) (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (source items (.var (BitVec.ofNat 256 i)) ρ k).run c s =
      (k (.var (item items i))).run c s := by
  simp only [source, evm_simp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans below small),
    List.getElem?_eq_getElem below, item_eq below]

private theorem first_bad {P : Nat → Prop} (n : Nat) (bad : ¬∀ i, i < n → P i) :
    ∃ j, j < n ∧ ¬P j ∧ ∀ i, i < j → P i := by
  induction n with
  | zero => exact False.elim (bad (fun _ h => by omega))
  | succ n ih =>
    by_cases before : ∀ i, i < n → P i
    · refine ⟨n, by omega, fun ok => bad ?_, before⟩
      intro i hi
      by_cases eq : i = n
      · exact eq.symm ▸ ok
      · exact before i (by omega)
    · obtain ⟨j, lt, fail, rest⟩ := ih before
      exact ⟨j, by omega, fail, rest⟩

theorem array_correct (law : f.Correct) : f.array.Correct where
  read := by
    intro c xs p place s ι ρ k
    exact f.array_read law place s k
  write := by
    intro c xs p e items place input size fits s ι
    let n := BitVec.ofNat 256 items.length
    have len : n.toNat = items.length := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt size.1)
    have valid (i : Nat) (lt : i < n.toNat) :
        f.Fits (item items i) ∧ f.Sized (item items i) := by
      rw [len] at lt
      rw [item_eq lt]
      exact ⟨fits _ (List.getElem_mem lt), size.2 _ (List.getElem_mem lt)⟩
    obtain ⟨u, run, read, keep⟩ := f.install_run (ι := ι) law place
      (count := .un .count (.var items)) (n := n) rfl (source items) (item items)
      (fun i lt => source_run size.1 i (by omega)) valid s
    rw [len, enumerate] at read
    refine ⟨u, ?_, read, keep⟩
    intro ρ k
    simp only [array, Code.bind_apply, val, Code.stmt, Stmt.run, input, Except.pure_eq,
      Except.ok_bind]
    exact run ρ k
  refused := by
    intro c xs p e items place input size invalid s ι ρ k
    let n := BitVec.ofNat 256 items.length
    have len : n.toNat = items.length := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt size.1)
    have bad : ¬∀ i, i < items.length → f.Fits (item items i) := by
      intro all
      apply invalid
      intro x hx
      obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hx
      rw [← item_eq lt]
      exact all _ lt
    obtain ⟨j, lt, fail, prev⟩ := first_bad _ bad
    simp only [array, Code.bind_apply, val, Code.stmt, Stmt.run, input, Except.pure_eq,
      Except.ok_bind]
    refine f.install_refused law place (count := .un .count (.var items)) (n := n) rfl
      (source items) (item items) j (by omega) (fun i _ => source_run size.1 i (by omega))
      ?_ prev fail k
    intro i hi
    have inside : i < items.length := by omega
    rw [item_eq inside]
    exact size.2 _ (List.getElem_mem inside)

end Indexed

/-- One structural induction covers every composition of arrays,
products and field formats, independent of its depth. -/
theorem Schema.correct {t : Ty} (schema : Schema t) : schema.access.Correct := by
  induction schema with
  | raw t => exact Access.raw_correct t
  | pack f _ ih => exact ih.pack f
  | pair src whole _ _ left right => exact left.pair src whole right
  | array r ih => exact (Indexed.whole r.access).array_correct ih
  | packed l => exact (Indexed.shared l).array_correct trivial

theorem Measured.indexed_correct (m : Measured t) : m.indexed.Correct := by
  unfold indexed
  split
  · exact True.intro
  · exact m.representation.correct

/-- Replacement needs both a movable layout and a public value.
Otherwise the selected plan keeps every independent alternative. -/
theorem Cell.choose_iff {α : Type} {σ S} [r : Replacement α] (canMove : Bool)
    (separate : StorageData α σ S) (p : StoragePlan α) :
    choose canMove separate = p ↔
      ((canMove = false ∨ r.value = none) ∧ p = StoragePlan.accept separate) ∨
      ∃ t v, canMove = true ∧ r.value = some ⟨t, v⟩ ∧
        p = StoragePlan.accept ((Whole.packed t).data v.ofVal) := by
  rcases r with ⟨_ | ⟨t, v⟩⟩ <;> cases canMove <;> simp [choose, eq_comm]
  constructor
  · exact fun h => ⟨t, v, ⟨rfl, HEq.rfl⟩, h⟩
  · rintro ⟨_, _, ⟨rfl, he⟩, h⟩
    cases he
    exact h

/-- A load through the installed handle gives the host decoder exactly
the value it observes in the same place. -/
theorem Whole.load_decode {α : Type} {t : Ty} (f : Whole t) (decode : t.denote → α)
    {xs : Ref Ty.denote f.schema.access.storage} {p : Place f.schema.access.storage}
    (place : xs.eval c = .ok p) (s : State) :
    ∃ x : t.denote, (∀ (ρ : Ty) (k : Expr Ty.denote t → Stmt Ty.denote ι ρ),
      (((f.data decode).store xs).load ρ k).run c s = (k (.var x)).run c s) ∧
      (f.data decode).ofShape (s.view p) = decode x :=
  ⟨_, fun _ k => f.schema.correct.read place s k, rfl⟩

/-- Replacing a cell gives the source decoder its exact input and
leaves every location outside the cell alone, in either region. -/
theorem Whole.set_decode {α : Type} {t : Ty} (f : Whole t) (decode : t.denote → α)
    {xs : Ref Ty.denote f.schema.access.storage}
    {p : Place f.schema.access.storage} {e : Expr Ty.denote t} {x : t.denote}
    (place : xs.eval c = .ok p) (input : e.eval c = .ok x)
    (size : f.schema.access.Sized x) (s : State) :
    ∃ s', (∀ (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ),
      (((f.data decode).store xs).set e ρ k).run c s = (k ()).run c s') ∧
      (f.data decode).ofShape (s'.view p) = decode x ∧ State.Kept p s s' := by
  obtain ⟨s', run, stored, frame⟩ := f.schema.correct.write place input size (f.total x) s ι
  exact ⟨s', run, congrArg decode stored, frame⟩

end Omegyu.Std.Packing
