import Omegyu.Compile.Law.Lower.Counts

/-!
# Requirements of the source path taken

Thread the locations and interaction sites through sequencing and loops
with the source values. A failed statement keeps the requirements of its
prefix and prevents the continuation from contributing any. The proof
relates this executable traversal to the compiler's logical coverage
condition, independently of any choice of hash domain or external model.
-/

namespace Omegyu.Compile.Sim

structure Requirements where
  slots : List Slot.Access := []
  ranges : List Slot.Window := []
  sites : List (CallRecord × State) := []

namespace Requirements

def merge (q other : Requirements) : Requirements where
  slots := q.slots ++ other.slots
  ranges := q.ranges ++ other.ranges
  sites := q.sites ++ other.sites

abbrev External := CallRecord → State → Prop

def Holds (q : Requirements) (used : Slot.Footprint) (A : External) : Prop :=
  (∀ a ∈ q.slots, used a.region a.input a.offset) ∧ (∀ p ∈ q.sites, A p.1 p.2)

theorem empty (used : Slot.Footprint) (A : External) : Holds {} used A := by simp [Holds]

/-- The range predicate is independent of the choice of slot domain.
Use it to audit every count observed by an execution. -/
def Checks (q : Requirements) (used : Slot.Footprint) (A : External) (C : Slot.Window → Prop) :=
  q.Holds used A ∧ ∀ w ∈ q.ranges, C w

theorem checks_merge (q other : Requirements) (used : Slot.Footprint) (A : External)
    (C : Slot.Window → Prop) :
    (q.merge other).Checks used A C ↔ q.Checks used A C ∧ other.Checks used A C := by
  simp only [Checks, Holds, merge, List.forall_mem_append, and_assoc, and_left_comm, and_comm]

def Access (l : Layout) (used : Slot.Footprint) (C : Slot.Window → Prop)
    (r : Region) (name : String) (path : List Step) (τ : Ty) (x : τ.denote) : Prop :=
  Places l used r name path τ x ∧ ∀ w ∈ counts l r name path τ x, C w

private def touch (q : Requirements) (l : Layout) (r : Region) (name : String) (path : List Step)
    (τ : Ty) (x : τ.denote) : Requirements :=
  { q with slots := locations l r name path τ x ++ q.slots
           ranges := counts l r name path τ x ++ q.ranges }

private def ask (q : Requirements) (call : CallRecord) (s : State) : Requirements :=
  { q with sites := (call, s) :: q.sites }

private theorem holds_touch (q : Requirements) (l : Layout) (r : Region) (name : String)
    (path : List Step) (τ : Ty) (x : τ.denote) (used : Slot.Footprint) (A : External)
    (C : Slot.Window → Prop) :
    (q.touch l r name path τ x).Checks used A C ↔
      q.Checks used A C ∧ Access l used C r name path τ x := by
  simp only [Checks, Access, Holds, touch, List.forall_mem_append, places_iff]
  simp only [and_assoc, and_left_comm, and_comm]

private theorem holds_ask (q : Requirements) (call : CallRecord) (s : State)
    (used : Slot.Footprint) (A : External) (C : Slot.Window → Prop) :
    (q.ask call s).Checks used A C ↔ q.Checks used A C ∧ A call s := by
  simp only [Checks, Holds, ask, List.forall_mem_cons, and_left_comm, and_comm]

private def leaf {ι : Operand} (l : Layout) (q : Requirements) (c : Context) (s : State) :
    {τ : Ty} → Stmt Ty.denote ι τ → Requirements
  | τ, .load r => match r.path.eval c with
    | .ok path => q.touch l r.region r.name path τ (s.read r.region r.name path τ)
    | _ => q
  | _, .store (τ := τ) r e => match r.path.eval c with
    | .ok path => match e.eval c with
      | .ok x => q.touch l r.region r.name path τ x
      | _ => q
    | _ => q
  | _, .call t sig e xs gas => match t.eval c, e.eval c, xs.values c with
    | .ok to, .ok sent, .ok vs =>
      q.ask (.call ⟨to, sent, .method sig (Values.encode sig.params vs)⟩ gas) s
    | _, _, _ => q
  | _, .transfer t e gas _ => match t.eval c, e.eval c with
    | .ok to, .ok sent => q.ask (.call ⟨to, sent, .ether⟩ gas) s
    | _, _ => q
  | _, .hasCode e => match e.eval c with
    | .ok to => q.ask (.hasCode to) s
    | _ => q
  | _, .staticCall xs gas => match xs.values c with
    | .ok (to, data, ()) => q.ask (.staticCall to data gas) s
    | _ => q
  | _, .rawCall xs gas => match xs.values c with
    | .ok (to, sent, data, ()) => q.ask (.call ⟨to, sent, .raw data⟩ gas) s
    | _ => q
  | _, .delegateCall xs gas => match xs.values c with
    | .ok (to, data, ()) => q.ask (.delegate to data gas) s
    | _ => q
  | _, .create xs => match xs.values c with
    | .ok (init, value, ()) =>
      if init.length ≤ 49152 then q.ask (.create ⟨value, init, none⟩) s else q
    | _ => q
  | _, .create2 xs => match xs.values c with
    | .ok (init, salt, value, ()) =>
      if init.length ≤ 49152 then q.ask (.create ⟨value, init, some salt⟩) s else q
    | _ => q
  | _, _ => q

abbrev Answer (τ : Ty) := Except Failure (τ.denote × State)
abbrev Scan (τ : Ty) := Answer τ × Requirements

private def turns {τ : Ty} (step : Nat → τ.denote → State → Requirements → Scan τ) :
    Nat → Nat → τ.denote × State → Requirements → Scan τ
  | 0, _, value, q => (.ok value, q)
  | n + 1, i, (x, s), q =>
    match step i x s q with
    | (.error err, next) => (.error err, next)
    | (.ok value, next) => turns step n (i + 1) value next

def scan {ι : Operand} (l : Layout) :
    {τ : Ty} → Stmt Ty.denote ι τ → Context → State → Requirements → Scan τ
  | _, .bind p k, c, s, q =>
    match scan l p c s q with
    | (.error err, next) => (.error err, next)
    | (.ok (v, st), next) => scan l (k v) c st next
  | _, .ite cond yes no, c, s, q =>
    match cond.eval c with
    | .error err => (.error err, q)
    | .ok true => scan l yes c s q
    | .ok false => scan l no c s q
  | _, .loop count init body, c, s, q =>
    match count.eval c with
    | .error err => (.error err, q)
    | .ok n =>
      match init.eval c with
      | .error err => (.error err, q)
      | .ok start =>
        turns (fun i x => scan l (body (BitVec.ofNat 256 i) x) c) n.toNat 0 (start, s) q
  | _, p, c, s, q => (p.run c s, leaf l q c s p)

variable {ι : Operand} {τ : Ty} (l : Layout) (used : Slot.Footprint) (A : External)
  (c : Context)

variable (C : Slot.Window → Prop)

private def Correct (q : Requirements) (out : Scan τ) (result : Answer τ) (covered : Prop) :=
  out.1 = result ∧ (out.2.Checks used A C ↔ q.Checks used A C ∧ covered)

private theorem turns_spec (body : U256 → τ.denote → Stmt Ty.denote ι τ)
    (each : ∀ j v st q, Correct used A C q (scan l (body j v) c st q) ((body j v).run c st)
      ((body j v).Covered (Access l used C) A c st)) :
    ∀ n i (value : τ.denote × State) q,
      Correct used A C q (turns (fun j x => scan l (body (BitVec.ofNat 256 j) x) c) n i value q)
        (iterate (fun j (x, st) => (body (BitVec.ofNat 256 j) x).run c st) n i value)
        (turnsHold (fun j x => (body (BitVec.ofNat 256 j) x).Covered (Access l used C) A c)
          (fun j (x, st) => (body (BitVec.ofNat 256 j) x).run c st) n i value)
  | 0, i, value, q => by simp [Correct, turns, turnsHold, iterate, pure, Except.pure]
  | n + 1, i, (x, s), q => by
    have h := each (BitVec.ofNat 256 i) x s q
    unfold Correct at h
    simp only [turns, iterate, turnsHold, ← h.1]
    generalize scan l (body (BitVec.ofNat 256 i) x) c s q = out at *
    obtain ⟨ans, next⟩ := out
    cases ans with
    | error => simpa [Correct, bind, Except.bind] using h.2
    | ok y =>
      have rest := turns_spec body each n (i + 1) y next
      simp only [Correct] at rest
      simpa [Correct, bind, Except.bind, h.2, and_assoc] using rest

theorem audit (p : Stmt Ty.denote ι τ) (s : State) (q : Requirements) :
    (scan l p c s q).1 = p.run c s ∧
    ((scan l p c s q).2.Checks used A C ↔ q.Checks used A C ∧ p.Covered (Access l used C) A c s) := by
  induction p generalizing s q with
  | bind p k ih next =>
    have h := ih s q
    simp only [scan, Stmt.run, Stmt.Covered, ← h.1]
    generalize scan l p c s q = out at h ⊢
    obtain ⟨ans, before⟩ := out
    cases ans with
    | error => simpa [bind, Except.bind] using h.2
    | ok y =>
      obtain ⟨v, st⟩ := y
      simpa [bind, Except.bind, h.2, and_assoc] using next v st before
  | ite b t e yes no =>
    simp only [scan, Stmt.run, Stmt.Covered]
    cases b.eval c with
    | error => simp [bind, Except.bind]
    | ok chosen =>
      cases chosen
      · simpa [bind, Except.bind] using no s q
      · simpa [bind, Except.bind] using yes s q
  | loop n init body ih =>
    simp only [scan, Stmt.run, Stmt.Covered]
    cases n.eval c with
    | error => simp [bind, Except.bind]
    | ok count =>
      cases init.eval c with
      | error => simp [bind, Except.bind]
      | ok start =>
        simpa [Correct, bind, Except.bind] using
          turns_spec l used A c C body ih count.toNat 0 (start, s) q
  | load r => cases h : r.path.eval c <;> simp [scan, leaf, holds_touch, Stmt.Covered, h]
  | store r e =>
    cases he : r.path.eval c <;> cases hv : e.eval c <;>
      simp [scan, leaf, holds_touch, Stmt.Covered, he, hv]
  | call t sig e xs g =>
    cases ht : t.eval c <;> cases he : e.eval c <;> cases hv : xs.values c <;>
      simp [scan, leaf, Stmt.Covered, holds_ask, ht, he, hv]
  | transfer t e g status =>
    cases ht : t.eval c <;> cases he : e.eval c <;>
      simp [scan, leaf, Stmt.Covered, holds_ask, ht, he]
  | hasCode e =>
    cases h : e.eval c <;> simp [scan, leaf, Stmt.Covered, holds_ask, h]
  | rawCall xs g | staticCall xs g | delegateCall xs g | create xs | create2 xs =>
    cases h : xs.values c with
    | error => simp [scan, leaf, Stmt.Covered, h]
    | ok vs =>
      first | obtain ⟨a, b, d, ⟨⟩⟩ := vs | obtain ⟨a, b, ⟨⟩⟩ := vs
      simp [scan, leaf, Stmt.Covered, holds_ask, h]
      all_goals split <;> rename_i hlen <;> simp [holds_ask, hlen]
  | ret | emit | revert | panic | immutable | calldata | balance =>
    simp [scan, leaf, Stmt.Covered]

theorem scan_spec (p : Stmt Ty.denote ι τ) (s : State) (q : Requirements) :
    (scan l p c s q).1 = p.run c s ∧
    ((scan l p c s q).2.Holds used A ↔ q.Holds used A ∧ p.Covered (Places l used) A c s) := by
  have same : Access l used (fun _ => True) = Places l used := by
    funext r name path t x
    simp [Access]
  simpa only [Checks, same, implies_true, and_true] using audit l used A c (fun _ => True) p s q

def call (contract : Contract) (ctx : Context) (data : ByteArray) (st : State) : Requirements :=
  let ctx := { ctx with input := data }
  if data.size = 0 then
    match contract.receive with
    | none => {}
    | some recv => (scan contract.layout (recv.body (V := Ty.denote)).indexed ctx st {}).2
  else if 4 ≤ data.size then
    match contract.route (U256.ofBytes (data.extract 0 4)) with
    | none => {}
    | some m =>
      if m.payable = true ∨ ctx.callvalue = 0 then
        match Values.read m.params data 4 with
        | none => {}
        | some args => (scan contract.layout (Fn.apply m.body args).indexed ctx st {}).2
      else {}
  else {}

def creation (contract : Contract) (ctx : Context) (args : ByteArray) (st : State) : Requirements :=
  if contract.ctorPayable = true ∨ ctx.callvalue = 0 then
    match Values.read contract.ctorParams args 0 with
    | none => {}
    | some values =>
      (scan contract.layout (Fn.apply contract.ctor values).indexed { ctx with input := .empty } st {}).2
  else {}

theorem initial (p : Stmt Ty.denote ι τ) (s : State) :
    (scan l p c s {}).2.Holds used A ↔ p.Covered (Places l used) A c s := by
  rw [(scan_spec l used A c p s {}).2, and_iff_right (empty _ _)]

variable (contract : Contract) (ctx : Context) (R : Models ctx.self) (children : Ir.Children)

theorem call_iff (data : ByteArray) (st : State) :
    contract.Covered used ctx R children data st ↔
      (call contract ctx data st).Holds used
        (Interacts (World contract.layout used R) {ctx with input := data} children) := by
  unfold Contract.Covered call
  by_cases hz : data.size = 0
  · cases contract.receive <;> simp [hz, empty, initial]
  by_cases len : 4 ≤ data.size
  · cases contract.route (U256.ofBytes (data.extract 0 4)) with
    | none => simp [hz, len, empty]
    | some m =>
      by_cases pay : m.payable = true ∨ ctx.callvalue = 0#256
      · cases read : Values.read m.params data 4 <;> simp [hz, len, pay, read, initial, empty]
      · simp [hz, len, pay, empty]
  · simp [hz, len, empty]

theorem creation_iff (args : ByteArray) (st : State) :
    contract.CtorCovered used ctx R children args st ↔
      (creation contract ctx args st).Holds used
        (Interacts (World contract.layout used R) {ctx with input := .empty} children) := by
  unfold Contract.CtorCovered creation
  by_cases pay : contract.ctorPayable = true ∨ ctx.callvalue = 0#256
  · cases Values.read contract.ctorParams args 0 <;> simp [pay, initial, empty]
  · simp [pay, empty]

end Requirements
end Omegyu.Compile.Sim
