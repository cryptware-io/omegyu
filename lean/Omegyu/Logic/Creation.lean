import Omegyu.Logic.World

/-!
# Creation in the source world

Once a nonce has been reserved a collision or failed constructor
restores everything else. Successful construction makes the paired
runtime callable in the same transaction and after settlement.

Isolated changes rejected with a passing control

| Mutation | Rejected at |
|---|---|
| Reserve a nonce at depth zero | `create_depth` |
| Refuse when the balance equals the endowment | `create_collision` |
| Restore the original nonce on collision | `create_collision` |
| Discard the destination's earlier balance | `initial_accounts` |
| Restore the original nonce on constructor failure | `create_revert` |
| Ignore the installed image when looking up runtime code | `create_install` |
-/

namespace Omegyu.World

variable {w : World} {inner : Oracle} {env : Env} {req : CreationRequest} {s : State}
  {target : Address}

theorem create_depth (w : World) (env : Env) (req : CreationRequest) (s : State) :
    (w.oracle 0).create env req s = (0, s) := rfl

theorem create_refused (no : s.nonce = -1 ∨ s.balance < req.value) :
    w.create inner env req s = (0, s) := by
  simp only [create, no, ↓reduceIte]

theorem create_collision (room : s.nonce ≠ -1) (funds : ¬s.balance < req.value)
    (at_ : req.target env.self s.nonce = target)
    (taken : (w.code target).isSome = true ∨ (s.account env.self target).nonce ≠ 0 ∨
      (s.account env.self target).created.isSome = true) :
    w.create inner env req s = (0, { s with nonce := s.nonce + 1 }) := by
  simp only [create, room, funds, or_self, ↓reduceIte, at_, Bool.or_eq_true,
    bne_iff_ne, or_assoc, taken, or_true]

/-- The child sees a blank account with any prior balance and the
endowment. The creator has already paid and reserved the nonce. -/
theorem initial_accounts (s : State) {self : Address} (other : self ≠ target) (value : U256) :
    let child := initial { s with nonce := s.nonce + 1 } self target value
    child.toAccount = { nonce := 1, balance := (s.others target).balance + value } ∧
    child.account target self =
      { s.toAccount with nonce := s.nonce + 1, balance := s.balance - value } := by
  simp [initial, State.holds, State.account, other, Ne.symm other]

/-- The preconditions common to both outcomes of a constructor. -/
structure Entry (w : World) (env : Env) (req : CreationRequest) (s : State)
    (target : Address) : Prop where
  room : s.nonce ≠ -1
  funds : ¬s.balance < req.value
  address : req.target env.self s.nonce = target
  direct : w.code target = none
  fresh : (s.account env.self target).nonce = 0
  absent : (s.account env.self target).created = none

theorem create_revert (entry : Entry w env req s target) {failure : Failure}
    (failed : w.construct
      { env with self := target, caller := env.self, callvalue := req.value, oracle := inner }
      req.bytes (initial { s with nonce := s.nonce + 1 } env.self target req.value) =
        .error failure) :
    w.create inner env req s = (0, { s with nonce := s.nonce + 1 }) := by
  simp only [create, entry.room, entry.funds, or_self, ↓reduceIte, entry.address, entry.direct,
    entry.fresh, entry.absent, Option.isSome, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, failed]

theorem create_install (entry : Entry w env req s target) (nonempty : req.bytes.size ≠ 0)
    {image : ContractImage} (known : w.image req.bytes = some image) {after : State}
    (ran : image.deploy
      { env with self := target, caller := env.self, callvalue := req.value, oracle := inner }
      (initial { s with nonce := s.nonce + 1 } env.self target req.value) .plain = .ok after) :
    let result := w.create inner env req s
    let child := result.2.account env.self target
    result.1 = target ∧ child = { after.toAccount with created := some req.bytes } ∧
      w.lookup target child = some image.run ∧
      w.lookup target { child with transient := fun _ => 0 } = some image.run := by
  simp only [create, entry.room, entry.funds, or_self, ↓reduceIte, entry.address, entry.direct,
    entry.fresh, entry.absent, Option.isSome, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, construct, nonempty, known, ran, bind, Except.bind, pure, Except.pure]
  simp [lookup, entry.direct, known]

end Omegyu.World
