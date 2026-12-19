import Examples.Access.Quorum
import Omegyu.Logic.Handler
import Omegyu.Logic.Box.Layer
import Omegyu.Logic.Derive
import Omegyu.Logic.Index
import Omegyu.Logic.Simp

/-!
# Approval laws

The control passed. Reversing the two routes broke `routes`. Writing
the contract's vote broke `vote`. Accepting zero broke `no_blank_approval`.
With a strict threshold, Lean checked a counterexample to `treasury_quorum`
for the lead and the first two reviewers.
-/

namespace Examples.Quorum

open Omegyu Omegyu.Dsl Omegyu.Std

variable {c : Context} {s post : State}

theorem routes : contract.entries.map Method.sig =
    [IApprovals.approveHash.sig, IERC1271.isValidSignature.sig] ∧
    contract.receive = none ∧ contract.calls = [] := ⟨rfl, rfl, by decide +kernel⟩

def active (s : State) (who : Address) : U256 := s.get (Ballot.Roots.approval.place.get who)

/-- Changing a vote replaces only the caller's digest. -/
theorem vote (digest : U256)
    (ok : (contract.handler IApprovals.approveHash.sig).run digest c s = .ok ((), post)) :
    active post c.caller = digest ∧
    (∀ who, who ≠ c.caller → active post who = active s who) ∧
    post.logs = ⟨Event.Approval.decl, (c.caller, digest, ())⟩ :: s.logs := by
  have quiet (k : Expr Ty.denote .u256 → Stmt Ty.denote .unit .unit) :
      Stmt.ReadsTo (fun x : U256 => k (.var x))
        (Ballot.store.policy.fold (seats caller) .unit k) := by
    repeat' first | exact .done _ | intro _ | constructor
  change (approvals.approveHash (.var digest)).toUnit.indexed.run c s = .ok ((), post) at ok
  have ok := Stmt.indexed_ok _ ok
  unfold approvals Code.toUnit at ok
  simp only [Code.bind_apply] at ok
  obtain ⟨_, done⟩ := (quiet _).resume ok
  simp only [evm_simp] at done
  simp [evm_simp] at done
  obtain ⟨_, rfl⟩ := done
  refine ⟨?_, ?_, ?_⟩
  · simp [active, evm_simp]
  · intro who other
    simp [active, evm_simp, other]
  · simp [evm_simp]

/-- A zero digest cannot turn default storage into an approval. -/
theorem no_blank_approval (c : Context) (s : State) :
    (contract.handler IERC1271.isValidSignature.sig).run (0 : U256) [] c s = .ok ((0xffffffff : U32), s) := by
  change (validation.isValidSignature (.var (0 : U256)) (.var [])).toStmt.indexed.run c s = _
  rfl

/-- A treasury needs its lead and two of the three reviewers. The
committee has just one seat on the outer council. -/
def treasury (lead a b d : Address) : Council :=
  .quorum 3 [.signer lead 2,
    .committee (.quorum 2 [.signer a 1, .signer b 1, .signer d 1]) 1]

private def ballot (lead a b d : Bool) : Option U32 := do
  let context (sender : Address) : Context := { self := 10, caller := sender, origin := sender }
  let policy := treasury 11 22 33 44
  let (_, initial) ← ((Fn.apply contract.ctor (toVal policy, ())).run (context 11) {}).toOption
  let mut state := initial
  for (account, yes) in [((11 : Address), lead), (22, a), (33, b), (44, d)] do
    if yes then
      let (_, post) ← ((contract.handler IApprovals.approveHash.sig).run (123 : U256) (context account) state).toOption
      state := post
  let (magic, _) ← ((contract.handler IERC1271.isValidSignature.sig).run (123 : U256) [] (context 55) state).toOption
  return magic

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The treasury approves a digest exactly when the lead and at least
two of the three reviewers approve it. -/
theorem treasury_quorum (lead a b d : Bool) :
    ballot lead a b d =
      some (if lead && ((a && b) || (b && d) || (a && d)) then 0x1626ba7e else 0xffffffff) := by
  simp only [ballot]
  rw [show toVal (treasury 11 22 33 44) =
    toVal (Council.emitNodes (treasury 11 22 33 44) #[]) from rfl]
  unfold Council.emitNodes Box.Coalgebra.emit treasury
  simp only [Box.Coalgebra.fold_eq, Box.Layer.map, Council.coalgebra, Council.project,
    Council.Layers.part1.project, Council.Layers.part2.project,
    Council.Layers.part1.family, Council.Layers.part2.family,
    Box.Family.group, Box.Family.one, Member.sortIn, Council.sortIn,
    Box.Layer.ap, Box.Layer.pure, Box.Layer.one, Box.Layer.many,
    List.append_nil, List.nil_append, List.map_cons, List.map_nil]
  cases lead <;> cases a <;> cases b <;> cases d <;> decide +kernel

end Examples.Quorum
