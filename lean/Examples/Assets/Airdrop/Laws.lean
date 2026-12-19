import Examples.Assets.Airdrop
import Omegyu.Logic.Handler
import Omegyu.Std.Crypto.Merkle.Law
import Omegyu.Std.Security.Lock.Law
import Omegyu.Std.Finance.Settlement.Law
import Omegyu.Std.Security.Restricted.Law

/-!
# Airdrop settlement

Assume the published root commits to one entitlement per index, Keccak
binds the encountered preimages, and the configured token honors
`Settlement.Faithful`. The distribution may run out of funds. A successful
claim must validate the opening and transfer the full allocation.

The control passed. Reversing the route order broke `routes`. Omitting the
lock broke `refused_while_held`. Changing the token failed
the call policy on `contract`. Paying the relayer, changing the amount, binding the leaf to the relayer
or clearing the index broke the settlement proof. Inverting the status
broke `claim_status`. Allowing replays broke `reject_replay`. Installing
the caller as token broke `configuration`.
-/

namespace Examples.Airdrop

open Omegyu Omegyu.Std

theorem routes : contract.entries.map Method.sig =
    [IAirdrop.claim.sig, IAirdrop.isClaimed.sig, IAirdrop.token.sig, IAirdrop.merkleRoot.sig] ∧
    contract.receive = none ∧ contract.calls = [.method IERC20.transfer.sig] :=
  ⟨rfl, rfl, by decide +kernel⟩

theorem refused_while_held :
    contract.All fun m => m.mutability ≠ .view → Lock.Refused Lock.default m :=
  Contract.all_around fun m _ writes => Lock.mutations_refused Lock.default m writes

variable {c : Context} {s post : State}

def claimed (s : State) (i : U256) := Bitmap.flag claims [] s i

private theorem same_claims {before after : State} (same : before.storage = after.storage)
    (i : U256) : claimed before i = claimed after i := by
  unfold claimed Bitmap.flag Bitmap.wordAt State.read
  change (@Ty.decodeAt .u256 (fun k => before.storage _) 0 : U256).getLsbD _ = _
  rw [same]
  rfl

private theorem allocation_hash (i : U256) (account : Address) (amount : U256) :
    (allocation (.var i) (.var account) (.var amount)).eval c =
      .ok (entitlement i account amount) := by
  apply Merkle.standardLeaf_ok
  rfl

/-- With a faithful token, a successful claim pays the account in a valid
opening, marks only its previously unused index, and releases the lock. -/
theorem claim_settles {book : Settlement.Ledger}
    (faithful : Settlement.Faithful book c (c.immutable Config).token)
    (i : U256) (account : Address) (amount : U256) (proof : List U256)
    (width : proof.length < 2^256)
    (ok : (contract.handler IAirdrop.claim.sig).run i account amount proof c s = .ok ((), post)) :
    claimed s i = false ∧
    Merkle.Binary.verify (entitlement i account amount) (c.immutable Config).root proof = true ∧
    (∀ j, claimed post j = if j = i then true else claimed s j) ∧
    Settlement.Balances book c s post [⟨.contract, (c.immutable Config).token, account, amount⟩] ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, after, ran, rfl⟩ := Lock.all_write Lock.default
    (IAirdrop.claim.sig.implement impl.claim) (by decide)
    (args := (i, account, amount, proof, ())) (value := ()) (c := c) (s := s)
    (post := post) ok
  change (impl.claim (.var i) (.var account) (.var amount) (.var proof)).toUnit.run c
    (s.set Lock.default.place true) = .ok ((), after) at ran
  unfold impl Code.toUnit at ran
  simp only [Code.bind_apply] at ran
  rw [Bitmap.get_run (i := i) (path := []) rfl rfl] at ran
  simp only [requireElse, Stmt.run, Expr.not, Expr.eval, UnOp.eval, Except.ok_bind,
    Except.pure_eq] at ran
  cases used : Bitmap.flag claims [] (s.set Lock.default.place true) i
  case true => rw [used] at ran; contradiction
  refine ⟨used, ?_⟩
  rw [used, ite_eq_left (by decide)] at ran
  simp only [immutable, Operand.NamedAt.named, Operand.Named.named, AsExpr.exact, Code.stmt,
    Stmt.run, Except.ok_bind, Merkle.binary, Code.bind_apply] at ran
  rw [Merkle.path_run (Merkle.sorted_ok Merkle.keccak_ok) (index := 0) rfl
    (allocation_hash i account amount) (xs := proof) rfl width] at ran
  simp only [Code.pure_apply, Stmt.run, Expr.eq, Expr.eval, BinOp.eval,
    Except.pure_eq, Except.ok_bind] at ran
  have root : (Config.Expr.root (.var ((Ty.of Config).decode c.immutables))).eval c =
      .ok (c.immutable Config).root := rfl
  erw [root, Except.ok_bind] at ran
  split at ran
  case isFalse => contradiction
  case isTrue valid =>
    simp only [decide_eq_true_eq] at valid
    constructor
    · unfold Merkle.Binary.verify
      rw [Merkle.rebuild_zero] at valid
      exact beq_iff_eq.mpr valid
    · unfold Bitmap.At.set at ran
      rw [Bitmap.write_run (i := i) (path := []) rfl rfl, Settlement.pay_ok] at ran
      obtain ⟨token, recipient, paid, returned, tokenEval, toEval, paidEval, receipt, done⟩ := ran
      cases toEval
      cases paidEval
      have fixed : (Config.Expr.token (.var ((Ty.of Config).decode c.immutables))).eval c =
          .ok (c.immutable Config).token := rfl
      erw [fixed] at tokenEval
      cases tokenEval
      obtain ⟨storage, _, _, balances⟩ := faithful.transfer _ _ _ rfl receipt
      simp only [evm_simp] at done
      cases done
      refine ⟨?_, balances.frame rfl rfl, free⟩
      intro j
      refine Eq.trans ?_ (Bitmap.write_flags claims [] (s.set Lock.default.place true) i true j)
      exact same_claims storage j

theorem claim_status (i : U256) :
    (contract.handler IAirdrop.isClaimed.sig).run i c s = .ok (claimed s i, s) := by
  change (claims.get (.var i)).toStmt.run c s = _
  unfold Code.toStmt
  rw [Bitmap.get_run (i := i) (path := []) rfl rfl]
  rfl

/-- A replay fails before consulting the token. -/
theorem reject_replay (i : U256) (account : Address) (amount : U256) (proof : List U256)
    (used : claimed s i = true) (free : s.get Lock.default.place = false) :
    (contract.handler IAirdrop.claim.sig).run i account amount proof c s =
      .error (.error Error.AlreadyClaimed.decl []) := by
  refine (Lock.holding_call Lock.default Lock.mutations rfl
    (IAirdrop.claim.sig.implement impl.claim) (by decide)
    (i, account, amount, proof, ()) c s free).trans ?_
  have stop : (impl.claim (.var i) (.var account) (.var amount) (.var proof)).toUnit.run c
      (s.set Lock.default.place true) = .error (.error Error.AlreadyClaimed.decl []) := by
    unfold impl Code.toUnit
    simp only [Code.bind_apply]
    rw [Bitmap.get_run (i := i) (path := []) rfl rfl]
    change Bitmap.flag claims [] (s.set Lock.default.place true) i = true at used
    rw [used]
    rfl
  exact congrArg (Except.map (fun v => (v.1, v.2.set Lock.default.place false))) stop

theorem configuration (token : Address) (root : U256) (ok : token ≠ 0) :
    (Fn.apply contract.ctor (token, root, ())).run c s = .ok ((token, root, ()), s) := by
  change (setup (.var token) (.var root)).toStmt.run c s = _
  unfold setup Code.toStmt
  erw [Code.bind_apply]
  have nonzero : token ≠ 0#160 := ok
  simp [evm_simp, nonzero]
  rfl

/-- Changing any other external response leaves every installed method's
outcome unchanged, including reverts. -/
theorem payment_frame (m : Method contract.immutables) (installed : m ∈ contract.entries)
    (args : Values m.params)
    {o o' : Oracle} (agree : (Surface.methods (c.immutable Config).token
      [IERC20.transfer.sig]).Agree c o o') :
    m.call args (c.within o') s = m.call args (c.within o) s :=
  contract.restricted.frame m installed args c agree s

end Examples.Airdrop
