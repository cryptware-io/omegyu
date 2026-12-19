import Omegyu.Logic.Invariant
import Omegyu.Std.Finance.Covers
import Examples.Assets.Wrapped
import Omegyu.Logic.Derive
import Omegyu.Logic.CallGas
import Omegyu.Std.Security.Lock.Law

/-!
# Wrapped ether

Both deposit routes credit the sender. A withdrawal debits the sender
before paying them under the lock. The recipient can call back.
`solvency` proves that ether covers every holder's credit together after
each transaction, subject to the callback conditions in `Callbacks`.

Mutation checks with passing controls:
* Paying early, twice, to self, without checking funds or for an extra
  wei broke `withdraw_pays`. Changing the failure action broke `withdraw_rejected`.
* Replacing the balance or bypassing the receiver credit broke `deposit_credits`.
* Weakening the lock broke the route inventory and callback isolation.
* Requesting 20,000 before the stipend broke `withdraw_request`.
* Zeroing other holders' credits broke `withdraw_pays`. Dropping the
  balance assumption broke `Callbacks.in_world`.
* Overcrediting a deposit by one wei broke `deposit_solvent`. Letting
  a callback spend one extra wei broke `withdraw_solvent`. Omitting
  the receiver proof left an unsolved goal in `solvency`.
-/

namespace Examples.Wrapped

open Omegyu Omegyu.Std

/-- What the contract owes a holder, in its state as it keeps it. -/
def owed (s : Omegyu.State) (holder : Address) : U256 := (s.root State).balances holder

/-- What a holder is owed is the value at the holder's key of the balances. -/
private theorem owed_get (s : Omegyu.State) (holder : Address) :
    owed s holder = s.get ((Root.of State).place.get holder) := rfl

/-- Adding a method or bypassing the lock changes this inventory. -/
theorem routes :
    contract.methods.map Method.sig =
      [IWrapped.balanceOf.sig, IWrapped.totalSupply.sig, IWrapped.deposit.sig, IWrapped.withdraw.sig] ∧
    contract.receive = (Receiver.ofCode impl.deposit).map (·.around Lock.all) ∧
    contract.calls = [] :=
  ⟨rfl, rfl, by decide +kernel⟩

/-- The installed withdrawal has one call site. Its explicit operand
leaves room for the full value stipend within the recipient's 20,000. -/
theorem withdraw_request :
    (contract.methods.find? IWrapped.withdraw.sig.reaches).map Method.callGas =
      some [.request 17_700] := by decide +kernel

/-- All methods and the receiver reject reentry. -/
theorem refused_while_held : contract.All (Lock.Refused Lock.default) :=
  Lock.contract_all_refused Lock.default _ _ _ _ _

/-- The deposit changes one credit and emits one event. -/
structure Credited (c : Context) (s s' : Omegyu.State) : Prop where
  credited : (owed s' c.caller).toNat = (owed s c.caller).toNat + c.callvalue.toNat
  others : ∀ holder, holder ≠ c.caller → owed s' holder = owed s holder
  ether : s'.balance = s.balance
  logged : s'.logs = ⟨Event.Deposit.decl, (c.caller, c.callvalue, ())⟩ :: s.logs

/-- A successful deposit or plain ether transfer preserves every other
credit and leaves the entry lock free. -/
theorem deposit_credits (c : Context) (s s' : Omegyu.State)
    (success : (contract.handler IWrapped.deposit.sig).run c s = .ok ((), s') ∨
      contract.receiver.run c s = .ok ((), s')) :
    Credited c s s' ∧ s'.get Lock.default.place = false := by
  obtain ⟨_, unlocked, after, ok, rfl⟩ := Lock.all_write Lock.default
    (IWrapped.deposit.sig.implement impl.deposit) (by decide)
    (args := ()) (value := ()) (c := c) (s := s) (post := s') (success.elim id id)
  refine ⟨?_, unlocked⟩
  change (Code.toUnit (V := Ty.denote) impl.deposit).run c (s.set Lock.default.place true) =
    .ok ((), after) at ok
  simp only [impl, state, evm_simp] at ok
  simp [evm_simp] at ok
  obtain ⟨_, ⟨fits, rfl⟩, rfl⟩ := ok
  constructor
  · simp [owed_get, Root.place, evm_simp] at *
    bv_omega
  · intro holder other
    simp [owed_get, Root.place, evm_simp, other]
  · simp [evm_simp]
  · simp [evm_simp]

/-- A successful withdrawal paid the caller after debiting the credit
and before releasing the lock. The recipient controls the callback. -/
theorem withdraw_pays (c : Context) (s s' : Omegyu.State) (amount : U256)
    (success : (contract.handler IWrapped.withdraw.sig).run amount c s = .ok ((), s')) :
    amount ≤ owed s c.caller ∧ amount ≤ s.balance ∧ s'.get Lock.default.place = false ∧
    ∃ asked out after,
      owed asked c.caller = owed s c.caller - amount ∧
      (∀ holder, holder ≠ c.caller → owed asked holder = owed s holder) ∧
      (c.caller ≠ c.self → asked.balance = s.balance - amount) ∧
      (c.caller = c.self → asked.balance = s.balance) ∧
      asked.get Lock.default.place = true ∧
      c.oracle.respond ⟨c.toEnv, .withStipend 20_000⟩ ⟨c.caller, amount, .ether⟩ asked =
        .ok (out, after) ∧
      s' = (after.log ⟨Event.Withdrawal.decl, (c.caller, amount, ())⟩).set Lock.default.place false := by
  obtain ⟨_, unlocked, inner, ok, rfl⟩ := Lock.all_write Lock.default
    (IWrapped.withdraw.sig.implement impl.withdraw) (by decide)
    (args := (amount, ())) (value := ()) (c := c) (s := s) (post := s') success
  simp only [impl, state, owed_get, Root.place, evm_simp] at ok ⊢
  simp at ok
  obtain ⟨covered, _, ⟨_, rfl⟩, ok⟩ := ok
  split at ok
  case h_2 => cases ok
  rename_i out after receipt
  obtain ⟨asked, paid, answered⟩ := (Except.bind_eq_ok ..).mp receipt
  cases ok
  obtain ⟨enough, _, _, _, _⟩ := State.pay_keeps paid
  refine ⟨covered, ?_, unlocked, asked, out, after, ?_, ?_, ?_, ?_, ?_, answered, rfl⟩
  · simpa [State.balance_write, State.balance_record] using enough
  · rw [State.read_pay paid]
    simp [evm_simp]
  · intro holder other
    simp [State.read_pay paid, evm_simp, other]
  · intro other
    simpa [State.balance_write, State.balance_record] using State.balance_pay paid other
  · intro same
    simp only [Omegyu.State.pay, same, ↓reduceIte] at paid
    split at paid
    · cases paid; rfl
    · split at paid <;> cases paid
      rfl
  · rw [State.read_pay paid]
    simp [evm_simp]

/-- A receiver that rejects all payments from this entry cannot choose
the error the withdrawer sees. This covers insufficient ether too. -/
theorem withdraw_rejected (c : Context) (s : Omegyu.State) (amount : U256)
    (free : s.get Lock.default.place = false) (covered : amount ≤ owed s c.caller)
    (reject : ∀ asked, ∃ f, c.oracle.respond ⟨c.toEnv, .withStipend 20_000⟩
      ⟨c.caller, amount, .ether⟩ asked = .error f) :
    (contract.handler IWrapped.withdraw.sig).run amount c s =
      .error (.error Error.TransferFailed.decl []) := by
  refine (Lock.holding_call Lock.default Lock.all rfl (IWrapped.withdraw.sig.implement impl.withdraw)
    (by decide) (amount, ()) c s free).trans ?_
  simp only [impl, state, owed_get, Root.place, evm_simp] at covered ⊢
  have enough := BitVec.le_def.mp covered
  simp [Lock.default, evm_simp, covered, enough]
  split
  · rename_i out after receipt
    obtain ⟨asked, _, reply⟩ := (Except.bind_eq_ok ..).mp receipt
    obtain ⟨_, refused⟩ := reject asked
    rw [refused] at reply
    contradiction
  · rfl

/-- The caller observes the same result in worlds that keep the lock
held and agree on responses while it is held. -/
theorem isolated {o o' : Oracle} (c : Context) (keeps : o.Keeps c.self (Lock.Held Lock.default))
    (agree : o.AgreeOn o' c.self (Lock.Held Lock.default)) :
    contract.All fun m => m.mutability ≠ .view →
      ∀ (args : Values m.params) (s : Omegyu.State), s.get Lock.default.place = false →
        m.call args (c.within o') s
          = m.call args (c.within o) s := by
  refine Contract.all_around ?_
  intro (m : Method .unit) installed writes args s free
  change m ∈ entered impl.module.methods (Receiver.ofCode impl.deposit) at installed
  refine Lock.call_isolated Lock.default Lock.all rfl m writes ?_ c keeps agree args s free
  rcases List.mem_append.mp installed with method | receiver
  · simp only [IWrapped.Impl.Given.module, IWrapped.Impl.Given.handlers,
      Interface.Handlers.module, Interface.Handlers.methods, List.mem_cons, List.not_mem_nil,
      or_false] at method
    rcases method with rfl | rfl | rfl | rfl
    · exact absurd rfl writes
    · exact absurd rfl writes
    · simp only [Sig.implement, Sig.body, Sig.Out.fn, Fn.All]
      avoids_root
    · simp only [Sig.implement, Sig.body, Sig.Out.fn, Fn.All]
      avoids_root
  · obtain rfl : m = _ := List.mem_singleton.mp receiver
    simp only [Receiver.method, Fn.All]
    avoids_root

/-- Installing Wrapped in the world discharges lock preservation. -/
theorem isolated_in_world (w : World) (contracts : w.Contracts) (c : Context)
    (installed : w.code c.self = some contract.respond) (depth : Nat) {o' : Oracle}
    (agree : (w.oracle depth).AgreeOn o' c.self (Lock.Held Lock.default)) :
    contract.All fun m => m.mutability ≠ .view →
      ∀ (args : Values m.params) (s : Omegyu.State), s.get Lock.default.place = false →
        m.call args (c.within o') s
          = m.call args (c.within (w.oracle depth)) s :=
  isolated c (Lock.world_keeps Lock.default w contracts installed
    (Lock.contract_all_keeps Lock.default _ _ _ _ _) depth) agree

/-- Sum the credits in natural numbers so a total can never wrap.
Extra ether can arrive without minting a matching credit. -/
def Solvent (s : Omegyu.State) : Prop :=
  Covers s.balance.toNat (fun holder => (owed s holder).toNat)

/-- While the lock is held, external frames leave storage alone and
cannot spend Wrapped's ether. The payment has already been deducted
when the recipient gets control. -/
structure Callbacks (addr : Address) (o : Oracle) : Prop where
  frozen : Lock.Frozen Lock.default addr o
  funds : Lock.NoDebit Lock.default addr o

/-- In a DSL world the lock proves storage isolation at any depth.
The remaining external assumption concerns only ether movement. -/
theorem Callbacks.in_world (w : World) (contracts : w.Contracts) {addr : Address}
    (installed : w.code addr = some contract.respond) (depth : Nat)
    (funds : Lock.NoDebit Lock.default addr (w.oracle depth)) :
    Callbacks addr (w.oracle depth) :=
  ⟨Lock.world_frozen Lock.default w contracts installed refused_while_held depth, funds⟩

private theorem deposit_solvent :
    Invariant.Preserves Solvent Callbacks (contract.handler IWrapped.deposit.sig) := by
  intro args ctx s v post prior _ _ paid before ok
  obtain ⟨change, _⟩ := deposit_credits ctx s post (.inl ok)
  change Covers post.balance.toNat (fun a => (owed post a).toNat)
  change Covers prior.toNat (fun a => (owed s a).toNat) at before
  apply before.update ctx.caller
  · rw [change.credited, change.ether]
    omega
  · intro a other
    rw [change.others a other]

private theorem withdraw_solvent :
    Invariant.Preserves Solvent Callbacks (contract.handler IWrapped.withdraw.sig) := by
  intro args ctx s v post prior callbacks _ paid before ok
  obtain ⟨(amount : U256), _⟩ := args
  obtain ⟨enough, funded, _, asked, out, after, debit, others, sent, self, held, reply, rfl⟩ :=
    withdraw_pays ctx s post amount ok
  have storage := callbacks.frozen _ _ _ _ _ rfl held reply
  have funds := callbacks.funds _ _ _ _ _ rfl held reply
  change Covers after.balance.toNat
    (fun a => (owed (.snapshot after.storage ctx.immutables after.balance) a).toNat)
  rw [storage]
  change Covers after.balance.toNat (fun a => (owed asked a).toNat)
  change Covers prior.toNat (fun a => (owed s a).toNat) at before
  apply before.update ctx.caller
  · rw [debit, BitVec.toNat_sub_of_le enough]
    have := BitVec.le_def.mp enough
    by_cases same : ctx.caller = ctx.self
    · rw [self same] at funds
      omega
    · rw [sent same, BitVec.toNat_sub_of_le funded] at funds
      omega
  · intro a other
    rw [others a other]

/-- Deployment starts with no liabilities. Every entry preserves coverage,
including payments with empty calldata. -/
theorem solvency : Invariant contract Solvent Callbacks where
  initial := .empty fun _ _ => Covers.empty fun _ => rfl
  credit := fun _ _ _ _ more before => Covers.credit before more
  entries := by
    invariant_entries
    · exact deposit_solvent
    · exact withdraw_solvent
    · exact deposit_solvent

end Examples.Wrapped
