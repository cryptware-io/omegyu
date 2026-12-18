import Omegyu.Compile.Law.Sound.Metered

/-!
# Funded creation

Inspect the executable creation prefix with the actual constructor arguments
appended as data. Only a successful constructor pays for code deposit.
-/

namespace Omegyu.Compile

open Evm.Gas Resources

variable {c : Contract} {p : Compiled} {t : Envelope} {b : Evm.Block}
  {w start rollback : Evm.World} {args : ByteArray} {share : Bool}
  {oracle : Evm.Gas.Oracle .prague} {replies : Stack.Replies oracle}
  {r : Receipt t} {fuel : Nat} {a : Estimate}

namespace Deployment

def message (t : Envelope) (w : Evm.World) : Evm.Message :=
  t.message (t.target w) .empty

def estimate (p : Compiled) (replies : Stack.Replies oracle) (fuel : Nat := 1024) :
    Option Estimate :=
  (Stack.checked (Stack.image p.creation) replies).solve fuel { input := Route.receive.input }

/-- The immutable suffix has a fixed length for every possible constructor result. -/
def deposit (c : Contract) (p : Compiled) : Nat :=
  (p.runtime.size + 32 * c.ctorResult.size) * Evm.Fork.prague.system.depositPerByte

/-- A deployment must fund both the constructor and installation of the
entire image. The fee event consumes no additional memory or stack. -/
def cost (c : Contract) (p : Compiled) (a : Estimate) : Estimate :=
  { a with work := a.work + deposit c p }

variable {limit : Budget}

theorem grant {spent bound : Nat} (fits : (cost c p a).Fits limit) (allowed : a.Allows spent)
    (le : spent ≤ bound) :
    a.localGas + spent + deposit c p ≤ limit.gas.eval bound := by
  have local_eq : (cost c p a).localGas = a.localGas + deposit c p := by
    simp only [Estimate.localGas, cost]
    omega
  have gas := fits.2.2
  cases h : limit.gas <;> rw [h] at gas <;> simp only [GasLimit.eval]
  · obtain ⟨k, eq, total⟩ := gas
    cases callsEq : a.calls <;> simp only [Estimate.totalGas,
      show (cost c p a).calls = a.calls from rfl, callsEq, Option.map, Option.some.injEq] at eq
    · contradiction
    have := allowed _ callsEq
    omega
  · omega

def Opens (t : Envelope) (b : Evm.Block) (w rollback start : Evm.World) : Prop :=
  (t.prepaid b w).beginCreation t.sender (t.target w) t.value = .enter rollback start

theorem frame (creation : t.to = none) (nonempty : t.data.size ≠ 0)
    (billed : transact oracle t b w = .ok r) (opened : Opens t b w rollback start) :
    let f := Evm.Frame.enter b (message t w) start
    r.rollback = rollback ∧
    ∃ (body : Answer (t.budget .prague) 0) (actual : Answer (t.budget .prague) (active f)),
      r.answer = body.deposit ∧
      run oracle w (t.budget .prague + 1) _ (Nat.lt_succ_self _) 0
        (t.warm b w (t.target w)) f (Nat.zero_le _) = .ok actual ∧
      actual.ledger.events = body.ledger.events ∧
      (⟨actual.left, actual.result⟩ : (l : Nat) × Exit l) = ⟨body.left, body.result⟩ := by
  unfold Opens at opened
  rcases (Evm.Fork.conformance billed).origin with ⟨_, refused, _⟩ | ⟨req, init, src⟩
  · rw [opened] at refused; contradiction
  have began := init.creation creation
  rw [opened] at began
  obtain ⟨rfl, rfl⟩ := Evm.Creation.Start.enter.inj began
  have dest := init.destination.trans creation
  have code : req.msg.code = t.data := by simp [init.code, creation]
  have native : req.native = false := by simp [Request.native, dest]
  unfold Evm.Fork.Source at src
  rw [ite_eq_right (by simp [native])] at src
  obtain ⟨body, eq, exec⟩ := src
  rw [ite_eq_right (by rwa [code])] at exec
  obtain ⟨actual, ran, trace, outcome⟩ := exec
  have msg : req.msg = message t w := by
    obtain ⟨caller, origin, txn, value, writable⟩ := init.context
    change Evm.Message.mk req.msg.self req.msg.code req.msg.codeAddress req.msg.caller
      req.msg.origin req.msg.tx req.msg.value req.msg.data req.msg.static = _
    simp only [message, Envelope.message, init.target, code, dest, caller, origin, txn, value,
      init.data, writable, creation, Option.isNone_none, ↓reduceIte]
  dsimp only
  rw [init.depth, init.snapshot, init.journal, ← init.block] at ran
  rw [← msg, ← init.block]
  exact ⟨rfl, body, actual, by simpa [dest] using eq, ran, trace, outcome⟩

/-- The successful deposit is a final fee event. Remove it before
counting child costs so the deposit is reserved exactly once. -/
def otherGas (r : Receipt t) : Nat :=
  (History.children 0 (if r.success then r.events.dropLast else r.events)).gross

/-- The constructor owns the deposit. Count actual child execution only
once in additive budgets. Peaks are local to the constructor. -/
structure Holds (limit : Budget) (r : Receipt t) : Prop where
  gas : r.events.gross ≤ limit.gas.eval (otherGas r)
  memory : (r.events.usage 0).memory ≤ limit.memory
  stack : (r.events.usage 0).stack ≤ limit.stack

private theorem children_le (body : Answer (t.budget .prague) 0) (h : r.answer = body.deposit) :
    (body.ledger.events.children 0).gross ≤ otherGas r := by
  obtain ⟨_, out, _, _, _⟩ := r
  change out = body.deposit at h
  obtain ⟨left, exit, ledger⟩ := body
  cases exit <;> simp only [Answer.deposit] at h
  all_goals repeat' split at h
  all_goals cases h <;> simp [otherGas, Receipt.success, Receipt.events, Ledger.finish, History.children, History.gross_append]

/-- Recover the reference result before deposit. The estimate reserves
enough gas to install any possible result of the declared type. -/
theorem reference (compiled : compile c share = .ok p) (creation : t.to = none)
    (payload : t.data = p.creation ++ args) (billed : transact oracle t b w = .ok r)
    (opened : Opens t b w rollback start)
    (found : estimate p replies fuel = some a)
    (fits : (cost c p a).Fits limit)
    (enough : limit.gas.eval (otherGas r) ≤ t.budget .prague)
    (children : a.invokes → Replay.Children oracle w 0 (t.budget .prague) (t.warm b w (t.target w))
      (.enter b (message t w) start)) :
    r.rollback = rollback ∧ ∃ (body : Answer (t.budget .prague) 0) (n : Nat),
      r.answer = body.deposit ∧ Evm.Fork.failed body.result = false ∧
      deposit c p ≤ body.left ∧
      t.budget .prague + deposit c p ≤ body.left + limit.gas.eval (otherGas r) ∧
      (r.events.usage 0).memory ≤ limit.memory ∧ (r.events.usage 0).stack ≤ limit.stack ∧
      Evm.execute n b (message t w) start .unbounded = Replay.result start body.result := by
  have nonempty : t.data.size ≠ 0 := by
    obtain ⟨-, _, _, _, _, _, _, _, _, image, _⟩ := compile_inv compiled
    rw [payload, image, ByteArray.size_append, ByteArray.size_append]
    have := p.nonempty
    omega
  obtain ⟨back, body, actual, eq, ran, trace, outcome⟩ := frame creation nonempty billed opened
  have code : (message t w).code = t.data := by simp [message, Envelope.message, creation]
  let model := Stack.checked (Stack.image p.creation) replies
  have entry : model.holds { input := Route.receive.input } w 0 (t.warm b w (t.target w))
      (Evm.Frame.enter b (message t w) start) :=
    ⟨Stack.enter b start (code.trans payload) (Route.input_holds (r := .receive) rfl
      (by simp [Route.Selects, message, Envelope.message, creation])),
      Stack.Access.blank_holds _ (Evm.Frame.enter b (message t w) start), Stack.Slice.empty _, Stack.Cells.empty, True.intro⟩
  have cov := model.safe entry found ran
  conv at cov => arg 2; rw [entry_empty b (message t w) start Evm.Op.decode]
  have peaks := cov.holds a.fits_budget
  have le : (actual.ledger.events.children 0).gross ≤ otherGas r := by
    rw [trace]
    exact children_le body eq
  have cost := grant fits cov.calls le
  have funds := Nat.le_trans cost enough
  have usage : r.events.usage 0 = actual.ledger.events.usage 0 := by
    rw [Receipt.events, eq, History.usage_deposit, trace]
  have accepted := model.funded entry found (entry_empty ..) ran (Nat.le_of_add_right_le funds)
  have debit := cov.debit
  simp only [Nat.zero_max, show Memory.price 0 = 0 from rfl, Nat.add_zero] at debit
  have paid := actual.ledger.paid
  rw [History.split 0] at paid
  have same : actual.left = body.left := congrArg Sigma.fst outcome
  have room : deposit c p ≤ body.left := by unfold Estimate.localGas at funds; omega
  obtain ⟨n, run⟩ := Replay.restores model
    (fun h ok => Stack.checked_local (image := Stack.image p.creation) (replies := replies) h ok)
    entry found children (.refl _) .start ran accepted
  refine ⟨back, body, n, eq, ?_, room, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun x : (n : Nat) × Exit n => Evm.Fork.failed x.2) outcome).symm.trans accepted
  · unfold Estimate.localGas at cost
    omega
  · rw [usage]
    exact Nat.le_trans peaks.2.1 fits.2.1
  · rw [usage]
    exact Nat.le_trans peaks.2.2 fits.1
  · rw [Evm.execute, ite_eq_right (by rwa [code])]
    exact run.trans (congrArg (fun x : (n : Nat) × Exit n => Replay.result start x.2) outcome)

end Deployment

/-- The block and envelope determine all the facts read by the DSL.
Only external behavior is supplied separately. -/
def invocation (t : Envelope) (b : Evm.Block) (addr : Address) (external : Oracle)
    (words : List U256 := []) : Context :=
  { toBlock := b, self := addr, caller := t.sender, origin := t.sender, tx := t.tx,
    callvalue := t.value, oracle := external, immutables := words }

namespace Deployment

variable {used : Slot.Footprint} {st : State} {external : Oracle}

/-- A deployment receipt records the exact installed image, the state
immediately before installation and the world after settlement. -/
def Settled (c : Contract) (p : Compiled) (used : Slot.Footprint)
    {addr : Address} (R : Sim.Models addr) (r : Receipt t) : Except Failure State → Prop
  | .ok state => ∃ after j,
      let image := p.runtime ++ wordBytes state.immutables
      r.answer.result = .returned image after j ∧
      Represents c used R state after ∧
      Installed c p addr state.immutables (after.installCode addr image) ∧
      r.settled = r.finalize (after.installCode addr image)
  | .error failure => r.answer.result = .reverted failure.data ∧ r.settled = r.finalize r.rollback

theorem settle {R : Sim.Models (t.target w)} {body : Answer (t.budget .prague) 0}
    (compiled : compile c share = .ok p) (creation : t.to = none)
    (target : r.target = t.target w) (charge : r.answer = body.deposit)
    (live : Evm.Fork.failed body.result = false) (reserve : deposit c p ≤ body.left)
    (agrees : Deployed c used R start p.runtime
      (c.deploy (invocation t b (t.target w) external) args st) (Replay.result start body.result)) :
    Settled c p used R r (c.deploy (invocation t b (t.target w) external) args st) ∧
      body.left ≤ r.answer.left + deposit c p := by
  obtain ⟨left, exit, ledger⟩ := body
  cases exit <;> try contradiction
  all_goals
    cases source : c.deploy (invocation t b (t.target w) external) args st <;> rw [source] at agrees
    all_goals simp only [Replay.result, Exit.visible, Exit.world, Deployed] at agrees
    all_goals try contradiction
  · rename_i data after j state
    obtain ⟨rfl, related⟩ := agrees
    obtain ⟨typed, fits, first⟩ := deployed_image compiled source
    let image := p.runtime ++ wordBytes state.immutables
    have room : image.size * depositPerByte ≤ left := by
      obtain ⟨v, words⟩ := typed
      simp only [image, ByteArray.size_append, size_wordBytes, words, Ty.length_encode _ _ c.fixed]
      exact reserve
    have charged : r.answer = ⟨left - image.size * depositPerByte, .returned image after j,
        ledger.finish (Nat.sub_le _ _)⟩ := by
      rw [charge]
      simp only [Answer.deposit, image, Nat.not_lt.mpr fits, first, or_self, ↓reduceIte]
      rw [ite_eq_left room]
    constructor
    case right =>
      rw [charged]
      change left ≤ left - image.size * depositPerByte + deposit c p
      obtain ⟨v, words⟩ := typed
      simp only [image, ByteArray.size_append, size_wordBytes, words, Ty.length_encode _ _ c.fixed]
      change left ≤ left - deposit c p + deposit c p
      omega
    have paid : r.answer.result = .returned image after j := by rw [charged]
    refine ⟨after, j, paid, related, ⟨⟨share, compiled⟩, typed, ?_⟩, ?_⟩
    · constructor
      · rw [Evm.World.installCode_account]
      · right
        rw [Evm.World.installCode_account]
        dsimp only
        rw [ByteArray.size_append]
        have := p.nonempty
        omega
    · simp [Receipt.settled, paid, creation, target, image]
  · obtain ⟨rfl, _⟩ := agrees
    rename_i failure _
    have reverted : r.answer.result = .reverted failure.data := by rw [charge]; rfl
    exact ⟨⟨reverted, by simp [Receipt.settled, reverted]⟩, by rw [charge]; exact Nat.le_add_right ..⟩

theorem metered {R : Sim.Models (t.target w)}
    (compiled : compile c share = .ok p) (creation : t.to = none)
    (payload : t.data = p.creation ++ args) (billed : transact oracle t b w = .ok r)
    (opened : Opens t b w rollback start)
    (found : estimate p replies fuel = some a)
    (fits : (cost c p a).Fits limit)
    (enough : limit.gas.eval (otherGas r) ≤ t.budget .prague)
    (capacity : Capacity.Constructor c p)
    (separates : Hash.Separates keccakWords used c.layout)
    (represents : Represents c used R st start)
    (covered : c.CtorCovered used (invocation t b (t.target w) external) R
      (machineChildren b (message t w)) args st)
    (children : a.invokes → Replay.Children oracle w 0 (t.budget .prague) (t.warm b w (t.target w))
      (.enter b (message t w) start)) :
    r.rollback = rollback ∧
    Holds limit r ∧ r.gasUsed ≤ max (Evm.Fork.prague.fees.floor t) (t.intrinsic .prague + limit.gas.eval (otherGas r)) ∧
    Settled c p used R r (c.deploy (invocation t b (t.target w) external) args st) := by
  obtain ⟨back, body, n, charge, live, reserve, cost, memory, stack, replay⟩ :=
    reference compiled creation payload billed opened found fits enough children
  have code : (message t w).code = t.data := by simp [message, Envelope.message, creation]
  have empty : (message t w).data = .empty := by simp [message, Envelope.message, creation]
  have proof := Compile.deploy_sound (block := b) compiled separates (code.trans payload)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ represents (by rw [code]; exact Evm.Fork.data_size billed)
    empty covered n .unbounded
  rw [replay] at proof
  obtain ⟨settled, left⟩ := settle compiled creation (Evm.Fork.conformance billed).target charge live reserve
    (proof.of_fits (Replay.result_live ..) (fun _ => capacity rfl empty))
  have balance := r.balance
  have bill : r.gasUsed ≤ max (Evm.Fork.prague.fees.floor t) r.gross :=
    by unfold Receipt.gasUsed; omega
  unfold Envelope.budget at cost
  unfold Receipt.gross at balance bill
  exact ⟨back, ⟨by omega, memory, stack⟩, by omega, settled⟩

end Deployment
end Omegyu.Compile
