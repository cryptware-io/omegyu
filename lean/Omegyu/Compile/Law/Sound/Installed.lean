import Omegyu.Compile.Law.Sound
import Omegyu.Evm.Law.Code

/-!
# From the constructor to calls on installed code

The constructor executes in a world prepared for creation. Its return
becomes the account's code. The following call can start from that state
without assuming the bytes or the value of an immutable.

Isolated mutations with passing controls

| Change | Rejected at |
|---|---|
| Clear prior logs on installation | `Represents.install` |
| Ignore the value credited on entry | `Represents.credit` |
| Clear executing code on return | `Installed.execute` |
| Load the host's code during delegation | `Installed.call_sound` |
| Start the next message with zero credit or empty code | `Installed.calls` |
| Expose the image as return data or omit the suffix | `deploy_call_sound` |
-/

namespace Omegyu.Compile

variable {backend : Target}

open Omegyu.Evm (Block Message execute)

variable {owner : Address} {C : Contract} {out : Compiled backend}
  {used : Slot.Footprint} {st : State} {world : Evm.World}

/-- An arbitrary model may describe the owner's old code. Transport it
through installation, comparing accounts by lookup so that credits at
other addresses commute with installation regardless of insertion order. -/
def Sim.Models.installed (R : Sim.Models owner) (image : ByteArray) : Sim.Models owner where
  rel o w := ∃ old, R.rel o old ∧ w.transient = old.transient ∧ w.logs = old.logs ∧
    (∀ a, w.account a = (old.installCode owner image).account a) ∧
    (∀ a, w.accounts.contains a = (old.installCode owner image).accounts.contains a)
  balance o w h a ne := by
    obtain ⟨old, prev, _, _, accounts, _⟩ := h
    rw [accounts, Evm.World.installCode, Evm.World.account_insert, ite_eq_right (Ne.symm ne)]
    exact R.balance o old prev a ne
  credit o w a amount ne h := by
    obtain ⟨old, prev, transient, logs, accounts, present⟩ := h
    have same : w.account a = old.account a := by
      rw [accounts, Evm.World.installCode, Evm.World.account_insert, ite_eq_right (Ne.symm ne)]
    refine ⟨_, R.credit o old a amount ne prev, transient, logs, ?_, ?_⟩
    · intro b
      have paid (u : Evm.World) (x : Address) : (u.credit a amount).account x =
          if a = x then { u.account a with balance := (u.account a).balance + amount }
          else u.account x := Evm.World.account_insert ..
      have put (u : Evm.World) : (u.installCode owner image).account b =
          if owner = b then { u.account owner with code := image } else u.account b :=
        Evm.World.account_insert ..
      rw [paid, put, paid, paid, same, accounts, put, ite_eq_right ne]
      by_cases eq : a = b
      · subst b; simp [Ne.symm ne]
      · simp [eq]
    · intro b
      have paid (u : Evm.World) : (u.credit a amount).accounts.contains b =
          (a == b || u.accounts.contains b) := Evm.World.contains_insert ..
      have put (u : Evm.World) : (u.installCode owner image).accounts.contains b =
          (owner == b || u.accounts.contains b) := Evm.World.contains_insert ..
      rw [paid, put, paid, present, put, Bool.or_left_comm]

/-- Installation changes only code, so the constructor's state still
represents the account at the start of a call. -/
theorem Represents.install {R : Sim.Models owner} (h : Represents C used R st world)
    (image : ByteArray) :
    Represents C used (R.installed image) st (world.installCode owner image) := by
  obtain ⟨m, state, storage, transient, balance, nonce, code, present,
    storageOf, transientOf, logsOf, logs⟩ := h
  refine ⟨{ m with world := m.world.installCode owner image }, ?_, ?_⟩
  · refine ⟨state.kept, state.canonical, state.balance,
      ⟨m.world, state.others, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, state.logs, ?_⟩
    dsimp only
    rw [Evm.World.installCode_account]
    exact state.nonce
  · refine ⟨?_, transient, ?_, ?_, ?_, ?_, ?_, transientOf, logsOf, logs⟩
    · intro k
      simp only [Evm.World.sload, Evm.World.installCode_account]
      exact storage k
    · intro a
      have bal := balance a
      simp only [Ir.Machine.holds] at bal ⊢
      simp only [Evm.World.installCode, Evm.World.account_insert]
      by_cases eq : owner = a
      · subst a; simpa using bal
      · simpa [eq] using bal
    · intro a
      simp only [Evm.World.installCode, Evm.World.account_insert]
      split <;> apply nonce
    · intro a
      simp only [Evm.World.installCode, Evm.World.account_insert]
      split
      · rfl
      · exact code a
    · intro a
      unfold Evm.World.installCode
      rw [Evm.World.contains_insert, Evm.World.contains_insert, present]
      simp [BEq.comm]
    · intro a ne k
      simp only [Evm.World.sload, Evm.World.installCode, Evm.World.account_insert,
        Ne.symm ne, ↓reduceIte]
      exact storageOf a ne k

/-- The implementation and its constructor result at a particular address.
For a delegate call the host can be a different account. -/
structure Installed (C : Contract) (out : Compiled backend) (target : Address)
    (words : List U256) (world : Evm.World) : Prop where
  compiled : ∃ share, compile C share backend = .ok out
  typed : ∃ v : C.ctorResult.denote, words = C.ctorResult.encode v
  account : world.CodeAt target (out.runtime ++ wordBytes words)

variable {target : Address} {words : List U256}

/-- The same constructor result is available even after arbitrary other code runs. -/
theorem Installed.execute (h : Installed C out target words world)
    (fuel : Nat) (block : Block) (msg : Message) (limits : Evm.Limits := .machine) :
    Installed C out target words (Evm.execute fuel block msg world limits).world :=
  ⟨h.compiled, h.typed, h.account.execute fuel block msg limits⟩

/-- Read the code at the implementation address, replacing any code
supplied by the caller. -/
def loadCode (world : Evm.World) (target : Address) (msg : Message) : Message :=
  { msg with code := (world.account target).code }

/-- Execute the installed bytes. The source reads the result bound by
installation, including when the storage belongs to a delegate host. -/
theorem Installed.call_sound (h : Installed C out target words world)
    (separates : Hash.Separates keccakWords used C.layout)
    {ctx : Context} {block : Block} {msg : Message} (facts : Fits ctx block msg)
    {R : Sim.Models ctx.self} (represents : Represents C used R st world)
    (small : msg.data.size < 2 ^ 64)
    (covered : C.Covered used { ctx with immutables := words } R
      (machineChildren block (loadCode world target msg)) msg.data st)
    (fuel : Nat) :
    Ended world msg.static (CallLimit C out block (loadCode world target msg) world)
      (Matches C used R world (C.call { ctx with immutables := words } msg.data st))
      (Evm.execute fuel block (loadCode world target msg) world) := by
  obtain ⟨share, compiled⟩ := h.compiled
  exact Compile.call_sound (ctx := { ctx with immutables := words })
    (msg := loadCode world target msg) compiled separates h.account.code h.typed
    ⟨facts.self, facts.caller, facts.origin, facts.value, facts.sameBlock, facts.sameTx⟩
    represents small covered fuel

/-- A top-level message can carry funds from outside the modeled
accounts. The credit leaves all storage, code, and earlier events intact. -/
theorem Represents.credit {R : Sim.Models owner} (h : Represents C used R st world)
    (value : U256) :
    Represents C used R { st with balance := st.balance + value } (world.credit owner value) := by
  obtain ⟨m, state, storage, transient, balance, nonce, code, present,
    storageOf, transientOf, logsOf, logs⟩ := h
  refine ⟨{ m with balance := m.balance + value }, ?_, ?_⟩
  · exact ⟨state.kept, state.canonical, congrArg (· + value) state.balance,
      state.others, state.logs, state.nonce⟩
  · refine ⟨?_, transient, ?_, ?_, ?_, ?_, ?_, transientOf, logsOf, logs⟩
    · intro k
      simp only [Evm.World.credit, Evm.World.sload, Evm.World.account_insert, ↓reduceIte]
      exact storage k
    · intro a
      by_cases eq : owner = a
      · subst a; simp [Evm.World.credit, Evm.World.account_insert, balance, Ir.Machine.holds]
      · simp [Evm.World.credit, Evm.World.account_insert, eq, Ne.symm eq, balance, Ir.Machine.holds]
    · intro a
      by_cases eq : owner = a <;> simp [Evm.World.credit, Evm.World.account_insert, eq, nonce]
    · intro a
      by_cases eq : owner = a <;> simp [Evm.World.credit, Evm.World.account_insert, eq, code]
    · intro a
      by_cases eq : owner = a <;> simp [Evm.World.credit, present, eq]
    · intro a ne k
      simp only [Evm.World.sload, Evm.World.credit, Evm.World.account_insert,
        Ne.symm ne, ↓reduceIte]
      exact storageOf a ne k

/-- Each next invocation starts at the installed account. It uses the
same block, sender, value and input on both sides. The endowment of the
call is credited from outside the two worlds, as in `Check.call`. -/
def CallsSound (C : Contract) (out : Compiled backend) (used : Slot.Footprint) {owner : Address}
    (R : Sim.Models owner) (words : List U256) (st : State) (world : Evm.World) : Prop :=
  ∀ (env : Context) (data : ByteArray) (static : Bool) (fuel : Nat),
    let ctx := { env with self := owner, immutables := words }
    let paid := world.credit owner ctx.callvalue
    let source := { st with balance := st.balance + ctx.callvalue }
    let msg : Message :=
      { self := owner, caller := ctx.caller, origin := ctx.origin, tx := ctx.tx
        value := ctx.callvalue, data, static, code := (paid.account owner).code }
    data.size < 2 ^ 64 →
    C.Covered used ctx R (machineChildren ctx.toBlock msg) data source →
    Ended paid static (CallLimit C out ctx.toBlock msg paid)
      (Matches C used R paid (C.call ctx data source))
      (execute fuel ctx.toBlock msg paid)

/-- Start a direct call using only the installed implementation and
the related states. No code, immutable value or message equality is assumed. -/
theorem Installed.calls (h : Installed C out owner words world)
    (separates : Hash.Separates keccakWords used C.layout)
    {R : Sim.Models owner} (represents : Represents C used R st world) :
    CallsSound C out used R words st world := by
  intro env data static fuel ctx paid source msg small covered
  have loaded : Installed C out owner words paid :=
    ⟨h.compiled, h.typed, h.account.credit owner ctx.callvalue⟩
  exact loaded.call_sound separates (ctx := ctx) (block := ctx.toBlock) (msg := msg)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (represents.credit ctx.callvalue) small covered fuel

/-- A constructor return accepted by the machine installs these bytes
without disturbing the state. This also describes the continuation of an
entered CREATE or CREATE2 frame. -/
structure Installation (C : Contract) (out : Compiled backend) (used : Slot.Footprint)
    {owner : Address} (R : Sim.Models owner) (after : State)
    (w : Evm.World) (image : ByteArray) : Prop where
  image_eq : image = out.runtime ++ wordBytes after.immutables
  resume : ∀ (scene : Evm.Scene) (rollback initial : Evm.World),
    scene.afterCreate owner (.enter rollback initial) (.returned image) w =
      (owner.toWord, { scene with world := w.installCode owner image, returndata := .empty })
  installed : Installed C out owner after.immutables (w.installCode owner image)
  represents : Represents C used (R.installed image) after (w.installCode owner image)
  calls : CallsSound C out used (R.installed image) after.immutables after (w.installCode owner image)

/-- Constructor execution and the next call, for any successfully compiled
contract. If the constructor returns, its actual return is installed and
all covered calls from the resulting state agree with the DSL up to the
machine's exceptional ends. A reverting constructor gives no installation. -/
theorem deploy_call_sound {share : Bool} (compiled : compile C share backend = .ok out)
    (separates : Hash.Separates keccakWords used C.layout) {ctx : Context}
    {block : Block} {msg : Message} {args : ByteArray}
    (code : msg.code = out.creation ++ args) (facts : Fits ctx block msg)
    {R : Sim.Models ctx.self} (represents : Represents C used R st world)
    (small : msg.code.size < 2 ^ 64)
    (noInput : msg.data = .empty)
    (covered : C.CtorCovered used ctx R (machineChildren block msg) args st)
    (fuel : Nat) :
    let r := execute fuel block msg world
    Ended world msg.static (DeployLimit C out block msg world)
      (Deployed C used R world out.runtime (C.deploy ctx args st)) r ∧
    ∀ image, r.outcome = .returned image →
      ∃ after, C.deploy ctx args st = .ok after ∧ Installation C out used R after r.world image := by
  have sound := deploy_sound compiled separates code facts represents small noInput covered fuel
  refine ⟨sound, ?_⟩
  generalize execute fuel block msg world = r at sound ⊢
  intro image returned
  obtain ⟨outcome, w⟩ := r
  cases returned
  rcases sound with exhausted | ⟨panic, _⟩ | ⟨_, refused | value, _⟩ | matched
  · cases exhausted
  · cases panic
  · cases refused
  · cases value
  cases source : C.deploy ctx args st with
  | error =>
    rw [source] at matched
    exact False.elim matched
  | ok after =>
    rw [source] at matched
    obtain ⟨eq, related⟩ := matched
    obtain ⟨typed, fits, allowed⟩ := deployed_image compiled source
    subst image
    have installed : Installed C out ctx.self after.immutables
        (w.installCode ctx.self (out.runtime ++ wordBytes after.immutables)) := by
      refine ⟨⟨share, compiled⟩, typed, ?_, .inr ?_⟩
      · rw [Evm.World.installCode_account]
      · rw [Evm.World.installCode_account]
        dsimp only
        rw [ByteArray.size_append]
        have := out.nonempty
        omega
    have installedState := related.install (out.runtime ++ wordBytes after.immutables)
    refine ⟨after, rfl, rfl, ?_, installed, installedState, installed.calls separates installedState⟩
    intro scene rollback initial
    simp only [Evm.Scene.afterCreate, gt_iff_lt, Nat.not_lt.mpr fits, allowed, or_self,
      ↓reduceIte]

end Omegyu.Compile
