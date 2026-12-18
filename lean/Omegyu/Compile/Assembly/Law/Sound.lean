import Omegyu.Compile.Assembly.Law.Stretch

/-!
# The check is sound

Every stretch of a checked program ends like the original or reaches a
related pair. For any finite budget on the optimised code, induction on
that budget proves that it never gets stuck and that every result other
than exhaustion of steps is a result of the original. Conversely, given
a terminating run of the original, induction on its remaining steps and
the rank of unmatched jumps produces a terminating optimised run with
exactly the same result. This concerns unbounded assembly semantics with
the same final code size on both sides. It does not establish a gas bound.

Lean rejected each mutation below. For mutations that affect `Law/Code`,
the earlier statement was changed to let the mutation reach this module.

| Mutation | Rejected at |
|---|---|
| `closed` does not check that the pairs a stretch needs are found | `related_claim` |
| `check` does not ask for the pair of the two starts | `check_sound` |
| `optimiseChecked` keeps the optimised code without `check` | `optimiseChecked_sound` |
| Reverse the arguments of the scheduler's cost test | `Schedule.block_cost` |
| Reverse the comparison of relocated lengths | `noLarger_size` |
| Append STOP to the fallback image | `optimiseChecked_size` |
-/

/-- Assembly already loaded in a frame. A nested invocation starts at
its actual depth, so callbacks observe the same remaining depth. -/
abbrev Omegyu.Compile.Assembly.loadedRun (code : Array Omegyu.Evm.Instr)
    (codeEnd fuel depth : Nat) (block : Omegyu.Evm.Block) (msg : Omegyu.Evm.Message)
    (world : Omegyu.Evm.World) : Option Omegyu.Evm.Result :=
  Omegyu.Evm.Asm.run .unbounded (.ofCode code codeEnd) fuel depth world { msg, block, world }

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Instr Label World Message Result)
open Omegyu.Evm.Asm (Frame Program)

/-- A frame, described from its own stack as the start. -/
theorem Model.start (f : Frame) (codeEnd : Nat) :
    Model ⟨f.stack, [], codeEnd⟩ { pc := f.pc } f := by
  refine ⟨rfl, Stack.intro (top := []) rfl rfl (Nat.zero_le _) (by simp) (by simp),
    ⟨Nat.zero_le _, by simp⟩, rfl, ?_⟩
  intro b x h
  simp at h

/-- Discharge one pair in either direction. -/
theorem one_stretch {orig opt : Code} {P Q : Program} {found : Pairs} {depth : Nat}
    {start : World} (S : Setting orig opt P Q found) (N : Horizon) {f g : Frame}
    (rel : Related orig opt found f g) (good : Good P depth start f)
    (ih : ∀ n : Horizon, n.more.Within N → ∀ a b, Related orig opt found a b →
      Good P depth start a → Descends P depth start opt f g a b →
      Simulates Q P depth start n b a) :
    Simulates Q P depth start N g f := by
  obtain ⟨needed, hex, sub⟩ := closed_has S.closed rel.pair
  obtain ⟨X⟩ := explore_ok hex
  have envRel : Env.Rel (Lab orig opt found) ⟨f.stack, [], P.codeEnd⟩
      ⟨g.stack, [], Q.codeEnd⟩ := ⟨rel.stack, rfl, S.codeEnd⟩
  exact stretch S sub (finish_ok X.finish) X.last X.ends X.effects X.needs X.uses
    (fun _ _ => X.shrinks) ih X.path N.refl envRel rfl (Model.start f _)
    (Model.start g _) X.trail good (Side.Inv.fresh _) (Side.Inv.fresh _) rfl rel.scene
    rel.msg rel.block (.refl _ _ _ _)

/-- The original accounts for every finite observation of the optimised code. -/
theorem related_claim {orig opt : Code} {P Q : Program} {found : Pairs} {depth : Nat}
    {start : World} (S : Setting orig opt P Q found) (n : Nat) (f g : Frame)
    (rel : Related orig opt found f g) (good : Good P depth start f) :
    Claim Q P depth start n g f := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    refine one_stretch S (.finite n) rel good ?_
    rintro (k | _) lt a b rel' good' _
    · exact ih k lt a b rel' good'
    · contradiction

/-- A terminating original run bounds the number of matched steps.
Between them each unmatched jump strictly decreases the rank. -/
theorem related_complete {orig opt : Code} {P Q : Program} {found : Pairs} {depth : Nat}
    {start : World} (S : Setting orig opt P Q found) (f g : Frame)
    (rel : Related orig opt found f g) (good : Good P depth start f)
    (m : Nat) (r : Result) (runs : Evm.Asm.run .unbounded P m depth start f = some r)
    (ne : r.outcome ≠ .failed .outOfSteps) :
    Simulates Q P depth start .complete g f := by
  refine one_stretch S .complete rel good ?_
  rintro (k | _) within a b rel' good' desc
  · contradiction
  rcases desc with less | ⟨rfl, lower⟩
  · obtain ⟨k, lt, hk⟩ := less m r runs ne
    exact related_complete S a b rel' good' k r hk ne
  · exact related_complete S _ b rel' good' m r runs ne
termination_by (m, rank opt g.pc)

/-- For a good original, checked assembly has exactly the same terminating
results with sufficient steps in each direction, and never gets stuck. -/
theorem check_sound {code improved : Array Instr} (checked : check code improved = true)
    (codeEnd : Nat) (block : Evm.Block) (msg : Message) (world : World) (depth : Nat)
    (unstuck : ∀ fuel, loadedRun code codeEnd fuel depth block msg world ≠ none)
    (deep : ∀ fuel r, loadedRun code codeEnd fuel depth block msg world = some r →
      r.outcome ≠ .failed .stackUnderflow) :
    (∀ fuel r, loadedRun improved codeEnd fuel depth block msg world = some r →
        r.outcome ≠ .failed .outOfSteps →
        ∃ fuel', loadedRun code codeEnd fuel' depth block msg world = some r) ∧
    (∀ fuel, loadedRun improved codeEnd fuel depth block msg world ≠ none) ∧
    ∀ fuel r, loadedRun code codeEnd fuel depth block msg world = some r →
      r.outcome ≠ .failed .outOfSteps →
      ∃ fuel', loadedRun improved codeEnd fuel' depth block msg world = some r := by
  obtain ⟨io, ii, found, has, closed⟩ := check_closed checked
  have S : Setting (Code.of code) (Code.of improved) (.ofCode code codeEnd)
      (.ofCode improved codeEnd) found :=
    ⟨⟨Code.atoms_of code codeEnd, Code.target_of io codeEnd⟩,
      ⟨Code.atoms_of improved codeEnd, Code.target_of ii codeEnd⟩, rfl, closed⟩
  have rel₀ : Related (Code.of code) (Code.of improved) found { msg, block, world }
      { msg, block, world } := ⟨has, rfl, rfl, rfl, .nil⟩
  have good : Good (.ofCode code codeEnd) depth world { msg, block, world } := fun m => by
    cases h : Evm.Asm.run .unbounded (.ofCode code codeEnd) m depth world { msg, block, world } with
    | none => exact absurd h (unstuck m)
    | some r => exact ⟨r, rfl, deep m r h⟩
  have claim := fun n => related_claim S n _ _ rel₀ good
  exact ⟨fun fuel r h ne => (claim fuel).2 r h ne, fun fuel => (claim fuel).1,
    fun m r h ne => related_complete S _ _ rel₀ good m r h ne m r h ne⟩

end Omegyu.Compile.Assembly.Check

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Instr World Message)

/-- Rebuilding a block preserves its exit and never increases the static
cost, the estimated size or either end of its stack range. -/
theorem Schedule.block_cost (fork : Evm.Fork) (b : Block) :
    let out := Schedule.block fork b
    out.exit = b.exit ∧
    (itemsCost fork out.body.toList).gas ≤ (itemsCost fork b.body.toList).gas ∧
    itemsBytes out.body ≤ itemsBytes b.body ∧
    (reach out).highest ≤ (reach b).highest ∧ (reach b).lowest ≤ (reach out).lowest := by
  simp only [Schedule.block]
  split
  · split
    · split
      next ok => exact ⟨rfl, Int.le_of_lt ok.1, ok.2⟩
      · simp
    · simp
  · simp

/-- The byte ceiling includes relocated labels and pushes of the code end. -/
theorem noLarger_size (original candidate : Array Instr) {n : Nat}
    (size : Evm.codeSize original = .ok n) :
    ∃ m ≤ n, Evm.codeSize (noLarger original candidate) = .ok m := by
  unfold noLarger
  rw [size]
  cases h : Evm.codeSize candidate with
  | error => exact ⟨n, Nat.le_refl _, size⟩
  | ok k =>
    by_cases small : k ≤ n
    · exact ⟨k, small, by simpa [small] using h⟩
    · exact ⟨n, Nat.le_refl _, by simpa [small] using size⟩

/-- Successful assembly stays within the original encoded byte count,
including when validation declines a proposal. -/
theorem optimiseChecked_size (fork : Evm.Fork) (code : Array Instr) {n : Nat}
    (size : Evm.codeSize code = .ok n) :
    ∃ m ≤ n, Evm.codeSize (optimiseChecked code fork) = .ok m := by
  simp only [optimiseChecked]
  split
  · unfold optimise
    split
    · exact ⟨n, Nat.le_refl _, size⟩
    · split
      · exact ⟨n, Nat.le_refl _, size⟩
      · exact noLarger_size _ _ size
  · exact ⟨n, Nat.le_refl _, size⟩

/-- The same semantic guarantee for what `optimiseChecked` returns. -/
theorem optimiseChecked_sound (fork : Evm.Fork) (code : Array Instr) (codeEnd : Nat) (block : Evm.Block)
    (msg : Message) (world : World) (depth : Nat)
    (unstuck : ∀ fuel, loadedRun code codeEnd fuel depth block msg world ≠ none)
    (deep : ∀ fuel r, loadedRun code codeEnd fuel depth block msg world = some r →
      r.outcome ≠ .failed .stackUnderflow) :
    (∀ fuel r, loadedRun (optimiseChecked code fork) codeEnd fuel depth block msg world =
        some r → r.outcome ≠ .failed .outOfSteps →
        ∃ fuel', loadedRun code codeEnd fuel' depth block msg world = some r) ∧
    (∀ fuel,
      loadedRun (optimiseChecked code fork) codeEnd fuel depth block msg world ≠ none) ∧
    ∀ fuel r, loadedRun code codeEnd fuel depth block msg world = some r →
      r.outcome ≠ .failed .outOfSteps →
      ∃ fuel', loadedRun (optimiseChecked code fork) codeEnd fuel' depth block msg world =
        some r := by
  unfold optimiseChecked
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    exact Check.check_sound h.2 codeEnd block msg world depth unstuck deep
  · exact ⟨fun fuel r runs _ => ⟨fuel, runs⟩, unstuck, fun fuel r runs _ => ⟨fuel, runs⟩⟩

end Omegyu.Compile.Assembly
