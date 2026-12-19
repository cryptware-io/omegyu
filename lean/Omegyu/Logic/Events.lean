import Omegyu.Lang.Contract
import Omegyu.Logic.Abi

/-!
# Laws of events and errors as Lean types

An event carries its declaration and typed arguments. `Events.read_values`
recovers the matching Lean constructor and `Events.read_emitted` proves
that the handler logged it. Errors carry ABI words. Their round trip
through `Errors.read` requires sized types and a bounded encoding.

The premise that no two cases share a declaration is decided: `decide`
proves it of a type whose constructors have distinct names or parameters.

Mutations the proofs reject, each tried as a well-typed change to
`Omegyu/Lang/Events.lean` (2026-12-13):

* Replacing the emitted values with `Values.zero` breaks `Events.read_values`.
* `Errors.read` taking the first case whatever its declaration breaks
  `Errors.read_encode`.

Dropping the log from `Stmt.run` breaks `Events.read_emitted`.
The unmodified copies check.

A contract's events and errors are those its code emits and raises.  One
that pins them to the cases of Lean types (`Declared.of E R`) emits and
raises only those cases' (`Contract.events_of`, `Contract.errors_of`), so
`Events.read E` and `Errors.read R` read every log and failure it gives.
Mutations of `Omegyu/Lang/Events.lean` these proofs reject (2026-12-13):

| Change | Rejected by |
|---|---|
| `Declared.Emits` holds of a pinned declaration whatever is emitted | `Contract.events_of` |
| `Declared.Raises` holds of a pinned declaration whatever is raised | `Contract.errors_of` |
| `Declared.of` pins nothing (`.inferred`) | `Contract.events_of`, `Contract.errors_of` |
-/

namespace Omegyu

namespace Events

/-- An event case can recover all its arguments, including values whose
wire representation contains no words. -/
theorem read_values {E : Type} [Events E] {c : EventCase E} (mem : c ∈ Events.cases (E := E))
    (distinct : (Events.decls E).Nodup) (vs : Values c.decl.params) :
    Events.read E ⟨c.decl, vs⟩ = some (c.build vs) := by
  unfold read
  unfold decls at distinct
  generalize Events.cases (E := E) = cs at mem distinct ⊢
  induction cs with
  | nil => cases mem
  | cons d rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with same | later
    · subst same
      simp
    · have other : c.decl ≠ d.decl := fun same =>
        distinct.1 (same ▸ List.mem_map_of_mem later)
      simp only [List.findSome?_cons, other, ↓reduceDIte]
      exact ih later distinct.2

/-- The most recent log after emitting a case reads as its Lean value. -/
theorem read_emitted {E : Type} [Events E] {c : EventCase E} (mem : c ∈ Events.cases (E := E))
    (distinct : (Events.decls E).Nodup) {xs : Args Ty.denote c.decl.params} {ctx : Context}
    {vs : Values c.decl.params} (values : xs.values ctx = .ok vs) (st : State) {ι : Operand} :
    ((Stmt.emit (ι := ι) c.decl xs).run ctx st).map (fun r => r.2.logs.head?.bind (Events.read E)) =
      .ok (some (c.build vs)) := by
  rw [Stmt.run, values]
  exact congrArg Except.ok (read_values mem distinct vs)

end Events

namespace Errors

/-- A failure with the declaration of a case and the encoding of some
values reads back as the case's Lean error at those values, when no two
cases share a declaration and the encoding fits the ABI's bounds. -/
theorem read_encode {E : Type} [Errors E] {c : ErrorCase E} (mem : c ∈ Errors.cases (E := E))
    (distinct : (Errors.decls E).Nodup) (vs : Values c.decl.params)
    (sized : Values.sized c.decl.params = true)
    (small : 32 * (Values.encode c.decl.params vs).length < 2 ^ 256) :
    Errors.read E (.error c.decl (Values.encode c.decl.params vs)) = some (c.build vs) := by
  unfold read
  unfold decls at distinct
  generalize Errors.cases (E := E) = cs at mem distinct ⊢
  induction cs with
  | nil => cases mem
  | cons d rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with same | later
    · subst same
      have decoded := Values.decode_encode c.decl.params vs [] sized small
      rw [List.append_nil] at decoded
      simp [decoded]
    · have other : c.decl ≠ d.decl := fun same =>
        distinct.1 (same ▸ List.mem_map_of_mem later)
      simp only [List.findSome?_cons, other, ↓reduceIte]
      exact ih later distinct.2

/-- What a `revert` with a case raises reads back as the case's Lean error
at the values of its arguments. -/
theorem read_raised {E : Type} [Errors E] {c : ErrorCase E} (mem : c ∈ Errors.cases (E := E))
    (distinct : (Errors.decls E).Nodup) {xs : Args Ty.denote c.decl.params} {ctx : Context}
    {vs : Values c.decl.params} (values : xs.values ctx = .ok vs) {ws : List U256}
    (encoded : xs.encoded ctx = .ok ws) (sized : Values.sized c.decl.params = true)
    (small : 32 * (Values.encode c.decl.params vs).length < 2 ^ 256) :
    Errors.read E (.error c.decl ws) = some (c.build vs) := by
  rw [Args.encoded_eq_encode, values] at encoded
  cases encoded
  exact read_encode mem distinct vs sized small

end Errors

namespace Contract

/-- A contract whose events are pinned to the cases of `E` emits only
those: each event of its ABI is the declaration of a case of `E`. -/
theorem events_of {E R : Type} [Events E] [Errors R] (C : Contract)
    (pinned : C.declared = .of E R) : ∀ e ∈ C.events, ∃ c ∈ Events.cases (E := E), c.decl = e :=
  fun e mem => by
    have emits := C.emits
    rw [pinned] at emits
    exact List.mem_map.mp (emits e mem)

/-- A contract whose errors are pinned to the cases of `R` reverts with no
other: each error of its ABI is the declaration of a case of `R`. -/
theorem errors_of {E R : Type} [Events E] [Errors R] (C : Contract)
    (pinned : C.declared = .of E R) : ∀ e ∈ C.errors, ∃ c ∈ Errors.cases (E := R), c.decl = e :=
  fun e mem => by
    have raises := C.raises
    rw [pinned] at raises
    exact List.mem_map.mp (raises e mem)

end Contract
end Omegyu
