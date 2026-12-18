import Omegyu.Compile.Law.Lower.Creation

/-!
# Lowering through the optimiser, shared or not

`runtime_lowered` and `creation_lowered` carry what lowering keeps
(`Sim.RuntimeSound`, `Sim.CreationSound` and their `Avoids`) to the code
`Compile.lowered` returns, with repeated code shared or not: the optimiser
keeps what code does (`Ir.Code.run_optimise`, `run_optimiseShared`) and the
cells it leaves alone (`Ir.Code.refines_optimise`, `avoids_optimiseShared`).
Both theorems apply to every contract in either sharing mode.
-/

namespace Omegyu.Compile

open Sim

/-- The code `lowered` returns for code that lowering built. -/
def optimised (backend : Target) (share : Bool) (code : Ir.Code) : Ir.Code :=
  if share then code.optimiseShared (outlinePrices backend.fork) else code.optimise

/-- What `lowered` returns: the code lowering built, optimised, and how far
it uses memory as scratch. -/
theorem lowered_inv {backend : Target} {slots : List ((Region × String) × Nat)} {code : LowerM Ir.Code}
    {share : Bool} {program : Ir.Code} {scratch : Nat}
    (h : lowered slots code share backend = .ok (program, scratch)) :
    ∃ raw g, code.run { slots } = .ok (raw, g) ∧ program = optimised backend share raw ∧
      scratch = g.scratch := by
  simp only [lowered, bind, Except.bind] at h
  split at h
  · cases h
  · next r run =>
    obtain ⟨raw, g⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨raw, g, run, rfl, rfl⟩

/-- Optimised code does what the code does. -/
theorem run_optimised (backend : Target) (share : Bool) (c : Ir.Context) (code : Ir.Code)
    (m : Ir.Machine) (unguarded : c.cells = none) : (optimised backend share code).run c {} m = code.run c {} m := by
  cases share
  · exact Ir.Code.run_optimise c code {} m unguarded
  · exact Ir.Code.run_optimiseShared c _ code {} m unguarded

/-- Optimised code leaves alone the cells the code does. -/
theorem avoids_optimised (backend : Target) (share : Bool) {cells : Ir.Cells} {c : Ir.Context}
    {code : Ir.Code} {m : Ir.Machine} (avoids : Ir.Avoids cells c code m) :
    Ir.Avoids cells c (optimised backend share code) m := by
  cases share
  · exact (Ir.Code.refines_optimise _ code (Ir.Scope.lawful_empty _) m).untouched avoids
  · exact Ir.Code.avoids_optimiseShared _ avoids

/-- What `lowered` returns for the runtime code does what the contract does
and leaves the cells above its scratch memory alone. -/
theorem runtime_lowered (C : Contract) : LoweredSound C := by
  intro backend share program scratch h used ctx c R st m assumes constants small hashed
  obtain ⟨raw, g, run, rfl, rfl⟩ := lowered_inv h
  refine ⟨?_, fun cells lo hi => ?_⟩
  · rw [run_optimised backend share c raw m assumes.unguarded]
    exact runtime_sound C raw g run used ctx R c st m assumes constants small hashed
  · exact avoids_optimised backend share
      (runtime_avoids C raw g run used ctx R c st m assumes constants small hashed cells lo hi)

/-- What `lowered` returns for the creation code deploys the contract as
`Contract.deploy` does and leaves the cells alone. -/
theorem creation_lowered (C : Contract) : LoweredCreationSound C := by
  intro image backend share program scratch h used ctx c R st m assumes loaded small hashed
  obtain ⟨raw, g, run, rfl, rfl⟩ := lowered_inv h
  refine ⟨?_, fun cells lo hi => ?_⟩
  · rw [run_optimised backend share c raw m assumes.unguarded]
    exact creation_sound C image raw g run used ctx R c st m assumes loaded small hashed
  · exact avoids_optimised backend share
      (creation_avoids C image raw g run used ctx R c st m assumes loaded small hashed cells lo hi)

end Omegyu.Compile
