import Omegyu.Ir.Law.Refines
import Omegyu.Ir.Pass.Dead

/-!
# Removing dead bindings keeps what code does

Swept code ends every call as the code did, from every machine and in
every scope: `Code.run_dead`.  Where cells are guarded, a removed read
may have touched them, and swept code does what the code did up to that
(`Code.refines_dead`); `run_dead` is that law where none is.

Mutations of `Pass/Dead.lean`, each made, seen to be rejected here and
undone on 2026-12-12, when the induction was that of `run_dead`:

| Mutation | Rejected at |
|---|---|
| an allocation nothing reads is removed | `run_dead` |
| a kept read of storage does not count its key as read | `sweep_free` |
| a binding is removed when it is read, kept when it is not | `run_dead` |
| an invocation whose results nothing reads is removed | `run_dead` |

And on 2026-12-13, a mutation that keeps what code does where no cell is
guarded:

| Mutation | Rejected at |
|---|---|
| a binding nothing reads becomes a load of the word at 0 | `refines_dead`, case `let_` |

Omitting the salt from the variables read by CREATE2 broke `sweep_free`
in an isolated copy. The unchanged copy passed.
-/

namespace Omegyu.Ir.Code

/-- The variables `sweep` computes are the free variables of its code. -/
theorem sweep_free (code : Code) : code.sweep.2 = code.sweep.1.free := by
  induction code <;> simp only [sweep] <;> (try split) <;> simp only [free, *]

/-- Code that does not read a variable refines what other code does with
it set, when it refines that with it set. -/
private theorem refines_unread {guard : Option Cells} (c : Context) {code : Code} {v : Var}
    {w : U256} {s : Scope} {m : Machine} {o : Outcome} (unread : v ∉ code.free)
    (h : Outcome.Refines guard (code.run c { s with vars := s.vars.set v w } m) o) :
    Outcome.Refines guard (code.run c s m) o := by
  rwa [run_set_unread c _ _ unread] at h

/-- Code without the bindings nothing reads does what the code did, or the
code touched guarded cells where a removed read would have. -/
theorem refines_dead (c : Context) (code : Code) {s : Scope} (lawful : s.Lawful c.cells)
    (m : Machine) : Outcome.Refines c.cells (code.dead.run c s m) (code.run c s m) := by
  simp only [dead]
  induction code generalizing s m with
  | let_ _ _ rest ih | sload _ _ _ rest ih | returndatasize _ rest ih | extcodesize _ _ rest ih
  | balance _ _ rest ih =>
    simp only [sweep]
    split
    next => simp only [run]; exact ih (by exact lawful) _
    next unread =>
      -- The rest ran with the variable set; the swept rest does not read it.
      simp only [run]
      exact refines_unread c (by simpa [sweep_free] using unread) (ih (by exact lawful) _)
  | mload _ _ rest ih | keccak _ _ _ rest ih =>
    simp only [sweep]
    split
    next => simp only [run]; exact .guarded id Cells.isSome_of_hit fun _ => ih (by exact lawful) _
    next unread =>
      simp only [run]
      exact .access Cells.isSome_of_hit fun _ =>
        refines_unread c (by simpa [sweep_free] using unread) (ih (by exact lawful) _)
  | sstore _ _ _ rest ih | alloc _ _ rest ih =>
    simp only [sweep, run]; exact ih (by exact lawful) _
  | mstore _ _ rest ih | mstore8 _ _ rest ih | calldatacopy _ _ _ rest ih
  | codecopy _ _ _ rest ih | log _ _ _ rest ih =>
    simp only [sweep, run]; exact .guarded id Cells.isSome_of_hit fun _ => ih (by exact lawful) _
  | mcopy _ _ _ rest ih =>
    simp only [sweep, run]; exact .guarded id Cells.isSome_of_hits fun _ => ih (by exact lawful) _
  | returndatacopy _ _ _ rest ih =>
    simp only [sweep, run]
    exact .ite (.refl _ _) (.guarded id Cells.isSome_of_hit fun _ => ih (by exact lawful) _)
  | create _ _ _ _ _ rest ih =>
    simp only [sweep, run]
    exact .ite (.refl _ _) (.guarded id Cells.isSome_of_hit fun _ => ih (by exact lawful) _)
  | call _ _ _ _ _ _ _ _ rest ih =>
    simp only [sweep, run]
    exact .guarded id Cells.isSome_of_hit fun _ =>
      .guarded id Cells.isSome_of_hit fun _ => ih (by exact lawful) _
  | branch _ _ _ ihn ihz =>
    simp only [sweep, run]; exact .ite (ihn lawful m) (ihz lawful m)
  | join j _ body scope ihb ihs =>
    -- The swept scope, then the scope, jumping to the swept body.
    simp only [sweep, run]
    exact (ihs (by exact lawful) m).trans
      (run_mono c _ (lawful.refines.join j fun _ m => ihb (by exact lawful) m) m)
  | loop _ index state _ body after ihb iha =>
    simp only [sweep, run]
    exact turns_refines
      (fun i values n' _ next m =>
        (ihb (s := { s with vars := (s.vars.set index i).bind state values, next := n' })
          (by exact lawful) m).trans
        (run_mono c _ (lawful.refines.loop ((s.vars.set index i).bind state values) next) m))
      (fun values m => iha (s := { s with vars := s.vars.bind state values }) (by exact lawful) m)
      _ _ _ m
  | proc p _ body scope ihb ihs =>
    simp only [sweep, run]
    -- The routine of the swept body refines itself and the routine of the body.
    refine (ihs (s := { s with procs := _ }) ?_ m).trans (run_mono c _ (lawful.refines.proc p ?_) m)
    · intro q
      by_cases h : q = p
      · simp only [h, ite_true]
        exact fun _ _ _ same m => run_routine c _ lawful _ same m
      · simp only [h, ite_false]; exact lawful q
    · exact fun _ _ _ same m => (run_routine c _ lawful _ same m).trans (ihb (by exact lawful) m)
  | invoke p _ _ rest ih =>
    simp only [sweep, run]
    exact lawful p _ _ _ (fun _ m => ih (by exact lawful) m) m
  | jump | continue_ | yield | ret | revert | limit | stop | panic | bubble | deploy =>
    exact .refl _ _

/-- Code without the bindings nothing reads does what the code did. -/
theorem run_dead (c : Context) (code : Code) (s : Scope) (m : Machine)
    (unguarded : c.cells = none) : code.dead.run c s m = code.run c s m :=
  (refines_dead c code (Scope.lawful_unguarded unguarded s) m).eq_of_unguarded unguarded

end Omegyu.Ir.Code
