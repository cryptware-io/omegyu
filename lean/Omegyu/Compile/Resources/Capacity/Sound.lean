import Omegyu.Compile.Resources.Capacity.Check

/-! # Soundness of capacity checks, independently of the gas schedule -/

namespace Omegyu.Compile.Capacity

open Evm.Gas

variable {input : Stack.Input} {msg : Evm.Message} {c : Ir.Context}

theorem arguments {v : Registers} {ρ : Ir.Vars} (data : c.calldata = msg.data)
    (facts : input.Holds msg) (vars : Describes v ρ) (args : List Ir.Expr) :
    Arguments (args.map (value input v)) (args.map (·.eval c ρ)) := by
  intro i
  simp only [Stack.get, Evm.Prague.word, List.getElem?_map]
  cases args[i]? with
  | none => exact Stack.Value.unknown ..
  | some e => exact value_holds data facts vars e

theorem failed (a : Option Arrival) : Accepts a (fun _ _ => .failed) := by
  simp [Accepts, Safe]

/-- Adding paths can only strengthen the obligation on the exits that
were already in the table, even if a label is temporarily shadowed. -/
theorem carry {v : Registers} {a : Control} {h : Ceiling} {code : Ir.Code}
    {s : Ir.Scope} {f g : Flow}
    (ok : walk input a v h code f = some g) (done : Resolved g s) : Resolved f s := by
  induction code generalizing s a v h f g <;> simp only [walk] at ok
  case branch cond _ _ left right =>
    obtain ⟨mid, first, last⟩ := Option.bind_eq_some_iff.mp ok
    have passed : Resolved mid s := by
      split at last
      · cases last; exact done
      · exact right last done
    split at first
    · cases first; exact passed
    · exact left first passed
  case join j _ _ _ body scope =>
    obtain ⟨mid, first, last⟩ := Option.bind_eq_some_iff.mp ok
    have passed : Resolved (mid.set j f.jumps[j]?) s := by
      unfold forward at last
      split at last
      · cases last; exact done
      · exact body last done
    obtain ⟨inside, saved⟩ := passed.restore (fun _ _ => .failed) (failed _)
    exact (scope first inside).opened saved
  case jump =>
    cases ok
    exact done.jump.1
  case loop body after =>
    obtain ⟨_, first, last⟩ := Option.bind_eq_some_iff.mp ok
    exact body first (after last done)
  case invoke ih =>
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp ok
    unfold forward at last
    split at last
    · cases last; exact done
    · exact ih last done
  case proc body scope => exact scope ok done
  case yield =>
    cases ok
    exact ⟨done.joins, done.back.add.2⟩
  case limit => split at ok <;> cases ok; exact done
  all_goals first | cases ok; exact done | rename_i ih; exact ih ok done

theorem walk_safe (data : c.calldata = msg.data) (facts : input.Holds msg) (code : Ir.Code)
    {s : Ir.Scope} {m : Ir.Machine} {a : Control} {v : Registers} {h : Ceiling}
    {f g : Flow} (next : ∀ ys m, Safe (s.next ys m))
    (control : Valid a s) (vars : Describes v s.vars) (heap : Below h m.heap)
    (ok : walk input a v h code f = some g) (done : Resolved g s) : Safe (code.run c s m) := by
  induction code generalizing s m a v h f g <;> simp only [walk] at ok <;> simp only [Ir.Code.run]
  case let_ i e _ ih =>
    exact ih next control (vars.put i (value_holds data facts vars e)) heap ok ⟨done.joins, done.back⟩
  case alloc i size _ ih =>
    exact ih next control (vars.put i heap.address)
      (heap.reserve (value_holds data facts vars size)) ok ⟨done.joins, done.back⟩
  case sload ih | returndatasize ih | extcodesize ih | balance ih =>
    exact ih next control (vars.put _ (Stack.Value.unknown ..)) heap ok ⟨done.joins, done.back⟩
  case sstore r _ _ _ ih =>
    cases r <;> exact ih next control vars heap ok done
  case mstore ih | mstore8 ih | mcopy ih | calldatacopy ih | codecopy ih | log ih =>
    split
    · exact fun _ eq => by contradiction
    · exact ih next control vars heap ok done
  case returndatacopy ih =>
    split
    · exact fun _ eq => by contradiction
    split
    · exact fun _ eq => by contradiction
    · exact ih next control vars heap ok done
  case mload ih | keccak ih =>
    split
    · exact fun _ eq => by contradiction
    · exact ih next control (vars.put _ (Stack.Value.unknown ..)) heap ok ⟨done.joins, done.back⟩
  case call ih | create ih =>
    split
    · exact fun _ eq => by contradiction
    split
    · exact fun _ eq => by contradiction
    · exact ih next control (vars.put _ (Stack.Value.unknown ..)) heap ok ⟨done.joins, done.back⟩
  case branch cond _ _ left right =>
    obtain ⟨mid, first, last⟩ := Option.bind_eq_some_iff.mp ok
    have valid := value_holds data facts vars cond
    split
    next nonzero =>
      have earlier : Resolved mid s := by
        split at last
        · cases last; exact done
        · exact carry last done
      split at first
      · rename_i zero
        apply False.elim
        apply nonzero
        apply BitVec.eq_of_toNat_eq
        exact Nat.eq_zero_of_le_zero (zero ▸ valid.upper)
      · exact left next control vars heap first earlier
    next zero =>
      split at last
      · rename_i pos
        have zero := Classical.byContradiction zero
        have lt := Nat.lt_of_lt_of_le pos valid.lower
        rw [zero] at lt
        exact False.elim (Nat.lt_irrefl _ lt)
      · exact right next control vars heap last done
  case limit b p n =>
    rintro _ eq
    cases eq
    split at ok
    · exact fits_sound (value_holds data facts vars p) (value_holds data facts vars n) ‹_›
    · contradiction
  case join j params bodyCode _ body scope =>
    obtain ⟨mid, first, last⟩ := Option.bind_eq_some_iff.mp ok
    let target : Ir.Target := fun ys m => bodyCode.run c { s with vars := s.vars.bind params ys } m
    have passed : Resolved (mid.set j f.jumps[j]?) s ∧ Accepts mid.jumps[j]? target := by
      unfold forward at last
      split at last
      · rename_i empty
        cases last
        exact ⟨done, by intro x ys m eq; rw [empty] at eq; contradiction⟩
      · rename_i a found
        refine ⟨carry last done, ?_⟩
        intro x ys m eq actual
        rw [found] at eq
        cases eq
        exact body (s := { s with vars := s.vars.bind params ys })
          next control (vars.bind params actual.1) actual.2 last ⟨done.joins, done.back⟩
    exact scope next control vars heap first (passed.1.restore target passed.2).1
  case jump j args =>
    cases ok
    exact done.jump.2 rfl ⟨arguments data facts vars args, heap⟩
  case continue_ args => exact next _ _
  case yield args =>
    cases ok
    exact done.back.add.1 rfl ⟨arguments data facts vars args, heap⟩
  case loop count index state init _ _ body after =>
    obtain ⟨mid, first, last⟩ := Option.bind_eq_some_iff.mp ok
    have prior := carry last done
    apply turns_safe
    · intro i values k machine cont
      exact body (s := { s with vars := (s.vars.set index i).bind state values, next := k })
        cont control (fun _ => Stack.Value.unknown ..) (fun _ eq => by contradiction)
        first ⟨prior.joins, prior.back⟩
    · intro values machine
      exact after (s := { s with vars := s.vars.bind state values })
        next control (fun _ => Stack.Value.unknown ..) (fun _ eq => by contradiction)
        last ⟨done.joins, done.back⟩
  case proc p params _ _ body scope =>
    refine scope next ?_ vars heap ok ⟨done.joins, done.back⟩
    intro i
    dsimp only
    split
    · intro x ys out back m actual ran accepts
      obtain ⟨paths, walked, rfl⟩ := Option.map_eq_some_iff.mp ran
      have zero : Describes empty (fun _ => 0) := fun _ => rfl
      exact body (s := { vars := Ir.Vars.bind (fun _ => 0) params ys, procs := s.procs, back })
        (by simp [Safe]) control (zero.bind params actual.1) actual.2 walked
        ⟨fun _ => failed _, accepts⟩
    · exact control i
  case invoke p args results _ ih =>
    obtain ⟨out, ran, last⟩ := Option.bind_eq_some_iff.mp ok
    refine control p ⟨arguments data facts vars args, heap⟩ ran ?_
    intro x ys m eq actual
    subst out
    exact ih (s := { s with vars := s.vars.bind results ys })
      next control (vars.bind results actual.1) actual.2 last ⟨done.joins, done.back⟩
  all_goals
    first
    | exact fun _ eq => by contradiction
    | split <;> exact fun _ eq => by contradiction

theorem safe (data : c.calldata = msg.data) (facts : input.Holds msg)
    {code : Ir.Code} {m : Ir.Machine} {h : Ceiling} (heap : Below h m.heap)
    (ok : check input {} empty h code) : Safe (code.run c {} m) := by
  obtain ⟨g, ran⟩ := Option.isSome_iff_exists.mp ok
  refine walk_safe (s := {}) (v := empty) (a := {}) data facts code (by simp [Safe]) ?_ (fun _ => rfl) heap ran
    ⟨fun _ => failed _, failed _⟩
  simp [Valid, Callable, Safe]

end Omegyu.Compile.Capacity
