import Omegyu.Compile.Law.Lower.StoredWorld
import Omegyu.Compile.Law.Codec.Valid

/-!
# Reading and writing runs of words

Each word takes one slot. Single leaves and wide integers use the
same machinery. Tuples, sums and vectors compose their field laws
even when all their members are static.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-! ### Reads -/

/-- Reads `n` words, from word `i` of the slots from `slot` on, each into a
fresh variable. -/
def loadWordsAt (r : Region) (slot : Ir.Expr) : Nat → Nat → Use → LowerM Ir.Code
  | _, 0, use => use []
  | i, n + 1, use => loadWord r slot i fun w => loadWordsAt r slot (i + 1) n fun ws => use (w ++ ws)

theorem loadWord_eq (r : Region) (slot : Ir.Expr) (i : Nat) (use : Use) :
    loadWord r slot i use = loadWordsAt r slot i 1 use := by
  simp only [loadWordsAt, List.append_nil]

theorem loadEach_word (r : Region) (slot : Ir.Expr) :
    ∀ (n i : Nat) (use : Use),
      loadEach (loadWord r slot) 1 n i use = loadWordsAt r slot i n use
  | 0, _, _ => rfl
  | n + 1, i, use => by
    rw [loadEach, loadWordsAt]
    congr 1
    funext ws
    exact loadEach_word r slot n (i + 1) _

/-- Reads of slots into variables, from word `i` of the slots from `slot`. -/
def sloads (r : Region) (slot : Ir.Expr) : Nat → List Ir.Var → Ir.Code → Ir.Code
  | _, [], rest => rest
  | i, v :: vs, rest => .sload v r (slotAt slot i) (sloads r slot (i + 1) vs rest)

/-- The code `loadWordsAt` makes reads the words into the next fresh
variables. -/
theorem loadWordsAt_sat {r : Region} {slot : Ir.Expr} {Q : Ir.Code → Lowering → Prop} :
    ∀ (n i : Nat) (g : Lowering) (use : Use),
      (∀ g₁, g.Le g₁ → g₁.nextVar = g.nextVar + n →
        Sat (use ((List.range' g.nextVar n).map .var)) g₁ fun code g₂ =>
          Q (sloads r slot i (List.range' g.nextVar n) code) g₂) →
      Sat (loadWordsAt r slot i n use) g Q
  | 0, _, g, _, next => next g (.refl g) rfl
  | n + 1, i, g, use, next => by
    refine Sat.bind (Sat.freshVar' (Sat.bind ?_))
    refine loadWordsAt_sat n (i + 1) _ _ fun g₁ le₁ grew => ?_
    have grew' : g₁.nextVar = g.nextVar + (n + 1) := by
      have : g₁.nextVar = g.nextVar + 1 + n := grew
      exact this.trans (Nat.add_right_comm _ _ _)
    exact (next g₁ ((le_fresh g).trans le₁) grew').mono fun code g₂ q => Sat.pure' q

theorem eval_slotAt (c : Ir.Context) (ρ : Ir.Vars) (slot : Ir.Expr) (i : Nat) :
    (slotAt slot i).eval c ρ = slot.eval c ρ + BitVec.ofNat 256 i := by
  unfold slotAt
  split
  · next zero => subst zero; simp
  · rfl

/-- The words of the slots from `slot + i` on. -/
def regionWords (m : Ir.Machine) (r : Region) (slot : U256) (i n : Nat) : List U256 :=
  (List.range n).map fun j => region m r (slot + BitVec.ofNat 256 (i + j))

theorem regionWords_succ (m : Ir.Machine) (r : Region) (slot : U256) (i n : Nat) :
    regionWords m r slot i (n + 1) =
      region m r (slot + BitVec.ofNat 256 i) :: regionWords m r slot (i + 1) n := by
  simp only [regionWords, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Nat.succ_eq_add_one, show i + (j + 1) = i + 1 + j by omega]

/-- Reads of slots set the variables to the words there. -/
theorem run_sloads (c : Ir.Context) (r : Region) (slot : Ir.Expr) (rest : Ir.Code) :
    ∀ (i : Nat) (vs : List Ir.Var) (s : Ir.Scope) (m : Ir.Machine),
      (∀ v ∈ vs, ∀ u ∈ slot.free, u ≠ v) →
      (sloads r slot i vs rest).run c s m = rest.run c
        { s with vars := s.vars.bind vs (regionWords m r (slot.eval c s.vars) i vs.length) } m
  | _, [], s, m, _ => rfl
  | i, v :: vs, s, m, apart => by
    simp only [sloads]
    rw [run_sload, eval_slotAt, run_sloads c r slot rest (i + 1) vs _ m
      fun v' mem => apart v' (List.mem_cons_of_mem _ mem)]
    have same : slot.eval c (s.vars.set v (region m r (slot.eval c s.vars +
        BitVec.ofNat 256 i))) = slot.eval c s.vars :=
      Ir.Expr.eval_congr c slot fun u free => by
        simp [Ir.Vars.set, apart v List.mem_cons_self u free]
    rw [same, List.length_cons, regionWords_succ]
    rfl

/-! ### Writes -/

/-- Writes of words to slots, from word `i` of the slots from `slot`. -/
def sstores (r : Region) (slot : Ir.Expr) : Nat → List Ir.Expr → Ir.Code → Ir.Code
  | _, [], rest => rest
  | i, w :: ws, rest => .sstore r (slotAt slot i) w (sstores r slot (i + 1) ws rest)

/-- The code `storeWordsAt` makes writes the words, then runs the rest. -/
theorem storeWordsAt_sat {r : Region} {slot : Ir.Expr} {rest : LowerM Ir.Code} {g : Lowering} :
    ∀ (i : Nat) (ws : List Ir.Expr) (Q : Ir.Code → Lowering → Prop),
      Sat rest g (fun code g' => Q (sstores r slot i ws code) g') →
      Sat (storeWordsAt r slot i ws rest) g Q
  | _, [], _, sat => sat
  | i, _ :: ws, _, sat =>
    Sat.bind (storeWordsAt_sat (i + 1) ws _ (sat.mono fun _ _ q => Sat.pure' q))

/-- Writes of words to slots put them there, one after the other. -/
theorem run_sstores (c : Ir.Context) (r : Region) (slot : Ir.Expr) (rest : Ir.Code) :
    ∀ (i : Nat) (ws : List Ir.Expr) (s : Ir.Scope) (m : Ir.Machine),
      (sstores r slot i ws rest).run c s m =
        rest.run c s (putAll m r (slot.eval c s.vars) i (ws.map (·.eval c s.vars)))
  | _, [], _, _ => rfl
  | i, w :: ws, s, m => by
    simp only [sstores, List.map_cons, putAll]
    rw [run_sstore, eval_slotAt, run_sstores c r slot rest (i + 1) ws s]

end Omegyu.Compile.Sim
