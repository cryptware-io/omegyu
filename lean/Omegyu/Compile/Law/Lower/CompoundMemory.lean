import Omegyu.Compile.Law.Lower.CompoundArray
import Omegyu.Compile.Law.Codec.Grow
import Omegyu.Compile.Law.Lower.Place
import Omegyu.Ir.Law.Memory.Bytes

/-!
# Words a fixed array copies to memory

A fixed array's value at an index only known when the code runs is read
from a copy of the array's leaves in memory just allocated.  The code that
`storeAt` makes writes words a word apart (`run_storeAt`, `storedAt`), and
the code of `loadAt` binds fresh variables to the words it reads
(`loadAt_sat`, `run_loadsAt`), the words stored there (`wordsAt_storedAt`,
`wordsAt_storedAt_over`), from the end of the cells a guard protects on.
`times` multiplies (`eval_times`), and an allocation that `overruns` lets
go on ends by `heapLimit` (`overruns_zero`).
-/

namespace Omegyu.Compile.Sim

open LowerM

/-! ### Words in memory -/

/-- Memory with words stored a word apart from an address. -/
def storedAt (M : Ir.Memory) (base : Nat) : List U256 → Ir.Memory
  | [] => M
  | w :: ws => storedAt (M.storeWord base w) (base + 32) ws

theorem loadWord_storeWord_self (M : Ir.Memory) (o : Nat) (w : U256) :
    (M.storeWord o w).loadWord o = w := by
  have := Ir.Memory.read_write_self M o w.toBytes
  rw [U256.size_toBytes] at this
  simp only [Ir.Memory.storeWord, Ir.Memory.loadWord, this, U256.ofBytes_toBytes]

theorem loadWord_storeWord_apart (M : Ir.Memory) {o o' : Nat} (w : U256)
    (apart : o' + 32 ≤ o ∨ o + 32 ≤ o') : (M.storeWord o w).loadWord o' = M.loadWord o' := by
  simp only [Ir.Memory.storeWord, Ir.Memory.loadWord]
  rw [Ir.Memory.read_write_apart M (by rw [U256.size_toBytes]; exact apart)]

/-- A store leaves the bytes apart from it. -/
theorem storedAt_outside : (M : Ir.Memory) → (base : Nat) → (ws : List U256) → (k : Nat) →
    k < base ∨ base + 32 * ws.length ≤ k → storedAt M base ws k = M k
  | _, _, [], _, _ => rfl
  | M, base, w :: ws, k, out => by
    simp only [List.length_cons] at out
    simp only [storedAt]
    rw [storedAt_outside _ (base + 32) ws k (by omega)]
    simp only [Ir.Memory.storeWord, Ir.Memory.write, U256.size_toBytes]
    rw [ite_eq_right (by omega)]

theorem loadWord_storedAt_outside :
    (M : Ir.Memory) → (base t : Nat) → (ws : List U256) →
      t + 32 ≤ base ∨ base + 32 * ws.length ≤ t → (storedAt M base ws).loadWord t = M.loadWord t
  | _, _, _, [], _ => rfl
  | M, base, t, w :: ws, out => by
    simp only [storedAt]
    simp only [List.length_cons] at out
    rw [loadWord_storedAt_outside _ (base + 32) t ws (by omega),
      loadWord_storeWord_apart M w (by omega)]

/-- The word stored `q` words from the address. -/
theorem loadWord_storedAt :
    (M : Ir.Memory) → (base : Nat) → (ws : List U256) → (q : Nat) → (lt : q < ws.length) →
      (storedAt M base ws).loadWord (base + 32 * q) = ws[q]
  | M, base, w :: ws, 0, _ => by
    simp only [storedAt, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
    rw [loadWord_storedAt_outside _ _ _ _ (.inl (Nat.le_refl _)), loadWord_storeWord_self]
  | M, base, w :: ws, q + 1, lt => by
    simp only [storedAt, List.getElem_cons_succ]
    have shift : base + 32 * (q + 1) = base + 32 + 32 * q := by omega
    rw [shift]
    exact loadWord_storedAt _ _ ws q (by simpa using lt)

theorem wordsAt_succ (M : Ir.Memory) (p k : Nat) :
    wordsAt M p (k + 1) = M.loadWord p :: wordsAt M (p + 32) k := by
  apply List.ext_getElem
  · simp only [wordsAt, List.length_map, List.length_range, List.length_cons]
  · intro t lt _
    cases t with
    | zero => simp only [wordsAt, List.getElem_map, List.getElem_range, Nat.mul_zero,
        Nat.add_zero, List.getElem_cons_zero]
    | succ t =>
      simp only [wordsAt, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
      rw [show p + 32 * (t + 1) = p + 32 + 32 * t by omega]

/-- The words read from `q` words past the address of stored words. -/
theorem wordsAt_storedAt (M : Ir.Memory) (base : Nat) (ws : List U256) (q k : Nat)
    (within : q + k ≤ ws.length) :
    wordsAt (storedAt M base ws) (base + 32 * q) k = (ws.drop q).take k := by
  apply List.ext_getElem
  · simp only [wordsAt, List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro t lt _
    simp only [wordsAt, List.length_map, List.length_range] at lt
    simp only [wordsAt, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    rw [show base + 32 * q + 32 * t = base + 32 * (q + t) by omega]
    exact loadWord_storedAt M base ws (q + t) (by omega)

/-- Words stored over some of others: the others, with those in their
place. -/
theorem wordsAt_storedAt_over (M : Ir.Memory) (base q : Nat) (W X : List U256)
    (within : q + X.length ≤ W.length) :
    wordsAt (storedAt (storedAt M base W) (base + 32 * q) X) base W.length =
      W.take q ++ X ++ W.drop (q + X.length) := by
  apply List.ext_getElem
  · simp only [wordsAt, List.length_map, List.length_range, List.length_append, List.length_take,
      List.length_drop]
    omega
  · intro t lt _
    simp only [wordsAt, List.length_map, List.length_range] at lt
    simp only [wordsAt, List.getElem_map, List.getElem_range]
    have taken : (W.take q).length = q := by simp only [List.length_take]; omega
    by_cases before : t < q
    · rw [loadWord_storedAt_outside _ _ _ _ (.inl (by omega)), loadWord_storedAt M base W t lt,
        List.getElem_append_left (by simp only [List.length_append, taken]; omega),
        List.getElem_append_left (by simp only [taken]; omega), List.getElem_take]
    · by_cases after : q + X.length ≤ t
      · rw [loadWord_storedAt_outside _ _ _ _ (.inr (by omega)), loadWord_storedAt M base W t lt,
          List.getElem_append_right (by simp only [List.length_append, taken]; omega),
          List.getElem_drop]
        congr 1
        simp only [List.length_append, taken]
        omega
      · rw [show base + 32 * t = base + 32 * q + 32 * (t - q) by omega,
          loadWord_storedAt _ _ X (t - q) (by omega),
          List.getElem_append_left (by simp only [List.length_append, taken]; omega),
          List.getElem_append_right (by simp only [taken]; omega)]
        simp only [taken]

/-! ### Code that stores and loads words -/

/-- An access from the end of the guarded cells on misses them. -/
theorem hit_above {cells : Option Ir.Cells} {offset size : Nat}
    (clear : ∀ g, cells = some g → g.hi ≤ offset) : Ir.Cells.hit cells offset size = false := by
  cases cells with
  | none => rfl
  | some g =>
    have := clear g rfl
    simp only [Ir.Cells.hit, decide_eq_false_iff_not]
    omega

/-- The code `storeAt` makes writes the words a word apart, from the end of
the guarded cells on. -/
theorem run_storeAt (c : Ir.Context) (s : Ir.Scope) (rest : Ir.Code) :
    (ws : List Ir.Expr) → (a : Ir.Expr) → (m : Ir.Machine) → (base : Nat) →
      (∀ g, c.cells = some g → g.hi ≤ base) →
      (a.eval c s.vars).toNat = base → base + 32 * ws.length < 2 ^ 256 →
      (storeAt a ws rest).run c s m =
        rest.run c s { m with memory := storedAt m.memory base (ws.map (·.eval c s.vars)) }
  | [], _, _, _, _, _, _ => rfl
  | w :: ws, a, m, base, clear, at', fits => by
    simp only [List.length_cons] at fits
    simp only [storeAt, Ir.Code.run, at', hit_above clear, Bool.false_eq_true, ↓reduceIte]
    rw [run_storeAt c s rest ws (plus a 32) _ (base + 32)
      (fun g found => Nat.le_trans (clear g found) (Nat.le_add_right _ _)) ?_ (by omega)]
    · rfl
    · rw [eval_plus, BitVec.toNat_add, at', BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 32 < 2 ^ 256), Nat.mod_eq_of_lt (by omega)]

/-- Code that reads words a word apart from an address into variables. -/
def loadsAt : Ir.Expr → List Ir.Var → Ir.Code → Ir.Code
  | _, [], rest => rest
  | a, v :: vs, rest => .mload v a (loadsAt (plus a 32) vs rest)

/-- The code of `loadAt` reads into fresh variables, then goes on with them. -/
theorem loadAt_sat : (count : Nat) → (a : Ir.Expr) → {use : Use} → {g : Lowering} →
    {Q : Ir.Code → Lowering → Prop} →
    (∀ g', g.Le g' → g'.nextVar = g.nextVar + count →
      Sat (use ((List.range' g.nextVar count).map .var)) g' fun code g'' =>
        Q (loadsAt a (List.range' g.nextVar count) code) g'') →
    Sat (loadAt a count use) g Q
  | 0, _, _, g, _, k => by
    simpa [loadAt, loadsAt] using k g (.refl g) rfl
  | count + 1, a, use, g, Q, k => by
    simp only [loadAt]
    refine Sat.bind (Sat.freshVar_le fun g₁ le₁ next₁ => Sat.bind ?_)
    refine loadAt_sat count (plus a 32) (use := fun ws => use (.var g.nextVar :: ws))
      fun g₂ le₂ next₂ => ?_
    have range : List.range' g.nextVar (count + 1) = g.nextVar :: List.range' g₁.nextVar count := by
      rw [next₁, List.range'_succ]
    have later := k g₂ (le₁.trans le₂) (by rw [next₂, next₁, Nat.add_assoc, Nat.add_comm 1 count])
    rw [range] at later
    exact later.mono fun code g₃ q => Sat.pure' q

/-- Code that reads words into variables, above or below the guarded
cells, binds them to the words. -/
theorem run_loadsAt (c : Ir.Context) (rest : Ir.Code) {n : Nat} :
    (vs : List Ir.Var) → (a : Ir.Expr) → (s : Ir.Scope) → (m : Ir.Machine) → (base : Nat) →
      (∀ g, c.cells = some g → g.hi ≤ base ∨ base + 32 * vs.length ≤ g.lo) →
      Reads n [a] → (∀ v ∈ vs, n ≤ v) → (a.eval c s.vars).toNat = base →
      base + 32 * vs.length < 2 ^ 256 →
      (loadsAt a vs rest).run c s m =
        rest.run c { s with vars := s.vars.bind vs (wordsAt m.memory base vs.length) } m
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | v :: vs, a, s, m, base, clear, reads, above, at', fits => by
    simp only [List.length_cons] at fits clear
    have miss : Ir.Cells.hit c.cells base 32 = false := by
      cases h : c.cells with
      | none => rfl
      | some g =>
        have := clear g h
        simp only [Ir.Cells.hit, decide_eq_false_iff_not]
        omega
    simp only [loadsAt, Ir.Code.run, at', miss, Bool.false_eq_true, ↓reduceIte]
    have le : n ≤ v := above v List.mem_cons_self
    have same : a.eval c (s.vars.set v (m.memory.loadWord base)) = a.eval c s.vars := by
      have := reads.eval_set c s.vars le (m.memory.loadWord base)
      simpa using this
    rw [run_loadsAt c rest vs (plus a 32) _ m (base + 32)
      (fun g found => by have := clear g found; omega) (Reads.plus reads 32)
      (fun u mem => above u (List.mem_cons_of_mem _ mem)) ?_ (by omega)]
    · simp only [wordsAt_succ, List.length_cons, Ir.Vars.bind, List.headD_cons, List.tail_cons]
    · simp only [eval_plus, same, BitVec.toNat_add, at', BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 32 < 2 ^ 256), Nat.mod_eq_of_lt (by omega)]

/-! ### Arithmetic of addresses -/

/-- `times` multiplies by its number. -/
theorem eval_times (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) {k : Nat} (small : k < 2 ^ 256) :
    ((times e k).eval c ρ).toNat = (e.eval c ρ).toNat * k % 2 ^ 256 := by
  unfold times
  split
  · next zero => subst zero; simp [Ir.Expr.eval, lit]
  · split
    · next _ one => subst one; simp [Nat.mod_eq_of_lt (e.eval c ρ).isLt]
    · split
      · next _ _ power =>
        have shift : k.log2 < 256 := (Nat.log2_lt (by omega)).mpr small
        have shift' : k.log2 < 2 ^ 256 := Nat.lt_trans shift (by decide)
        simp only [Ir.Expr.eval, Ir.Op2.eval, lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt shift',
          shift, ↓reduceIte, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, power]
      · simp only [Ir.Expr.eval, Ir.Op2.eval, lit, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- An allocation of a size known now that `overruns` lets go on ends by
`heapLimit`. -/
theorem overruns_zero (c : Ir.Context) (ρ : Ir.Vars) {p : Ir.Var} {K : Nat}
    (high : (ρ p).toNat < 2 ^ 64) (zero : (overruns (.var p) (lit K)).eval c ρ = 0) :
    (ρ p).toNat + K % 2 ^ 256 ≤ heapLimit := by
  simp only [overruns, lit] at zero
  split at zero
  · next k0 =>
    have none : K % 2 ^ 256 = 0 := by simpa using congrArg BitVec.toNat k0
    rw [none]
    unfold heapLimit
    omega
  · split at zero
    · next _ fits =>
      simp only [Ir.Expr.eval, Ir.Op2.eval, ofBool_eq_zero, decide_eq_false_iff_not,
        BitVec.lt_def, BitVec.toNat_ofNat, Nat.not_lt] at zero fits
      have small : heapLimit - K % 2 ^ 256 < 2 ^ 256 := by unfold heapLimit; omega
      rw [Nat.mod_eq_of_lt small] at zero
      omega
    · simp [Ir.Expr.eval] at zero

end Omegyu.Compile.Sim
