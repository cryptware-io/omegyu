import Omegyu.Compile.Law.Codec.Loop
import Omegyu.Compile.Law.Codec.Load
import Omegyu.Compile.Law.Lower.StoredWorld

/-!
# Copying a row between memory and storage

Both byte strings and arrays of static values use this loop. The memory
address increases by 32, the storage slot by one. Only storage uses
modular addressing. Each turn extends the copied prefix by one word.
-/

namespace Omegyu.Compile.Sim.StorageCopy

open LowerM
open Codec (Does)

theorem put_snoc (r : Region) (base w : U256) :
    ∀ (ws : List U256) (m : Ir.Machine) (i : Nat),
      putAll m r base i (ws ++ [w]) =
        (putAll m r base i ws).put r (base + BitVec.ofNat 256 (i + ws.length)) w
  | [], _, _ => rfl
  | _ :: ws, m, i => by
    simp only [List.cons_append, putAll, List.length_cons, put_snoc r base w ws]
    rw [show i + 1 + ws.length = i + (ws.length + 1) by omega]

theorem store_snoc (w : U256) :
    ∀ (ws : List U256) (M : Ir.Memory) (p : Nat),
      storedAt M p (ws ++ [w]) = (storedAt M p ws).storeWord (p + 32 * ws.length) w
  | [], _, _ => by simp [storedAt]
  | _ :: ws, M, p => by
    simp only [List.cons_append, storedAt, List.length_cons, store_snoc w ws]
    rw [show p + 32 + 32 * ws.length = p + 32 * (ws.length + 1) by omega]

/-- The result of moving a row from the first storage slot to the
memory payload when reading, and in the other direction when writing. -/
def moved (reading : Bool) (r : Region) (base : U256) (P : Nat) (m : Ir.Machine)
    (ws : List U256) : Ir.Machine :=
  if reading then {m with memory := storedAt m.memory (P + 32) ws}
  else putAll m r base 0 ws

def turn (reading : Bool) (r : Region) (first p i : Ir.Expr) (_ : List Ir.Expr)
    (next : Use) : LowerM Ir.Code := do
  let w ← freshVar
  if reading then
    return .sload w r (.bin .add first i) (.mstore (wordAt p i) (.var w) (← next []))
  else
    return .mload w (wordAt p i) (.sstore r (.bin .add first i) (.var w) (← next []))

variable {reading : Bool} {r : Region} {base : U256} {P : Nat} {ws : List U256}
  {c : Ir.Context} {g : Lowering} {count first p : Ir.Expr}
  {pre : Ir.Scope → Ir.Machine → Prop} {post : Lowering → Ir.Outcome → Prop}

structure Input (c : Ir.Context) (reading : Bool) (r : Region) (base : U256) (P : Nat)
    (ws : List U256) (count first p : Ir.Expr) (s : Ir.Scope) (m : Ir.Machine) : Prop where
  countEq : count.eval c s.vars = BitVec.ofNat 256 ws.length
  start : first.eval c s.vars = base
  ptr : p.eval c s.vars = BitVec.ofNat 256 P
  clear : ∀ cells, c.cells = some cells → cells.hi ≤ P
  bound : P + 32 + 32 * ws.length < 2 ^ 256
  source : if reading then (Image.row ws).Installed r base m
    else wordsAt m.memory (P + 32) ws.length = ws

def Inv (pre : Ir.Scope → Ir.Machine → Prop) (reading : Bool) (r : Region) (base : U256)
    (P : Nat) (ws : List U256) (i : Nat) (args : List U256) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  args = [] ∧ ∃ m₀, pre s m₀ ∧ m = moved reading r base P m₀ (ws.take i)

theorem turn_ok (rf : Reads g.nextVar [first]) (rp : Reads g.nextVar [p])
    (input : ∀ s m, pre s m → Input c reading r base P ws count first p s m)
    {g₁ : Lowering} (fresh : g₁.nextVar = g.nextVar + 1) :
    Sat (turn reading r first p (.var g.nextVar) [] (fun next => pure (.continue_ next))) g₁
      fun code _ => ∀ Q, Does c code
        (Codec.Turn g.nextVar [] ws.length (Inv pre reading r base P ws) Q) Q := by
  unfold turn
  refine Sat.bind (Sat.freshVar' ?_)
  have step : ∀ (s₀ s : Ir.Scope) m₀ i, pre s₀ m₀ → i < ws.length →
      (∀ v < g.nextVar, s.vars v = s₀.vars v) → s.vars g.nextVar = BitVec.ofNat 256 i →
      ∀ (v : Nat) (w : U256), g.nextVar < v →
        let ρ := s.vars.set v w
        (Ir.Expr.bin .add first (.var g.nextVar)).eval c ρ = base + BitVec.ofNat 256 i ∧
        ((wordAt p (.var g.nextVar)).eval c ρ).toNat = P + 32 + 32 * i := by
    intro s₀ s m₀ i hp hi same idx v w hv
    have h := input _ _ hp
    have bound := h.bound
    have below (u : Nat) (lt : u ≤ g.nextVar) : s.vars.set v w u = s.vars u := by
      simp [Ir.Vars.set, Nat.ne_of_lt (Nat.lt_of_le_of_lt lt hv)]
    have val (e : Ir.Expr) (read : Reads g.nextVar [e]) :
        e.eval c (s.vars.set v w) = e.eval c s₀.vars := by
      apply Ir.Expr.eval_congr
      intro u mem
      have lt := read e List.mem_cons_self u mem
      rw [below u (Nat.le_of_lt lt), same u lt]
    dsimp only
    constructor
    · change first.eval c _ + s.vars.set v w g.nextVar = _
      rw [val _ rf, below _ (Nat.le_refl _), idx, h.start]
    · have addr := Codec.itemAt_eval c (s.vars.set v w) p (.var g.nextVar) 1 P i
        ((val _ rp).trans h.ptr) ((below _ (Nat.le_refl _)).trans idx)
        (by decide) (by omega) (by omega)
      change ((itemAt p (.var g.nextVar) 1).eval c (s.vars.set v w)).toNat = _
      rw [addr, Codec.toNat_lit (by omega), Nat.mul_one]
  cases reading <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine Sat.bind (Sat.pure' (Sat.pure' ?_)) <;>
    rintro Q s m ⟨s₀, i, vals, hi, ⟨_, m₀, hp, rfl⟩, _, same, idx, _, next⟩
  all_goals
    have h := input _ _ hp
    have src := h.source
    have clear := hit_above (size := 32) (offset := P + 32 + 32 * i)
      (fun cl hc => Nat.le_trans (h.clear cl hc) (by omega))
    have addr := step s₀ s m₀ i hp hi same idx g₁.nextVar
    have later : g.nextVar < g₁.nextVar := fresh ▸ Nat.lt_succ_self _
    have self := addr (s.vars g₁.nextVar) later
    have finalAddr := addr ws[i] later
    have idSet : s.vars.set g₁.nextVar (s.vars g₁.nextVar) = s.vars := by
      funext v
      by_cases e : v = g₁.nextVar <;> simp [Ir.Vars.set, e]
    rw [idSet] at self
  · simp only [Bool.false_eq_true, ↓reduceIte] at src
    have word : m₀.memory.loadWord (P + 32 + 32 * i) = ws[i] := by
      have eq := congrArg (·[i]?) src
      simpa [wordsAt, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem hi]
        using eq
    rw [Ir.Code.run]
    simp only [moved, Bool.false_eq_true, ↓reduceIte, self.2, clear,
      (putAll_keeps r base m₀ 0 (ws.take i)).1, word]
    rw [run_sstore, finalAddr.1]
    refine next [] _ ⟨rfl, m₀, hp, ?_⟩
    rw [List.take_succ_eq_append_getElem hi]
    simp only [moved, Bool.false_eq_true, ↓reduceIte, put_snoc, Nat.zero_add,
      List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
      Ir.Expr.eval, Ir.Vars.set, ↓reduceIte]
  · simp only [↓reduceIte] at src
    have word := src ([], i) _ ⟨rfl, List.getElem?_eq_getElem hi⟩
    rw [run_sload, self.1]
    have read : region (moved true r base P m₀ (ws.take i)) r (base + BitVec.ofNat 256 i) =
        ws[i] := by cases r <;> exact word
    rw [read]
    simp only [Ir.Code.run, finalAddr.2, clear, Bool.false_eq_true, ↓reduceIte]
    refine next [] _ ⟨rfl, m₀, hp, ?_⟩
    rw [List.take_succ_eq_append_getElem hi]
    simp only [moved, ↓reduceIte, store_snoc, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
      Ir.Expr.eval, Ir.Vars.set, ↓reduceIte]

/-- The loop executes exactly the number of words in the row, including
when the input is empty. The continuation sees the original scope. -/
theorem copy (rf : Reads g.nextVar [first]) (rp : Reads g.nextVar [p])
    (input : ∀ s m, pre s m → Input c reading r base P ws count first p s m)
    {rest : LowerM Ir.Code}
    (after : ∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ =>
      Does c code (fun s m => ∃ m₀, pre s m₀ ∧ m = moved reading r base P m₀ ws) (post g₂)) :
    Sat (repeated count [] (turn reading r first p) (fun _ => rest)) g
      fun code g' => Does c code pre (post g') := by
  refine Codec.repeated_does count [] _ _ g pre ws.length (Inv pre reading r base P ws)
    (fun _ _ _ _ h => congrArg List.length h.1) ?_ ?_ ?_
  · intro s m hp
    have facts := input _ _ hp
    have bound := facts.bound
    exact ⟨facts.countEq, by omega, rfl, m, hp, by cases reading <;> rfl⟩
  · intro g₁ _ fresh
    exact (turn_ok rf rp input fresh).mono fun _ _ does g' _ => does (post g')
  · intro g₂ le _
    refine (after g₂ le).mono fun _ _ does => does.weaken ?_
    rintro s m ⟨s₀, args, rfl, _, m₀, hp, done⟩
    rw [List.take_length] at done
    exact ⟨m₀, hp, done⟩

end Omegyu.Compile.Sim.StorageCopy
