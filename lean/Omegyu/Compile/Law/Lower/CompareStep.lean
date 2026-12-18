import Omegyu.Compile.Law.Lower.Compare
import Omegyu.Compile.Law.Codec.Load

/-!
# Comparing elements in memory

The loop carries equality of the prefixes through the current index.
Both loads are in bounds because a turn only runs when both buffers
have the same length. The element comparison may itself run loops.
-/

namespace Omegyu.Compile.Sim.Comparison

open LowerM
open Codec (Does Stable Turn)

variable {a : Ty} {c : Ir.Context} {lo : Nat}

/-- The body of a buffer at a pointer. The header can count bytes or elements. -/
def BufferAt (lo : Nat) (a : Ty) (xs : List a.denote) (p : U256) (m : Ir.Machine) : Prop :=
  lo ≤ p.toNat ∧ p.toNat + 32 + 32 * a.size * xs.length ≤ m.heap ∧ m.heap < 2 ^ 64 ∧
  ∀ i (lt : i < xs.length),
    Leaves m.memory lo m.heap a xs[i] (wordsAt m.memory (p.toNat + 32 + 32 * a.size * i) a.size)

theorem entry {m : Ir.Machine} {ρ : Ir.Vars} {p j : Ir.Expr} {xs : List a.denote} {i : Nat}
    (buf : BufferAt lo a xs (p.eval c ρ) m) (lt : i < xs.length)
    (idx : j.eval c ρ = BitVec.ofNat 256 i) (pos : 0 < a.size) :
    let addr := (itemAt p j a.size).eval c ρ
    addr.toNat + 32 * a.size < 2 ^ 256 ∧ lo ≤ addr.toNat ∧
      Leaves m.memory lo m.heap a (xs[i]?.getD a.zero) (wordsAt m.memory addr.toNat a.size) := by
  obtain ⟨low, top, bound, body⟩ := buf
  have lim := Nat.mul_le_mul_left (32 * a.size) (show i + 1 ≤ xs.length from lt)
  rw [Nat.mul_succ] at lim
  have small := Nat.le_mul_of_pos_left i (show 0 < 32 * a.size by omega)
  have fit : (p.eval c ρ).toNat + 32 + 32 * a.size * i < 2 ^ 256 := by omega
  have ev := Codec.itemAt_eval c ρ p j a.size (p.eval c ρ).toNat i
    (by simp) idx (by omega) (by omega) fit
  dsimp only
  rw [ev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, List.getElem?_eq_getElem lt]
  exact ⟨by omega, by omega, body i lt⟩

theorem load_entry {post : Lowering → Ir.Outcome → Prop}
    {p j : Ir.Expr} {xs : List a.denote} {i : Nat} {g : Lowering}
    {pre : Ir.Scope → Ir.Machine → Prop} {use : Use} (pos : 0 < a.size)
    (stable : Stable g.nextVar pre) (rp : Reads g.nextVar [p]) (rj : Reads g.nextVar [j])
    (clear : ∀ cells, c.cells = some cells → cells.hi ≤ lo)
    (at_ : ∀ s m, pre s m → BufferAt lo a xs (p.eval c s.vars) m ∧ i < xs.length ∧
      j.eval c s.vars = BitVec.ofNat 256 i)
    (cont : ∀ ws g₁, g.Le g₁ → Reads g₁.nextVar ws →
      Sat (use ws) g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        Rep c s.vars m lo a (xs[i]?.getD a.zero) ws) (post g₂)) :
    Sat (loadAt (itemAt p j a.size) a.size use) g fun code g' => Does c code pre (post g') := by
  refine Codec.loadAt_does _ _ _ g pre stable (Codec.Reads.itemAt rp rj _) ?_ ?_
  · intro s m h
    obtain ⟨buf, lt, idx⟩ := at_ s m h
    have ok := entry buf lt idx pos
    exact ⟨ok.1, fun cells eq => Nat.le_trans (clear cells eq) ok.2.1⟩
  · intro ws g₁ le reads
    refine (cont ws g₁ le reads).mono fun _ _ d => d.weaken fun s m h => ⟨h.1, ?_⟩
    obtain ⟨buf, lt, idx⟩ := at_ s m h.1
    unfold Rep
    rw [h.2]
    exact (entry buf lt idx pos).2.2

theorem stable_rep {n : Nat} {v : a.denote} {ws : List Ir.Expr} (r : Reads n ws) :
    Stable n fun s m => Rep c s.vars m lo a v ws := by
  intro s m u w le h
  unfold Rep
  rw [r.eval_set c s.vars le w]
  exact h

def Inv (pre : Ir.Scope → Ir.Machine → Prop) (xs ys : List a.denote)
    (i : Nat) (vals : List U256) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  pre s m ∧ vals = [Ir.ofBool (decide (xs.take i = ys.take i))]

theorem next {i : Nat} {xs ys : List a.denote} (lx : i < xs.length) (ly : i < ys.length) :
    (decide (xs.take i = ys.take i) && decide (xs[i]?.getD a.zero = ys[i]?.getD a.zero)) =
      decide (xs.take (i + 1) = ys.take (i + 1)) := by
  rw [List.take_succ_eq_append_getElem lx, List.take_succ_eq_append_getElem ly,
    List.getElem?_eq_getElem lx, List.getElem?_eq_getElem ly, ← Bool.decide_and]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨same, item⟩
    change xs[i] = ys[i] at item
    rw [same, item]
  · intro h
    have eq := List.append_inj h (by simp [Nat.min_eq_left (Nat.le_of_lt lx),
      Nat.min_eq_left (Nat.le_of_lt ly)])
    exact ⟨eq.1, List.singleton_inj.mp eq.2⟩

/-- A single turn extends equality by one value. The continuation for the
next turn belongs to the scope, so fresh variables cannot change it. -/
theorem step {p q : Ir.Expr} {xs ys : List a.denote} {g : Lowering}
    {pre : Ir.Scope → Ir.Machine → Prop} {one} (ih : CompareLaw a one)
    (pos : 0 < a.size) (clear : ∀ cells, c.cells = some cells → cells.hi ≤ lo)
    {idx n : Nat} (fresh : idx + 1 < g.nextVar) (rp : Reads idx [p]) (rq : Reads idx [q])
    (buffers : ∀ s m, pre s m → BufferAt lo a xs (p.eval c s.vars) m ∧
      BufferAt lo a ys (q.eval c s.vars) m ∧ n ≤ xs.length ∧ n ≤ ys.length)
    (Q : Ir.Outcome → Prop) :
    Sat (loadAt (itemAt p (.var idx) a.size) a.size fun us =>
      loadAt (itemAt q (.var idx) a.size) a.size fun vs =>
        one us vs fun same => pure (.continue_ [both (.var (idx + 1)) same])) g
      fun code _ => Does c code (Turn idx [idx + 1] n (Inv pre xs ys) Q) Q := by
  let ready (i : Nat) (s : Ir.Scope) (m : Ir.Machine) :=
    BufferAt lo a xs (p.eval c s.vars) m ∧ i < xs.length ∧
    BufferAt lo a ys (q.eval c s.vars) m ∧ i < ys.length ∧
    s.vars idx = BitVec.ofNat 256 i ∧
    s.vars (idx + 1) = Ir.ofBool (decide (xs.take i = ys.take i)) ∧
    Q (s.next [Ir.ofBool (decide (xs.take (i + 1) = ys.take (i + 1)))] m)
  have stable (i) : Stable g.nextVar (ready i) := by
    rintro s m u w le ⟨bx, lx, bys, ly, j, flag, last⟩
    have keep (e : Ir.Expr) (r : Reads idx [e]) :
        e.eval c (s.vars.set u w) = e.eval c s.vars :=
      Ir.Expr.eval_congr c e fun v hv => by
        have lt : v < idx := r e List.mem_cons_self v hv
        simp [Ir.Vars.set, Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (show idx ≤ u by omega))]
    unfold ready
    simp only [keep p rp, keep q rq, Ir.Vars.set, show idx ≠ u by omega,
      show idx + 1 ≠ u by omega, ↓reduceIte]
    exact ⟨bx, lx, bys, ly, j, flag, last⟩
  have rj : Reads g.nextVar [.var idx] := Reads.var (by omega)
  refine (Sat.forall (ι := Nat) 0 fun i =>
    load_entry (post := fun _ => Q) (xs := xs) (i := i) pos (stable i)
      (rp.mono (by omega)) rj clear (fun _ _ h => ⟨h.1, h.2.1, h.2.2.2.2.1⟩)
      fun us g₁ le₁ ru =>
    load_entry (post := fun _ => Q) (xs := ys) (i := i) pos
      (((stable i).mono le₁.vars).and (stable_rep ru))
      ((rq.mono (show idx ≤ g.nextVar by omega)).mono le₁.vars) (rj.mono le₁.vars) clear
      (fun _ _ h => ⟨h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩)
      fun vs g₂ le₂ rv =>
    ih (post := fun _ => Q) (xs[i]?.getD a.zero) (ys[i]?.getD a.zero) us vs g₂ _
      (((((stable i).mono le₁.vars).and (stable_rep ru)).mono le₂.vars).and (stable_rep rv))
      (ru.mono le₂.vars) rv clear (fun _ _ h => ⟨h.1.2, h.2⟩) _
      fun same _ _ _ => Sat.pure' ?_).mono fun _ _ each s m h => ?_
  · rintro s m ⟨⟨⟨⟨_, lx, _, ly, _, flag, last⟩, _⟩, _⟩, eq⟩
    have f : (Ir.Expr.var (idx + 1)).eval c s.vars = _ := flag
    simp only [Ir.Code.run, List.map_cons, List.map_nil, both_eval c s.vars f eq, next lx ly]
    exact last
  · obtain ⟨s₀, i, vals, lt, ⟨hp, hv⟩, _, agree, j, vars, more⟩ := h
    obtain ⟨bx, bys, nx, ny⟩ := buffers s₀ m hp
    have keep (e : Ir.Expr) (r : Reads idx [e]) : e.eval c s.vars = e.eval c s₀.vars :=
      Ir.Expr.eval_congr c e fun v hv => agree v (r e List.mem_cons_self v hv)
    refine each i s m ⟨?_, by omega, ?_, by omega, j, ?_, more _ m ⟨hp, rfl⟩⟩
    · rwa [keep p rp]
    · rwa [keep q rq]
    · exact List.singleton_inj.mp (vars.trans hv)

end Omegyu.Compile.Sim.Comparison
