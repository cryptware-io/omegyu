import Omegyu.Std.Storage.Packing.Projection
import Omegyu.Std.Storage.Packing.Image.Law

/-!
# Shared blocks

Every read after a write to the same group sees the new value at the
selected index and the old value at every other index. A member can
itself be a nested sum, tuple or vector.
-/

namespace Omegyu.Std.Packing

variable {g : Group} {σ τ ρ : Ty} {c : Context} {s : State}
  {p : Part g τ} {q : Part g σ}

namespace Part

theorem fits (p : Part g τ) : p.format.stop p.offset ≤ g.count * 256 := by
  have h := g.fits _ (List.get_mem g.parts p.index)
  rw [p.selected] at h
  dsimp only at h
  have := p.format.advance p.offset
  omega

theorem read_take (p : Part g τ) (w : Words) :
    p.read (g.block.take w) = p.format.read p.offset w p.format.side.zero := by
  apply p.format.congr
  intro i _ hi
  unfold bit
  rw [g.block.prefix_eq _ _ (by have := p.fits; omega)]

theorem read_put (p : Part g τ) (w : g.block.ty.denote) (x : τ.denote)
    (ok : p.format.Fits x) :
    p.read (p.put w x) = x := by
  rw [put, read_take, ← (Image.empty_unique _ p.empty).2 (p.format.save x)]
  exact p.format.read_put p.offset x ok _

theorem read_other (ne : p.index ≠ q.index) (w : g.block.ty.denote) (x : τ.denote) :
    q.read (p.put w x) = q.read w := by
  rw [put, read_take]
  apply q.format.congr
  intro i lo hi
  apply p.format.frame
  have h := List.pairwise_iff_getElem.mp g.apart
  have hp := p.format.advance p.offset
  have hq := q.format.advance q.offset
  rcases Nat.lt_trichotomy p.index.val q.index.val with lt | eq | gt
  · have a := h _ _ p.index.isLt q.index.isLt lt
    change (g.parts.get p.index).Apart (g.parts.get q.index) at a
    rw [p.selected, q.selected] at a
    simp only [Bits.Apart] at a
    omega
  · exact False.elim (ne (Fin.ext eq))
  · have a := h _ _ q.index.isLt p.index.isLt gt
    change (g.parts.get q.index).Apart (g.parts.get p.index) at a
    rw [p.selected, q.selected] at a
    simp only [Bits.Apart] at a
    omega

theorem extract_eval (p : Part g τ) {e : Expr Ty.denote g.block.ty} {w}
    (hw : e.eval c = .ok w) : (p.extract e).eval c = .ok (p.read w) :=
  p.format.extract_eval rfl (g.block.project_eval hw) _

theorem replace_eval (p : Part g τ) {e : Expr Ty.denote g.block.ty} {w}
    {v : Expr Ty.denote τ} {x} (hw : e.eval c = .ok w) (hx : v.eval c = .ok x)
    (ok : p.format.Fits x) :
    (p.replace e v).eval c = .ok (p.put w x) :=
  g.block.intro_eval (p.format.replace_eval ok hx (g.block.project_eval hw) _)

end Part

end Omegyu.Std.Packing
