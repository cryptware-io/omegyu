import Omegyu.Compile.Law.Lower.StorageWalk

/-!
# Writing an array of dynamic elements

The loop invariant describes exactly the images of the elements already
written. The next writer preserves those images, the rest of storage,
and the entire source buffer.
-/

namespace Omegyu.Compile.Sim

namespace Image

variable {a : Ty} {xs : List a.denote} {base : U256}

theorem Separated.take (h : (many a.size a.image xs).Separated base) (n : Nat) :
    (many a.size a.image (xs.take n)).Separated base := by
  have subset : ∀ t w, many a.size a.image (xs.take n) t w → many a.size a.image xs t w := by
    rintro t w ⟨i, hi, cell⟩
    rw [List.getElem_take] at cell
    exact ⟨i, _, cell⟩
  exact fun t w cell u v other => h _ _ (subset t w cell) _ _ (subset u v other)

theorem take_next (i : Nat) (hi : i < xs.length) :
    many a.size a.image (xs.take (i + 1)) =
      pair (many a.size a.image (xs.take i)) (i * a.size) (a.image xs[i]) := by
  funext t w
  apply propext
  constructor
  · rintro ⟨j, hj, cell⟩
    have le : j ≤ i := by rw [List.length_take] at hj; omega
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · rw [List.getElem_take] at cell
      exact .inr cell
    · refine .inl ⟨j, by rw [List.length_take]; omega, ?_⟩
      rw [List.getElem_take] at cell ⊢
      exact cell
  · rintro (⟨j, hj, cell⟩ | cell)
    · rw [List.length_take] at hj
      refine ⟨j, by rw [List.length_take]; omega, ?_⟩
      rw [List.getElem_take] at cell ⊢
      exact cell
    · refine ⟨i, by rw [List.length_take]; omega, ?_⟩
      rw [List.getElem_take]
      exact cell

end Image

namespace StorageArray

open LowerM
open Codec (Stable Does ArrayAt)
open StorageHeader (Saved)

variable {S : Setting} {a : Ty} {r : Region} {base : U256} {P : Nat}
  {first p j n : Ir.Expr} {Q : Ir.Outcome → Prop} {i : Nat} {x : a.denote}
  {g : Lowering} {xs : List a.denote} {pre : Ir.Scope → Ir.Machine → Prop}
  {post : Lowering → Ir.Outcome → Prop}

def Writable (S : Setting) (a : Ty) (base : U256) (P : Nat) : Needs a := fun i x m =>
  Heap S.c S.lo m ∧ 32 ≤ S.lo ∧
  Leaves m.memory S.floor m.heap a x (wordsAt m.memory (address P a.size i) a.size) ∧
  (a.image x).Separated (place base a.size i)

def Written (S : Setting) (a : Ty) (r : Region) (base : U256) : Effect a :=
  fun i x => Saved S r (place base a.size i) (a.image x)

def writeOne (r : Region) (a : Ty) (first p j : Ir.Expr) (_ : List Ir.Expr) (next : Use) :=
  loadAt (itemAt p j a.size) a.size fun ws =>
    named (sum first (times j a.size)) fun slot => storeValue r slot a 0 ws (next [])

theorem write_one (law : Saves a) (rf : Reads g.nextVar [first])
    (rp : Reads g.nextVar [p]) (rj : Reads g.nextVar [j]) :
    Sat (writeOne r a first p j [] fun ws => pure (.continue_ ws)) g fun code _ =>
      Does S.c code (Visit S a base P first p j (Writable S a base P) (Written S a r base)
        Q i x) Q := by
  let visit := Visit S a base P first p j (Writable S a base P) (Written S a r base) Q i x
  let addr := itemAt p j a.size
  have stable : Stable g.nextVar visit := Visit.stable rf rp rj
  have ra : Reads g.nextVar [addr] := Codec.Reads.itemAt rp rj _
  have rk := Codec.Reads.sum rf (Codec.Reads.times rj a.size)
  refine Codec.loadAt_does (Q := fun _ => Q) addr _ _ _ _ stable ra ?_ ?_
  · intro s m h
    unfold addr
    rw [h.position]
    exact ⟨h.limit, h.clear⟩
  · intro ws g₁ le₁ reads
    let loaded (s : Ir.Scope) (m : Ir.Machine) :=
      visit s m ∧ ws.map (·.eval S.c s.vars) = wordsAt m.memory (addr.eval S.c s.vars).toNat a.size
    have stays : Stable g₁.nextVar loaded := by
      rintro s m v w le ⟨h, eq⟩
      refine ⟨stable.mono le₁.vars s m _ _ le h, ?_⟩
      have same : addr.eval S.c (s.vars.set v w) = addr.eval S.c s.vars :=
        Stable.eval (ra.mono le₁.vars) _ s m v w le rfl
      simp only [reads.eval_set S.c s.vars le w, same, eq]
    refine Codec.named_does (post := fun _ => Q) stays (rk.mono le₁.vars) ?_
    intro slot g₂ le₂ rs
    let ready (s : Ir.Scope) (m : Ir.Machine) :=
      loaded s m ∧ slot.eval S.c s.vars = place base a.size i
    have stable₂ : Stable g₂.nextVar ready := (stays.mono le₂.vars).and (Stable.eval rs _)
    refine (law S r (place base a.size i) x slot 0 ws _ g₂ ready (fun _ => Q)
      rs (reads.mono le₂.vars) stable₂ ?_ ?_).mono fun _ _ run => run.weaken ?_
    · rintro s m ⟨⟨h, eq⟩, key⟩
      obtain ⟨heap, room, leaves, sep⟩ := h.ready
      refine ⟨by simp [key], heap, room, ?_, sep⟩
      unfold Rep
      rw [eq]
      unfold addr
      rw [h.position]
      exact leaves
    · intro g₃ _
      refine Sat.pure' ?_
      rintro g' _ s m ⟨m₀, ⟨⟨h, _⟩, _⟩, done⟩
      exact h.finish m done
    · rintro s m ⟨⟨h, eq⟩, key⟩
      exact ⟨⟨h, eq⟩, key.trans h.key⟩

theorem write_loop (law : Saves a) (rf : Reads g.nextVar [first])
    (rp : Reads g.nextVar [p])
    (input : ∀ s m, pre s m → first.eval S.c s.vars = base ∧
      p.eval S.c s.vars = BitVec.ofNat 256 P ∧ n.eval S.c s.vars = BitVec.ofNat 256 xs.length ∧
      Heap S.c S.lo m ∧ 32 ≤ S.lo ∧ ArrayAt a xs m.memory S.floor m.heap P ∧
      (Image.many a.size a.image xs).Separated base)
    {rest : LowerM Ir.Code}
    (after : ∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ =>
      Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧
        Saved S r base (Image.many a.size a.image xs) m₀ m) (post g₂)) :
    Sat (repeated n [] (writeOne r a first p) (fun _ => rest)) g fun code g' =>
      Does S.c code pre (post g') := by
  let inv (i : Nat) := Saved S r base (Image.many a.size a.image (xs.take i))
  refine walk (xs := xs) (P := P) (base := base) (need := Writable S a base P)
    (effect := Written S a r base) rf rp inv ?_ ?_ ?_ ?_
  · intro s m hp
    obtain ⟨key, ptr, count, heap, _, held, _⟩ := input s m hp
    have few := held.2.2.2.1
    refine ⟨count, few ▸ (m.memory.loadWord P).isLt, key, ptr, held.1,
      Nat.lt_of_le_of_lt held.2.1 heap.high, ⟨?_, rfl, fun _ _ => rfl⟩⟩
    exact ⟨by simp [Image.Installed, Image.many], fun _ _ _ => rfl, rfl, rfl, rfl⟩
  · intro s m₀ hp i hi m prior
    obtain ⟨_, _, _, heap, room, held, sep⟩ := input s m₀ hp
    have part := sep.take (i + 1)
    rw [Image.take_next i hi] at part
    refine ⟨⟨heap.machine prior.top, room, ?_, part.parts.2⟩, ?_⟩
    · have low : S.floor ≤ address P a.size i :=
        Nat.le_trans held.1 (by unfold address; omega)
      rw [← wordsAt_congr prior.same low, prior.top]
      exact Leaves.congr prior.same _ _ _ (held.2.2.2.2 i hi)
    · intro m' done
      have bound := Image.bounded_many (xs.take i) a.image_bound
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at bound
      unfold inv
      rw [Image.take_next i hi]
      exact ⟨Image.Writes.pair part bound prior.written done.written,
        done.top.trans prior.top, fun j hj => (prior.same j hj).trans (done.same j hj)⟩
  · intro i x g₁ le lt end_
    exact write_one law (rf.mono le.vars) (rp.mono le.vars) (Reads.var lt)
  · intro g₁ le
    simpa only [inv, List.take_length] using after g₁ le

end StorageArray
end Omegyu.Compile.Sim
