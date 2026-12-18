import Omegyu.Compile.Law.Lower.StorageRow

/-!
# Adjacent parts of a stored value

A second part starts after the width of the first. Its nested payloads
may be anywhere. Separation of the whole image protects all live words
of the first part, even across hashes and modular slot arithmetic.
-/

namespace Omegyu.Compile.Sim

namespace Image

variable {a b : Image} {n : Nat} {r : Region} {base : U256} {m m₁ m₂ : Ir.Machine}

theorem Installed.parts (h : (pair a n b).Installed r base m) :
    a.Installed r base m ∧ b.Installed r (base + BitVec.ofNat 256 n) m := by
  refine ⟨fun t w cell => h t w (.inl cell), ?_⟩
  intro t w cell
  rw [← Slot.reach_shift]
  exact h _ _ (.inr ⟨t, rfl, cell⟩)

theorem Separated.parts (h : (pair a n b).Separated base) :
    a.Separated base ∧ b.Separated (base + BitVec.ofNat 256 n) := by
  refine ⟨fun t w cell u v other => h _ _ (.inl cell) _ _ (.inl other), ?_⟩
  intro t w cell u v other eq
  apply Slot.shift_inj (n := n)
  exact h _ _ (.inr ⟨t, rfl, cell⟩) _ _ (.inr ⟨u, rfl, other⟩)
    (by rw [Slot.reach_shift, Slot.reach_shift]; exact eq)

theorem Writes.pair (sep : (Image.pair a n b).Separated base) (bound : Bounded n a)
    (first : a.Writes r base m m₁) (rest : b.Writes r (base + BitVec.ofNat 256 n) m₁ m₂) :
    (Image.pair a n b).Writes r base m m₂ := by
  refine ⟨?_, ?_, rest.balance.trans first.balance, rest.others.trans first.others,
    rest.logs.trans first.logs⟩
  · rintro t w (here | ⟨u, rfl, there⟩)
    · rw [rest.outside r _ ?_]
      · exact first.installed _ _ here
      · intro _ u v cell eq
        rw [← Slot.reach_shift] at eq
        have same := sep _ _ (.inl here) _ _ (.inr ⟨u, rfl, cell⟩) eq
        have lt := bound _ _ here
        rw [same, Slot.first_shift] at lt
        omega
    · rw [Slot.reach_shift]
      exact rest.installed _ _ there
  · intro r' k outside
    rw [rest.outside r' k ?_]
    · exact first.outside r' k fun hr t w cell => outside hr _ _ (.inl cell)
    · intro hr t w cell
      rw [← Slot.reach_shift]
      exact outside hr _ _ (.inr ⟨t, rfl, cell⟩)

end Image

open LowerM
open Codec (Stable Does)
open StorageHeader (Saved)

/-- A decomposition specifies adjacent storage images, their bounds
and the split of the in-memory leaves, including any pointers. -/
def Parts (τ a b : Ty) : Prop :=
  ∀ x : τ.denote, ∃ y : a.denote, ∃ z : b.denote,
    τ.image x = Image.pair (a.image y) a.size (b.image z) ∧
    (τ.StorageFits x → a.StorageFits y ∧ b.StorageFits z) ∧
    ∀ M lo heap ws, Leaves M lo heap τ x ws ↔
      Leaves M lo heap a y (ws.take a.size) ∧ Leaves M lo heap b z (ws.drop a.size)

variable {τ a b : Ty}

theorem Parts.fetch (parts : Parts τ a b) (left : Fetches a) (right : Fetches b)
    (code : ∀ r slot i use, loadValue r slot τ i use =
      loadValue r slot a i fun ws =>
        loadValue r slot b (i + a.size) fun rest => use (ws ++ rest)) :
    Fetches τ := by
  intro S r base x slot i use g pre post rs stable input oom cont
  obtain ⟨y, z, image, fits, leaves⟩ := parts x
  rw [code]
  refine left S r base y slot i _ g pre post rs stable ?_ oom ?_
  · intro s m hp
    obtain ⟨key, heap, room, size, installed⟩ := input s m hp
    rw [image] at installed
    exact ⟨key, heap, room, (fits size).1, installed.parts.1⟩
  intro ws g₁ le₁ reads
  let mid (s : Ir.Scope) (m₁ : Ir.Machine) := ∃ m, pre s m ∧
    Fetched S a y m (ws.map (·.eval S.c s.vars)) m₁
  have stays : Stable g₁.nextVar mid := by
    rintro s m₁ v w le ⟨m, hp, fetched⟩
    refine ⟨m, stable.mono le₁.vars s m _ _ le hp, ?_⟩
    simp only [reads.eval_set S.c s.vars le w]
    exact fetched
  let later (g₂ : Lowering) (o : Ir.Outcome) := ∀ g', g₂.Le g' → post g' o
  refine (right S r (base + BitVec.ofNat 256 a.size) z slot (i + a.size) _ g₁ mid later
    (rs.mono le₁.vars) stays ?_ (fun _ d over g' _ => oom g' d over) ?_).mono
      fun _ _ run g' le s m hp => run s m hp g' le
  · rintro s m₁ ⟨m, hp, fetched⟩
    obtain ⟨key, _, room, size, installed⟩ := input _ _ hp
    rw [image] at installed
    refine ⟨by rw [BitVec.ofNat_add, ← BitVec.add_assoc, key], fetched.heap, room,
      (fits size).2, ?_⟩
    intro t w cell
    rw [fetched.rest]
    cases r <;> exact installed.parts.2 t w cell
  · intro rest g₂ le₂ rr
    refine (cont _ _ (le₁.trans le₂) ((reads.mono le₂.vars).append rr)).mono ?_
    rintro k g₃ run g₄ le₄ s m₂ ⟨m₁, ⟨m, hp, first⟩, second⟩ g' le
    refine run g' (le₄.trans le) s m₂ ⟨m, hp, ?_, first.low, Nat.le_trans first.le second.le,
      fun j low hi => (first.agree j low hi).trans
        (second.agree j low (Nat.lt_of_lt_of_le hi first.le)), second.heap, ?_⟩
    · have len := Leaves.length a y _ first.leaves
      rw [List.map_append, leaves, List.take_left' len, List.drop_left' len]
      exact ⟨Codec.Leaves.grow (fun j low => second.agree j (Nat.le_trans first.low low))
        second.le second.heap.high _ _ _ first.fresh,
        Codec.Leaves.lower first.le _ _ _ second.fresh⟩
    · rw [second.rest, first.rest]

theorem Parts.save (parts : Parts τ a b) (left : Saves a) (right : Saves b)
    (code : ∀ r slot i ws rest g Q,
      Sat (storeValue r slot a i (ws.take a.size)
        (storeValue r slot b (i + a.size) (ws.drop a.size) rest)) g Q →
      Sat (storeValue r slot τ i ws rest) g Q) :
    Saves τ := by
  intro S r base x slot i ws rest g pre post rs reads stable input cont
  obtain ⟨y, z, image, _, leaves⟩ := parts x
  apply code
  refine left S r base y slot i _ _ g pre post rs (Codec.Reads.take reads _)
    stable ?_ ?_
  · intro s m hp
    obtain ⟨key, heap, room, rep, sep⟩ := input s m hp
    rw [image] at sep
    refine ⟨key, heap, room, ?_, sep.parts.1⟩
    unfold Rep
    rw [List.map_take]
    exact ((leaves _ _ _ _).mp rep).1
  intro g₁ le₁
  let mid (s : Ir.Scope) (m₁ : Ir.Machine) := ∃ m, pre s m ∧ Saved S r base (a.image y) m m₁
  have stays : Stable g₁.nextVar mid := by
    rintro s m₁ v w le ⟨m, hp, saved⟩
    exact ⟨m, stable.mono le₁.vars s m _ _ le hp, saved⟩
  let later (g₂ : Lowering) (o : Ir.Outcome) := ∀ g', g₂.Le g' → post g' o
  refine (right S r (base + BitVec.ofNat 256 a.size) z slot (i + a.size) _ rest g₁ mid later
    (rs.mono le₁.vars) (Codec.Reads.drop (reads.mono le₁.vars) _) stays ?_ ?_).mono
      fun _ _ run g' le s m hp => run s m hp g' le
  · rintro s m₁ ⟨m, hp, saved⟩
    obtain ⟨key, heap, room, rep, sep⟩ := input s m hp
    rw [image] at sep
    refine ⟨by rw [BitVec.ofNat_add, ← BitVec.add_assoc, key], heap.machine saved.top, room,
      ?_, sep.parts.2⟩
    unfold Rep
    rw [List.map_drop, saved.top]
    exact Leaves.congr saved.same _ _ _ ((leaves _ _ _ _).mp rep).2
  · intro g₂ le₂
    refine (cont _ (le₁.trans le₂)).mono ?_
    rintro k g₃ run g₄ le₄ s m₂ ⟨m₁, ⟨m, hp, first⟩, second⟩ g' le
    have sep := (input s m hp).2.2.2.2
    rw [image] at sep
    refine run g' (le₄.trans le) s m₂ ⟨m, hp, ?_⟩
    rw [image]
    exact ⟨Image.Writes.pair sep (a.image_bound y) first.written second.written,
      second.top.trans first.top, fun j h => (first.same j h).trans (second.same j h)⟩

end Omegyu.Compile.Sim
