import Omegyu.Compile.Law.Lower.StorageValue

/-!
# The two text types share a physical representation

A byte sequence and a string use the same slot header and payload.
These laws apply at any component offset of the containing structure.
-/

namespace Omegyu.Compile.Sim

open LowerM
open Codec (Stable)
open StorageHeader

variable {τ : Ty}

theorem Reads.slotAt {n : Nat} {e : Ir.Expr} (rs : Reads n [e]) (i : Nat) :
    Reads n [Compile.slotAt e i] := by
  unfold Compile.slotAt
  split
  · exact rs
  · exact Codec.Reads.bin.mpr ⟨rs, Codec.Reads.lit _⟩

theorem text_representation (kind : τ = .bytes ∨ τ = .string) (x : τ.denote) :
    ∃ bs : List UInt8, τ.image x = Image.text bs ∧
      (τ.StorageFits x ↔ bs.length < 2 ^ 64) ∧
      ∀ M lo heap ws, Leaves M lo heap τ x ws ↔
        ∃ p : U256, ws = [p] ∧ Text M lo heap p.toNat bs := by
  rcases kind with rfl | rfl <;> exact ⟨x, rfl, Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

theorem fetch_text (kind : τ = .bytes ∨ τ = .string) : Fetches τ := by
  intro S r base x slot i use g pre post rs stable input oom cont
  obtain ⟨bs, image, size, leaves⟩ := text_representation kind x
  have code : loadValue r slot τ i use =
      named (slotAt slot i) fun here => loadString r here fun p => use [p] := by
    rcases kind with rfl | rfl <;> rfl
  rw [code]
  refine Codec.named_does stable (rs.slotAt i) fun here g₁ le₁ rh => ?_
  let namedPre (s : Ir.Scope) (m : Ir.Machine) := pre s m ∧ here.eval S.c s.vars = base
  have stays : Stable g₁.nextVar namedPre := (stable.mono le₁.vars).and (Stable.eval rh _)
  refine (StorageHeader.load (S := S) (r := r) (bs := bs) (base := base) (post := post)
    rh stays ?_ (fun _ _ _ => oom) ?_).mono fun _ _ run => run.weaken ?_
  · rintro s m ⟨hp, key⟩
    obtain ⟨_, heap, room, fits, inst⟩ := input _ _ hp
    rw [image] at inst
    exact ⟨heap, key, size.mp fits, inst, room⟩
  · intro p g₂ le₂ rp
    refine (cont _ _ (le₁.trans le₂) rp).mono fun _ _ run g' le => (run g' le).weaken ?_
    rintro s m ⟨m₀, ⟨hp, _⟩, loaded⟩
    refine ⟨m₀, hp, (leaves _ _ _ _).mpr ⟨BitVec.ofNat 256 m₀.heap, loaded.ptr, ?_⟩,
      (input s m₀ hp).2.1.top.low, loaded.le, loaded.agree, loaded.heap, loaded.rest⟩
    have high := (input s m₀ hp).2.1.high
    rw [Codec.toNat_lit (by omega)]
    exact loaded.text
  · rintro s m ⟨hp, eq⟩
    exact ⟨hp, eq.trans ((eval_slotAt _ _ _ _).trans (input s m hp).1)⟩

theorem save_text (kind : τ = .bytes ∨ τ = .string) : Saves τ := by
  intro S r base x slot i ws rest g pre post rs read stable input cont
  obtain ⟨bs, image, _, leaves⟩ := text_representation kind x
  have code : storeValue r slot τ i ws rest = (do
      let w ← oneWord "a byte string" ws
      named (slotAt slot i) fun here => named w fun p => storeString r here p rest) := by
    rcases kind with rfl | rfl <;> rfl
  rw [code]
  refine Sat.bind (oneWord_sat fun w eq => ?_)
  subst ws
  refine Codec.named_does stable (rs.slotAt i) fun here g₁ le₁ rh => ?_
  let namedPre (s : Ir.Scope) (m : Ir.Machine) := pre s m ∧ here.eval S.c s.vars = base
  have stays : Stable g₁.nextVar namedPre := (stable.mono le₁.vars).and (Stable.eval rh _)
  refine (Codec.named_does (c := S.c) (post := post) stays (read.mono le₁.vars)
    ?_).mono fun _ _ run => run.weaken ?_
  · intro p g₂ le₂ rp
    let pinned (P : Nat) (s : Ir.Scope) (m : Ir.Machine) :=
      namedPre s m ∧ p.eval S.c s.vars = BitVec.ofNat 256 P ∧ (w.eval S.c s.vars).toNat = P
    have fixed (P : Nat) : Stable g₂.nextVar (pinned P) := by
      rintro s m v z le ⟨hp, a, b⟩
      have same : w.eval S.c (s.vars.set v z) = w.eval S.c s.vars :=
        Stable.eval read _ s m v z (Nat.le_trans (le₁.trans le₂).vars le) rfl
      exact ⟨stays.mono le₂.vars _ _ _ _ le hp, Stable.eval rp _ s m v z le a,
        (congrArg BitVec.toNat same).trans b⟩
    refine (Sim.Sat.forall 0 fun P =>
      StorageHeader.store (S := S) (r := r) (base := base) (bs := bs) (P := P)
        (post := post) (rh.mono le₂.vars) rp (fixed P) ?_ ?_).mono fun _ _ each => ?_
    · rintro s m ⟨⟨hp, key⟩, ptr, at_⟩
      obtain ⟨_, heap, room, rep, sep⟩ := input _ _ hp
      obtain ⟨q, same, text⟩ := (leaves _ _ _ _).mp rep
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
      rw [image] at sep
      rw [← same, at_] at text
      exact ⟨key, ptr, heap, text, room, sep⟩
    · intro g₃ le₃
      refine (cont _ (le₁.trans (le₂.trans le₃))).mono fun _ _ run g' le => (run g' le).weaken ?_
      rintro s m ⟨m₀, ⟨⟨hp, _⟩, _⟩, saved⟩
      rw [image]
      exact ⟨m₀, hp, saved⟩
    · rintro s m ⟨hp, eq⟩
      exact each (w.eval S.c s.vars).toNat s m ⟨hp, by simp [eq], rfl⟩
  · rintro s m ⟨hp, eq⟩
    exact ⟨hp, eq.trans ((eval_slotAt _ _ _ _).trans (input s m hp).1)⟩

end Omegyu.Compile.Sim
