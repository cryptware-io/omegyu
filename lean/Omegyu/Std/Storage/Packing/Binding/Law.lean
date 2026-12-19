import Omegyu.Lang.Binding

/-!
# A single field of a relocatable record

A path selects a Lean projection, the corresponding handle and a
functional update on the parent. A write through this handle realizes
that update on the whole decoded record at any depth.
-/

namespace Omegyu.Binding

/-- One path determines all three observations. Product steps keep the
other branch and record steps rebuild the parent with its constructor. -/
inductive Member {β : Type} (t : Ty) (decode : t.denote → β) :
    {α : Type} → {S : (Ty → Type) → Type} → Members α S →
      (α → β) → (∀ V, S V → Focus V t) → (α → β → α) → Prop where
  | here : Member t decode (.leaf t decode) id (fun _ => id) (fun _ x => x)
  | left {α γ S T} {l : Members α S} {r : Members γ T} {get handle put}
      (child : Member t decode l get handle put) :
      Member t decode (.product l r) (fun a => get a.1) (fun V h => handle V h.1)
        (fun a x => (put a.1 x, a.2))
  | right {α γ S T} {l : Members α S} {r : Members γ T} {get handle put}
      (child : Member t decode r get handle put) :
      Member t decode (.product l r) (fun a => get a.2) (fun V h => handle V h.2)
        (fun a x => (a.1, put a.2 x))
  | record {α γ S} {body : Members α S} {ctor : α → γ} {fields inverse get handle put}
      (child : Member t decode body get handle put) :
      Member t decode (.record ctor fields inverse body) (get ∘ fields) handle
        (fun a x => ctor (put (fields a) x))
  | view {α S} {T : (Ty → Type) → Type} {body : Members α S}
      {expose : ∀ V, T V → S V} {get handle put}
      (child : Member t decode body get handle put) :
      Member t decode (.view expose body) get (fun V h => handle V (expose V h)) put

namespace Member

variable {α β : Type} {S : (Ty → Type) → Type} {t : Ty} {decode : t.denote → β}
  {get : α → β} {handle : ∀ V, S V → Focus V t} {put : α → β → α}

theorem select {m : Members α S} (path : Member t decode m get handle put)
    {c : Context} {h : S Ty.denote} {observe : State → α} {keep : State → State → Prop}
    (valid : m.law c h observe keep) : updates t decode get handle put c h observe keep := by
  induction path generalizing keep with
  | here => exact valid
  | left _ ih =>
    intro ι s ρ
    obtain ⟨load, set⟩ := ih valid.1 ι s ρ
    refine ⟨load, fun e x value k => ?_⟩
    obtain ⟨u, run, same, kept, rest⟩ := set e x value k
    exact ⟨u, run, Prod.ext same rest, kept⟩
  | right _ ih =>
    intro ι s ρ
    obtain ⟨load, set⟩ := ih valid.2 ι s ρ
    refine ⟨load, fun e x value k => ?_⟩
    obtain ⟨u, run, same, kept, rest⟩ := set e x value k
    exact ⟨u, run, Prod.ext rest same, kept⟩
  | @record _ _ _ _ ctor _ _ _ _ _ _ ih =>
    intro ι s ρ
    obtain ⟨load, set⟩ := ih valid.2 ι s ρ
    refine ⟨load, fun e x value k => ?_⟩
    obtain ⟨u, run, same, kept⟩ := set e x value k
    exact ⟨u, run, (valid.1 u).symm.trans (congrArg ctor same), kept⟩
  | view _ ih => exact ih valid

/-- The same operation can be used in a shared block, a whole static
block or an indexed row. Only the law at the enclosing focus changes. -/
theorem satisfies {b : Binding α S} (path : Member t decode b.members get handle put) :
    b.Satisfies (updates t decode get handle put) := by
  intro c p read replace frame loc model place keep weaken
  exact path.select (b.satisfies model place keep weaken)

end Member

/-- A custom handle retains any stronger law proved for the original
binding, including the guarantee about a single nested write. -/
theorem Satisfies.withHandle {α : Type} {S T : (Ty → Type) → Type}
    {b : Binding α S} {P : Law α S} (h : b.Satisfies P)
    (wrap : ∀ V, S V → T V) (expose : ∀ V, T V → S V)
    (recover : ∀ V (p : Focus V b.ty), expose V (wrap V (b.bind p)) = b.bind p) :
    (b.withHandle wrap expose recover).Satisfies (fun c t => P c (expose _ t)) :=
  supports_handle h wrap expose recover

end Omegyu.Binding
