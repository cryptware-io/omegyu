import Omegyu.Compile.Law.Codec.Canon

/-!
# Static values, read and checked

A static component is its words (`component_static`), checked leaf by leaf
(`words`) and then for sums (`canonical`): `component_does`, from where its
head is the address `a`, goes on with expressions of the words from `a`
when they encode a value of its type and reverts without data otherwise.
`components_does` reads the components of a tuple in turn, `decode_does`
the values of an encoding, after checking that their words lie within the
data.  `Encodes`: the expressions given for each value compute its words.

Premises: the types are static; the data ends below `2 ^ 64`.  Types the
codec does not take (`addressable`) are not compiled (`decode_refused`):
the code after the check is lowered knowing the types are `small` and
their words end below `2 ^ 64` bytes (`addressable_bind`).

Mutations rejected on isolated copies of the codec with unchanged proofs.

| Change | Rejected by |
|---|---|
| a leaf not validated (`words` without `validated [τ] [v]`) | `words_does` |
| each leaf read from the same offset (`plus offset 0`) | `words_does` |
| a static sum not checked (`use ws tail` for `canonical`) | `component_static` |
| a tag one past the last accepted (`ownCheck`: `lit τs.length`) | `ownCheck_does` |
| another alternative's words not checked (`ownCheck`: no `held`) | `alternatives_does` |
| the next value read from the same head (`components`) | `components_does` |
| the length check a word short (`decode`: `32 * heads - 32`) | `decode_does` |
| no length check for one word (`decode`: `heads ≤ 1`) | `decode_does` |
-/

namespace Omegyu.Compile.Codec

open LowerM

/-- A static component is read as its words, then checked. -/
theorem component_static (src : Source) (τ : Ty) (static : τ.dynamic = false)
    (base head tail : Ir.Expr) (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) :
    component src τ base head tail use =
      words src (leaves τ) head fun ws => canonical τ ws (use ws tail) := by
  cases τ with
  | tuple τs ns =>
    simp only [Ty.dynamic] at static
    simp only [component, static, Bool.false_eq_true, ↓reduceIte, leaves]
  | vector a n p =>
    simp only [Ty.dynamic] at static
    simp only [component, static, Bool.false_eq_true, ↓reduceIte, leaves]
  | sum τs ns l =>
    simp only [Ty.dynamic] at static
    simp only [component, static, Bool.false_eq_true, ↓reduceIte]
  | bytes | string | array _ => cases static
  | uint _ | int _ | address | bool | fixed _ | wide _ => simp only [component, canonical]

/-- The head of static values is all their words. -/
theorem headSize_static : (τs : List Ty) → Values.dynamic τs = false →
    Values.headSize τs = Values.size τs
  | [], _ => rfl
  | τ :: τs, static => by
    rw [static_cons] at static
    have := headSize_static τs static.2
    simp only [Values.headSize, List.map_cons, List.sum_cons, Ty.headSize, static.1,
      Bool.false_eq_true, ↓reduceIte, Values.size] at this ⊢
    omega

/-- Reading a static component: from where `head` is the address `a`, the
code goes on with expressions of the words from `a` when they encode a
value of the type, and reverts without data otherwise. -/
theorem component_does {c : Ir.Context} {src : Source} (M : Model c src)
    {post : Lowering → Ir.Outcome → Prop} (τ : Ty) (static : τ.dynamic = false)
    (small : τ.small = true) (base head tail : Ir.Expr) (a : Nat)
    (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop)
    (vars : M.vars ≤ g.nextVar) (stable : Stable g.nextVar pre)
    (reads : Sim.Reads g.nextVar [head])
    (eval : ∀ s m, pre s m → M.inv s m ∧ head.eval c s.vars = BitVec.ofNat 256 a ∧
      M.start ≤ a ∧ a + 32 * τ.size ≤ M.stop)
    (bad : (∃ s m, pre s m) → (¬ ∃ v, wordsFrom M.W a τ.size = τ.encode v) →
      ∀ g', post g' (.reverted .empty))
    (cont : ∀ es g₁, g.Le g₁ → Sim.Reads g₁.nextVar es →
      Sat (use es tail) g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        ∃ v, wordsFrom M.W a τ.size = τ.encode v ∧ es.map (·.eval c s.vars) = τ.encode v)
        (post g₂)) :
    Sat (component src τ base head tail use) g fun code g' => Does c code pre (post g') := by
  have len := length_leaves τ small
  have valid := valid τ static small (wordsFrom M.W a τ.size) (length_wordsFrom _ _ _)
  rw [component_static src τ static]
  refine words_does M (leaves τ) head a _ g pre vars stable reads
    (fun s m h => by rw [len]; exact eval s m h)
    (fun ex no => bad ex fun found => by
      rw [len] at no
      have := valid.mpr found
      rw [no, Bool.false_and] at this
      cases this) ?_
  intro es g₁ le₁ readsEs
  rw [len]
  refine canonical_does τ static small es (wordsFrom M.W a τ.size) (use es tail) g₁ _
    (fun s m h => h.2.1)
    (fun ex no => bad (by obtain ⟨s, m, h⟩ := ex; exact ⟨s, m, h.1⟩) fun found => by
      obtain ⟨s, m, h⟩ := ex
      have := valid.mpr found
      rw [h.2.2, no, Bool.and_false] at this
      cases this)
    ((cont es g₁ le₁ readsEs).mono fun k g₂ does => does.weaken fun s m h => ?_)
  obtain ⟨⟨hpre, hes, hok⟩, hcanon⟩ := h
  obtain ⟨v, hv⟩ := valid.mp (by rw [hok, hcanon]; rfl)
  exact ⟨hpre, v, hv, hes.trans hv⟩

/-- Expressions of the words of values, one list for each. -/
def Encodes (c : Ir.Context) (ρ : Ir.Vars) :
    (τs : List Ty) → List (List Ir.Expr) → Values τs → Prop
  | [], [], () => True
  | τ :: τs, es :: ess, (v, vs) => es.map (·.eval c ρ) = τ.encode v ∧ Encodes c ρ τs ess vs
  | _, _, _ => False

theorem Encodes.length {c : Ir.Context} {ρ : Ir.Vars} :
    {τs : List Ty} → {ess : List (List Ir.Expr)} → {vs : Values τs} →
    Encodes c ρ τs ess vs → ess.length = τs.length
  | [], [], (), _ => rfl
  | _ :: _, _ :: _, (_, _), ⟨_, rest⟩ => by simp [rest.length]

theorem words_cons_take {τ : Ty} {τs : List Ty} {v : τ.denote} {vs : Values τs}
    (static : τ.dynamic = false) (ws : List U256)
    (eq : ws = Values.words (τ :: τs) (v, vs)) :
    ws.take τ.size = τ.encode v ∧ ws.drop τ.size = Values.words τs vs := by
  subst eq
  have len := Ty.length_encode τ v static
  simp only [Values.words]
  constructor
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]

/-- Code after the check that the codec takes values (`addressable`) is
lowered knowing they are small and their words end below `2 ^ 64` bytes. -/
theorem addressable_bind {α : Type} {τs : List Ty} {head : Nat} {k : Unit → LowerM α}
    {g : Lowering} {Q : α → Lowering → Prop}
    (go : Values.small τs = true → head + 32 * Values.size τs < 2 ^ 64 → Sat (k ()) g Q) :
    Sat (addressable τs head >>= k) g Q := by
  by_cases ok : (Values.small τs && decide (head + 32 * Values.size τs < 2 ^ 64)) = true
  · simp only [addressable, ok, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact Sat.bind (Sat.pure' (go ok.1 ok.2))
  · rw [Bool.not_eq_true] at ok
    simp only [addressable, ok, Bool.false_eq_true, ↓reduceIte]
    exact Sat.bind Sat.throw'

/-- Reading the static components of a tuple at `base` from the word
`head` of its head on: from where `base` is the address `b`, the code goes
on with expressions of the words of each component when the words from
`b + head` encode values of the types, and reverts without data
otherwise. -/
theorem components_does {c : Ir.Context} {src : Source} (M : Model c src)
    {post : Lowering → Ir.Outcome → Prop} :
    (τs : List Ty) → Values.dynamic τs = false →
    (base : Ir.Expr) → (b head : Nat) → (tail : Ir.Expr) →
    (use : List (List Ir.Expr) → LowerM Ir.Code) → (g : Lowering) →
    (pre : Ir.Scope → Ir.Machine → Prop) →
    M.vars ≤ g.nextVar → Stable g.nextVar pre → Sim.Reads g.nextVar [base] →
    (∀ s m, pre s m → M.inv s m ∧ base.eval c s.vars = BitVec.ofNat 256 b ∧
      M.start ≤ b + head ∧ b + head + 32 * Values.size τs ≤ M.stop) →
    ((∃ s m, pre s m) → (¬ ∃ vs, wordsFrom M.W (b + head) (Values.size τs) = Values.words τs vs) →
      ∀ g', post g' (.reverted .empty)) →
    (∀ ess g₁, g.Le g₁ → (∀ es ∈ ess, Sim.Reads g₁.nextVar es) → ess.length = τs.length →
      Values.small τs = true →
      Sat (use ess) g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        ∃ vs, wordsFrom M.W (b + head) (Values.size τs) = Values.words τs vs ∧
          Encodes c s.vars τs ess vs) (post g₂)) →
    Sat (components src base τs head tail use) g fun code g' => Does c code pre (post g')
  | [], _, base, b, head, tail, use, g, pre, _, _, _, _, _, cont => by
    simp only [components]
    exact (cont [] g (.refl g) (fun _ mem => nomatch mem) rfl rfl).mono fun k _ does s m h =>
      does s m ⟨h, (), by simp [wordsFrom, Values.size, Values.words], trivial⟩
  | τ :: τs, static, base, b, head, tail, use, g, pre, vars, stable, reads, eval, bad,
      cont => by
    rw [static_cons] at static
    simp only [components]
    refine addressable_bind fun smallAll _ => ?_
    have small := Values.small_cons.mp smallAll
    have size : (τ :: τs).length = τs.length + 1 := rfl
    have whole : ∀ ws : List U256, ws.length = τ.size + Values.size τs →
        ((∃ vs, ws = Values.words (τ :: τs) vs) ↔
          (∃ v, ws.take τ.size = τ.encode v) ∧ ∃ vs, ws.drop τ.size = Values.words τs vs) := by
      intro ws len
      constructor
      · rintro ⟨⟨v, vs⟩, eq⟩
        have := words_cons_take static.1 ws eq
        exact ⟨⟨v, this.1⟩, ⟨vs, this.2⟩⟩
      · rintro ⟨⟨v, hv⟩, ⟨vs, hvs⟩⟩
        exact ⟨(v, vs), by rw [← List.take_append_drop τ.size ws, hv, hvs]; rfl⟩
    have split_at : wordsFrom M.W (b + head) (Values.size (τ :: τs)) =
        wordsFrom M.W (b + head) τ.size ++
          wordsFrom M.W (b + (head + 32 * τ.headSize)) (Values.size τs) := by
      simp only [Values.size, Ty.headSize, static.1, Bool.false_eq_true, ↓reduceIte]
      rw [wordsFrom_add, Nat.add_assoc]
    have take_eq : (wordsFrom M.W (b + head) (Values.size (τ :: τs))).take τ.size =
        wordsFrom M.W (b + head) τ.size := by
      rw [split_at, List.take_left' (length_wordsFrom _ _ _)]
    have drop_eq : (wordsFrom M.W (b + head) (Values.size (τ :: τs))).drop τ.size =
        wordsFrom M.W (b + (head + 32 * τ.headSize)) (Values.size τs) := by
      rw [split_at, List.drop_left' (length_wordsFrom _ _ _)]
    have whole' := whole (wordsFrom M.W (b + head) (Values.size (τ :: τs)))
      (by rw [length_wordsFrom]; rfl)
    rw [take_eq, drop_eq] at whole'
    refine component_does M τ static.1 small.1 base (plus base head) tail (b + head) _ g pre
      vars stable (Reads.plus reads _)
      (fun s m h => by
        have ⟨inv, at_, low, high⟩ := eval s m h
        refine ⟨inv, by rw [eval_plus, at_, BitVec.ofNat_add], low, ?_⟩
        have : Values.size (τ :: τs) = τ.size + Values.size τs := rfl
        omega)
      (fun ex no => bad ex fun found => no (whole'.mp found).1) ?_
    intro es g₁ le₁ readsEs
    have headSize : τ.headSize = τ.size := by simp [Ty.headSize, static.1]
    have sizes : Values.size (τ :: τs) = τ.size + Values.size τs := rfl
    refine components_does M τs static.2 base b (head + 32 * τ.headSize) tail
      (fun rest => use (es :: rest)) g₁
      (fun s m => pre s m ∧ ∃ v, wordsFrom M.W (b + head) τ.size = τ.encode v ∧
        es.map (·.eval c s.vars) = τ.encode v)
      (Nat.le_trans vars le₁.vars)
      ((stable.mono le₁.vars).and fun s m x w hx ⟨v, hv, hes⟩ =>
        ⟨v, hv, Stable.evals readsEs _ s m x w hx hes⟩)
      (reads.mono le₁.vars)
      (fun s m h => by
        have ⟨inv, at_, low, high⟩ := eval s m h.1
        refine ⟨inv, at_, by omega, by omega⟩)
      (fun ⟨s, m, h⟩ no => bad ⟨s, m, h.1⟩ fun found => no (whole'.mp found).2) ?_
    intro ess g₂ le₂ readsEss lenEss _
    refine (cont (es :: ess) g₂ (le₁.trans le₂) (fun es' mem => ?_)
      (by simp [lenEss]) smallAll).mono fun k g₃ does => does.weaken fun s m h => ?_
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact readsEs.mono le₂.vars
      · exact readsEss es' mem
    · obtain ⟨⟨hpre, v, hv, hes⟩, vs, hvs, henc⟩ := h
      exact ⟨hpre, (v, vs), by rw [split_at, hv, hvs]; rfl, hes, henc⟩

/-- The check that the data ends before a known offset after `y`. -/
theorem lt_end_eval {c : Ir.Context} {ρ : Ir.Vars} {x y : Ir.Expr} {X Y : Nat}
    (hx : x.eval c ρ = BitVec.ofNat 256 X) (hy : y.eval c ρ = BitVec.ofNat 256 Y) (n : Nat)
    (fx : X < 2 ^ 256) (fy : Y + n < 2 ^ 256) :
    (Ir.Expr.bin .lt x (plus y n)).eval c ρ = 0 ↔ Y + n ≤ X := by
  simp only [Ir.Expr.eval, Ir.Op2.eval, eval_plus, hx, hy, ← BitVec.ofNat_add, ofBool_eq_zero,
    decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fx,
    Nat.mod_eq_of_lt fy]
  omega

/-- Reading the static values of an encoding at `base`: from where `base`
is the address `b`, the code reverts without data unless the words of the
values lie within the data and encode values of the types, and goes on
with expressions of the words of each value otherwise. -/
theorem decode_does {c : Ir.Context} {src : Source} (M : Model c src)
    {post : Lowering → Ir.Outcome → Prop} (τs : List Ty) (static : Values.dynamic τs = false)
    (fits : 32 * Values.size τs < 2 ^ 64) (base : Ir.Expr) (b : Nat)
    (use : List (List Ir.Expr) → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop)
    (vars : M.vars ≤ g.nextVar) (stable : Stable g.nextVar pre)
    (reads : Sim.Reads g.nextVar [base])
    (eval : ∀ s m, pre s m → M.inv s m ∧ base.eval c s.vars = BitVec.ofNat 256 b ∧
      M.start ≤ b ∧ b ≤ M.stop)
    (bad : (∃ s m, pre s m) → ¬ (b + 32 * Values.size τs ≤ M.stop ∧
      ∃ vs, wordsFrom M.W b (Values.size τs) = Values.words τs vs) →
      ∀ g', post g' (.reverted .empty))
    (cont : ∀ ess g₁, g.Le g₁ → (∀ es ∈ ess, Sim.Reads g₁.nextVar es) →
      ess.length = τs.length → Values.small τs = true →
      Sat (use ess) g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        b + 32 * Values.size τs ≤ M.stop ∧
        ∃ vs, wordsFrom M.W b (Values.size τs) = Values.words τs vs ∧
          Encodes c s.vars τs ess vs) (post g₂)) :
    Sat (decode src τs base use) g fun code g' => Does c code pre (post g') := by
  unfold decode
  rw [headSize_static τs static]
  by_cases zero : Values.size τs = 0
  · refine Sat.bind ((components_does (post := post) M τs static base b 0 _ use g pre
      vars stable reads
      (fun s m h => by
        have ⟨inv, at_, low, high⟩ := eval s m h
        exact ⟨inv, at_, by omega, by omega⟩)
      (fun _ no => absurd ⟨Values.zero τs, by
        rw [Values.words_zero, zero]; rfl⟩ no) ?_).mono fun rest g' does => Sat.pure' ?_)
    · intro ess g₁ le₁ readsEss lenEss small
      refine (cont ess g₁ le₁ readsEss lenEss small).mono fun k g₂ does =>
        does.weaken fun s m ⟨h, vs, hvs, henc⟩ => ⟨h, ?_, vs, by simpa using hvs, henc⟩
      have := (eval s m h).2.2.2
      omega
    · simp only [zero, ↓reduceIte]
      exact does
  · refine Sat.bind ((components_does (post := post) M τs static base b 0 _ use g
      (fun s m => pre s m ∧ b + 32 * Values.size τs ≤ M.stop) vars
      (stable.and (Stable.const _)) reads
      (fun s m h => by
        have ⟨inv, at_, low, high⟩ := eval s m h.1
        exact ⟨inv, at_, by omega, by omega⟩)
      (fun ⟨s, m, h⟩ no => bad ⟨s, m, h.1⟩ fun ⟨_, found⟩ => no (by simpa using found))
      ?_).mono fun rest g' does => Sat.pure' ?_)
    · intro ess g₁ le₁ readsEss lenEss small
      exact (cont ess g₁ le₁ readsEss lenEss small).mono fun k g₂ does =>
        does.weaken fun s m ⟨⟨h, within⟩, vs, hvs, henc⟩ =>
          ⟨h, within, vs, by simpa using hvs, henc⟩
    · simp only [zero, ↓reduceIte]
      have check : ∀ s m, pre s m →
          ((Ir.Expr.bin .lt src.stop (plus base (32 * Values.size τs))).eval c s.vars = 0 ↔
            b + 32 * Values.size τs ≤ M.stop) := fun s m h => by
        have ⟨inv, at_, _, le⟩ := eval s m h
        have := M.fits s m inv
        exact lt_end_eval (M.stopEval s m inv) at_ _ (by omega) (by omega)
      refine does_check (fun ⟨s, m, h, cond⟩ => bad ⟨s, m, h⟩
          (fun ⟨within, _⟩ => cond ((check s m h).mpr within)) g')
        (does.weaken fun s m ⟨h, cond⟩ => ⟨h, (check s m h).mp cond⟩)

/-- Values whose words end `2 ^ 64` bytes or more into a tuple are not
compiled: whatever is said of their code holds. -/
theorem components_refused {src : Source} {base : Ir.Expr} {τ : Ty} {τs : List Ty}
    {head : Nat} {tail : Ir.Expr} {use : List (List Ir.Expr) → LowerM Ir.Code} {g : Lowering}
    {Q : Ir.Code → Lowering → Prop} (far : ¬ head + 32 * Values.size (τ :: τs) < 2 ^ 64) :
    Sat (components src base (τ :: τs) head tail use) g Q := by
  simp only [components]
  exact addressable_bind fun _ near => absurd near far

/-- `components_refused` of `decode`. -/
theorem decode_refused {src : Source} {τs : List Ty} {base : Ir.Expr}
    {use : List (List Ir.Expr) → LowerM Ir.Code} {g : Lowering}
    {Q : Ir.Code → Lowering → Prop} (far : ¬ 32 * Values.size τs < 2 ^ 64) :
    Sat (decode src τs base use) g Q := by
  cases τs with
  | nil => simp [Values.size] at far
  | cons τ τs =>
    unfold decode
    exact Sat.bind (components_refused (by simpa using far))

end Omegyu.Compile.Codec
