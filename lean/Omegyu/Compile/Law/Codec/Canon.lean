import Omegyu.Compile.Law.Codec.Valid

/-!
# The check of a static value's sums

`canonical_does`: `canonical τ es rest`, for a static, small type and
expressions of words `ws`, goes on with `rest` when `canonOk τ ws` and
reverts without data otherwise.  It adds no variable: `rest` is lowered
where `canonical` is.
-/

namespace Omegyu.Compile.Codec

open LowerM

/-- What `nonzero` gives of the words of a static value: their `or`, none
of no words. -/
def orNone : List Ir.Expr → Option Ir.Expr
  | [] => none
  | e :: es => some (match orNone es with | some r => .bin .or e r | none => e)

theorem nonzero_static : (ls : List Ty) → (es : List Ir.Expr) →
    (use : Option Ir.Expr → LowerM Ir.Code) → (∀ σ ∈ ls, σ.dynamic = false) →
    es.length ≤ ls.length → nonzero ls es use = use (orNone es)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, le => by simp at le
  | _ :: _, [], _, _, _ => rfl
  | τ :: τs, e :: es, use, static, le => by
    have rest := nonzero_static τs es
      (fun r => use (some (match r with | some r => .bin .or e r | none => e)))
      (fun σ m => static σ (by simp [m])) (by simp at le; omega)
    have hτ := static τ (by simp)
    cases τ with
    | bytes | string | array => cases hτ
    | _ => exact rest

theorem orNone_eval (c : Ir.Context) (ρ : Ir.Vars) : (es : List Ir.Expr) → (x : Ir.Expr) →
    orNone es = some x → (x.eval c ρ = 0 ↔ zeros (es.map (·.eval c ρ)) = true)
  | [], _, found => by cases found
  | e :: es, x, found => by
    simp only [orNone, Option.some.injEq] at found
    subst found
    simp only [List.map_cons, zeros, List.all_cons, Bool.and_eq_true, beq_iff_eq]
    split
    · next r hr =>
      have ih := orNone_eval c ρ es r hr
      simp only [zeros] at ih
      show Ir.Expr.eval c ρ e ||| Ir.Expr.eval c ρ r = 0 ↔ _
      rw [Wide.or_eq_zero, ih]
    · next hr =>
      have : es = [] := by cases es with | nil => rfl | cons => simp [orNone] at hr
      subst this
      simp

theorem orNone_none : (es : List Ir.Expr) → orNone es = none → es = []
  | [], _ => rfl
  | _ :: _, h => by simp [orNone] at h

theorem leaves_word {τ : Ty} (word : isWord τ = true) : leaves τ = [τ] := by
  cases τ <;> first | rfl | cases word

mutual
/-- The leaves of a static type are static. -/
theorem leaves_static : (τ : Ty) → τ.dynamic = false → ∀ σ ∈ leaves τ, σ.dynamic = false
  | .tuple τs _, static => leavesAll_static τs static
  | .vector a _ _, static => fun σ m => by
    obtain ⟨l, hl, hσ⟩ := List.mem_flatten.mp m
    rw [(List.mem_replicate.mp hl).2] at hσ
    exact leaves_static a static σ hσ
  | .wide _, _ => fun σ m => by
    rw [List.eq_of_mem_replicate m]; rfl
  | .sum τs _ _, static => fun σ m => by
    rcases List.mem_cons.mp m with h | h
    · rw [h]; rfl
    · exact leavesAll_static τs static σ h
  | .uint _, _ | .int _, _ | .address, _ | .bool, _ | .fixed _, _ => fun σ m => by
    rw [leaves_word rfl, List.mem_singleton] at m
    rw [m]; rfl
  | .bytes, static | .string, static | .array _, static => by cases static
/-- The leaves of static types are static. -/
theorem leavesAll_static : (τs : List Ty) → Values.dynamic τs = false →
    ∀ σ ∈ leavesAll τs, σ.dynamic = false
  | [], _ => fun _ m => nomatch m
  | τ :: τs, static => fun σ m => by
    rw [static_cons] at static
    rcases List.mem_append.mp m with h | h
    · exact leaves_static τ static.1 σ h
    · exact leavesAll_static τs static.2 σ h
end

theorem ofBool_eq_zero (b : Bool) : Ir.ofBool b = 0 ↔ b = false := by
  cases b <;> decide

theorem eq_lit_iff (T : U256) (j : Nat) (lt : j < 2 ^ 256) :
    T = BitVec.ofNat 256 j ↔ T.toNat = j := by
  constructor
  · rintro rfl; simp [Nat.mod_eq_of_lt lt]
  · intro h; apply BitVec.eq_of_toNat_eq; simp [h, Nat.mod_eq_of_lt lt]

/-- The condition `ownCheck` reverts on for an alternative `j` whose words
`or` to `x`: the tag is not `j` and `x` is not zero. -/
theorem held_eval (c : Ir.Context) (ρ : Ir.Vars) (tag x : Ir.Expr) (j : Nat) (lt : j < 2 ^ 256) :
    (Ir.Expr.un .iszero (.bin .or (.bin .eq tag (lit j)) (.un .iszero x))).eval c ρ ≠ 0 ↔
      ((tag.eval c ρ).toNat ≠ j ∧ x.eval c ρ ≠ 0) := by
  show Ir.ofBool ((Ir.ofBool (tag.eval c ρ == BitVec.ofNat 256 j) |||
      Ir.ofBool (x.eval c ρ == 0)) == 0) ≠ 0 ↔ _
  rw [ne_eq, ofBool_eq_zero, Bool.not_eq_false, beq_iff_eq, Wide.or_eq_zero, ofBool_eq_zero,
    ofBool_eq_zero, beq_eq_false_iff_ne, beq_eq_false_iff_ne, ne_eq, eq_lit_iff _ _ lt]

/-- `ownCheck`'s check of the alternatives from the `j`th on, for a tag `T`. -/
theorem alternatives_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} {tag : Ir.Expr}
    {rest : LowerM Ir.Code} {T : U256} {g : Lowering} :
    (j : Nat) → (τs : List Ty) → (es : List Ir.Expr) → (ws : List U256) →
    (pre : Ir.Scope → Ir.Machine → Prop) →
    Values.dynamic τs = false → Values.small τs = true → j + τs.length ≤ 2 ^ 256 →
    (∀ s m, pre s m → es.map (·.eval c s.vars) = ws ∧ tag.eval c s.vars = T) →
    ((∃ s m, pre s m) → altsOk T.toNat j τs ws = false → ∀ g', post g' (.reverted .empty)) →
    Sat rest g (fun k g₂ =>
      Does c k (fun s m => pre s m ∧ altsOk T.toNat j τs ws = true) (post g₂)) →
    Sat (ownCheck.alternatives tag rest j τs es) g (fun code g' => Does c code pre (post g'))
  | _, [], _, _, _, _, _, _, _, _, cont => by
    show Sat rest g _
    exact cont.mono fun k _ d s m h => d s m ⟨h, rfl⟩
  | j, τ :: τs, es, ws, pre, static, small, bound, eval, bad, cont => by
    rw [static_cons] at static
    rw [Values.small_cons] at small
    have lenL := length_leaves τ small.1
    have jlt : j < 2 ^ 256 := by simp at bound; omega
    have next := alternatives_does (j + 1) τs (es.drop τ.size) (ws.drop τ.size)
      (fun s m => pre s m ∧ (zeros (ws.take τ.size) || T.toNat == j) = true) static.2 small.2
      (by simp at bound; omega)
      (fun s m h => ⟨by rw [List.map_drop, (eval s m h.1).1], (eval s m h.1).2⟩)
      (fun ⟨s, m, h⟩ no => bad ⟨s, m, h.1⟩ (by simp only [altsOk, no, Bool.and_false]))
      (cont.mono fun k _ d s m h => d s m ⟨h.1.1, by simp only [altsOk, h.1.2, h.2, Bool.and_self]⟩)
    show Sat (nonzero (leaves τ) (es.take τ.size) _) g _
    rw [nonzero_static (leaves τ) (es.take τ.size) _ (leaves_static τ static.1)
      (by simp [lenL]; omega)]
    cases hx : orNone (es.take τ.size) with
    | none =>
      have e0 := orNone_none _ hx
      refine next.mono fun k _ d => d.weaken fun s m h => ⟨h, ?_⟩
      rw [← (eval s m h).1, ← List.map_take, e0]
      rfl
    | some x =>
      refine Sat.bind (next.mono fun k g' d => Sat.pure' ?_)
      refine does_check (fun ⟨s, m, h, cond⟩ => bad ⟨s, m, h⟩ ?_ g')
        (d.weaken fun s m h => ⟨h.1, ?_⟩)
      · rw [held_eval c _ _ _ _ jlt, (eval s m h).2] at cond
        have zx := orNone_eval c s.vars _ x hx
        rw [List.map_take, (eval s m h).1] at zx
        simp only [altsOk, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact .inl ⟨Bool.eq_false_iff.mpr fun z => cond.2 (zx.mpr z), cond.1⟩
      · have cond := h.2
        have zx := orNone_eval c s.vars _ x hx
        rw [List.map_take, (eval s m h.1).1] at zx
        have cond' : ¬ (_ ≠ (0 : U256)) := fun no => no cond
        rw [held_eval c _ _ _ _ jlt, (eval s m h.1).2] at cond'
        simp only [Bool.or_eq_true, beq_iff_eq]
        by_cases tj : T.toNat = j
        · exact .inr tj
        · exact .inl (zx.mp (Decidable.of_not_not fun nz => cond' ⟨tj, nz⟩))

theorem sumOnly_sat {τs : List Ty} {g : Lowering} (one : Ty.tagWords τs.length = 1)
    {Q : Unit → Lowering → Prop} (q : Q () g) : Sat (sumOnly τs) g Q := by
  unfold sumOnly
  simp only [one, ne_eq, not_true_eq_false, ↓reduceIte]
  exact Sat.pure' q

theorem gt_lit_eval (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) (n : Nat) (lt : n < 2 ^ 256) :
    (Ir.Expr.bin .gt e (lit n)).eval c ρ ≠ 0 ↔ n < (e.eval c ρ).toNat := by
  show Ir.ofBool (decide (BitVec.ofNat 256 n < e.eval c ρ)) ≠ 0 ↔ _
  cases h : decide (BitVec.ofNat 256 n < e.eval c ρ) <;>
    simp_all [Ir.ofBool, BitVec.lt_def, Nat.mod_eq_of_lt lt]

/-- What `ownCheck` checks of a sum, given its tag and the words of its
alternatives. -/
theorem ownCheck_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} {tag : Ir.Expr}
    {τs : List Ty} {es : List Ir.Expr} {ws : List U256} {rest : LowerM Ir.Code} {g : Lowering}
    {pre : Ir.Scope → Ir.Machine → Prop} {T : U256}
    (static : Values.dynamic τs = false) (small : Values.small τs = true)
    (count : τs.length < 2 ^ 256)
    (eval : ∀ s m, pre s m → es.map (·.eval c s.vars) = ws ∧ tag.eval c s.vars = T)
    (bad : (∃ s m, pre s m) → (decide (T.toNat ≤ τs.length - 1) && altsOk T.toNat 0 τs ws) =
      false → ∀ g', post g' (.reverted .empty))
    (cont : Sat rest g fun k g₂ => Does c k (fun s m => pre s m ∧
      (decide (T.toNat ≤ τs.length - 1) && altsOk T.toNat 0 τs ws) = true) (post g₂)) :
    Sat (ownCheck tag τs es rest) g fun code g' => Does c code pre (post g') := by
  show Sat (do
    let zeros ← ownCheck.alternatives tag rest 0 τs es
    pure (Ir.Code.branch (.bin .gt tag (lit (τs.length - 1))) revertEmpty zeros)) g _
  refine Sat.bind ((alternatives_does 0 τs es ws
    (fun s m => pre s m ∧ T.toNat ≤ τs.length - 1) static small (by omega)
    (fun s m h => eval s m h.1)
    (fun ⟨s, m, h⟩ no => bad ⟨s, m, h.1⟩ (by simp [no]))
    (cont.mono fun k _ d => d.weaken fun s m h => ⟨h.1.1, by simp [h.1.2, h.2]⟩)).mono
      fun k g' d => Sat.pure' ?_)
  refine does_check (fun ⟨s, m, h, cond⟩ => bad ⟨s, m, h⟩ ?_ g')
    (d.weaken fun s m h => ⟨h.1, ?_⟩)
  · rw [gt_lit_eval c _ _ _ (by omega), (eval s m h).2] at cond
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (by omega)
  · have cond := h.2
    have no : ¬ (_ ≠ (0 : U256)) := fun ne => ne cond
    rw [gt_lit_eval c _ _ _ (by omega), (eval s m h.1).2] at no
    omega

/-- `eachChunk check size n`: a check of each of `n` chunks in turn. -/
theorem eachChunk_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    {check : List Ir.Expr → LowerM Ir.Code → LowerM Ir.Code} {ok : List U256 → Bool}
    {size : Nat}
    (each : ∀ es ws rest g pre, (∀ s m, pre s m → es.map (·.eval c s.vars) = ws) →
      ((∃ s m, pre s m) → ok ws = false → ∀ g', post g' (.reverted .empty)) →
      Sat rest g (fun k g₂ => Does c k (fun s m => pre s m ∧ ok ws = true) (post g₂)) →
      Sat (check es rest) g (fun code g' => Does c code pre (post g'))) :
    (n : Nat) → (es : List Ir.Expr) → (ws : List U256) → (rest : LowerM Ir.Code) →
    (g : Lowering) → (pre : Ir.Scope → Ir.Machine → Prop) →
    (∀ s m, pre s m → es.map (·.eval c s.vars) = ws) →
    ((∃ s m, pre s m) → chunksOk ok size n ws = false → ∀ g', post g' (.reverted .empty)) →
    Sat rest g (fun k g₂ =>
      Does c k (fun s m => pre s m ∧ chunksOk ok size n ws = true) (post g₂)) →
    Sat (eachChunk check size n es rest) g (fun code g' => Does c code pre (post g'))
  | 0, _, _, _, _, _, _, _, cont => cont.mono fun _ _ d s m h => d s m ⟨h, rfl⟩
  | n + 1, es, ws, rest, g, pre, eval, bad, cont =>
    each (es.take size) (ws.take size) _ g pre
      (fun s m h => by rw [List.map_take, eval s m h])
      (fun some no => bad some (by simp [chunksOk, no]))
      (eachChunk_does each n (es.drop size) (ws.drop size) rest g _
        (fun s m h => by rw [List.map_drop, eval s m h.1])
        (fun ⟨s, m, h⟩ no => bad ⟨s, m, h.1⟩ (by simp [chunksOk, no]))
        (cont.mono fun _ _ d s m h => d s m ⟨h.1.1, by simp [chunksOk, h.1.2, h.2]⟩))

theorem chunksOk_true {check : List U256 → Bool} (all : ∀ ws, check ws = true) (size : Nat) :
    (n : Nat) → (ws : List U256) → chunksOk check size n ws = true
  | 0, _ => rfl
  | n + 1, ws => by simp [chunksOk, all, chunksOk_true all size n]

mutual
/-- A type without sums passes `canonOk` whatever its words. -/
theorem canonOk_noSum : (τ : Ty) → hasSum τ = false → (ws : List U256) → canonOk τ ws = true
  | .tuple τs _, h, ws => canonAll_noSum τs h ws
  | .vector a _ _, h, ws => chunksOk_true (canonOk_noSum a h) _ _ ws
  | .sum _ _ _, h, _ => by cases h
  | .uint _, _, _ | .int _, _, _ | .address, _, _ | .bool, _, _ | .fixed _, _, _
  | .bytes, _, _ | .string, _, _ | .array _, _, _ | .wide _, _, _ => rfl
/-- `canonOk_noSum` of the members of a tuple. -/
theorem canonAll_noSum : (τs : List Ty) → hasSumAll τs = false → (ws : List U256) →
    canonAll τs ws = true
  | [], _, _ => rfl
  | τ :: τs, h, ws => by
    have h' : (hasSum τ || hasSumAll τs) = false := h
    rw [Bool.or_eq_false_iff] at h'
    show (canonOk τ _ && canonAll τs _) = true
    rw [canonOk_noSum τ h'.1, canonAll_noSum τs h'.2]; rfl
end

mutual
/-- `canonical τ es rest` of a static, small type, where `es` are words
`ws`: `rest` when `canonOk τ ws`, a revert without data otherwise. -/
theorem canonical_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} :
    (τ : Ty) → τ.dynamic = false → τ.small = true → (es : List Ir.Expr) → (ws : List U256) →
    (rest : LowerM Ir.Code) → (g : Lowering) → (pre : Ir.Scope → Ir.Machine → Prop) →
    (∀ s m, pre s m → es.map (·.eval c s.vars) = ws) →
    ((∃ s m, pre s m) → canonOk τ ws = false → ∀ g', post g' (.reverted .empty)) →
    Sat rest g (fun k g₂ => Does c k (fun s m => pre s m ∧ canonOk τ ws = true) (post g₂)) →
    Sat (canonical τ es rest) g (fun code g' => Does c code pre (post g'))
  | .tuple τs _, static, small, es, ws, rest, g, pre, eval, bad, cont => by
    simp only [Ty.small, Bool.and_eq_true] at small
    exact canonicalAll_does τs static small.2 es ws rest g pre eval bad cont
  | .vector a n _, static, small, es, ws, rest, g, pre, eval, bad, cont => by
    simp only [Ty.small, Bool.and_eq_true] at small
    show Sat (if hasSum a then eachChunk (canonical a) a.size n es rest else rest) g _
    split
    · exact eachChunk_does
        (fun es ws rest g pre => canonical_does a static small.2 es ws rest g pre)
        n es ws rest g pre eval bad cont
    · next none =>
      exact cont.mono fun _ _ d s m h =>
        d s m ⟨h, chunksOk_true (canonOk_noSum a (by simpa using none)) _ _ _⟩
  | .sum τs ns l, static, small, es, ws, rest, g, pre, eval, bad, cont => by
    have s := small
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at s
    have one := Ty.tagWords_one s.1.1
    cases es with
    | nil =>
      show Sat rest g _
      exact cont.mono fun _ _ d s m h => d s m ⟨h, by rw [← eval s m h]; rfl⟩
    | cons tag es' =>
      show Sat (do sumOnly τs; ownCheck tag τs es' (canonicalAll τs es' rest)) g _
      refine Sat.bind (sumOnly_sat one ?_)
      have shape : ∀ s m, pre s m → ws = ws.headD 0 :: ws.tail := fun s m h => by
        rw [← eval s m h]; rfl
      have eval' : ∀ s m, pre s m →
          es'.map (·.eval c s.vars) = ws.tail ∧ tag.eval c s.vars = ws.headD 0 := fun s m h => by
        have e := eval s m h
        rw [shape s m h] at e
        simp only [List.map_cons, List.cons.injEq] at e
        exact ⟨e.2, e.1⟩
      have canon : ∀ s m, pre s m → canonOk (.sum τs ns l) ws =
          (decide ((ws.headD 0).toNat ≤ τs.length - 1) && altsOk (ws.headD 0).toNat 0 τs ws.tail
            && canonAll τs ws.tail) := fun s m h => by
        rw [shape s m h]; rfl
      refine ownCheck_does (T := ws.headD 0) static s.2 s.1.1 eval'
        (fun ⟨s, m, h⟩ no => bad ⟨s, m, h⟩ (by rw [canon s m h, no, Bool.false_and])) ?_
      refine canonicalAll_does τs static s.2 es' ws.tail rest g _
        (fun s m h => (eval' s m h.1).1)
        (fun ⟨s, m, h⟩ no => bad ⟨s, m, h.1⟩ (by rw [canon s m h.1, no, Bool.and_false]))
        (cont.mono fun _ _ d s m h => d s m ⟨h.1.1, by rw [canon s m h.1.1, h.1.2, h.2]; rfl⟩)
  | .uint _, _, _, _, _, _, _, _, _, _, cont | .int _, _, _, _, _, _, _, _, _, _, cont
  | .address, _, _, _, _, _, _, _, _, _, cont | .bool, _, _, _, _, _, _, _, _, _, cont
  | .fixed _, _, _, _, _, _, _, _, _, _, cont | .wide _, _, _, _, _, _, _, _, _, _, cont =>
    cont.mono fun _ _ d s m h => d s m ⟨h, rfl⟩
  | .bytes, static, _, _, _, _, _, _, _, _, _ | .string, static, _, _, _, _, _, _, _, _, _
  | .array _, static, _, _, _, _, _, _, _, _, _ => by cases static
/-- `canonicalAll` of static, small types. -/
theorem canonicalAll_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} :
    (τs : List Ty) → Values.dynamic τs = false → Values.small τs = true →
    (es : List Ir.Expr) → (ws : List U256) →
    (rest : LowerM Ir.Code) → (g : Lowering) → (pre : Ir.Scope → Ir.Machine → Prop) →
    (∀ s m, pre s m → es.map (·.eval c s.vars) = ws) →
    ((∃ s m, pre s m) → canonAll τs ws = false → ∀ g', post g' (.reverted .empty)) →
    Sat rest g (fun k g₂ => Does c k (fun s m => pre s m ∧ canonAll τs ws = true) (post g₂)) →
    Sat (canonicalAll τs es rest) g (fun code g' => Does c code pre (post g'))
  | [], _, _, _, _, _, _, _, _, _, cont => cont.mono fun _ _ d s m h => d s m ⟨h, rfl⟩
  | τ :: τs, static, small, es, ws, rest, g, pre, eval, bad, cont => by
    rw [static_cons] at static
    rw [Values.small_cons] at small
    exact canonical_does τ static.1 small.1 (es.take τ.size) (ws.take τ.size) _ g pre
      (fun s m h => by rw [List.map_take, eval s m h])
      (fun some no => bad some (by show (canonOk τ _ && canonAll τs _) = false; rw [no]; rfl))
      (canonicalAll_does τs static.2 small.2 (es.drop τ.size) (ws.drop τ.size) rest g _
        (fun s m h => by rw [List.map_drop, eval s m h.1])
        (fun ⟨s, m, h⟩ no => bad ⟨s, m, h.1⟩
          (by show (canonOk τ _ && canonAll τs _) = false; rw [no, Bool.and_false]))
        (cont.mono fun _ _ d s m h => d s m ⟨h.1.1, by
          show (canonOk τ _ && canonAll τs _) = true; rw [h.1.2, h.2]; rfl⟩))
end

end Omegyu.Compile.Codec
