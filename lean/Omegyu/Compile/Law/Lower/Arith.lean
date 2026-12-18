import Omegyu.Compile.Law.Lower.Word

/-!
# Operations on words

The code `binOp` makes of a checked sum or difference panics with `0x11`
exactly when the source's operation is out of range, and otherwise goes on
with the word of the result; a comparison is the word of its boolean.
Operands are source variables of `Γ`, the result a source variable of the
continuation's.

Mutations the proofs reject, on 2026-12-13, each made to a copy of
`binOp` with the proof's text unchanged (the copy unchanged passes):

| Change | Rejected by |
|---|---|
| the full-width sum overflows when above an operand (`.gt` for `.lt`) | `add_sat` |
| a difference panics on equal operands (`.iszero (.gt x y)` for `.lt x y`) | `sub_sat` |
| `≤` as `<` (`.lt x y` for `.iszero (.gt x y)`) | `le_sat` |
-/

namespace Omegyu.Compile.Sim

open LowerM

theorem Reads.bin {n : Nat} {op : Ir.Op2} {x y : Ir.Expr} (rx : Reads n [x]) (ry : Reads n [y]) :
    Reads n [.bin op x y] := by
  intro e mem v free
  simp only [List.mem_singleton] at mem
  subst mem
  simp only [Ir.Expr.free, List.mem_append] at free
  rcases free with free | free
  · exact rx x List.mem_cons_self v free
  · exact ry y List.mem_cons_self v free

theorem Reads.un {n : Nat} {op : Ir.Op1} {x : Ir.Expr} (rx : Reads n [x]) :
    Reads n [.un op x] := by
  intro e mem v free
  simp only [List.mem_singleton] at mem
  subst mem
  exact rx x List.mem_cons_self v free

theorem Below.word {Γ : Pairs Ty.denote Words} {n : Nat} (below : Below Γ n) {τ : Ty}
    {v : τ.denote} {e : Ir.Expr} (mem : ⟨τ, v, [e]⟩ ∈ Γ) : Reads n [e] :=
  below _ mem

theorem eval_add {n : Fin 257} (a b : BitVec n.val) : (BinOp.add (n := n)).eval a b =
    if a.toNat + b.toNat < 2 ^ n.val then .ok (a + b) else .error (.panic 0x11) := rfl

theorem eval_sub {n : Fin 257} (a b : BitVec n.val) : (BinOp.sub (n := n)).eval a b =
    if b.toNat ≤ a.toNat then .ok (a - b) else .error (.panic 0x11) := rfl

namespace Setting

variable {S : Setting}

theorem add_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {n : Fin 257} {a b : BitVec n.val}
    {x y : Ir.Expr} (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use}
    {P : (Ty.uint n).denote → State → Prop}
    {K : (Ty.uint n).denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.add (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (BinOp.add (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.add (n := n)).eval a b).bind (K · st) := by
  have isLt := a.isLt
  have isLt' := b.isLt
  have hx := toNat_wordOf_uint a
  have hy := toNat_wordOf_uint b
  have small : 2 ^ n.val ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [binOp]
  split
  · next wide =>
    have pow : 2 ^ n.val = 2 ^ 256 := by rw [wide]
    refine named_sat (pre := []) (post := []) mx below fun x' g₁ le₁ below₁ => ?_
    refine Sat.bind (Sat.freshVar' ?_)
    refine Sat.bind ?_
    refine ((ok.weaken (Γ' := ⟨.uint n, a, [] ++ [x']⟩ :: Γ) fun p mem =>
      List.mem_cons_of_mem _ mem) [.var g₁.nextVar] _ (le₁.trans (le_fresh g₁))
      (Reads.var (Nat.lt_succ_self _))).mono fun code g₃ runs => Sat.pure' ?_
    intro bound s st m env heap world hold scope
    have ex : x'.eval S.c s.vars = wordOf (.uint n) a := env.word rfl List.mem_cons_self
    have ey : y.eval S.c s.vars = wordOf (.uint n) b := env.word rfl (List.mem_cons_of_mem _ my)
    have ex' : x'.eval S.c (s.vars.set g₁.nextVar (wordOf (.uint n) a + wordOf (.uint n) b))
        = wordOf (.uint n) a :=
      (env.set below₁ (Nat.le_refl _) _).word rfl List.mem_cons_self
    simp only [Ir.Code.run, Ir.Expr.eval, Ir.Op2.eval, ex, ey, Ir.Vars.set, ↓reduceIte, ex',
      ofBool_ne_zero, decide_eq_true_eq, eval_add]
    have total : (wordOf (.uint n) a + wordOf (.uint n) b).toNat
        = (a.toNat + b.toNat) % 2 ^ 256 := by
      rw [BitVec.toNat_add, hx, hy]
    by_cases fits : a.toNat + b.toNat < 2 ^ n.val
    · have noWrap : ¬ (wordOf (.uint n) a + wordOf (.uint n) b < wordOf (.uint n) a) := by
        rw [BitVec.lt_def, total, hx, Nat.mod_eq_of_lt (by omega)]
        omega
      have sum : wordOf (.uint n) (a + b) = wordOf (.uint n) a + wordOf (.uint n) b := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_wordOf_uint, BitVec.toNat_add, total, Nat.mod_eq_of_lt fits,
          Nat.mod_eq_of_lt (by omega)]
      simp only [noWrap, ↓reduceIte, fits]
      have env' := Env.fresh env below₁ (τ := .uint n) rfl (a + b)
      rw [sum] at env'
      exact runs (a + b) bound _ st m env' heap world
        (hold _ (by rw [eval_add, ite_eq_left fits])) scope
    · have wrap : wordOf (.uint n) a + wordOf (.uint n) b < wordOf (.uint n) a := by
        rw [BitVec.lt_def, total, hx, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [wrap, ↓reduceIte, fits]
      exact final_panic _ _
  · next narrow =>
    have below256 : n.val < 256 := by have := n.isLt; omega
    have pow : 2 ^ n.val ≤ 2 ^ 255 := Nat.pow_le_pow_right (by omega) (by omega)
    refine Sat.bind (Sat.freshVar' ?_)
    refine Sat.bind ?_
    refine (ok [.var g.nextVar] _ (le_fresh g) (Reads.var (Nat.lt_succ_self _))).mono
      fun code g₃ runs => Sat.pure' ?_
    intro bound s st m env heap world hold scope
    have ex : x.eval S.c s.vars = wordOf (.uint n) a := env.word rfl mx
    have ey : y.eval S.c s.vars = wordOf (.uint n) b := env.word rfl my
    simp only [Ir.Code.run, Ir.Expr.eval, Ir.Op2.eval, ex, ey, Ir.Vars.set, ↓reduceIte,
      ofBool_ne_zero, decide_eq_true_eq, eval_add, lit]
    have total : (wordOf (.uint n) a + wordOf (.uint n) b).toNat = a.toNat + b.toNat := by
      rw [BitVec.toNat_add, hx, hy, Nat.mod_eq_of_lt (by omega)]
    have limit : (BitVec.ofNat 256 (2 ^ n.val - 1)).toNat = 2 ^ n.val - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases fits : a.toNat + b.toNat < 2 ^ n.val
    · have inRange :
          ¬ BitVec.ofNat 256 (2 ^ n.val - 1) < wordOf (.uint n) a + wordOf (.uint n) b := by
        rw [BitVec.lt_def, total, limit]
        omega
      have sum : wordOf (.uint n) (a + b) = wordOf (.uint n) a + wordOf (.uint n) b := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_wordOf_uint, BitVec.toNat_add, Nat.mod_eq_of_lt fits, total]
      simp only [inRange, ↓reduceIte, fits]
      have env' := Env.fresh env below (τ := .uint n) rfl (a + b)
      rw [sum] at env'
      exact runs (a + b) bound _ st m env' heap world
        (hold _ (by rw [eval_add, ite_eq_left fits])) scope
    · have outOfRange :
          BitVec.ofNat 256 (2 ^ n.val - 1) < wordOf (.uint n) a + wordOf (.uint n) b := by
        rw [BitVec.lt_def, total, limit]
        omega
      simp only [outOfRange, ↓reduceIte, fits]
      exact final_panic _ _

theorem sub_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {n : Fin 257} {a b : BitVec n.val}
    {x y : Ir.Expr} (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use}
    {P : (Ty.uint n).denote → State → Prop}
    {K : (Ty.uint n).denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.sub (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (BinOp.sub (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.sub (n := n)).eval a b).bind (K · st) := by
  have isLt := a.isLt
  have isLt' := b.isLt
  have hx := toNat_wordOf_uint a
  have hy := toNat_wordOf_uint b
  have small : 2 ^ n.val ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [binOp]
  refine named_sat (pre := []) (post := []) mx below fun x' g₁ le₁ below₁ => ?_
  refine named_sat (pre := []) (post := []) (List.mem_cons_of_mem _ my) below₁
    fun y' g₂ le₂ below₂ => ?_
  refine Sat.bind ?_
  have reads : Reads g₂.nextVar [.bin .sub x' y'] :=
    Reads.bin ((below₂.mono (Nat.le_refl _)).word (List.mem_cons_of_mem _ List.mem_cons_self))
      (below₂.word List.mem_cons_self)
  refine ((ok.weaken (Γ' := ⟨.uint n, b, [] ++ [y']⟩ :: ⟨.uint n, a, [] ++ [x']⟩ :: Γ)
    fun p mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)) [.bin .sub x' y'] _
    (le₁.trans le₂) reads).mono fun code g₃ runs => Sat.pure' ?_
  intro bound s st m env heap world hold scope
  have ex : x'.eval S.c s.vars = wordOf (.uint n) a :=
    env.word rfl (List.mem_cons_of_mem _ List.mem_cons_self)
  have ey : y'.eval S.c s.vars = wordOf (.uint n) b := env.word rfl List.mem_cons_self
  simp only [Ir.Code.run, Ir.Expr.eval, Ir.Op2.eval, ex, ey, ofBool_ne_zero, decide_eq_true_eq,
    eval_sub]
  by_cases fits : b.toNat ≤ a.toNat
  · have inRange : ¬ wordOf (.uint n) a < wordOf (.uint n) b := by
      rw [BitVec.lt_def, hx, hy]
      omega
    have diff : (Ir.Expr.bin .sub x' y').eval S.c s.vars = wordOf (.uint n) (a - b) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Ir.Expr.eval, Ir.Op2.eval, ex, ey]
      rw [toNat_wordOf_uint, BitVec.toNat_sub_of_le (BitVec.le_def.mpr fits),
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hx, hy]; exact fits), hx, hy]
    simp only [inRange, ↓reduceIte, fits]
    exact runs (a - b) bound s st m (env.known rfl diff) heap world
      (hold _ (by rw [eval_sub, ite_eq_left fits])) scope
  · have outOfRange : wordOf (.uint n) a < wordOf (.uint n) b := by
      rw [BitVec.lt_def, hx, hy]
      omega
    simp only [outOfRange, ↓reduceIte, fits]
    exact final_panic _ _

theorem lt_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {n : Fin 257} {a b : BitVec n.val}
    {x y : Ir.Expr} (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use}
    {P : Ty.bool.denote → State → Prop}
    {K : Ty.bool.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.lt (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (BinOp.lt (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.lt (n := n)).eval a b).bind (K · st) := by
  simp only [binOp]
  refine (ok.apply (Reads.bin (below.word mx) (below.word my)) (v := decide (a < b))
    fun ρ m env => (rep_word rfl).mpr ⟨_, rfl, ?_⟩).mono fun _ _ runs =>
      runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  simp only [Ir.Expr.eval, Ir.Op2.eval, env.word rfl mx, env.word rfl my, wordOf_bool]
  congr 1
  simp only [BitVec.lt_def, toNat_wordOf_uint]

theorem le_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {n : Fin 257} {a b : BitVec n.val}
    {x y : Ir.Expr} (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use}
    {P : Ty.bool.denote → State → Prop}
    {K : Ty.bool.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.le (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (BinOp.le (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.le (n := n)).eval a b).bind (K · st) := by
  simp only [binOp]
  refine (ok.apply (Reads.un (Reads.bin (below.word mx) (below.word my))) (v := decide (a ≤ b))
    fun ρ m env => (rep_word rfl).mpr ⟨_, rfl, ?_⟩).mono fun _ _ runs =>
      runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  simp only [Ir.Expr.eval, Ir.Op2.eval, Ir.Op1.eval, env.word rfl mx, env.word rfl my,
    wordOf_bool]
  by_cases le : a ≤ b
  · have : ¬ wordOf (.uint n) b < wordOf (.uint n) a := by
      rw [BitVec.lt_def, toNat_wordOf_uint, toNat_wordOf_uint]
      rw [BitVec.le_def] at le
      omega
    simp [this, le, Ir.ofBool]
  · have : wordOf (.uint n) b < wordOf (.uint n) a := by
      rw [BitVec.lt_def, toNat_wordOf_uint, toNat_wordOf_uint]
      rw [BitVec.le_def] at le
      omega
    simp [this, le, Ir.ofBool]

/-- Equality of values of one word: equality of their words. -/
theorem equal_word {τ : Ty} (word : τ.word = true) (x y : Ir.Expr)
    (use : Ir.Expr → LowerM Ir.Code) : equal τ [x] [y] use = use (.bin .eq x y) := by
  rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> rfl

theorem eq_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τ : Ty} (word : τ.word = true)
    {a b : τ.denote} {x y : Ir.Expr} (mx : ⟨τ, a, [x]⟩ ∈ Γ) (my : ⟨τ, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use}
    {P : Ty.bool.denote → State → Prop}
    {K : Ty.bool.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (equal τ [x] [y] fun same => use [same]) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (BinOp.eq (τ := τ)).eval a b = .ok v → P v st)
        fun st => ((BinOp.eq (τ := τ)).eval a b).bind (K · st) := by
  rw [equal_word word]
  refine (ok.apply (Reads.bin (below.word mx) (below.word my)) (v := decide (a = b))
    fun ρ m env => (rep_word rfl).mpr ⟨_, rfl, ?_⟩).mono fun _ _ runs =>
      runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  simp only [Ir.Expr.eval, Ir.Op2.eval, env.word word mx, env.word word my, wordOf_bool]
  congr 1
  by_cases same : a = b
  · simp [same]
  · have : wordOf τ a ≠ wordOf τ b := fun h => same (wordOf_inj word h)
    simp [same, this]

end Setting

end Omegyu.Compile.Sim
