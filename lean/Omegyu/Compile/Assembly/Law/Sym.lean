import Omegyu.Data.Word.Law
import Omegyu.Compile.Assembly.Check.Sym
import Omegyu.Evm.Asm.Semantics

/-!
# What symbolic values denote

A symbolic value (`Omegyu/Compile/Assembly/Check/Sym.lean`) denotes a value
of the stack of assembly once the stack where its stretch starts, the words
its effects left and the end of the code are known (`Sym.eval`).  A pure
operation is folded by the machine's `Op.plan` in every scene (`fold_plan`),
so the walk's folds are the machine's.  The normal forms denote what the
operations they stand for denote, wherever those are defined (`bin'_eval`
and its kin), and `truth` keeps whether a value is zero (`truth_eval`).
Values computed from the same symbols in two starts whose stacks are
related are related (`eval_rel`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `commutes` holds of `SUB` | `fold_comm` |
| `mirror` takes `GT` to `LT` of the operands as they are | `mirror_eval` |
| `boolean` holds of `ADD` | `un'_eval` |
| `simplify` takes a `MUL` by `0` to `1` | `simplify_eval` |
| `truth` of `SUB` is negated | `truth_eval` |
| choose the opposite polarity for a constant branch | `truth_eval` |
| `isWord` holds of a value of the start | `eval_isWord` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Label Message Scene)
open Omegyu.Evm.Asm (Val)

/-- Where a stretch starts: its stack, the words its effects left so far,
and where the code ends. -/
structure Env where
  entry : List Val
  results : List U256
  codeEnd : Nat

namespace Sym

/-- The value a symbolic value denotes, if it is defined. -/
def eval (E : Env) : Sym → Option Val
  | slot i => E.entry[i]?
  | label l => some (.label l)
  | word w => some (.word w)
  | codeEnd e => some (.word (BitVec.ofNat 256 (E.codeEnd + e)))
  | result k => E.results[k]?.map .word
  | un o a =>
    match eval E a with
    | some (.word x) => (fold o [x]).map .word
    | _ => none
  | bin o a b =>
    match eval E a, eval E b with
    | some (.word x), some (.word y) => (fold o [x, y]).map .word
    | _, _ => none
  | tern o a b c =>
    match eval E a, eval E b, eval E c with
    | some (.word x), some (.word y), some (.word z) => (fold o [x, y, z]).map .word
    | _, _, _ => none

/-- The value a symbolic value denotes, a word if it is not defined. -/
def value (E : Env) (x : Sym) : Val := (eval E x).getD (.word 0)

theorem value_of {E : Env} {x : Sym} {v : Val} (h : eval E x = some v) : value E x = v := by
  simp [value, h]

theorem eval_un {E : Env} {o : Op} {a : Sym} {v : Val} :
    eval E (un o a) = some v ↔
      ∃ x w, eval E a = some (.word x) ∧ fold o [x] = some w ∧ v = .word w := by
  simp only [eval]
  split
  · next x h =>
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨w, fw, rfl⟩
      exact ⟨x, w, h, fw, rfl⟩
    · rintro ⟨x', w, e, fw, rfl⟩
      rw [h] at e
      cases e
      exact ⟨w, fw, rfl⟩
  · next h => simp only [reduceCtorEq, false_iff, not_exists, not_and]; grind

theorem eval_bin {E : Env} {o : Op} {a b : Sym} {v : Val} :
    eval E (bin o a b) = some v ↔ ∃ x y w, eval E a = some (.word x) ∧
      eval E b = some (.word y) ∧ fold o [x, y] = some w ∧ v = .word w := by
  simp only [eval]
  split
  · next x y ha hb =>
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨w, fw, rfl⟩
      exact ⟨x, y, w, ha, hb, fw, rfl⟩
    · rintro ⟨x', y', w, ea, eb, fw, rfl⟩
      rw [ha] at ea
      rw [hb] at eb
      cases ea
      cases eb
      exact ⟨w, fw, rfl⟩
  · next h => simp only [reduceCtorEq, false_iff, not_exists, not_and]; grind

theorem eval_tern {E : Env} {o : Op} {a b c : Sym} {v : Val} :
    eval E (tern o a b c) = some v ↔ ∃ x y z w, eval E a = some (.word x) ∧
      eval E b = some (.word y) ∧ eval E c = some (.word z) ∧ fold o [x, y, z] = some w ∧
      v = .word w := by
  simp only [eval]
  split
  · next x y z ha hb hc =>
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨w, fw, rfl⟩
      exact ⟨x, y, z, w, ha, hb, hc, fw, rfl⟩
    · rintro ⟨x', y', z', w, ea, eb, ec, fw, rfl⟩
      rw [ha] at ea
      rw [hb] at eb
      rw [hc] at ec
      cases ea
      cases eb
      cases ec
      exact ⟨w, fw, rfl⟩
  · next h => simp only [reduceCtorEq, false_iff, not_exists, not_and]; grind

/-- A value that `isWord` holds of denotes a word wherever it is defined. -/
theorem eval_isWord {E : Env} {x : Sym} {v : Val} (h : x.isWord = true)
    (ev : eval E x = some v) : ∃ w, v = .word w := by
  cases x with
  | slot _ | label _ => cases h
  | word w => cases ev; exact ⟨w, rfl⟩
  | codeEnd e => cases ev; exact ⟨_, rfl⟩
  | result k =>
    simp only [eval, Option.map_eq_some_iff] at ev
    obtain ⟨w, -, rfl⟩ := ev
    exact ⟨w, rfl⟩
  | un o a =>
    obtain ⟨_, w, -, -, rfl⟩ := eval_un.mp ev
    exact ⟨w, rfl⟩
  | bin o a b =>
    obtain ⟨_, _, w, -, -, -, rfl⟩ := eval_bin.mp ev
    exact ⟨w, rfl⟩
  | tern o a b c =>
    obtain ⟨_, _, _, w, -, -, -, -, rfl⟩ := eval_tern.mp ev
    exact ⟨w, rfl⟩

end Sym

/-! ## Folds -/

/-- A fold is the machine's plan for the operation in every scene. -/
theorem fold_plan {o : Op} {ws : List U256} {v : U256} (h : fold o ws = some v)
    (msg : Message) (block : Evm.Block) (s : Scene) :
    o.plan msg block s ws = .reach [] (fun _ => .next [v] s) := by
  unfold fold at h
  split at h
  · next pure =>
    cases o <;> simp [isPure] at pure <;>
    rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ws⟩⟩⟩⟩ <;>
    simp [Op.plan] at h ⊢ <;> subst h <;> rfl
  · cases h

/-- A pure operation folds on as many words as it takes. -/
theorem fold_total {o : Op} (pure : isPure o = true) {ws : List U256}
    (len : ws.length = o.takes) : ∃ v, fold o ws = some v := by
  cases o <;> simp [isPure] at pure <;>
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ws⟩⟩⟩⟩ <;>
  simp [Op.takes] at len <;> exact ⟨_, rfl⟩

theorem fold_add (x y : U256) : fold .add [x, y] = some (x + y) := rfl
theorem fold_mul (x y : U256) : fold .mul [x, y] = some (x * y) := rfl
theorem fold_and (x y : U256) : fold .and [x, y] = some (x &&& y) := rfl
theorem fold_or (x y : U256) : fold .or [x, y] = some (x ||| y) := rfl
theorem fold_xor (x y : U256) : fold .xor [x, y] = some (x ^^^ y) := rfl
theorem fold_sub (x y : U256) : fold .sub [x, y] = some (x - y) := rfl
theorem fold_eq (x y : U256) : fold .eq [x, y] = some (if x == y then 1 else 0) := rfl
theorem fold_iszero (x : U256) : fold .iszero [x] = some (if x == 0 then 1 else 0) := rfl
theorem fold_lt (x y : U256) : fold .lt [x, y] = some (if decide (x < y) then 1 else 0) := rfl
theorem fold_slt (x y : U256) : fold .slt [x, y] = some (if x.slt y then 1 else 0) := rfl
theorem fold_gt (x y : U256) : fold .gt [x, y] = fold .lt [y, x] := rfl
theorem fold_sgt (x y : U256) : fold .sgt [x, y] = fold .slt [y, x] := rfl

theorem fold_shl (x y : U256) :
    fold .shl [x, y] = some (if x.toNat < 256 then y <<< x.toNat else 0) := rfl

theorem fold_shr (x y : U256) : fold .shr [x, y] = some (y >>> x.toNat) := rfl

/-! ## Normal forms -/

namespace Sym

theorem un'_eval {E : Env} {o : Op} {a : Sym} {v : Val} (h : eval E (un o a) = some v) :
    eval E (un' o a) = some v := by
  obtain ⟨x, w, ha, fo, rfl⟩ := eval_un.mp h
  unfold un'
  split
  · next y =>
    simp only [eval, Option.some.injEq, Val.word.injEq] at ha
    subst ha
    simp [fo, eval]
  · next b =>
    split
    · next same =>
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨rfl, bool⟩ := same
      obtain ⟨y, u, hb, fu, e⟩ := eval_un.mp ha
      simp only [Val.word.injEq] at e
      subst e
      rw [fold_iszero] at fu fo
      cases fu
      cases fo
      rw [hb]
      rcases boolean_eval bool hb with rfl | rfl <;> rfl
    · exact h
  · exact h
where
  boolean_eval {E : Env} {b : Sym} {y : U256} (bool : boolean b = true)
      (hb : eval E b = some (.word y)) : y = 0 ∨ y = 1 := by
    unfold boolean at bool
    split at bool
    · obtain ⟨_, _, _, fu, h⟩ := eval_un.mp hb
      rw [fold_iszero] at fu
      cases fu
      cases h
      split <;> simp
    · next o c d =>
      obtain ⟨x, z, u, _, _, fu, h⟩ := eval_bin.mp hb
      cases h
      have : o = .lt ∨ o = .slt ∨ o = .eq := by revert bool; cases o <;> simp
      rcases this with rfl | rfl | rfl <;>
        simp only [fold_lt, fold_slt, fold_eq, Option.some.injEq] at fu <;>
        subst fu <;> split <;> simp
    · cases bool

theorem mirror_eval {E : Env} {o : Op} {a b : Sym} {v : Val}
    (h : eval E (bin o a b) = some v) :
    eval E (bin (mirror o a b).1 (mirror o a b).2.1 (mirror o a b).2.2) = some v := by
  unfold mirror
  split
  · obtain ⟨x, y, w, ha, hb, fo, rfl⟩ := eval_bin.mp h
    rw [fold_gt] at fo
    exact eval_bin.mpr ⟨y, x, w, hb, ha, fo, rfl⟩
  · obtain ⟨x, y, w, ha, hb, fo, rfl⟩ := eval_bin.mp h
    rw [fold_sgt] at fo
    exact eval_bin.mpr ⟨y, x, w, hb, ha, fo, rfl⟩
  · exact h

/-- The operations `commutes` names do. -/
theorem fold_comm {o : Op} (c : commutes o = true) (x y : U256) :
    fold o [x, y] = fold o [y, x] := by
  have : o = .add ∨ o = .mul ∨ o = .and ∨ o = .or ∨ o = .xor ∨ o = .eq := by
    revert c; cases o <;> simp [commutes]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [fold_add, BitVec.add_comm]
  · simp [fold_mul, BitVec.mul_comm]
  · simp [fold_and, BitVec.and_comm]
  · simp [fold_or, BitVec.or_comm]
  · simp [fold_xor, BitVec.xor_comm]
  · simp only [fold_eq]
    by_cases e : x = y <;> simp [e, Ne.symm]

theorem order_eval {E : Env} {o : Op} {a b : Sym} {v : Val}
    (h : eval E (bin o a b) = some v) :
    eval E (bin o (order o a b).1 (order o a b).2) = some v := by
  unfold order
  split
  · next c =>
    simp only [Bool.and_eq_true] at c
    obtain ⟨x, y, w, ha, hb, fo, rfl⟩ := eval_bin.mp h
    rw [fold_comm c.1] at fo
    exact eval_bin.mpr ⟨y, x, w, hb, ha, fo, rfl⟩
  · exact h

theorem other_eq {v : U256} {a b x : Sym} (h : other v a b = some x) :
    (a = word v ∧ x = b) ∨ (b = word v ∧ x = a) := by
  unfold other at h
  split at h
  · next e => cases h; exact .inl ⟨by simpa using e, rfl⟩
  · split at h
    · next e => cases h; exact .inr ⟨by simpa using e, rfl⟩
    · cases h

theorem simplify_eval {E : Env} {o : Op} {a b : Sym} {v : Val}
    (h : eval E (bin o a b) = some v) : eval E (simplify o a b) = some v := by
  obtain ⟨x, y, w, ha, hb, fo, rfl⟩ := eval_bin.mp h
  -- An operand `u` that leaves the other alone.
  have unit {u : U256} (g : U256 → U256 → U256) (fg : fold o [x, y] = some (g x y))
      (left : ∀ z, g u z = z) (right : ∀ z, g z u = z) (z : Sym) (hz : other u a b = some z) :
      eval E z = some (.word w) := by
    rw [fg] at fo
    cases fo
    rcases other_eq hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [eval, Option.some.injEq, Val.word.injEq] at ha
      subst ha
      rw [hb, left]
    · simp only [eval, Option.some.injEq, Val.word.injEq] at hb
      subst hb
      rw [ha, right]
  unfold simplify
  split
  · cases hz : other 0 a b with
    | none => exact h
    | some z => exact unit _ (fold_add x y) (BitVec.zero_add) (BitVec.add_zero) z hz
  · cases hz : other 0 a b with
    | none => exact h
    | some z => exact unit _ (fold_or x y) (fun _ => BitVec.zero_or) (fun _ => BitVec.or_zero) z hz
  · cases hz : other 0 a b with
    | none => exact h
    | some z =>
      exact unit _ (fold_xor x y) (fun _ => BitVec.zero_xor) (fun _ => BitVec.xor_zero) z hz
  · split
    · next zero =>
      rw [fold_mul] at fo
      cases fo
      simp only [Bool.or_eq_true, beq_iff_eq] at zero
      rcases zero with rfl | rfl
      · simp only [eval, Option.some.injEq, Val.word.injEq] at ha
        subst ha
        simp [eval]
      · simp only [eval, Option.some.injEq, Val.word.injEq] at hb
        subst hb
        simp [eval]
    · cases hz : other 1 a b with
      | none => exact h
      | some z => exact unit _ (fold_mul x y) (BitVec.one_mul) (BitVec.mul_one) z hz
  · split
    · next zero =>
      simp only [beq_iff_eq] at zero
      subst zero
      simp only [eval, Option.some.injEq, Val.word.injEq] at ha
      subst ha
      rw [fold_shl] at fo
      cases fo
      simp [hb]
    · exact h
  · split
    · next zero =>
      simp only [beq_iff_eq] at zero
      subst zero
      simp only [eval, Option.some.injEq, Val.word.injEq] at ha
      subst ha
      rw [fold_shr] at fo
      cases fo
      simp [hb]
    · exact h
  · split
    · next z hz =>
      apply un'_eval
      rw [fold_eq] at fo
      cases fo
      rcases other_eq hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [eval, Option.some.injEq, Val.word.injEq] at ha
        subst ha
        refine eval_un.mpr ⟨y, _, hb, fold_iszero y, ?_⟩
        by_cases e : y = 0
        · subst e
          rfl
        · simp only [beq_iff_eq, Val.word.injEq]
          rw [ite_eq_right (Ne.symm e), ite_eq_right e]
      · simp only [eval, Option.some.injEq, Val.word.injEq] at hb
        subst hb
        exact eval_un.mpr ⟨x, _, ha, fold_iszero x, rfl⟩
    · exact h
  · exact h

theorem bin'_eval {E : Env} {o : Op} {a b : Sym} {v : Val} (h : eval E (bin o a b) = some v) :
    eval E (bin' o a b) = some v := by
  unfold bin'
  split
  · next x y =>
    obtain ⟨x', y', w, ha, hb, fo, rfl⟩ := eval_bin.mp h
    simp only [eval, Option.some.injEq, Val.word.injEq] at ha hb
    subst ha hb
    rw [fo]
    rfl
  · exact simplify_eval (order_eval (mirror_eval h))

theorem tern'_eval {E : Env} {o : Op} {a b c : Sym} {v : Val}
    (h : eval E (tern o a b c) = some v) : eval E (tern' o a b c) = some v := by
  unfold tern'
  split
  · next x y z =>
    obtain ⟨x', y', z', w, ha, hb, hc, fo, rfl⟩ := eval_tern.mp h
    simp only [eval, Option.some.injEq, Val.word.injEq] at ha hb hc
    subst ha hb hc
    rw [fo]
    rfl
  · exact h

/-- A pure operation on operands that denote words denotes the word it folds
them to. -/
theorem apply_eval {E : Env} {o : Op} {args : List Sym} {x : Sym} {ws : List U256} {v : U256}
    (h : apply o args = some x) (words : args.map (eval E) = ws.map (some ∘ .word))
    (fo : fold o ws = some v) : eval E x = some (.word v) := by
  unfold apply at h
  split at h
  · next a =>
    cases h
    rcases ws with _ | ⟨w, _ | _⟩ <;> simp at words
    exact un'_eval (eval_un.mpr ⟨w, v, words, fo, rfl⟩)
  · next a b =>
    cases h
    rcases ws with _ | ⟨w, _ | ⟨w', _ | _⟩⟩ <;> simp at words
    exact bin'_eval (eval_bin.mpr ⟨w, w', v, words.1, words.2, fo, rfl⟩)
  · next a b c =>
    cases h
    rcases ws with _ | ⟨w, _ | ⟨w', _ | ⟨w'', _ | _⟩⟩⟩ <;> simp at words
    exact tern'_eval (eval_tern.mpr ⟨w, w', w'', v, words.1, words.2.1, words.2.2, fo, rfl⟩)
  · cases h

end Sym

/-! ## Branches -/

/-- `truth` keeps whether a value is zero: a word is zero exactly when the
core is, or, if negated, exactly when the core is not. -/
theorem truth_eval {E : Env} {c : Sym} {w : U256} (h : Sym.eval E c = some (.word w)) :
    ∃ u, Sym.eval E (truth c).2 = some (.word u) ∧ (w == 0) = ((truth c).1 ^^ (u == 0)) := by
  induction c using truth.induct generalizing w with
  | case1 a n c t ih =>
    obtain ⟨x, w', ha, fo, e⟩ := Sym.eval_un.mp h
    rw [fold_iszero] at fo
    cases fo
    cases e
    obtain ⟨u, hc, z⟩ := ih ha
    rw [t] at hc z
    refine ⟨u, by rw [truth, t]; exact hc, ?_⟩
    rw [truth, t]
    simp only at z ⊢
    by_cases x0 : x = 0
    · subst x0
      cases n <;> cases u0 : (u == 0) <;> simp_all
    · cases n <;> cases u0 : (u == 0) <;> simp_all
  | case2 a b =>
    obtain ⟨x, y, w', ha, hb, fo, e⟩ := Sym.eval_bin.mp h
    rw [fold_eq] at fo
    cases fo
    cases e
    refine ⟨x ^^^ y, Sym.bin'_eval (Sym.eval_bin.mpr ⟨x, y, _, ha, hb, fold_xor x y, rfl⟩), ?_⟩
    by_cases xy : x = y
    · subst xy
      simp [truth]
    · simp [truth, xy, BitVec.xor_eq_zero_iff]
  | case3 a b =>
    obtain ⟨x, y, w', ha, hb, fo, e⟩ := Sym.eval_bin.mp h
    rw [fold_sub] at fo
    cases fo
    cases e
    refine ⟨x ^^^ y, Sym.bin'_eval (Sym.eval_bin.mpr ⟨x, y, _, ha, hb, fold_xor x y, rfl⟩), ?_⟩
    simp only [truth, Bool.false_xor]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    rw [U256.sub_eq_zero]
    exact BitVec.xor_eq_zero_iff.symm
  | case4 v =>
    simp only [Sym.eval, Option.some.injEq, Val.word.injEq] at h
    subst h
    exact ⟨1, rfl, by simp [truth]⟩
  | case5 s n1 n2 n3 n4 =>
    have : truth s = (false, s) := by
      unfold truth
      split <;> first | rfl | (exfalso; grind)
    rw [this]
    exact ⟨w, h, by simp⟩

/-! ## Starts related -/

/-- Lists related element by element. -/
inductive Twin {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Twin R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Twin R as bs →
      Twin R (a :: as) (b :: bs)

namespace Twin

theorem length {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (t : Twin R as bs) :
    as.length = bs.length := by
  induction t with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem getElem? {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (t : Twin R as bs)
    {i : Nat} {a : α} (h : as[i]? = some a) : ∃ b, bs[i]? = some b ∧ R a b := by
  induction t generalizing i with
  | nil => simp at h
  | cons r _ ih =>
    cases i with
    | zero => simp at h; subst h; exact ⟨_, rfl, r⟩
    | succ i => exact ih (by simpa using h)

theorem drop {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (t : Twin R as bs)
    (n : Nat) : Twin R (as.drop n) (bs.drop n) := by
  induction t generalizing n with
  | nil => simpa using Twin.nil
  | cons r t ih =>
    cases n with
    | zero => exact .cons r t
    | succ n => exact ih n

theorem append {α β : Type} {R : α → β → Prop} {as cs : List α} {bs ds : List β}
    (t : Twin R as bs) (u : Twin R cs ds) : Twin R (as ++ cs) (bs ++ ds) := by
  induction t with
  | nil => exact u
  | cons r _ ih => exact .cons r ih

end Twin

/-- Values related by a relation of labels: the same word, or related
labels. -/
def ValRel (R : Label → Label → Prop) : Val → Val → Prop
  | .word a, .word b => a = b
  | .label l, .label l' => R l l'
  | _, _ => False

/-- Two starts whose stacks are related, with the same results and the same
end of the code. -/
structure Env.Rel (R : Label → Label → Prop) (E E' : Env) : Prop where
  entry : Twin (ValRel R) E.entry E'.entry
  results : E.results = E'.results
  codeEnd : E.codeEnd = E'.codeEnd

/-- A value that is not a label denotes related values in related starts. -/
theorem eval_rel {R : Label → Label → Prop} {E E' : Env} (rel : Env.Rel R E E') :
    ∀ {x : Sym} {v v' : Val}, (∀ l, x ≠ .label l) → Sym.eval E x = some v →
      Sym.eval E' x = some v' → ValRel R v v'
  | .slot i, v, v', _, h, h' => by
    obtain ⟨b, hb, r⟩ := rel.entry.getElem? h
    simp only [Sym.eval] at h'
    rw [hb] at h'
    cases h'
    exact r
  | .label l, _, _, nl, _, _ => absurd rfl (nl l)
  | .word w, v, v', _, h, h' => by
    simp only [Sym.eval, Option.some.injEq] at h h'
    subst h h'
    rfl
  | .codeEnd e, v, v', _, h, h' => by
    simp only [Sym.eval, Option.some.injEq] at h h'
    subst h h'
    rw [rel.codeEnd]
    rfl
  | .result k, v, v', _, h, h' => by
    simp only [Sym.eval, rel.results] at h
    simp only [Sym.eval] at h'
    rw [h] at h'
    cases h'
    obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | .un o a, v, v', _, h, h' => by
    obtain ⟨x, w, ha, fo, rfl⟩ := Sym.eval_un.mp h
    obtain ⟨x', w', ha', fo', rfl⟩ := Sym.eval_un.mp h'
    have same := eval_rel rel (word_not_label ha) ha ha'
    cases same
    rw [fo] at fo'
    cases fo'
    rfl
  | .bin o a b, v, v', _, h, h' => by
    obtain ⟨x, y, w, ha, hb, fo, rfl⟩ := Sym.eval_bin.mp h
    obtain ⟨x', y', w', ha', hb', fo', rfl⟩ := Sym.eval_bin.mp h'
    have sa := eval_rel rel (word_not_label ha) ha ha'
    have sb := eval_rel rel (word_not_label hb) hb hb'
    cases sa
    cases sb
    rw [fo] at fo'
    cases fo'
    rfl
  | .tern o a b c, v, v', _, h, h' => by
    obtain ⟨x, y, z, w, ha, hb, hc, fo, rfl⟩ := Sym.eval_tern.mp h
    obtain ⟨x', y', z', w', ha', hb', hc', fo', rfl⟩ := Sym.eval_tern.mp h'
    have sa := eval_rel rel (word_not_label ha) ha ha'
    have sb := eval_rel rel (word_not_label hb) hb hb'
    have sc := eval_rel rel (word_not_label hc) hc hc'
    cases sa
    cases sb
    cases sc
    rw [fo] at fo'
    cases fo'
    rfl
where
  word_not_label {E : Env} {x : Sym} {w : U256} (h : Sym.eval E x = some (.word w)) :
      ∀ l, x ≠ .label l := by
    rintro l rfl
    simp [Sym.eval] at h

/-- What a value denotes stays as more effects leave words. -/
theorem eval_extend {E : Env} {more : List U256} :
    ∀ {x : Sym} {v : Val}, Sym.eval E x = some v →
      Sym.eval { E with results := E.results ++ more } x = some v
  | .slot _, _, h | .label _, _, h | .word _, _, h | .codeEnd _, _, h => h
  | .result k, v, h => by
    simp only [Sym.eval] at h ⊢
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).1, hw]
    rfl
  | .un o a, v, h => by
    obtain ⟨x, w, ha, fo, rfl⟩ := Sym.eval_un.mp h
    exact Sym.eval_un.mpr ⟨x, w, eval_extend ha, fo, rfl⟩
  | .bin o a b, v, h => by
    obtain ⟨x, y, w, ha, hb, fo, rfl⟩ := Sym.eval_bin.mp h
    exact Sym.eval_bin.mpr ⟨x, y, w, eval_extend ha, eval_extend hb, fo, rfl⟩
  | .tern o a b c, v, h => by
    obtain ⟨x, y, z, w, ha, hb, hc, fo, rfl⟩ := Sym.eval_tern.mp h
    exact Sym.eval_tern.mpr ⟨x, y, z, w, eval_extend ha, eval_extend hb, eval_extend hc, fo, rfl⟩

end Omegyu.Compile.Assembly.Check
