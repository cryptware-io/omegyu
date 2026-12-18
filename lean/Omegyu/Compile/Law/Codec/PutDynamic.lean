import Omegyu.Compile.Law.Codec.PutItems

/-!
# Writing a dynamic array of dynamic values

The count occupies one word before the base for all element offsets.
The outer cursor includes that word.

Mutation checks on the isolated array branch of `put`. Using the count
address as the offset base, storing zero for the count, or advancing by
an extra word at exit each breaks `putLaw_array_dynamic`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem array_abi_dynamic {a : Ty} (dyn : a.dynamic = true) (xs : List a.denote) :
    (Ty.array a).abi xs = (BitVec.ofNat 256 xs.length ::
      Abi.offsets (xs.map a.abi) xs.length) ++ (xs.map a.abi).flatten := by
  simp [Ty.abi, Abi.sequence, dyn]

theorem array_words_dynamic {a : Ty} (dyn : a.dynamic = true) (xs : List a.denote) :
    tailWords (.array a) xs = 1 + xs.length + (xs.map a.abi).flatten.length := by
  rw [tailWords_dynamic rfl, array_abi_dynamic dyn, List.length_append, List.length_cons,
    length_offsets, List.length_map]
  omega

/-- The two header writes followed by the loop fill exactly the component. -/
theorem put_of_loop {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop}
    {a : Ty} {xs : List a.denote} {B h T : Nat} {t' : Ir.Expr} {s : Ir.Scope}
    {m₀ m : Ir.Machine} (dyn : a.dynamic = true) (hp : pre s m₀) (before : h + 32 ≤ T)
    (w : Wrote {m₀ with memory :=
        (m₀.memory.storeWord (B + h) (BitVec.ofNat 256 T)).storeWord (B + T) (BitVec.ofNat 256 xs.length)} m
      (Spans (B + T + 32) 0 (32 * xs.length) xs.length (xs.map a.abi).flatten.length))
    (hd : wordsAt m.memory (B + T + 32) xs.length = Abi.offsets (xs.map a.abi) xs.length)
    (tl : wordsAt m.memory (B + T + 32 + 32 * xs.length) (xs.map a.abi).flatten.length =
      (xs.map a.abi).flatten)
    (at_ : t'.eval c s.vars =
      BitVec.ofNat 256 (T + 32 + (32 * xs.length + 32 * (xs.map a.abi).flatten.length))) :
    Put c pre (.array a) xs B h T t' s m := by
  let m₁ := {m₀ with memory := m₀.memory.storeWord (B + h) (BitVec.ofNat 256 T)}
  have count := Wrote.storeWord m₁ (B + T) (BitVec.ofNat 256 xs.length)
  have rest := count.trans (R := Within (B + T)
    (32 * (1 + xs.length + (xs.map a.abi).flatten.length))) w
    (fun i r => by unfold Within at r ⊢; omega)
    (fun i r => by unfold Spans Within at r; unfold Within; omega)
  refine put_of_nested rfl (array_abi_dynamic dyn xs) (Hw := 1 + xs.length)
    (by rw [List.length_cons, length_offsets, List.length_map]; omega) ⟨m₀, hp, ?_, ?_, ?_, ?_⟩
  · exact (Wrote.storeWord m₀ (B + h) _).trans rest (fun _ r => .inl r) (fun _ r => .inr r)
  · rw [wordsAt_wrote rest fun i low high r => by unfold Within at r; omega]
    exact wordsAt_storeWord _ _ _
  · rw [wordsAt_append, Nat.add_comm 1, wordsAt_succ, hd, List.cons_append,
      show B + T + 32 * (xs.length + 1) = B + T + 32 + 32 * xs.length by omega, tl]
    have atN := wordsAt_wrote w (a := B + T) (n := 1) fun i low high r => by
      unfold Spans Within at r; omega
    rw [wordsAt_storeWord] at atN
    exact congrArg (fun n => n :: _) (List.cons.inj atN).1
  · rw [at_]; congr 1; omega

/-- The writer for an array of dynamic values, given its element law. -/
theorem putLaw_array_dynamic {a : Ty} (dyn : a.dynamic = true) (ih : PutLaw a) :
    PutLaw (.array a) := by
  intro c post ws base head tail xs ls B h T lo use g pre small stable readsWs rb _ rt
    eval cont
  match ws with
  | [] => exact Sat.bind Sat.throw'
  | _ :: _ :: _ => exact Sat.bind Sat.throw'
  | [p] =>
  let ptr := ls.headD 0
  let N := BitVec.ofNat 256 xs.length
  let A := B + T
  let stored (m : Ir.Machine) := {m with memory := m.memory.storeWord (B + h) (BitVec.ofNat 256 T)}
  let filled (m : Ir.Machine) := {m with memory := (stored m).memory.storeWord A N}
  have hs : (Ty.array a).headSize = 1 := rfl
  have tw := array_words_dynamic dyn xs
  have inputs : ∀ s m, pre s m → p.eval c s.vars = ptr ∧ lo ≤ ptr.toNat ∧
      (stored m).memory.loadWord ptr.toNat = N ∧
      Leaves (filled m).memory lo (filled m).heap (.array a) xs [ptr] := by
    intro s m hp
    obtain ⟨_, _, _, words, held, _, _, high, above, _, _⟩ := eval s m hp
    obtain ⟨q, rfl, low, top, _, count, _⟩ := held
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at words
    refine ⟨words, low, ?_, ?_⟩
    · change (m.memory.storeWord (B + h) _).loadWord q.toNat = _
      rw [loadWord_storeWord_apart _ _ (.inl (by omega))]
      unfold N
      rw [← count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have w₁ := Wrote.storeWord m (B + h) (BitVec.ofNat 256 T)
      have w₂ := Wrote.storeWord (stored m) A N
      exact Leaves.wrote w₂ (fun j r => by unfold Within A at r; change m.heap ≤ j; omega)
        high (Leaves.wrote w₁ (fun j r => by unfold Within at r; omega) high (eval s m hp).2.2.2.2.1)
  simp only [put, oneWord, pure_bind, dyn, ↓reduceIte]
  let count := Ir.Expr.var g.nextVar
  let loaded (s : Ir.Scope) m := (∃ m₀, pre s m₀ ∧ m = stored m₀) ∧ count.eval c s.vars = N
  have fresh : g.Le {g with nextVar := g.nextVar + 1} :=
    ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  have rc : Sim.Reads (g.nextVar + 1) [count] := Reads.var (Nat.lt_succ_self _)
  have stable₁ : Stable (g.nextVar + 1) loaded :=
    Stable.and (fun s m v w hv ⟨m₀, hp, eq⟩ =>
      ⟨m₀, stable s m₀ v w (by omega) hp, eq⟩) (Stable.eval rc _)
  refine Sat.bind (Sat.freshVar' (Sat.bind (Sat.mono
    (Q := fun code g' => Does c code loaded (post g'))
    (fun written g' does => Sat.pure' ?_) ?_)))
  · refine does_mstore (B + h) (BitVec.ofNat 256 T) (fun s m hp => ?_)
      (does_mload g.nextVar ptr.toNat (Nat.le_refl _) (fun s m v w hv ⟨m₀, hp, eq⟩ =>
        ⟨m₀, stable s m₀ v w hv hp, eq⟩) (fun s m ⟨m₀, hp, _⟩ => ?_)
        (does.weaken fun s m ⟨⟨m₀, hp, eq⟩, read⟩ =>
          ⟨⟨m₀, hp, eq⟩, read.trans (by rw [eq]; exact (inputs s m₀ hp).2.2.1)⟩))
    · obtain ⟨_, atH, atT, _, _, clear, low, _, above, before, fits⟩ := eval s m hp
      rw [hs] at before
      exact ⟨by rw [atH, toNat_lit (by omega)], atT, fun cl found => by
        have := clear cl found; omega⟩
    · obtain ⟨ap, low, _⟩ := inputs s m₀ hp
      exact ⟨by rw [ap], fun cl found => Nat.le_trans ((eval s m₀ hp).2.2.2.2.2.1 cl found) low⟩
  refine named_does stable₁ (Reads.sum (rb.mono fresh.vars) (rt.mono fresh.vars))
    fun start g₁ le₁ rs => ?_
  let started (s : Ir.Scope) m := loaded s m ∧ start.eval c s.vars = BitVec.ofNat 256 A
  have stable₂ : Stable g₁.nextVar started :=
    Stable.and (stable₁.mono le₁.vars) (Stable.eval rs _)
  refine (?_ : Sat _ g₁ fun code g' => Does c code started (post g')).mono
    fun _ _ does => does.weaken fun s m ⟨hp, eq⟩ => ⟨hp, ?_⟩
  rotate_left
  · obtain ⟨m₀, hp₀, _⟩ := hp.1
    obtain ⟨ab, _, atT, _⟩ := eval s m₀ hp₀
    rw [eq, eval_sum, ab, atT, ← BitVec.ofNat_add]
  refine named_does stable₂ (Reads.plus rs _) fun inner g₂ le₂ ri => ?_
  have le := (fresh.trans le₁).trans le₂
  let ready (s : Ir.Scope) m := (∃ m₀, pre s m₀ ∧ m = filled m₀) ∧
    count.eval c s.vars = N ∧ inner.eval c s.vars = BitVec.ofNat 256 (A + 32)
  have stable₃ : Stable g₂.nextVar ready :=
    Stable.and (fun s m v w hv ⟨m₀, hp, eq⟩ =>
      ⟨m₀, stable.mono le.vars s m₀ v w hv hp, eq⟩)
      (Stable.and (Stable.eval (rc.mono (le₁.trans le₂).vars) _) (Stable.eval ri _))
  refine Sat.bind ((putLoop_does (c := c) (post := post) dyn small ih xs inner p count (A + 32)
    lo ptr _ g₂ ready stable₃ ri (readsWs.mono le.vars) (fun s m hr => ?_)
    (fun cur g₃ le₃ rcur => ?_)).mono fun values g' does => Sat.pure' ?_)
  · obtain ⟨⟨m₀, hp, rfl⟩, hc, hi⟩ := hr
    obtain ⟨ap, _, _, arr⟩ := inputs s m₀ hp
    obtain ⟨_, _, _, _, _, clear, _, high, above, _, fits⟩ := eval s m₀ hp
    rw [tw] at fits
    exact ⟨⟨hi, ap, arr, clear, high, by change m₀.heap ≤ B + T + 32; omega,
      by unfold A; omega⟩, hc⟩
  · simp only [pure_bind]
    refine named_does (Puts.stable (stable₃.mono le₃.vars) rcur)
      (Reads.bin.mpr ⟨Reads.plus (rt.mono (le.trans le₃).vars) _, rcur⟩)
      fun t' g₄ le₄ rt' => (cont t' g₄ ((le.trans le₃).trans le₄) rt').mono
        fun _ _ does => does.weaken ?_
    rintro s m ⟨⟨_, ⟨⟨m₀, hp, rfl⟩, _⟩, w, hd, tl, atC⟩, endEq⟩
    obtain ⟨_, _, atT, _, _, _, _, _, _, before, _⟩ := eval s m₀ hp
    rw [hs] at before
    simp only [length_offsets, List.length_map, Nat.add_zero] at w hd
    refine put_of_loop dyn hp before w hd tl ?_
    rw [endEq]
    show (plus tail 32).eval c s.vars + cur.eval c s.vars = _
    rw [eval_plus, atT, atC, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  · refine does_mstore A N (fun s m hp => ?_) (does.weaken ?_)
    · obtain ⟨⟨⟨m₀, h₀, _⟩, hc⟩, atS⟩ := hp.1
      obtain ⟨_, _, _, _, _, clear, low, _, above, _, fits⟩ := eval s m₀ h₀
      exact ⟨by rw [atS, toNat_lit (by unfold A; omega)], hc, fun cl found => by
        have := clear cl found; unfold A; omega⟩
    · rintro s m ⟨_, ⟨⟨⟨⟨m₀, hp, rfl⟩, hc⟩, atS⟩, hi⟩, rfl⟩
      exact ⟨⟨m₀, hp, rfl⟩, hc, by rw [hi, eval_plus, atS, ← BitVec.ofNat_add]⟩

mutual
/-- Every component writer implements the ABI head and tail of its type. -/
theorem putLaw : (τ : Ty) → PutLaw τ
  | .uint n => putLaw_static (.uint n) rfl
  | .int n => putLaw_static (.int n) rfl
  | .address => putLaw_static .address rfl
  | .bool => putLaw_static .bool rfl
  | .fixed n => putLaw_static (.fixed n) rfl
  | .wide k => putLaw_static (.wide k) rfl
  | .bytes => putLaw_text (.inl rfl)
  | .string => putLaw_text (.inr rfl)
  | .array a => by
    cases dyn : a.dynamic with
    | false => exact putLaw_array_static dyn
    | true => exact putLaw_array_dynamic dyn (putLaw a)
  | .vector a n pos => by
    cases dyn : a.dynamic with
    | false => exact putLaw_static (.vector a n pos) dyn
    | true => exact putLaw_vector dyn (putLaw a)
  | .tuple τs ns => by
    cases dyn : Values.dynamic τs with
    | false => exact putLaw_static (.tuple τs ns) dyn
    | true => exact putLaw_tuple dyn (membersPutLaw τs)
  | .sum τs ns l => by
    cases dyn : Values.dynamic τs with
    | false => exact putLaw_static (.sum τs ns l) dyn
    | true => exact putLaw_sum dyn (membersPutLaw τs)

theorem membersPutLaw : (τs : List Ty) → MembersPutLaw τs
  | [] => membersPutLaw_nil
  | τ :: τs => membersPutLaw_cons (putLaw τ) (membersPutLaw τs)
end

end Omegyu.Compile.Codec
