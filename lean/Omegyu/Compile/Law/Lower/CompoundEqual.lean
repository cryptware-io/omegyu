import Omegyu.Compile.Law.Lower.CompareValues

/-!
# Equality for all source types

The comparison of two represented values yields a flag for equality of the
source values. It compares a sum's tag and alternatives, a tuple's fields,
a vector's elements, and a dynamic buffer's length and contents. Distinct
pointers may represent equal values.

On isolated copies of `equal` and `equalAll`, dropping the first member's
flag broke `Comparison.members`, ignoring the tag broke `Comparison.sum`,
and increasing the vector stride by one broke `equal_law`. The unchanged
copy checked.
-/

namespace Omegyu.Compile.Sim

open LowerM
open Codec (Stable)

namespace Comparison

variable {a : Ty} {m : Ir.Machine} {lo : Nat} {x : a.denote} {xs : List a.denote}

def Entries (lo : Nat) (a : Ty) (xs : List a.denote) (m : Ir.Machine) (ws : List U256) : Prop :=
  ∀ i (lt : i < xs.length), Leaves m.memory lo m.heap a xs[i]
    ((ws.drop (i * a.size)).take a.size)

theorem split {ws : List U256} (h : Entries lo a (x :: xs) m ws) :
    Leaves m.memory lo m.heap a x (ws.take a.size) ∧ Entries lo a xs m (ws.drop a.size) := by
  have head := h 0 (by simp)
  rw [Nat.zero_mul, List.drop_zero] at head
  refine ⟨head, ?_⟩
  intro i lt
  have item := h (i + 1) (by simpa)
  rw [Nat.succ_mul, Nat.add_comm (i * a.size), ← List.drop_drop] at item
  exact item

theorem each {one} (ih : CompareLaw a one) {c : Ir.Context}
    (clear : ∀ cells, c.cells = some cells → cells.hi ≤ lo) :
    (k : Nat) → (xs ys : List a.denote) → xs.length = k → ys.length = k →
    (us vs : List Ir.Expr) → (g : Lowering) → (pre : Ir.Scope → Ir.Machine → Prop) →
    Stable g.nextVar pre → Reads g.nextVar us → Reads g.nextVar vs →
    (∀ s m, pre s m → Entries lo a xs m (us.map (·.eval c s.vars)) ∧
      Entries lo a ys m (vs.map (·.eval c s.vars))) →
    Flag c g pre (equalEach one a.size k us vs) (decide (xs = ys))
  | 0, xs, ys, lx, ly, _, _, g, _, _, _, _, _ => by
    rw [List.length_eq_zero_iff.mp lx, List.length_eq_zero_iff.mp ly]
    exact Flag.expr (Reads.lit g.nextVar 1) (fun _ _ _ => by simp [Ir.ofBool, Ir.Expr.eval])
  | k + 1, x :: xs, y :: ys, lx, ly, us, vs, g, pre, stable, ru, rv, reps => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at lx ly
    simp only [List.cons.injEq, Bool.decide_and]
    refine Flag.and (first := one (us.take a.size) (vs.take a.size))
      (rest := equalEach one a.size k (us.drop a.size) (vs.drop a.size)) stable
      (ih x y _ _ g pre stable (ru.sub fun _ => List.mem_of_mem_take)
        (rv.sub fun _ => List.mem_of_mem_take) clear ?_) ?_
    · intro s m h
      unfold Rep
      rw [List.map_take, List.map_take]
      exact ⟨(split (reps s m h).1).1, (split (reps s m h).2).1⟩
    · intro g' pre' le st sub
      refine each ih clear k xs ys lx ly _ _ g' pre' st
        ((ru.sub fun _ => List.mem_of_mem_drop).mono le.vars)
        ((rv.sub fun _ => List.mem_of_mem_drop).mono le.vars) ?_
      intro s m h
      rw [List.map_drop, List.map_drop]
      obtain ⟨left, right⟩ := reps s m (sub s m h)
      exact ⟨(split left).2, (split right).2⟩

theorem vector {one} (ih : CompareLaw a one) (n : Nat) (pos : 0 < n) :
    CompareLaw (.vector a n pos) (equalEach one a.size n) := by
  intro c lo x y us vs g pre stable ru rv clear reps
  have eq : decide (x = y) = decide (x.1 = y.1) := decide_eq_decide.mpr Subtype.ext_iff
  rw [eq]
  intro post use
  exact each ih clear n x.1 y.1 x.2 y.2 us vs g pre stable ru rv (fun s m h =>
    ⟨(reps s m h).1.2, (reps s m h).2.2⟩) use

theorem wide (j : Nat) : CompareLaw (.wide j) (equal (.wide j)) := by
  intro c lo u w xs ys g pre _ rx ry _ reps
  refine Flag.expr (Reads.foldl_both _ _ (Reads.lit g.nextVar 1)
    (Reads.zipWith_eq xs ys rx ry)) ?_
  intro s m h
  obtain ⟨eu, ew⟩ := reps s m h
  have length : xs.length = ys.length := by
    have lx := Leaves.length _ _ _ eu
    have ly := Leaves.length _ _ _ ew
    simp only [List.length_map] at lx ly
    exact lx.trans ly.symm
  simp only [Rep, Leaves] at eu ew
  rw [foldl_both c s.vars xs ys length (.lit 1) true rfl, Bool.true_and, eu, ew]
  simp only [Ty.encode_inj _ (Ty.fits_wide j u) (Ty.fits_wide j w)]

end Comparison

/-- A sum is equal to another when their tags and their alternatives are. -/
theorem Choice.eq_iff {τs : List Ty} (u w : Choice τs) :
    u = w ↔ Choice.index τs u = Choice.index τs w ∧ Choice.spread τs u = Choice.spread τs w := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨index, spread⟩
    rw [← Choice.gather_spread τs u, ← Choice.gather_spread τs w, index, spread]

namespace Comparison

theorem tag {τs : List Ty} {u w : Choice τs} {x y : Ir.Expr} {c : Ir.Context} {ρ : Ir.Vars}
    (few : τs.length < 2 ^ 256)
    (ex : x.eval c ρ = BitVec.ofNat 256 (Choice.index τs u))
    (ey : y.eval c ρ = BitVec.ofNat 256 (Choice.index τs w)) :
    (Ir.Expr.bin .eq x y).eval c ρ = Ir.ofBool (decide (Choice.index τs u = Choice.index τs w)) := by
  have lu := Choice.index_le τs u
  have lw := Choice.index_le τs w
  exact header_eq (x := x.eval c ρ) (y := y.eval c ρ)
    (by rw [ex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (by rw [ey, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])

theorem sum (τs : List Ty) (ns : List String) (label : String)
    (ih : CompareLaw (.tuple τs) (equalAll τs)) :
    CompareLaw (.sum τs ns label) (equal (.sum τs ns label)) := by
  intro c lo u w us vs g pre stable ru rv clear reps post use cont
  simp only [equal]
  refine Sat.bind (oneWord_sat fun x hx => Sat.bind (oneWord_sat fun y hy => ?_))
  match us, vs, hx, hy with
  | x :: xs, y :: ys, hx, hy =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hx hy
    subst hx hy
    have flag : Reads g.nextVar [.bin .eq x y] :=
      Reads.bin (Codec.Reads.cons.mp ru).1 (Codec.Reads.cons.mp rv).1
    have heads : ∀ s m, pre s m → (Ir.Expr.bin .eq x y).eval c s.vars =
        Ir.ofBool (decide (Choice.index τs u = Choice.index τs w)) := by
      intro s m h
      obtain ⟨eu, ew⟩ := reps s m h
      exact tag eu.1.2 (Option.some.inj eu.1.1) (Option.some.inj ew.1.1)
    refine Flag.and (rest := equalAll τs xs ys) (b := decide (Choice.spread τs u =
        Choice.spread τs w)) stable (Flag.expr flag heads) ?_ use ?_
    · intro g' pre' le st sub post' k
      exact ih (Choice.spread τs u) (Choice.spread τs w) xs ys g' pre' st
        ((Codec.Reads.cons.mp ru).2.mono le.vars) ((Codec.Reads.cons.mp rv).2.mono le.vars)
        clear (fun s m h => ⟨(reps s m (sub s m h)).1.2, (reps s m (sub s m h)).2.2⟩) k
    · rw [← Bool.decide_and, decide_eq_decide.mpr (Choice.eq_iff u w).symm]
      exact cont
  | [], _, hx, _ => cases hx
  | _ :: _, [], _, hy => cases hy

theorem members (a : Ty) (τs : List Ty) (left : CompareLaw a (equal a))
    (right : CompareLaw (.tuple τs) (equalAll τs)) :
    CompareLaw (.tuple (a :: τs)) (equalAll (a :: τs)) := by
  intro c lo ⟨x, xs⟩ ⟨y, ys⟩ us vs g pre stable ru rv clear reps
  simp only [Prod.mk.injEq, Bool.decide_and]
  refine Flag.and (first := equal a (us.take a.size) (vs.take a.size))
    (rest := equalAll τs (us.drop a.size) (vs.drop a.size)) stable
    (left x y _ _ g pre stable (ru.sub fun _ => List.mem_of_mem_take)
      (rv.sub fun _ => List.mem_of_mem_take) clear ?_) ?_
  · intro s m h
    unfold Rep
    rw [List.map_take, List.map_take]
    exact ⟨(reps s m h).1.1, (reps s m h).2.1⟩
  · intro g' pre' le st sub post use
    refine right xs ys _ _ g' pre' st
      ((ru.sub fun _ => List.mem_of_mem_drop).mono le.vars)
      ((rv.sub fun _ => List.mem_of_mem_drop).mono le.vars) clear ?_ use
    intro s m h
    unfold Rep
    rw [List.map_drop, List.map_drop]
    exact ⟨(reps s m (sub s m h)).1.2, (reps s m (sub s m h)).2.2⟩

end Comparison

mutual
theorem equal_law : (τ : Ty) → CompareLaw τ (equal τ)
  | .tuple τs _ => equalAll_law τs
  | .vector a n pos => Comparison.vector (equal_law a) n pos
  | .wide j => Comparison.wide j
  | .sum τs ns label => Comparison.sum τs ns label (equalAll_law τs)
  | .array a => Comparison.array (equal_law a)
  | .bytes | .string => fun x y => Comparison.text x y
  | .uint _ | .int _ | .fixed _ | .address | .bool => by
    apply equalWord_law
    · rfl
    · exact fun _ _ _ _ _ h => h
theorem equalAll_law : (τs : List Ty) → CompareLaw (.tuple τs) (equalAll τs)
  | [] => by
    intro u w xs ys g pre _ _ _ _ _
    cases u
    cases w
    exact Flag.expr (Reads.lit g.nextVar 1) (fun _ _ _ => rfl)
  | τ :: τs => Comparison.members τ τs (equal_law τ) (equalAll_law τs)
end

namespace Setting

variable {S : Setting}

/-- Equality of two represented values, both source variables. -/
theorem equality_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τ : Ty}
    {u w : τ.denote} {xs ys : List Ir.Expr}
    (mx : ⟨τ, u, xs⟩ ∈ Γ) (my : ⟨τ, w, ys⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : Ty.bool.denote → State → Prop}
    {K : Ty.bool.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (equal τ xs ys fun same => use [same]) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (BinOp.eq (τ := τ)).eval u w = .ok v → P v st)
        fun st => ((BinOp.eq (τ := τ)).eval u w).bind (K · st) := by
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
    P (decide (u = w)) st ∧ S.Active s.joins s.next m
  let post (st : State) (g' : Lowering) (o : Ir.Outcome) :=
    g'.scratch ≤ S.lo → Final S.ok o (K (decide (u = w)) st)
  have stable (st : State) : Codec.Stable g.nextVar (pre st) :=
    fun s m v x lt ⟨env, rest⟩ => ⟨env.set below lt x, rest⟩
  refine (Sat.forall (default : State) fun st =>
    equal_law τ (post := post st) u w xs ys g (pre st) (stable st) (below _ mx) (below _ my)
      S.cells_le_floor (fun _ _ h => ⟨h.1 _ mx, h.1 _ my⟩) _ ?_).mono
    fun _ _ does bound s st m env heap world hold active =>
      does st s m ⟨env, heap, world, hold _ rfl, active⟩ bound
  intro flag g₁ le reads
  refine (ok [flag] g₁ le reads).mono ?_
  rintro _ _ runs s m ⟨⟨env, heap, world, hold, active⟩, same⟩ bound
  exact runs (decide (u = w)) bound s st m (env.known rfl (by rw [wordOf_bool]; exact same))
    heap world hold active

end Setting

end Omegyu.Compile.Sim
