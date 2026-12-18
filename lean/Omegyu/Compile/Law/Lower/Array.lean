import Omegyu.Compile.Law.Lower.Allocate
import Omegyu.Compile.Law.Lower.Stmt
import Omegyu.Compile.Law.Lower.Dynamic

/-!
# Building arrays in fresh memory

The first word stores the exact count, even if the element type has
zero words. The following words are the elements' leaves. Pointers in
those leaves still refer to the old heap. The count and payload checks
for `toArray_sat` are shared with `buffer_sat` in `Allocate.lean`.

Mutations on isolated copies with unchanged proof text:

| Change | Rejected by |
|---|---|
| Copy the new buffer over itself or write the last element over the count | `snoc_sat` |
| Increment the stored count by two | `snoc_sat` |
| Drop the zero-stride guard or panic with 0x32 on overflow | `snoc_sat` |

The unchanged copy checks.
-/

namespace Omegyu.Compile.Sim.Setting

open LowerM

variable {S : Setting} {Γ : Pairs Ty.denote Words} {g : Lowering} {use : Use}

/-- A vector's leaves can be stored directly after the new count. -/
theorem toArray_sat {a : Ty} {n : Nat} {pos : 0 < n}
    {xs : (Ty.vector a n pos).denote} {ws : List Ir.Expr}
    (mem : ⟨.vector a n pos, xs, ws⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {P : (Ty.array a).denote → State → Prop}
    {K : (Ty.array a).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.toArray (a := a) (p := pos)) ws use) g fun code g' => S.Runs Γ g'.scratch code
      (fun st => ∀ v, (UnOp.toArray (a := a) (p := pos)).eval xs = .ok v → P v st)
      fun st => ((UnOp.toArray (a := a) (p := pos)).eval xs).bind (K · st) := by
  simp only [unOp]
  refine Sat.counted' fun count => (buffer_sat (x := xs.1) (ws := ws) n below ok ?_).mono
    fun _ _ runs => runs.conv (fun _ hold => hold _ rfl) (fun _ _ => rfl)
  intro ρ m m' env heap grown top header payload
  have vec : Rep S.c ρ m S.floor (.vector a n pos) xs ws := env _ mem
  obtain ⟨len, each⟩ := vec
  have len' : ws.length = n * a.size := by simpa using len
  refine ⟨_, rfl, ?_⟩
  rw [Codec.toNat_lit (by have := heap.high; omega)]
  refine ⟨heap.top.low, ?_, grown.high, ?_, ?_⟩
  · rw [top, xs.2, len', Nat.mul_assoc, Nat.mul_comm a.size n]
    omega
  · rw [header, Codec.toNat_lit count, xs.2]
  · intro i lt
    have step := Nat.mul_le_mul_right a.size (show i + 1 ≤ n by rw [← xs.2]; exact lt)
    rw [Nat.succ_mul, ← len'] at step
    have data := wordsAt_part (M := m'.memory) (p := m.heap + 32) step
    rw [payload, show 32 * (i * a.size) = 32 * a.size * i by
      rw [Nat.mul_comm i, Nat.mul_assoc]] at data
    rw [← data]
    exact grown.retains S.floor _ _ _ (each i lt)

/-- Copy a buffer, replace its count and store the last element. -/
def appended (m : Ir.Machine) (p bytes size count : Nat) (ws : List U256) : Ir.Machine :=
  let copied := m.memory.write m.heap (m.memory.read p bytes)
  let filled := copied.storeWord m.heap (BitVec.ofNat 256 count)
  { m with
    heap := m.heap + (bytes + 32 * size)
    memory := storedAt filled (m.heap + bytes) ws }

/-- Old elements keep all their leaves, including references to earlier
buffers. The new element occupies exactly the final stride. -/
theorem appended_ok {m : Ir.Machine} {a : Ty} {xs : List a.denote} {x : a.denote}
    {lo : Nat} {p : U256} {ws : List U256}
    (old : Leaves m.memory lo m.heap (.array a) xs [p])
    (last : Leaves m.memory lo m.heap a x ws) (low : lo ≤ m.heap)
    (fits : xs.length + 1 < 2 ^ 256)
    (high : m.heap + (32 + 32 * a.size * xs.length + 32 * a.size) < 2 ^ 64) :
    let m' := appended m p.toNat (32 + 32 * a.size * xs.length) a.size (xs.length + 1) ws
    Codec.Grown m m' ∧
      Leaves m'.memory lo m'.heap (.array a) (xs ++ [x]) [BitVec.ofNat 256 m.heap] := by
  intro m'
  let bytes := 32 + 32 * a.size * xs.length
  let copied := m.memory.write m.heap (m.memory.read p.toNat bytes)
  let filled := copied.storeWord m.heap (BitVec.ofNat 256 (xs.length + 1))
  have len := Leaves.length a x ws last
  have grown : Codec.Grown m m' := by
    refine ⟨Nat.le_add_right _ _, high, ?_, rfl⟩
    intro i lt
    change _ = storedAt filled (m.heap + bytes) ws i
    rw [storedAt_outside _ _ _ _ (.inl (by omega))]
    unfold filled Ir.Memory.storeWord copied
    rw [Ir.Memory.write_apart _ (.inl lt), Ir.Memory.write_apart _ (.inl lt)]
  obtain ⟨q, eq, _, _, _, _, each⟩ := old
  cases eq
  refine ⟨grown, _, rfl, ?_⟩
  rw [Codec.toNat_lit (by omega)]
  refine ⟨low, ?_, high, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, Nat.mul_succ]
    change _ ≤ m.heap + (bytes + 32 * a.size)
    unfold bytes
    omega
  · change ((storedAt filled (m.heap + bytes) ws).loadWord m.heap).toNat = _
    rw [loadWord_storedAt_outside _ _ _ _ (.inl (by unfold bytes; omega)),
      loadWord_storeWord_self, Codec.toNat_lit fits, List.length_append]
    rfl
  · intro i lt
    by_cases before : i < xs.length
    · rw [List.getElem_append_left before]
      let start := 32 + 32 * a.size * i
      have span : start + 32 * a.size ≤ bytes := by
        have step := Nat.mul_le_mul_left (32 * a.size) before
        rw [Nat.mul_succ] at step
        unfold start bytes
        omega
      have same : wordsAt m'.memory (m.heap + start) a.size =
          wordsAt copied (m.heap + start) a.size := by
        apply Codec.wordsAt_agree
        intro j left right
        change storedAt filled (m.heap + bytes) ws j = _
        rw [storedAt_outside _ _ _ _ (.inl (by omega))]
        exact Ir.Memory.write_apart _ (.inr (by rw [U256.size_toBytes]; unfold start at *; omega))
      rw [Nat.add_assoc m.heap, same, Codec.wordsAt_copy_slice _ _ _ _ _ _ span]
      exact grown.retains lo _ _ _ (by rw [← Nat.add_assoc]; exact each i before)
    · have endAt : i = xs.length := by
        simp only [List.length_append, List.length_singleton] at lt
        omega
      subst i
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      rw [Nat.add_assoc m.heap]
      have new := wordsAt_storedAt filled (m.heap + bytes) ws 0 a.size (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero,
        List.take_of_length_le (by omega : ws.length ≤ a.size)] at new
      change Leaves _ _ _ _ _ (wordsAt (storedAt filled (m.heap + bytes) ws) (m.heap + bytes) _)
      rw [new]
      exact grown.retains lo _ _ _ last

/-- Given the old buffer size and count, allocating, copying and filling
the new buffer represents the extended array. -/
theorem copyAppend_sat {a : Ty} {xs : List a.denote} {x : a.denote}
    {p bytes count : Ir.Expr} {ws : List Ir.Expr}
    (small : 32 + 32 * a.size < 2 ^ 64)
    (mp : ⟨.array a, xs, [p]⟩ ∈ Γ) (mx : ⟨a, x, ws⟩ ∈ Γ)
    (mc : ⟨.u256, BitVec.ofNat 256 xs.length, [count]⟩ ∈ Γ)
    (mb : ⟨.u256, BitVec.ofNat 256 (32 + 32 * a.size * xs.length), [bytes]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {P : (Ty.array a).denote → State → Prop}
    {K : (Ty.array a).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (allocate (plus bytes (32 * a.size)) fun q => do
      return .mcopy q p bytes
        (.mstore q (plus count 1) (storeAt (.bin .add q bytes) ws (← use [q])))) g
      fun code g' => S.Runs Γ g'.scratch code
        (fun st => xs.length + 1 < 2 ^ 256 ∧ P (xs ++ [x]) st) (K (xs ++ [x])) := by
  let n := 32 + 32 * a.size * xs.length
  have rb : Reads g.nextVar [bytes] := below _ mb
  refine allocate_sat (n := n + 32 * a.size) below (Codec.Reads.plus rb _) ?_
    fun q g₁ le rq => ?_
  · intro s m env heap
    have val := (env.word rfl mb).trans (wordOf_u256 _)
    have old : Rep S.c s.vars m S.floor (.array a) xs [p] := env _ mp
    obtain ⟨_, _, _, stop, _, _⟩ := old
    rw [Codec.eval_plus, val, ← BitVec.ofNat_add]
    unfold n
    have := heap.high
    exact ⟨rfl, by rw [Nat.mul_assoc]; omega, by omega⟩
  refine Sat.bind ((ok _ g₁ le rq).mono fun code _ runs => Sat.pure' ?_)
  rintro bound s st m env heap world ⟨fits, hold⟩ active ptr high
  have old : Rep S.c s.vars m S.floor (.array a) xs [p] := env _ mp
  obtain ⟨u, eq, low, stop, _, _⟩ := old
  have atP : p.eval S.c s.vars = u := (List.cons.inj eq).1
  have clear := fun cl h => Nat.le_trans (S.cells_le_floor cl h) low
  have last : Rep S.c s.vars m S.floor a x ws := env _ mx
  have len : ws.length = a.size := by
    simpa using Leaves.length _ _ _ last
  have atQ : (q.eval S.c s.vars).toNat = m.heap := by rw [ptr, Codec.toNat_lit (by omega)]
  have atB : bytes.eval S.c s.vars = BitVec.ofNat 256 n :=
    (env.word rfl mb).trans (wordOf_u256 _)
  have atC : (plus count 1).eval S.c s.vars = BitVec.ofNat 256 (xs.length + 1) := by
    rw [Codec.eval_plus, (env.word rfl mc).trans (wordOf_u256 _), BitVec.ofNat_add]
  have base : ((Ir.Expr.bin .add q bytes).eval S.c s.vars).toNat = m.heap + n := by
    simp only [Ir.Expr.eval, Ir.Op2.eval, ptr, atB, ← BitVec.ofNat_add, Codec.toNat_lit (by omega :
      m.heap + n < 2 ^ 256)]
  simp only [Ir.Code.run, atP, atQ, atB, Codec.toNat_lit (by omega : n < 2 ^ 256),
    hit_above clear, hit_above heap.guarded, Bool.false_or, Bool.false_eq_true, ↓reduceIte, atC]
  rw [run_storeAt S.c s code ws _ _ (m.heap + n)
    (fun cl h => Nat.le_trans (heap.guarded cl h) (Nat.le_add_right _ _)) base (by omega)]
  have src : Leaves m.memory S.floor m.heap (.array a) xs [u] := by
    simpa only [Rep, List.map_cons, List.map_nil, atP] using (env _ mp)
  have ⟨grown, result⟩ := appended_ok src last heap.top.low fits high
  refine (runs (xs ++ [x])).fresh (s := s) bound env heap world hold active grown ?_
  simp only [Rep, List.map_cons, List.map_nil, ptr]
  exact result

/-- Appending preserves the old array. A zero stride allows a full-word
count independently of heap size, so its increment is checked explicitly. -/
theorem snoc_sat {a : Ty} {xs : List a.denote} {x : a.denote}
    {p : Ir.Expr} {ws : List Ir.Expr}
    (mp : ⟨.array a, xs, [p]⟩ ∈ Γ) (mx : ⟨a, x, ws⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {P : (Ty.array a).denote → State → Prop}
    {K : (Ty.array a).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (snoc a.size p ws use) g fun code g' => S.Runs Γ g'.scratch code
      (fun st => ∀ v, (BinOp.snoc (a := a)).eval xs x = .ok v → P v st)
      fun st => ((BinOp.snoc (a := a)).eval xs x).bind (K · st) := by
  unfold snoc
  refine needsSpace_sat fun small => ?_
  refine named_sat (pre := []) (post := []) mp below fun e g₁ le₁ below₁ => ?_
  refine namedAll_sat ws (pre := []) (List.mem_cons_of_mem _ mx) below₁ fun ys g₂ le₂ below₂ => ?_
  refine Sat.bind (Sat.freshVar_le fun g₃ le₃ next => Sat.bind ?_)
  let count := Ir.Expr.var g₂.nextVar
  let size := plus (times count (32 * a.size)) 32
  let n := 32 + 32 * a.size * xs.length
  let Γ₂ : Pairs Ty.denote Words := ⟨a, x, ys⟩ :: ⟨.array a, xs, [e]⟩ :: Γ
  let Γ₃ : Pairs Ty.denote Words := ⟨.u256, BitVec.ofNat 256 n, [size]⟩ ::
    ⟨.u256, BitVec.ofNat 256 xs.length, [count]⟩ :: Γ₂
  have rc : Reads g₃.nextVar [count] := Reads.var (by rw [next]; omega)
  have rs := Codec.Reads.plus (Codec.Reads.times rc (32 * a.size)) 32
  have all : Below Γ₃ g₃.nextVar := Below.cons rs (Below.cons rc (below₂.mono le₃.vars))
  let pre (st : State) := xs.length + 1 < 2 ^ 256 ∧ P (xs ++ [x]) st
  refine (named_sat (S := S) (Γ := Γ₃) (σ := .u256) (v := BitVec.ofNat 256 n)
    (P := pre) (R := K (xs ++ [x])) (pre := []) (post := []) List.mem_cons_self all
    (fun bytes g₄ le₄ below₄ => ?_)).mono fun code _ runs => Sat.pure' ?_
  · have le := ((le₁.trans le₂).trans le₃).trans le₄
    have sub : ∀ q ∈ Γ, q ∈ (⟨.u256, BitVec.ofNat 256 n, [bytes]⟩ :: Γ₃) := by
      intro q h
      exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))
    exact copyAppend_sat (p := e) (ws := ys) (count := count) (bytes := bytes) small
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.head _))))
      (.tail _ (.tail _ (.head _))) (.head _) below₄ ((ok.mono le).weaken sub)
  · intro bound s st m env heap world hold active
    have old : Rep S.c s.vars m S.floor (.array a) xs [e] :=
      env _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨q, eq, low, top, high, len, _⟩ := old
    have atP : e.eval S.c s.vars = q := (List.cons.inj eq).1
    have clear := fun cl h => Nat.le_trans (S.cells_le_floor cl h) low
    let w := m.memory.loadWord q.toNat
    let s' := {s with vars := s.vars.set g₂.nextVar w}
    have atC : count.eval S.c s'.vars = BitVec.ofNat 256 xs.length := by
      simp only [count, Ir.Expr.eval, s', w, Ir.Vars.set, ↓reduceIte, ← len, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    have limit : xs.length < 2 ^ 256 := len ▸ w.isLt
    have atSize : size.eval S.c s'.vars = BitVec.ofNat 256 n := by
      have fits : xs.length * (32 * a.size) < 2 ^ 256 := by rw [Nat.mul_comm]; omega
      unfold size n
      rw [Codec.eval_plus, Codec.times_eval _ _ _ _ _ atC
        (by omega) limit fits, ← BitVec.ofNat_add, Nat.mul_comm xs.length, Nat.add_comm]
    have live : Env S.c Γ₃ s'.vars m S.floor := by
      refine ((env.set below₂ (Nat.le_refl _) w).known rfl ?_).known rfl ?_
      · exact atC.trans (wordOf_u256 _).symm
      · exact atSize.trans (wordOf_u256 _).symm
    have run := fun (fits : xs.length + 1 < 2 ^ 256) =>
      runs bound s' st m live heap world ⟨fits, hold _ rfl⟩ active
    simp only [Ir.Code.run, atP, hit_above clear, Bool.false_eq_true, ↓reduceIte]
    split
    · have inc : (plus count 1).eval S.c s'.vars = BitVec.ofNat 256 (xs.length + 1) := by
        rw [Codec.eval_plus, atC, BitVec.ofNat_add]
      change Final _ ((Ir.Code.branch (plus count 1) code
        (.limit .length count (lit 0))).run S.c s' m) _
      rw [Ir.Code.run, inc]
      split
      · next ne =>
        apply run
        apply Classical.byContradiction
        intro h
        have max : xs.length + 1 = 2 ^ 256 := by omega
        rw [max] at ne
        exact ne (by decide)
      · next zero =>
        left
        rw [Ir.Code.run, atC, Ir.Bound.demand, Codec.toNat_lit limit]
        change 2 ^ 256 ≤ xs.length + 1
        apply Nat.le_of_not_gt
        intro fits
        have eq := congrArg BitVec.toNat (Decidable.of_not_not zero)
        rw [Codec.toNat_lit fits] at eq
        simp at eq
    · next nz =>
      have := Nat.le_mul_of_pos_left xs.length (show 0 < 32 * a.size by omega)
      exact run (by omega)

end Omegyu.Compile.Sim.Setting
