import Omegyu.Compile.Emit.Law.Bytes

/-!
# Allocation

`walk_alloc` proves `WalkOk` for `alloc`, which runs no instruction: the walk
binds the variable to `heapBase` past the counter's word and counts the size
rounded up to words, `(size + 31) & ~31`, as the heap's new distance from
`heapBase`.  `round_word` shows that the rounding of words is the rounding of
numbers that intermediate code performs, so the node of the variable holds
where the allocation starts and the counter stays the distance of the heap.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13. The replay on 2026-12-14 failed at the node comparison
in both cases, with the unchanged control passing.

| Mutation | Rejected at |
|---|---|
| the size is rounded with `63` | `walk_alloc_inv` |
| the address is the heap without `heapBase` | `walk_alloc_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem round_toNat (y : U256) : ((~~~(31 : U256)) &&& y).toNat = y.toNat / 32 * 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_not]
  have lt := y.isLt
  have mask : 2 ^ 256 - 1 - (31 : U256).toNat = (2 ^ 251 - 1) <<< 5 := by
    rw [Nat.shiftLeft_eq]; rfl
  have round : y.toNat / 32 * 32 = y.toNat >>> 5 <<< 5 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [mask, round]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases five : 5 ≤ i
  · by_cases top : i < 256
    · simp [five, show i - 5 < 251 by omega, Nat.add_sub_cancel' five]
    · have : y.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [five, show ¬ i - 5 < 251 by omega, Nat.add_sub_cancel' five, this]
  · simp [five]

/-- A size rounded up to words on words, as on numbers: `2 ^ 256` is a
multiple of 32. -/
theorem round_word (x : U256) :
    (~~~(31 : U256)) &&& (31 + x) = BitVec.ofNat 256 ((x.toNat + 31) / 32 * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [round_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, show (31 : U256).toNat = 31 from rfl]
  have lt := x.isLt
  omega

/-- The walk's state after `alloc v` of the size at node `n`, as `walk`
builds it. -/
def allocated (p : Prog) (S : Sym) (v : Ir.Var) (n : Nat) : Sym :=
  let (S, base) := S.lit (BitVec.ofNat 256 p.cert.heapBase)
  let (S, address) := S.op .add [S.heap, base]
  let (S, w) := S.lit 31
  let (S, sum) := S.op .add [w, n]
  let (S, mask) := S.op .not [w]
  let (S, rounded) := S.op .and [mask, sum]
  let (S, heap) := S.op .add [S.heap, rounded]
  { S.bind v address with heap }

theorem walk_alloc_inv {p : Prog} {ctx : Ctx} {v : Ir.Var} {size : Ir.Expr} {rest : Ir.Code}
    {S : Sym} {recs : List Record} (h : walk p ctx (.alloc v size rest) S = .ok recs) :
    ∃ S1 n, num p.cert.runtimeSize S size = .ok (S1, n) ∧
      walk p ctx rest (allocated p S1 v n) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, n⟩, hn, h⟩ := bind_eq_ok h
  refine ⟨S1, n, hn, ?_⟩
  unfold allocated
  dsimp only at h ⊢
  -- Compare the nodes before unfolding the symbolic table operations.
  with_reducible exact h

theorem pair_below {a b k : Nat} (ha : a < k) (hb : b < k) : ∀ x ∈ [a, b], x < k := by
  intro x mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> assumption

namespace Setting

/-- The heap grown by `r` bytes, its distance from `heapBase` at `heap`. -/
theorem Rel.allocate {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label} {hidden : Hidden}
    {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars} (rel : E.Rel S ν back hidden f m vars)
    {heap r : Nat} (lt : heap < S.table.size)
    (value : ν heap = BitVec.ofNat 256 (m.heap + r - E.cert.heapBase)) :
    E.Rel { S with heap } ν back hidden f { m with heap := m.heap + r } vars :=
  { rel with
    base :=
      { rel.base with
        heap := Nat.le_trans rel.base.heap (Nat.le_add_right _ _)
        world := Mirrors.remachine rel.base.world rfl rfl rfl rfl rfl }
    heapBelow := lt
    heap := value }

/-- An allocation: the variable holds where the heap of the machine of
intermediate code ends, and the heap grows by the size rounded up to words. -/
theorem walk_alloc {E : Setting} (ok : E.Ok) {ctx : Ctx} {v : Ir.Var} {size : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record} (h : walk E.prog ctx (.alloc v size rest) S = .ok recs) :
    E.WalkOk ctx (.alloc v size rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, n, hn, hw⟩ := walk_alloc_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok size hn rel.models rel.wf rel.vars
  have hb1 : S.heap < t1.size := Nat.lt_of_lt_of_le rel.heapBelow ext1.grows
  simp only [allocated, Sym.lit_split, Sym.op_split, Sym.bind] at hw
  -- The nodes `walk` adds, in order, under names.
  obtain ⟨t2, base, e2, ν2, st2⟩ :=
    Table.lit_named ext1.models ext1.wf (F := E.facts) (BitVec.ofNat 256 E.prog.cert.heapBase)
  simp only [e2] at hw
  obtain ⟨t3, address, e3, ν3, st3⟩ := Table.op_named .add [S.heap, base]
    (v := ν2 S.heap + ν2 base) st2.models st2.wf
    (pair_below (Nat.lt_of_lt_of_le hb1 st2.grows) st2.lt) (compute_add _ _ _ _)
  simp only [e3] at hw
  obtain ⟨t4, w, e4, ν4, st4⟩ := Table.lit_named st3.models st3.wf (F := E.facts) 31
  simp only [e4] at hw
  have n4 : n < t4.size :=
    Nat.lt_of_lt_of_le lt1 (Nat.le_trans st2.grows (Nat.le_trans st3.grows st4.grows))
  obtain ⟨t5, sum, e5, ν5, st5⟩ := Table.op_named .add [w, n] (v := ν4 w + ν4 n) st4.models
    st4.wf (pair_below st4.lt n4) (compute_add _ _ _ _)
  simp only [e5] at hw
  obtain ⟨t6, mask, e6, ν6, st6⟩ := Table.op_named .not [w] (v := ~~~(ν5 w)) st5.models st5.wf
    (by
      intro x mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      exact Nat.lt_of_lt_of_le st4.lt st5.grows)
    rfl
  simp only [e6] at hw
  obtain ⟨t7, rounded, e7, ν7, st7⟩ := Table.op_named .and [mask, sum]
    (v := ν6 mask &&& ν6 sum) st6.models st6.wf
    (pair_below st6.lt (Nat.lt_of_lt_of_le st5.lt st6.grows)) rfl
  simp only [e7] at hw
  have heap7 : S.heap < t7.size :=
    Nat.lt_of_lt_of_le hb1 (Nat.le_trans st2.grows (Nat.le_trans st3.grows
      (Nat.le_trans st4.grows (Nat.le_trans st5.grows (Nat.le_trans st6.grows st7.grows)))))
  obtain ⟨t8, heap, e8, ν8, st8⟩ := Table.op_named .add [S.heap, rounded]
    (v := ν7 S.heap + ν7 rounded) st7.models st7.wf (pair_below heap7 st7.lt)
    (compute_add _ _ _ _)
  simp only [e8] at hw
  -- The words of the nodes.
  have ext48 : Table.Ext E.facts t4 ν4 t8 ν8 :=
    st5.ext.trans (st6.ext.trans (st7.ext.trans st8.ext))
  have ext : Table.Ext E.facts S.table ν t8 ν8 :=
    ext1.trans (st2.ext.trans (st3.ext.trans (st4.ext.trans ext48)))
  have heapν : ∀ {t' : Table} {ν' : Nat → U256}, Table.Ext E.facts S.table ν t' ν' →
      ν' S.heap = BitVec.ofNat 256 (m.heap - E.cert.heapBase) :=
    fun e => (e.value rel.heapBelow).trans rel.heap
  have room := rel.base.heap
  let r := ((size.eval E.c s.vars).toNat + 31) / 32 * 32
  have atAddress : ν8 address = BitVec.ofNat 256 m.heap := by
    rw [(st4.ext.trans ext48).value st3.lt, st3.value, st2.value, prog_cert,
      heapν (ext1.trans st2.ext), BitVec.ofNat_add_ofNat, Nat.sub_add_cancel room]
  have atHeap : ν8 heap = BitVec.ofNat 256 (m.heap + r - E.cert.heapBase) := by
    have w5 : ν5 w = 31 := (st5.agree w st4.lt).trans st4.value
    have n4 : ν4 n = size.eval E.c s.vars :=
      ((st2.ext.trans (st3.ext.trans st4.ext)).value lt1).trans val1
    have sum6 : ν6 sum = 31 + size.eval E.c s.vars := by
      rw [st6.agree sum st5.lt, st5.value, st4.value, n4]
    have rounded7 : ν7 rounded = BitVec.ofNat 256 r := by
      rw [st7.value, st6.value, w5, sum6, round_word]
    rw [st8.value, rounded7,
      heapν (ext1.trans (st2.ext.trans (st3.ext.trans (st4.ext.trans
        (st5.ext.trans (st6.ext.trans st7.ext)))))),
      BitVec.ofNat_add_ofNat]
    congr 1
    omega
  -- The relation after the allocation.
  have rel8 := Rel.allocate (rel.retable ext) (heap := heap) st8.lt atHeap
  have vars8 : E.VarsOk { S with table := t8, heap } ν8 s.vars := rel8.vars
  have bound := vars8.bind (v := v) (n := address)
    (Nat.lt_of_lt_of_le st3.lt (Nat.le_trans st4.grows ext48.grows))
  rw [atAddress] at bound
  have rel9 := Rel.revars (S' := { S with table := t8, vars := S.vars.insert v address, heap })
    rel8 rfl bound
  have run : (Ir.Code.alloc v size rest).run E.c s m =
      rest.run E.c { s with vars := s.vars.set v (BitVec.ofNat 256 m.heap) }
        { m with heap := m.heap + r } := rfl
  rw [run]
  exact (ih _ _ hw).apply (Reaches.refl E f) rel9 ext.agree ext.grows (sc.revars _) recOk

end Setting

end Omegyu.Compile.Emit.Check
