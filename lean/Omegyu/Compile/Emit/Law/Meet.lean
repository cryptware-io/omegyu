import Omegyu.Compile.Emit.Law.Walk

/-!
# Meeting the jumps to a join point

`meet_spec`: the state `meet` finds at a join point's label describes every
frame a jump to it lands with. Where the jumps leave the same entry, a word
declared before the join point or a label, the state keeps it; the other
words, the heap where the jumps differ and the arguments become new atoms,
valued from the frame. The cells kept are those every jump knows alike.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `meet` does not check that the jumps leave stacks of one height | `meet_spec` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- Whether `agreed` may keep an entry: a word of a node declared before
the join point, or a label. -/
def oldOf (size : Nat) : Entry → Bool
  | .word n => decide (n < size)
  | _ => true

theorem agreed_cons (size : Nat) (recs : List Record) (t : Table) (e : Entry) (es : List Entry)
    (i : Nat) : agreed size recs t (e :: es) i =
      if (oldOf size e && recs.all (·.stack[i]? == some e)) = true then
        ((agreed size recs t es (i + 1)).1, e :: (agreed size recs t es (i + 1)).2)
      else
        ((agreed size recs t.atom.1 es (i + 1)).1,
          .word t.size :: (agreed size recs t.atom.1 es (i + 1)).2) := by
  cases e <;> simp only [agreed, oldOf] <;> split <;> rename_i c <;> simp only [c, ↓reduceIte] <;>
    rfl

theorem exists_off {recs : List Record} {e : Entry} {i : Nat}
    (no : ¬ ∀ r ∈ recs, r.stack[i]? = some e) : ∃ r ∈ recs, r.stack[i]? ≠ some e :=
  Classical.byContradiction fun none => no fun r mem =>
    Classical.byContradiction fun ne => none ⟨r, mem, ne⟩

/-- The entries `agreed` keeps from `es`, at positions from `i` of every
record's stack, stand for the words and labels a record `r` has there, the
new atoms for the words it has. -/
theorem agreed_spec {F : Facts} {size : Nat} {recs : List Record} {r : Record}
    (mem : r ∈ recs) {ν0 ν' : Nat → U256} (agree' : Agree ν0 ν' size) (back : Label) :
    ∀ (es : List Entry) (t : Table) (i : Nat) (ν : Nat → U256), t.Models F ν → t.WF →
      size ≤ t.size → Agree ν0 ν size → r.stack.length = i + es.length →
      (∀ r' ∈ recs, ∀ j (hj : j < es.length), ∃ y, r'.stack[i + j]? = some y ∧
        (y = es[j] ∨ y.isWord = true ∧ es[j].isWord = true)) →
      ∃ ν1, Agree ν ν1 t.size ∧ (agreed size recs t es i).1.Models F ν1 ∧
        (agreed size recs t es i).1.WF ∧ t.size ≤ (agreed size recs t es i).1.size ∧
        (∀ e ∈ (agreed size recs t es i).2, e.Below (agreed size recs t es i).1.size) ∧
        (agreed size recs t es i).2.map (Entry.val ν1 back) =
          (r.stack.drop i).map (Entry.val ν' back)
  | [], t, i, ν, models, wf, _, _, len, _ => by
    have drop : r.stack.drop i = [] := List.drop_eq_nil_of_le (by simp at len; omega)
    refine ⟨ν, Agree.refl ν _, models, wf, Nat.le_refl _, ?_, ?_⟩
    · intro e mem
      simp [agreed] at mem
    · simp [agreed, drop]
  | e :: es, t, i, ν, models, wf, le, agree, len, shape => by
    have hi : i < r.stack.length := by simp at len; omega
    have drop : r.stack.drop i = r.stack[i] :: r.stack.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have shape' : ∀ r' ∈ recs, ∀ j (hj : j < es.length), ∃ y, r'.stack[i + 1 + j]? = some y ∧
        (y = es[j] ∨ y.isWord = true ∧ es[j].isWord = true) := fun r' mem' j hj => by
      obtain ⟨y, get, eq⟩ := shape r' mem' (j + 1) (by simp; omega)
      exact ⟨y, by rw [show i + 1 + j = i + (j + 1) by omega]; exact get, by simpa using eq⟩
    have len' : r.stack.length = i + 1 + es.length := by simp at len; omega
    rw [agreed_cons]
    by_cases keep : (oldOf size e && recs.all (·.stack[i]? == some e)) = true
    · simp only [keep, ↓reduceIte]
      obtain ⟨ν1, agree1, models1, wf1, le1, below1, vals1⟩ :=
        agreed_spec mem agree' back es t (i + 1) ν models wf le agree len' shape'
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at keep
      have at_i : r.stack[i] = e := by
        have := keep.2 r mem
        rw [List.getElem?_eq_getElem hi] at this
        exact Option.some.inj this
      refine ⟨ν1, agree1, models1, wf1, le1, ?_, ?_⟩
      · intro e' mem'
        rcases List.mem_cons.mp mem' with rfl | mem'
        · cases e' with
          | word n =>
            have := keep.1
            simp only [oldOf, decide_eq_true_eq] at this
            simp only [Entry.Below]
            omega
          | _ => trivial
        · exact below1 e' mem'
      · rw [drop, List.map_cons, List.map_cons, vals1, at_i]
        congr 1
        cases e with
        | word n =>
          have := keep.1
          simp only [oldOf, decide_eq_true_eq] at this
          simp only [Entry.val, agree1 n (by omega), agree n this, agree' n this]
        | _ => rfl
    · simp only [keep, Bool.false_eq_true, ↓reduceIte]
      -- The record's entry there is a word.
      have word : ∃ n, r.stack[i] = .word n := by
        obtain ⟨y, get, eq⟩ := shape r mem 0 (by simp)
        simp only [Nat.add_zero, List.getElem?_eq_getElem hi, Option.some.injEq,
          List.getElem_cons_zero] at get eq
        subst get
        rcases eq with same | ⟨wy, _⟩
        · rw [same]
          cases e with
          | word n => exact ⟨n, rfl⟩
          | _ =>
            exfalso
            simp only [oldOf, Bool.true_and, List.all_eq_true, beq_iff_eq] at keep
            obtain ⟨r', mem', ne⟩ := exists_off keep
            obtain ⟨y', get', eq'⟩ := shape r' mem' 0 (by simp)
            simp only [Nat.add_zero, List.getElem_cons_zero] at get' eq'
            rcases eq' with same' | ⟨_, no⟩
            · exact ne (by rw [get', same'])
            · simp [Entry.isWord] at no
        · cases h : r.stack[i] with
          | word n => exact ⟨n, rfl⟩
          | _ => rw [h] at wy; simp [Entry.isWord] at wy
      obtain ⟨n, wordAt⟩ := word
      have st := Table.atom_step models wf (ν' n)
      have le2 : size ≤ t.atom.1.size := by rw [Table.atom_size]; omega
      obtain ⟨ν1, agree1, models1, wf1, le1, below1, vals1⟩ :=
        agreed_spec mem agree' back es t.atom.1 (i + 1) (upd ν t.size (ν' n)) st.models st.wf
          le2 (agree.trans st.agree le) len' shape'
      rw [Table.atom_size] at agree1 le1
      refine ⟨ν1, st.agree.trans agree1 (by omega), models1, wf1, by omega, ?_, ?_⟩
      · intro e' mem'
        rcases List.mem_cons.mp mem' with rfl | mem'
        · simp only [Entry.Below]; omega
        · exact below1 e' mem'
      · rw [drop, List.map_cons, List.map_cons, vals1, wordAt]
        congr 1
        simp only [Entry.val, agree1 t.size (by omega), upd_self]

namespace Setting

/-- The state `meet` finds at a join point's label describes every frame
that a jump to it lands with: the words the jumps leave alike are the
declaration's, the others, the heap where they differ and the arguments new
atoms holding what the frame holds. -/
theorem meet_spec {E : Setting} {D B : Sym} {recs : List Record} {params : List Ir.Var}
    {pc : Nat} (h : meet D recs params pc = .ok B) {r : Record} (mem : r ∈ recs)
    {ν0 : Nat → U256} (models : D.table.Models E.facts ν0) (wf : D.table.WF)
    {vars : Ir.Vars} (varsOk : E.VarsOk D ν0 vars) {back : Label} {hidden : Hidden}
    (floor : hidden.floor ≤ D.floor) {ν' : Nat → U256} {f : Asm.Frame} {m : Ir.Machine}
    (agree' : Agree ν0 ν' D.table.size) (lands : E.Lands back hidden r pc ν' f m) :
    ∃ ν, Agree ν0 ν D.table.size ∧ D.table.size ≤ B.table.size ∧
      E.Rel B ν back hidden f m
        (vars.bind params (argsOf params.length (r.stack.map (Entry.val ν' back)))) := by
  unfold meet at h
  split at h
  · rename_i r0 _
    split at h
    · rename_i lengths
      simp only at h
      split at h
      · rename_i shapes
        simp only [List.all_eq_true, beq_iff_eq] at lengths
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
          beq_iff_eq] at shapes
        have len : r.stack.length = r0.stack.length := lengths r mem
        obtain ⟨⟨long, words⟩, _⟩ := shapes r mem
        generalize hA : agreed D.table.size recs D.table (List.drop params.length r0.stack)
          params.length = A at h
        -- The words under the arguments.
        obtain ⟨ν1, agree1, models1, wf1, le1, below1, vals1⟩ :=
          agreed_spec (F := E.facts) mem agree' back (r0.stack.drop params.length) D.table
            params.length ν0 models wf (Nat.le_refl _) (Agree.refl _ _)
            (by simp only [List.length_drop]; omega) (by
              intro r' mem' j hj
              have len' := lengths r' mem'
              have hj' : params.length + j < r0.stack.length := by simp at hj; omega
              refine ⟨r'.stack[params.length + j], List.getElem?_eq_getElem (by omega), ?_⟩
              have zip := (shapes r' mem').2
                (r'.stack[params.length + j], r0.stack[params.length + j]) (by
                  rw [List.mem_iff_getElem]
                  exact ⟨params.length + j, by simp; omega, by simp⟩)
              simpa using zip)
        rw [hA] at models1 wf1 le1 below1 vals1
        -- The heap: the declaration's node where the jumps agree, else an atom.
        obtain ⟨t2, hN, ν2, hH, agree2, models2, wf2, le2, lt2, val2⟩ : ∃ t2 hN ν2,
            (if (decide (r0.heap < D.table.size) && recs.all fun x => x.heap == r0.heap) = true
              then (A.1, r0.heap) else A.1.atom) = (t2, hN) ∧ Agree ν1 ν2 A.1.size ∧
            t2.Models E.facts ν2 ∧ t2.WF ∧ A.1.size ≤ t2.size ∧ hN < t2.size ∧
            ν2 hN = BitVec.ofNat 256 (m.heap - E.cert.heapBase) := by
          split
          · rename_i keepHeap
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
              at keepHeap
            refine ⟨A.1, r0.heap, ν1, rfl, Agree.refl _ _, models1, wf1, Nat.le_refl _,
              by omega, ?_⟩
            rw [agree1 _ keepHeap.1, ← agree' _ keepHeap.1, ← keepHeap.2 r mem]
            exact lands.heap
          · have st := Table.atom_step models1 wf1 (BitVec.ofNat 256 (m.heap - E.cert.heapBase))
            exact ⟨A.1.atom.1, A.1.atom.2, _, rfl, st.agree, st.models, st.wf, st.grows, st.lt,
              st.value⟩
        rw [hH] at h
        -- The arguments.
        have argsLen : (argsOf params.length (r.stack.map (Entry.val ν' back))).length =
            params.length := by
          simp only [argsOf, List.length_map, List.length_reverse, List.length_take]; omega
        obtain ⟨ν3, agree3, models3, wf3, size3, vals3, idx3⟩ :=
          Table.atoms_step params.length t2 _ argsLen models2 wf2 (F := E.facts)
        generalize hT : t2.atoms params.length = T3 at h
        rw [hT] at models3 wf3 size3 vals3 idx3
        cases h
        have agree23 : Agree ν1 ν3 A.1.size := agree2.trans agree3 le2
        have agree03 : Agree ν0 ν3 D.table.size := agree1.trans agree23 le1
        have grows : D.table.size ≤ T3.1.size := by omega
        have heapLt : hN < T3.1.size := by omega
        have top : ((T3.2.map ν3).map Asm.Val.word).reverse =
            (r.stack.take params.length).map (Entry.val ν' back) := by
          rw [← List.map_reverse, vals3]
          simp only [argsOf, ← List.map_take, List.map_reverse, List.reverse_reverse, List.map_map]
          apply List.map_congr_left
          intro e mem'
          have := words e mem'
          cases e with
          | word n => rfl
          | _ => simp [Entry.isWord] at this
        have keep : A.2.map (Entry.val ν3 back) = A.2.map (Entry.val ν1 back) :=
          List.map_congr_left fun e mem' => by
            cases e with
            | word n =>
              have := below1 (.word n) mem'
              simp only [Entry.Below] at this
              simp only [Entry.val, agree23 n this]
            | _ => rfl
        have rel : E.Rel
            { table := T3.1, stack := T3.2.reverse.map Entry.word ++ A.2
              cells := r0.cells.filter fun x =>
                decide (x.2 < D.table.size) && recs.all fun y => y.cells.lookup x.1 == some x.2
              counter := hN, heap := hN, vars := D.vars, pc := pc, floor := D.floor }
            ν3 back hidden f m vars :=
          { models := models3
            wf := wf3
            base := lands.base
            pc := lands.pc
            stack := by
              rw [lands.stack, List.map_append, List.map_map, List.map_reverse,
                show Entry.val ν3 back ∘ Entry.word = Asm.Val.word ∘ ν3 from rfl,
                ← List.map_map, top, keep, vals1, ← List.map_append, List.take_append_drop]
            floor := floor
            under := lands.under
            below := by
              intro e mem'
              rcases List.mem_append.mp mem' with mem' | mem'
              · simp only [List.mem_map, List.mem_reverse] at mem'
                obtain ⟨a, amem, rfl⟩ := mem'
                have := idx3 a amem
                simp only [Entry.Below]
                omega
              · have := below1 e mem'
                cases e <;> simp only [Entry.Below] at * <;> first | trivial | omega
            vars := fun v n get => by
              obtain ⟨lt, value⟩ := varsOk v n get
              exact ⟨Nat.lt_of_lt_of_le lt grows, value.trans (agree03 n lt).symm⟩
            counterBelow := heapLt
            counter := by
              rw [lands.counter, lands.heap]
              show _ = ν3 hN
              rw [agree3 hN lt2, val2]
            heapBelow := heapLt
            heap := by
              show ν3 hN = _
              rw [agree3 hN lt2, val2]
            cells := fun o n mem' => by
              obtain ⟨mem', keep⟩ := List.mem_filter.mp mem'
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
                at keep
              obtain ⟨cell, held⟩ := lands.cells o n (lookup_mem (keep.2 r mem))
              refine ⟨cell, Nat.lt_of_lt_of_le keep.1 grows, ?_⟩
              rw [held, agree03 n keep.1, agree' n keep.1] }
        refine ⟨ν3, agree03, grows, rel.revars rfl ?_⟩
        have := VarsOk.bindAll (E := E) params T3.2 rel.vars
          (fun a mem' => by have := idx3 a mem'; show a < T3.1.size; omega)
          (by have := congrArg List.length vals3; rw [List.length_map] at this; rw [this, argsLen])
        rwa [vals3] at this
      · cases h
    · cases h
  · cases h

end Setting

end Omegyu.Compile.Emit.Check
