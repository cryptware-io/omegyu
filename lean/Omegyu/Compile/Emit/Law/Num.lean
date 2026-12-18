import Omegyu.Compile.Emit.Law.Internal

/-!
# The nodes of expressions

`num_sound`: the node that `num` gives an expression holds, under words
that extend the table's, the expression's value in intermediate code, as
long as the variables' nodes hold the variables' values (`VarsOk`).
`nums_sound` is the same for a list of expressions.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `num` exchanges the operands of a binary operation | `num_sound` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

namespace Setting

/-- The variables' nodes: in the table, holding the variables' values. -/
def VarsOk (_E : Setting) (S : Sym) (ν : Nat → U256) (vars : Ir.Vars) : Prop :=
  ∀ v n, S.vars.get? v = some n → n < S.table.size ∧ vars v = ν n

/-- The node of an expression holds its value. -/
theorem num_sound {E : Setting} (ok : E.Ok) {vars : Ir.Vars} :
    ∀ (e : Ir.Expr) {S S' : Sym} {n : Nat}, num E.prog.cert.runtimeSize S e = .ok (S', n) →
    ∀ {ν : Nat → U256}, S.table.Models E.facts ν → S.table.WF → E.VarsOk S ν vars →
    ∃ ν' t, S' = { S with table := t } ∧ Table.Ext E.facts S.table ν t ν' ∧ n < t.size ∧
      ν' n = e.eval E.c vars
  | .lit w, S, S', n, h, ν, models, wf, _ => by
    cases h
    obtain ⟨ν', st⟩ := Table.lit_step models wf (F := E.facts) w
    exact ⟨ν', _, rfl, st.ext, st.lt, st.value⟩
  | .var v, S, S', n, h, ν, models, wf, varsOk => by
    simp only [num] at h
    split at h
    next k get =>
      cases h
      obtain ⟨lt, value⟩ := varsOk v _ get
      exact ⟨ν, S.table, rfl, Table.Ext.refl models wf, lt, value.symm⟩
    next => cases h
  | .env e, S, S', n, h, ν, models, wf, _ => by
    by_cases end' : e = .codeEnd
    · subst end'
      cases h
      obtain ⟨ν', st⟩ := Table.add_step (n := .codeEnd E.prog.cert.runtimeSize) models wf
        (by simp [Node.args]) rfl
      refine ⟨ν', _, rfl, st.ext, st.lt, st.value.trans ?_⟩
      simp only [Ir.Expr.eval, Ir.Env.eval, ok.facts.codeEnd]
      rfl
    · have h' : num E.prog.cert.runtimeSize S (.env e) = pure (S.op (envOp e) []) := by
        cases e <;> first | exact absurd rfl end' | rfl
      rw [h'] at h
      cases h
      obtain ⟨ν', st⟩ := Table.op_step (args := []) models wf (fun _ mem => by cases mem)
        (compute_env ok.facts end')
      exact ⟨ν', _, rfl, st.ext, st.lt, st.value⟩
  | .input o x, S, S', n, h, ν, models, wf, varsOk => by
    rw [num] at h
    obtain ⟨⟨S1, a⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok x hx models wf varsOk
    cases h
    obtain ⟨ν', st⟩ := Table.op_step (args := [a]) ext1.models ext1.wf (by simpa using lt1)
      (by simp only [List.map, val1]; exact compute_input ok.facts o _)
    exact ⟨ν', _, rfl, ext1.trans st.ext, st.lt, st.value⟩
  | .un o x, S, S', n, h, ν, models, wf, varsOk => by
    rw [num] at h
    obtain ⟨⟨S1, a⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok x hx models wf varsOk
    cases h
    obtain ⟨ν', st⟩ := Table.op_step (args := [a]) ext1.models ext1.wf (by simpa using lt1)
      (by simp only [List.map, val1]; exact compute_op1 _ _ o _)
    exact ⟨ν', _, rfl, ext1.trans st.ext, st.lt, st.value⟩
  | .bin o x y, S, S', n, h, ν, models, wf, varsOk => by
    rw [num] at h
    obtain ⟨⟨S1, a⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨⟨S2, b⟩, hy, h⟩ := bind_eq_ok h
    obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok x hx models wf varsOk
    have varsOk1 : E.VarsOk { S with table := t1 } ν1 vars := fun v k get => by
      obtain ⟨lt, value⟩ := varsOk v k get
      exact ⟨Nat.lt_of_lt_of_le lt ext1.grows, value.trans (ext1.value lt).symm⟩
    obtain ⟨ν2, t2, rfl, ext2, lt2, val2⟩ := num_sound ok y hy ext1.models ext1.wf varsOk1
    cases h
    have a2 : ν2 a = ν1 a := ext2.value lt1
    obtain ⟨ν', st⟩ := Table.op_step (args := [a, b]) ext2.models ext2.wf
      (by intro c mem; simp at mem; rcases mem with rfl | rfl
          · exact Nat.lt_of_lt_of_le lt1 ext2.grows
          · exact lt2)
      (by simp only [List.map, a2, val1, val2]; exact compute_op2 _ _ o _ _)
    exact ⟨ν', _, rfl, ext1.trans (ext2.trans st.ext), st.lt, st.value⟩
  | .tern o x y z, S, S', n, h, ν, models, wf, varsOk => by
    rw [num] at h
    obtain ⟨⟨S1, a⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨⟨S2, b⟩, hy, h⟩ := bind_eq_ok h
    obtain ⟨⟨S3, d⟩, hz, h⟩ := bind_eq_ok h
    obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok x hx models wf varsOk
    have varsOk1 : E.VarsOk { S with table := t1 } ν1 vars := fun v k get => by
      obtain ⟨lt, value⟩ := varsOk v k get
      exact ⟨Nat.lt_of_lt_of_le lt ext1.grows, value.trans (ext1.value lt).symm⟩
    obtain ⟨ν2, t2, rfl, ext2, lt2, val2⟩ := num_sound ok y hy ext1.models ext1.wf varsOk1
    have varsOk2 : E.VarsOk { S with table := t2 } ν2 vars := fun v k get => by
      obtain ⟨lt, value⟩ := varsOk1 v k get
      exact ⟨Nat.lt_of_lt_of_le lt ext2.grows, value.trans (ext2.value lt).symm⟩
    obtain ⟨ν3, t3, rfl, ext3, lt3, val3⟩ := num_sound ok z hz ext2.models ext2.wf varsOk2
    cases h
    have a3 : ν3 a = ν1 a := (ext3.value (Nat.lt_of_lt_of_le lt1 ext2.grows)).trans
      (ext2.value lt1)
    have b3 : ν3 b = ν2 b := ext3.value lt2
    obtain ⟨ν', st⟩ := Table.op_step (args := [a, b, d]) ext3.models ext3.wf
      (by intro c mem; simp at mem; rcases mem with rfl | rfl | rfl
          · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le lt1 ext2.grows) ext3.grows
          · exact Nat.lt_of_lt_of_le lt2 ext3.grows
          · exact lt3)
      (by simp only [List.map, a3, b3, val1, val2, val3]; exact compute_op3 _ _ o _ _ _)
    exact ⟨ν', _, rfl, ext1.trans (ext2.trans (ext3.trans st.ext)), st.lt, st.value⟩

theorem VarsOk.retable {E : Setting} {S : Sym} {ν ν' : Nat → U256} {vars : Ir.Vars} {t : Table}
    (ok : E.VarsOk S ν vars) (ext : Table.Ext E.facts S.table ν t ν') :
    E.VarsOk { S with table := t } ν' vars := fun v k get => by
  obtain ⟨lt, value⟩ := ok v k get
  exact ⟨Nat.lt_of_lt_of_le lt ext.grows, value.trans (ext.value lt).symm⟩

/-- The nodes of expressions hold their values. -/
theorem nums_sound {E : Setting} (ok : E.Ok) {vars : Ir.Vars} :
    ∀ (es : List Ir.Expr) {S S' : Sym} {ns : List Nat},
    nums E.prog.cert.runtimeSize S es = .ok (S', ns) →
    ∀ {ν : Nat → U256}, S.table.Models E.facts ν → S.table.WF → E.VarsOk S ν vars →
    ∃ ν' t, S' = { S with table := t } ∧ Table.Ext E.facts S.table ν t ν' ∧
      (∀ n ∈ ns, n < t.size) ∧ ns.map ν' = es.map (·.eval E.c vars)
  | [], S, S', ns, h, ν, models, wf, _ => by
    cases h
    exact ⟨ν, S.table, rfl, Table.Ext.refl models wf, (fun _ mem => by cases mem), rfl⟩
  | e :: es, S, S', ns, h, ν, models, wf, varsOk => by
    rw [nums] at h
    obtain ⟨⟨S1, a⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨⟨S2, as⟩, hes, h⟩ := bind_eq_ok h
    cases h
    obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok e he models wf varsOk
    obtain ⟨ν2, t2, rfl, ext2, lt2, val2⟩ :=
      nums_sound ok es hes ext1.models ext1.wf (varsOk.retable ext1)
    refine ⟨ν2, t2, rfl, ext1.trans ext2, ?_, ?_⟩
    · intro n mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.lt_of_lt_of_le lt1 ext2.grows
      · exact lt2 n mem
    · simp only [List.map_cons, ext2.value lt1, val1, val2]

end Setting

end Omegyu.Compile.Emit.Check
