import Omegyu.Compile.Emit.Law.Effect

/-!
# Effects: what other accounts hold

`walk_extcodesize` and `walk_balance` prove `WalkOk` for reads of the size
of an account's code and of the ether it holds: the word read is the one
the machine of intermediate code holds, which `Mirrors` relates to the
world.  A balance of the contract's own address may be read with
`SELFBALANCE`.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `extcodesize` is checked as `BALANCE` | `walk_extcodesize_inv` |
| `SELFBALANCE` is accepted for any address | `walk_balance_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem walk_extcodesize_inv {p : Prog} {ctx : Ctx} {v : Ir.Var} {account : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.extcodesize v account rest) S = .ok recs) :
    ∃ S1 a S2 n, num p.cert.runtimeSize S account = .ok (S1, a) ∧
      effectResult p S1 .extcodesize [a] = .ok (S2, n) ∧
      walk p ctx rest (S2.bind v n) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, a⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨⟨S2, n⟩, hn, h⟩ := bind_eq_ok h
  exact ⟨S1, a, S2, n, ha, hn, h⟩

theorem walk_balance_inv {p : Prog} {ctx : Ctx} {v : Ir.Var} {account : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.balance v account rest) S = .ok recs) :
    ∃ S1 a S2 S3 n, num p.cert.runtimeSize S account = .ok (S1, a) ∧
      advance p false p.fuel (S1.op .address []).1 = .ok S2 ∧
      (a = (S1.op .address []).2 ∧ p.atoms[S2.pc]? = some (.op .selfbalance) ∧
          effectResult p S2 .selfbalance [] = .ok (S3, n) ∨
        effectResult p S2 .balance [a] = .ok (S3, n)) ∧
      walk p ctx rest (S3.bind v n) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, a⟩, ha, h⟩ := bind_eq_ok h
  simp only at h
  generalize hq : S1.op Op.address [] = q at h
  obtain ⟨S1', self⟩ := q
  simp only at h
  obtain ⟨S2, hadv, h⟩ := bind_eq_ok h
  by_cases c : (a == self && p.atoms[S2.pc]? == some (.op .selfbalance)) = true
  · simp only [c, ↓reduceIte] at h
    obtain ⟨⟨S3, n⟩, hn, h⟩ := bind_eq_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    exact ⟨S1, a, S2, S3, n, ha, by rw [hq]; exact hadv,
      .inl ⟨by rw [hq]; exact c.1, c.2, hn⟩, h⟩
  · simp only [c, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨S3, n⟩, hn, h⟩ := bind_eq_ok h
    exact ⟨S1, a, S2, S3, n, ha, by rw [hq]; exact hadv, .inr hn, h⟩

theorem extcodesize_plan (msg : Message) (block : Block) (s : Scene) (a : U256) :
    Op.extcodesize.plan msg block s [a] =
      .reach [] fun _ =>
        .next [BitVec.ofNat 256 (s.world.account (Address.ofWord a)).code.size] s := rfl

theorem balance_plan (msg : Message) (block : Block) (s : Scene) (a : U256) :
    Op.balance.plan msg block s [a] =
      .reach [] fun _ => .next [(s.world.account (Address.ofWord a)).balance] s := rfl

theorem selfbalance_plan (msg : Message) (block : Block) (s : Scene) :
    Op.selfbalance.plan msg block s [] =
      .reach [] fun _ => .next [(s.world.account msg.self).balance] s := rfl

/-- An address read back from its word. -/
theorem setWidth_toWord (a : Address) : (Address.toWord a).setWidth 160 = a := by
  simp [Address.toWord]

namespace Setting

/-- After a word read and bound to a variable, the code runs on as the
machine of intermediate code with the variable set to the word. -/
theorem read_tail {E : Setting} {ctx : Ctx} {rest : Ir.Code} {v : Ir.Var} {S S3 : Sym}
    {rest3 : List Entry} {recs : List Record}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    (hw : walk E.prog ctx rest (({ S3 with
      table := S3.table.atom.1, stack := .word S3.table.size :: rest3, pc := S3.pc + 1 } : Sym).bind
        v S3.table.size) = .ok recs)
    {ν ν3 : Nat → U256} {back : Label} {hidden : Hidden} {f f4 : Asm.Frame} {m : Ir.Machine}
    {s : Ir.Scope} {T : Obligations} {x : U256} (reach : E.Reaches f f4)
    (rel : E.Rel { S3 with
      table := S3.table.atom.1, stack := .word S3.table.size :: rest3, pc := S3.pc + 1 }
        (upd ν3 S3.table.size x) back hidden f4 m s.vars)
    (agree : Agree ν ν3 S.table.size) (le : S.table.size ≤ S3.table.size)
    (sc : E.Scoped ctx s T ν S.table.size back hidden)
    (recOk : ∀ r ∈ recs, E.RecOk back hidden T ν S.table.size r) :
    E.Sim f (rest.run E.c { s with vars := s.vars.set v x } m) := by
  have lt : S3.table.size < S3.table.atom.1.size := by rw [Table.atom_size]; omega
  have rel' := rel.revars
    (S' := ({ S3 with
              table := S3.table.atom.1, stack := .word S3.table.size :: rest3
              pc := S3.pc + 1 } : Sym).bind v S3.table.size)
    (vars' := s.vars.set v x) rfl (by
      have := VarsOk.bind (E := E) (v := v) rel.vars lt
      rwa [upd_self] at this)
  have agree' : Agree ν (upd ν3 S3.table.size x) S.table.size :=
    agree.trans (agree_upd ν3 x (Nat.le_refl _)) le
  have le' : S.table.size ≤ S3.table.atom.1.size := by rw [Table.atom_size]; omega
  exact (ih _ _ hw).apply reach rel' agree' le' (sc.revars _) recOk

/-- A read of the size of an account's code. -/
theorem walk_extcodesize {E : Setting} (ok : E.Ok) {ctx : Ctx} {v : Ir.Var}
    {account : Ir.Expr} {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.extcodesize v account rest) S = .ok recs) :
    E.WalkOk ctx (.extcodesize v account rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, a, S2, n, ha, hn, hw⟩ := walk_extcodesize_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok account ha rel.models rel.wf rel.vars
  obtain ⟨S2', e, rfl, rfl⟩ := effectResult_inv hn
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, vars3, heap3, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok e (rel.retable ext1)
  have aval : ν3 a = account.eval E.c s.vars := (ext3.value lt1).trans val1
  let x : U256 := BitVec.ofNat 256 (m.codeSize ((account.eval E.c s.vars).setWidth 160))
  have plan := extcodesize_plan f3.msg f3.block f3.toScene (ν3 a)
  rw [show BitVec.ofNat 256 (f3.toScene.world.account (Address.ofWord (ν3 a))).code.size = x by
    rw [aval, Mirrors.code rel3.base.world]; rfl] at plan
  obtain ⟨f4, step, rel4⟩ := rel3.result atom3 rfl stack3 args3 plan
  exact read_tail ih hw (r3.trans (Reaches.step step)) rel4
    (ext1.agree.trans ext3.agree ext1.grows) (Nat.le_trans ext1.grows ext3.grows) sc recOk

/-- A read of the ether an account holds, of the contract's own with
`SELFBALANCE` when the walk knows the address is its own. -/
theorem walk_balance {E : Setting} (ok : E.Ok) {ctx : Ctx} {v : Ir.Var} {account : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record} (h : walk E.prog ctx (.balance v account rest) S = .ok recs) :
    E.WalkOk ctx (.balance v account rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, a, S2, S3, n, ha, hadv, hn, hw⟩ := walk_balance_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok account ha rel.models rel.wf rel.vars
  obtain ⟨ν2, st⟩ := Table.op_step (o := .address) (args := []) (v := Address.toWord E.msg.self)
    ext1.models ext1.wf (by simp) rfl
  obtain ⟨ν3, f3, r3, rel3, ext3, _, _⟩ :=
    advance_sound ok false _ hadv ((rel.retable ext1).retable st.ext)
  have aval : ν3 a = account.eval E.c s.vars :=
    (ext3.value (Nat.lt_of_lt_of_le lt1 st.grows)).trans ((st.agree a lt1).trans val1)
  have lt3 : a < S2.table.size :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le lt1 st.grows) ext3.grows
  let x : U256 := m.holds E.c.address ((account.eval E.c s.vars).setWidth 160)
  have self : E.c.address = E.msg.self := ok.facts.address
  -- Either read leaves the word the world holds, which the machine holds.
  have reads : ∃ (S4 : Sym) (rest4 : List Entry) (ν4 : Nat → U256) (f4 : Asm.Frame),
      E.Reaches f3 f4 ∧ Table.Ext E.facts S2.table ν3 S4.table ν4 ∧
      S3 = { S4 with
        table := S4.table.atom.1, stack := .word S4.table.size :: rest4, pc := S4.pc + 1 } ∧
      n = S4.table.size ∧
      E.Rel { S4 with
        table := S4.table.atom.1, stack := .word S4.table.size :: rest4, pc := S4.pc + 1 }
        (upd ν4 S4.table.size x) back hidden f4 m s.vars := by
    rcases hn with ⟨same, _, hn⟩ | hn
    · obtain ⟨S2', e, rfl, rfl⟩ := effectResult_inv hn
      obtain ⟨S4, rest4, ν4, f4, r4, rel4, ext4, _, _, atom4, stack4, _, rfl, args4⟩ :=
        effect_sound (xs := []) ok e rel3
      have plan := selfbalance_plan f4.msg f4.block f4.toScene
      have own : account.eval E.c s.vars = Address.toWord E.msg.self := by
        rw [← aval, same]
        exact (ext3.value st.lt).trans st.value
      rw [show (f4.toScene.world.account f4.msg.self).balance = x by
        rw [rel4.base.msg, Mirrors.balance rel4.base.world]
        simp only [x, own, self, setWidth_toWord]] at plan
      obtain ⟨f5, step, rel5⟩ := rel4.result atom4 rfl stack4 args4 plan
      exact ⟨S4, rest4, ν4, f5, r4.trans (Reaches.step step), ext4, rfl, rfl, rel5⟩
    · obtain ⟨S2', e, rfl, rfl⟩ := effectResult_inv hn
      obtain ⟨S4, rest4, ν4, f4, r4, rel4, ext4, _, _, atom4, stack4, _, rfl, args4⟩ :=
        effect_sound ok e rel3
      have plan := balance_plan f4.msg f4.block f4.toScene (ν4 a)
      rw [show (f4.toScene.world.account (Address.ofWord (ν4 a))).balance = x by
        rw [Mirrors.balance rel4.base.world, ext4.value lt3, aval]
        simp only [x, self]
        rfl] at plan
      obtain ⟨f5, step, rel5⟩ := rel4.result atom4 rfl stack4 args4 plan
      exact ⟨S4, rest4, ν4, f5, r4.trans (Reaches.step step), ext4, rfl, rfl, rel5⟩
  obtain ⟨S4, rest4, ν4, f4, r4, ext4, rfl, rfl, rel4⟩ := reads
  have agree : Agree ν ν4 S.table.size :=
    ((ext1.agree.trans st.agree ext1.grows).trans ext3.agree
      (Nat.le_trans ext1.grows st.grows)).trans ext4.agree
      (Nat.le_trans ext1.grows (Nat.le_trans st.grows ext3.grows))
  have le : S.table.size ≤ S4.table.size :=
    Nat.le_trans ext1.grows (Nat.le_trans st.grows (Nat.le_trans ext3.grows ext4.grows))
  exact read_tail ih hw (r3.trans r4) rel4 agree le sc recOk

end Setting

end Omegyu.Compile.Emit.Check
