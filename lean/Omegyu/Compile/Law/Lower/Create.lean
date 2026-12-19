import Omegyu.Compile.Law.Lower.RawCall

/-!
# Lowering contract creation

The input starts after the length word and excludes ABI padding. Both
creation forms check the size before entering a child frame. The same
continuation receives an address or zero, with the resumed state in
either case.

In isolated copies the unchanged proofs passed. Starting at byte 31,
lowering the limit to 49151, dropping the endowment or passing zero to
the continuation broke `createContract_sat`. Forcing salt zero on CREATE
broke `create_ok`. Discarding the salt on CREATE2 broke `create2_ok`.
-/

namespace Omegyu.Compile.Sim.Setting

open LowerM

variable {S : Setting} {ι : Operand}

/-- Only an input accepted by the size check needs a constructor reply. -/
def CreationPre (S : Setting) (req : CreationRequest) (P : Address → State → Prop)
    (st : State) : Prop :=
  (req.init.length ≤ 49152 → Creates (World S.l S.used S.models) S.ctx S.c.toChildren req st) ∧
    ∀ a after, Stmt.createResult S.ctx st req = .ok (a, after) → P a after

theorem createContract_sat {Γ' Γ'' : Pairs Ty.denote Words} {g g₁ : Lowering} {use : Use}
    {P : Address → State → Prop} {K : Address → State → Except Failure (S.β × State)}
    (ok : S.UseOk (τ := .address) Γ' g use P K)
    (sub' : ∀ p ∈ Γ', p ∈ Γ'') (le₁ : g.Le g₁) (below₁ : Below Γ'' g₁.nextVar)
    (req : CreationRequest) {inputs amounts : List Ir.Expr} {salt : Option Ir.Expr}
    (md : ⟨.bytes, req.init, inputs⟩ ∈ Γ'') (ma : ⟨.u256, req.value, amounts⟩ ∈ Γ'')
    (saltEq : ∀ ρ m, Env S.c Γ'' ρ m S.floor → salt.map (·.eval S.c ρ) = req.salt)
    {pre : State → Prop} (covered : ∀ st, pre st → S.CreationPre req P st) :
    Sat (createContract inputs amounts salt use) g₁ fun code g' =>
      S.Runs Γ'' g'.scratch code pre fun st =>
        (Stmt.createResult S.ctx st req).bind fun r => K r.1 r.2 := by
  unfold createContract
  refine Sat.bind (oneWord_sat fun p hd => ?_)
  refine Sat.bind (oneWord_sat fun sent ha => ?_)
  subst hd ha
  refine Sat.bind (Sat.freshVar_le fun g₂ le₂ _ =>
    Sat.bind (Sat.freshVar_le fun g₃ le₃ next₃ =>
      Sat.bind ((ok [.var g₂.nextVar] g₃ ((le₁.trans le₂).trans le₃)
        (Reads.var (by rw [next₃]; exact Nat.lt_succ_self _))).mono
          fun code _ runs => Sat.pure' ?_)))
  intro bound s st m env heap world hold active
  have ptr : Rep S.c s.vars m S.floor .bytes req.init [p] := env _ md
  obtain ⟨addr, eq, text⟩ := ptr
  have atP : p.eval S.c s.vars = addr := (List.cons.inj eq).1
  have clear := fun cl h => Nat.le_trans (S.cells_le_floor cl h) text.1
  have clear' := fun cl h => Nat.le_trans (clear cl h) (Nat.le_add_right _ 32)
  let w := m.memory.loadWord addr.toNat
  have atP' := Codec.Stable.eval (c := S.c) (below₁ _ md) addr s m g₁.nextVar w
    (Nat.le_refl _) atP
  have offset : ((plus p 32).eval S.c (s.vars.set g₁.nextVar w)).toNat = addr.toNat + 32 := by
    rw [Codec.eval_plus, atP', BitVec.toNat_add, Codec.toNat_lit (by decide)]
    have top := text.2.1
    exact Nat.mod_eq_of_lt (by have := heap.high; omega)
  have size : (Ir.Expr.var g₁.nextVar).eval S.c (s.vars.set g₁.nextVar w) = w := by
    simp [Ir.Expr.eval, Ir.Vars.set]
  have length : w.toNat = req.init.length := by
    have small : req.init.length < 2 ^ 256 := by
      have := text.2.1
      have := heap.high
      omega
    rw [show w = BitVec.ofNat 256 req.init.length from text.2.2.2.1,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have test : (Ir.Expr.bin .gt (.var g₁.nextVar) (lit 49152)).eval S.c
      (s.vars.set g₁.nextVar w) ≠ 0 ↔ req.init.length > 49152 := by
    simp only [Ir.Expr.eval, Ir.Vars.set, ↓reduceIte, lit, Ir.Op2.eval, ofBool_ne_zero,
      decide_eq_true_eq, BitVec.lt_def, length]
    rfl
  have env' := env.set below₁ (Nat.le_refl _) w
  have value : sent.eval S.c (s.vars.set g₁.nextVar w) = req.value := env'.word rfl ma
  simp only [Ir.Code.run, atP, hit_above clear, Bool.false_eq_true, ↓reduceIte]
  by_cases big : req.init.length > 49152
  · rw [ite_eq_left (test.mpr big), run_revertEmpty]
    simp only [big, ↓reduceIte, Stmt.createResult, Except.bind]
    exact .inr rfl
  obtain ⟨agrees, post⟩ := covered st hold
  obtain ⟨word, related⟩ := agrees (Nat.le_of_not_gt big) m world
  let result := S.ctx.oracle.create S.ctx.toEnv req (st.record (.create req))
  have made : Stmt.createResult S.ctx st req = .ok result := by
    simp only [Stmt.createResult, big, ↓reduceIte, result]
  have read : m.memory.read (addr.toNat + 32) req.init.length = ⟨req.init.toArray⟩ := by
    rw [← length]
    exact Text.read text
  rw [ite_eq_right (mt test.mp big), size, length, ite_eq_right big, offset, hit_above clear', value, read,
    saltEq _ _ env', made, word]
  simp only [Bool.false_eq_true, ↓reduceIte, Except.bind]
  refine runs result.1 bound _ _ _ ?_ (heap.machine rfl)
    (related.machine rfl rfl rfl rfl rfl) (post _ _ made) active
  refine Env.machine (m := m) ?_ rfl rfl
  exact (env'.mono sub').fresh (fun p mem => below₁.mono le₂.vars p (sub' p mem)) rfl _

theorem create_ok {Γ : Pairs Ty.denote Words} {xs₁ : Args Ty.denote [.bytes, .u256]}
    {xs₂ : Args Words [.bytes, .u256]} (rel : Args.Related Γ xs₁ xs₂)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.create xs₁) (.create xs₂) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  refine (args_sat rel Γ' sub g _
    (fun vs st => S.CreationPre ⟨vs.2.1, vs.1, none⟩ P st)
    (fun vs st => (Stmt.createResult S.ctx st ⟨vs.2.1, vs.1, none⟩).bind fun r => K r.1 r.2)
    ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
  · intro Γ'' each vs g₁ sub' le₁ below₁ each'
    cases each'
    rename_i inputs _ init md _ rest
    cases rest
    rename_i amounts _ value ma _ rest
    cases rest
    dsimp only
    refine createContract_sat ok sub' le₁ below₁ ⟨value, init, none⟩ md ma
      (salt := none) (fun _ _ _ => rfl) ?_
    exact fun _ h => h.2
  · intro st hold vs hvs
    obtain ⟨init, value, _⟩ := vs
    refine ⟨hold.1 init value hvs, ?_⟩
    intro a after made
    apply hold.2 a after
    rw [Stmt.run, hvs]
    exact made
  · intro st _
    rw [Stmt.run]
    cases xs₁.values S.ctx <;> rfl

theorem create2_ok {Γ : Pairs Ty.denote Words} {xs₁ : Args Ty.denote [.bytes, .u256, .u256]}
    {xs₂ : Args Words [.bytes, .u256, .u256]} (rel : Args.Related Γ xs₁ xs₂)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.create2 xs₁) (.create2 xs₂) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  refine (args_sat rel Γ' sub g _
    (fun vs st => S.CreationPre ⟨vs.2.2.1, vs.1, some vs.2.1⟩ P st)
    (fun vs st => (Stmt.createResult S.ctx st ⟨vs.2.2.1, vs.1, some vs.2.1⟩).bind fun r => K r.1 r.2)
    ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
  · intro Γ'' each vs g₁ sub' le₁ below₁ each'
    cases each'
    rename_i inputs _ init md _ rest
    cases rest
    rename_i salts _ salt ms _ rest
    cases rest
    rename_i amounts _ value ma _ rest
    cases rest
    dsimp only
    refine Sat.bind (oneWord_sat fun x hs => ?_)
    subst hs
    refine createContract_sat ok sub' le₁ below₁ ⟨value, init, some salt⟩ md ma
      (salt := some x) (fun _ _ env => congrArg some (env.word rfl ms)) ?_
    exact fun _ h => h.2
  · intro st hold vs hvs
    obtain ⟨init, salt, value, _⟩ := vs
    refine ⟨hold.1 init salt value hvs, ?_⟩
    intro a after made
    apply hold.2 a after
    rw [Stmt.run, hvs]
    exact made
  · intro st _
    rw [Stmt.run]
    cases xs₁.values S.ctx <;> rfl

end Omegyu.Compile.Sim.Setting
