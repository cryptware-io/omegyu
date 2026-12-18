import Omegyu.Compile.Codec
import Omegyu.Compile.Law.Lower.Core
import Omegyu.Compile.Law.Signed.Word
import Omegyu.Logic.Abi

/-!
# What the laws of the ABI codec are stated with

`Does c code pre post`: every run of `code` from a scope and a machine
where `pre` holds ends as `post` says.  A codec function builds code in
continuation style; its law takes what the code its continuation builds
does from where the facts it is given hold, and gives what the whole code
does.  `post g'`, the end of the whole run, is the same throughout, given
the lowering state `g'` the whole code ends lowering in: the continuation
is lowered last, so it is the state the continuation's code ends in (a
caller's law may depend on it, as `Setting.Runs` does on the scratch
memory).  A revert without data satisfies `post` only when the source
refuses the data, so a law takes that as the premise of the case that
reverts.

`Stable n pre`: `pre` survives setting a variable from `n` on, as naming
a fresh variable does.  The evaluation lemmas below say what the
expressions the codec computes offsets with evaluate to.
-/

namespace Omegyu.Compile.Codec

open LowerM

/-- Every run of code from a scope and a machine where `pre` holds ends as
`post` says. -/
def Does (c : Ir.Context) (code : Ir.Code) (pre : Ir.Scope → Ir.Machine → Prop)
    (post : Ir.Outcome → Prop) : Prop :=
  ∀ s m, pre s m → post (code.run c s m)

/-- A property of scopes and machines that setting a variable from `n` on
keeps. -/
def Stable (n : Nat) (pre : Ir.Scope → Ir.Machine → Prop) : Prop :=
  ∀ s m v w, n ≤ v → pre s m → pre { s with vars := s.vars.set v w } m

theorem Does.weaken {c : Ir.Context} {code : Ir.Code} {pre pre' : Ir.Scope → Ir.Machine → Prop}
    {post : Ir.Outcome → Prop} (does : Does c code pre post) (imp : ∀ s m, pre' s m → pre s m) :
    Does c code pre' post :=
  fun s m h => does s m (imp s m h)

theorem Stable.mono {n n' : Nat} {pre : Ir.Scope → Ir.Machine → Prop} (stable : Stable n pre)
    (le : n ≤ n') : Stable n' pre :=
  fun s m v w hv h => stable s m v w (Nat.le_trans le hv) h

theorem Stable.and {n : Nat} {p q : Ir.Scope → Ir.Machine → Prop} (hp : Stable n p)
    (hq : Stable n q) : Stable n fun s m => p s m ∧ q s m :=
  fun s m v w hv h => ⟨hp s m v w hv h.1, hq s m v w hv h.2⟩

/-- What expressions that read variables below `n` evaluate to survives. -/
theorem Stable.evals {c : Ir.Context} {n : Nat} {es : List Ir.Expr} (reads : Sim.Reads n es)
    (ws : List U256) : Stable n fun s _ => es.map (·.eval c s.vars) = ws := by
  intro s m v w hv h
  rw [reads.eval_set c s.vars hv w]
  exact h

theorem Stable.eval {c : Ir.Context} {n : Nat} {e : Ir.Expr} (reads : Sim.Reads n [e])
    (x : U256) : Stable n fun s _ => e.eval c s.vars = x := by
  intro s m v w hv h
  have := Stable.evals (c := c) reads [x] s m v w hv (by simpa using h)
  simpa using this

theorem Stable.const {n : Nat} (p : Prop) : Stable n fun _ _ => p :=
  fun _ _ _ _ _ h => h

/-! ### Expressions -/

@[simp] theorem eval_lit (c : Ir.Context) (ρ : Ir.Vars) (n : Nat) :
    (lit n).eval c ρ = BitVec.ofNat 256 n := rfl

theorem eval_plus (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) (n : Nat) :
    (plus e n).eval c ρ = e.eval c ρ + BitVec.ofNat 256 n := by
  unfold plus
  split
  · next h => subst h; simp
  · split
    · rfl
    · simp only [Ir.Expr.eval, Ir.Op2.eval, BitVec.add_assoc]
    · rfl

theorem eval_sum (c : Ir.Context) (ρ : Ir.Vars) (x y : Ir.Expr) :
    (sum x y).eval c ρ = x.eval c ρ + y.eval c ρ := by
  unfold sum
  split
  · rw [eval_plus, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · rfl

theorem Reads.plus {n : Nat} {e : Ir.Expr} (reads : Sim.Reads n [e]) (k : Nat) :
    Sim.Reads n [plus e k] := by
  intro x mem v free
  simp only [List.mem_singleton] at mem
  subst mem
  have base : ∀ v ∈ e.free, v < n := reads e List.mem_cons_self
  unfold Compile.plus at free
  split at free
  · exact base v free
  · split at free
    · simp [Ir.Expr.free] at free
    · next e' w =>
      simp only [Ir.Expr.free, List.append_nil] at free base
      exact base v free
    · simp only [Ir.Expr.free, List.append_nil, lit] at free
      exact base v free

theorem Reads.sum {n : Nat} {x y : Ir.Expr} (rx : Sim.Reads n [x]) (ry : Sim.Reads n [y]) :
    Sim.Reads n [sum x y] := by
  unfold Compile.sum
  split
  · exact Reads.plus rx _
  · intro e mem v free
    simp only [List.mem_singleton] at mem
    subst mem
    simp only [Ir.Expr.free, List.mem_append] at free
    rcases free with free | free
    · exact rx x List.mem_cons_self v free
    · exact ry y List.mem_cons_self v free

theorem Reads.one {n : Nat} {e : Ir.Expr} : Sim.Reads n [e] ↔ ∀ v ∈ e.free, v < n :=
  ⟨fun r => r e List.mem_cons_self, fun r x mem => by
    simp only [List.mem_singleton] at mem; subst mem; exact r⟩

theorem Reads.bin {n : Nat} {op : Ir.Op2} {x y : Ir.Expr} :
    Sim.Reads n [.bin op x y] ↔ Sim.Reads n [x] ∧ Sim.Reads n [y] := by
  simp only [Reads.one, Ir.Expr.free, List.mem_append]
  exact ⟨fun h => ⟨fun v hv => h v (.inl hv), fun v hv => h v (.inr hv)⟩,
    fun h v hv => hv.elim (h.1 v) (h.2 v)⟩

theorem Reads.lit {n : Nat} (k : Nat) : Sim.Reads n [Compile.lit k] := Sim.Reads.lit n _

theorem Reads.var {n v : Nat} (lt : v < n) : Sim.Reads n [.var v] := Sim.Reads.var lt

theorem Reads.cons {n : Nat} {e : Ir.Expr} {es : List Ir.Expr} :
    Sim.Reads n (e :: es) ↔ Sim.Reads n [e] ∧ Sim.Reads n es := by
  constructor
  · intro h
    exact ⟨fun x mem => h x (by simp at mem; simp [mem]), fun x mem => h x (by simp [mem])⟩
  · rintro ⟨h₁, h₂⟩ x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h₁ x List.mem_cons_self
    · exact h₂ x mem

/-! ### Ends of runs -/

/-- The bytes of no memory. -/
theorem read_zero (M : Ir.Memory) (offset : Nat) : M.read offset 0 = .empty := by
  apply ByteArray.ext
  rfl

/-- A revert without data reverts with no bytes, whatever the guard. -/
@[simp] theorem run_revertEmpty (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) :
    revertEmpty.run c s m = .reverted .empty := by
  simp only [revertEmpty, Ir.Code.run, eval_lit, BitVec.toNat_ofNat, Nat.zero_mod,
    Ir.Cells.hit_zero, Bool.false_eq_true, ↓reduceIte, read_zero]

theorem run_branch (c : Ir.Context) (cond : Ir.Expr) (a b : Ir.Code) (s : Ir.Scope)
    (m : Ir.Machine) :
    (Ir.Code.branch cond a b).run c s m =
      if cond.eval c s.vars ≠ 0 then a.run c s m else b.run c s m := rfl

/-- A check that reverts without data where its condition is not zero. -/
theorem does_check {c : Ir.Context} {cond : Ir.Expr} {rest : Ir.Code}
    {pre : Ir.Scope → Ir.Machine → Prop} {post : Ir.Outcome → Prop}
    (bad : (∃ s m, pre s m ∧ cond.eval c s.vars ≠ 0) → post (.reverted .empty))
    (good : Does c rest (fun s m => pre s m ∧ cond.eval c s.vars = 0) post) :
    Does c (.branch cond revertEmpty rest) pre post := by
  intro s m h
  rw [run_branch]
  split
  · next nz => rw [run_revertEmpty]; exact bad ⟨s, m, h, nz⟩
  · next z => exact good s m ⟨h, Classical.not_not.mp z⟩

/-! ### Naming -/

/-- Naming an expression: the code that uses the name runs where it has
the expression's value. -/
theorem named_does {c : Ir.Context} {e : Ir.Expr} {use : Ir.Expr → LowerM Ir.Code}
    {g : Lowering} {pre : Ir.Scope → Ir.Machine → Prop} {post : Lowering → Ir.Outcome → Prop}
    (stable : Stable g.nextVar pre) (reads : Sim.Reads g.nextVar [e])
    (cont : ∀ e' g₁, g.Le g₁ → Sim.Reads g₁.nextVar [e'] →
      Sat (use e') g₁ fun k g₂ =>
        Does c k (fun s m => pre s m ∧ e'.eval c s.vars = e.eval c s.vars) (post g₂)) :
    Sat (named e use) g fun code g' => Does c code pre (post g') := by
  unfold named
  split
  · exact (cont e g (.refl g) reads).mono fun k _ does s m h => does s m ⟨h, rfl⟩
  · refine Sat.bind (Sat.freshVar' ?_)
    have le : g.Le { g with nextVar := g.nextVar + 1 } :=
      ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
    refine Sat.bind ((cont (.var g.nextVar) _ le (Reads.var (Nat.lt_succ_self _))).mono
      fun k g₂ does => Sat.pure' ?_)
    intro s m h
    simp only [Ir.Code.run]
    refine does _ m ⟨stable s m _ _ (Nat.le_refl _) h, ?_⟩
    have same := (Stable.eval (c := c) reads (e.eval c s.vars)) s m g.nextVar
      (e.eval c s.vars) (Nat.le_refl _) rfl
    simp only [Ir.Expr.eval, Ir.Vars.set, ↓reduceIte] at same ⊢
    exact same.symm

end Omegyu.Compile.Codec
