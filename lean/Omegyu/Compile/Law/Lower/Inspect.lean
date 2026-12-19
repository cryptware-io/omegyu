import Omegyu.Compile.Law.Lower.Buffer
import Omegyu.Compile.Law.Lower.CallEther

/-! Read-only observations of the current input and another account's code.

A passing control and five isolated changes to the lowering rules were checked.
Skipping the first four bytes, copying zero bytes and leaving nonzero padding
each broke `calldata_ok`. Checking for zero code or using the balance in place
of EXTCODESIZE each broke `hasCode_ok`.
-/

namespace Omegyu.Compile.Sim.Setting

open LowerM

variable {S : Setting} {ι : Operand} {Γ : Pairs Ty.denote Words}

theorem calldata_ok (Γ : Pairs Ty.denote Words) (tail : Bool) :
    S.StmtOk (ι := ι) Γ .calldata .calldata tail := by
  intro g use P K _ below ok
  let v := S.ctx.input.data.toList
  let size := Ir.Expr.env .calldatasize
  let n := 32 * Codec.chunks v.length + 32
  have small : v.length < 2 ^ 64 := by
    simpa [v, S.input] using S.small
  have data : S.c.calldata = ⟨v.toArray⟩ := by simp [v, S.input]
  have len (s : Ir.Scope) : size.eval S.c s.vars = BitVec.ofNat 256 v.length := by
    simp [size, Ir.Expr.eval, Ir.Env.eval, v, S.input]
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
    P v st ∧ S.Active s.joins s.next m
  let post (st : State) (g' : Lowering) (out : Ir.Outcome) :=
    g'.scratch ≤ S.lo → Final S.ok out (K v st)
  have stable (st) : Codec.Stable g.nextVar (pre st) := by
    rintro s m u w later ⟨env, rest⟩
    exact ⟨env.set below later w, rest⟩
  simp only [stmt]
  refine (Sat.forall (default : State) fun st =>
    Codec.allocate_does (c := S.c) (post := post st) (Codec.span size) n S.lo _ g
      (pre st) (stable st) (Codec.Reads.span (Reads.env _ _)) (fun s m hp => ?_)
      (fun _ _ _ exceeds _ _ => .inl exceeds) (fun p g₁ le rp => ?_)).mono fun _ _ each => ?_
  · exact ⟨Codec.span_eval _ _ _ _ (len s) (by omega), by unfold n; omega,
      by unfold n Codec.chunks; omega, hp.2.1⟩
  · refine Sat.bind ((ok [p] g₁ le rp).mono fun rest _ runs => Sat.pure' ?_)
    rintro s m ⟨m₀, ⟨env, heap, world, hold, active⟩, _, grow, same, ptr, top⟩ bound
    have high := grow.high
    rw [top] at high
    have eq : m = {m₀ with heap := m₀.heap + n} :=
      grow.rest.trans (by rw [same, top])
    have filled := fill_buffer true (k := rest)
      (fun cl h => Nat.le_trans (S.cells_le_floor cl h) heap.top.low)
      ptr (len s) small heap.high data
    simp only [↓reduceIte] at filled
    rw [eq, filled]
    obtain ⟨grown, text⟩ := filledText_ok v heap.top.low high
    refine (runs v).fresh (s := s) bound env heap world hold active grown ⟨_, rfl, ?_⟩
    simp only [ptr, Codec.toNat_lit (by have := heap.high; omega : m₀.heap < 2 ^ 256)]
    exact text
  · intro bound s st m env heap world hold active
    exact each st _ _ ⟨env, heap, world, hold.2 _ _ rfl, active⟩ bound

theorem hasCode_ok {a₁ : Expr Ty.denote .address}
    {a₂ : Expr Words .address} (ra : Expr.Related Γ a₁ a₂)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.hasCode a₁) (.hasCode a₂) tail := by
  intro g use P K ready below ok
  let result (x : Address) (st : State) := S.ctx.oracle.hasCode x (st.account S.ctx.self x)
  simp only [stmt]
  refine (expr_ok ra Γ' sub g _ (fun x st =>
    Interacts (World S.l S.used S.models) S.ctx S.c.toChildren (.hasCode x) st ∧
    P (result x st) st) (fun x st => K (result x st) st) false ready below ?_).mono
    fun code g' runs => runs.conv ?_ ?_
  · intro ws g₁ le₁ reads
    refine Sat.forall (someOf .address) fun x => ?_
    refine Sat.bind (Sat.freshVar' ?_)
    refine Sat.bind (oneWord_sat fun e he => ?_)
    subst he
    have le₂ := le₁.trans (le_fresh g₁)
    refine Sat.bind ((ok [.bin .gt (.var g₁.nextVar) (lit 0)] _ le₂
      (Reads.bin (Reads.var (Nat.lt_succ_self _)) (Reads.lit _ _))).mono
      fun rest g₃ runs => Sat.pure' ?_)
    rintro bound s st m env heap world ⟨covered, hold⟩ scope
    obtain ⟨small, same⟩ := covered m world
    simp only [Ir.Code.run, env.word rfl List.mem_cons_self, setWidth_wordOf_address]
    refine runs (result x st) bound _ st m ?_ heap world hold scope
    refine Env.known (env.tail.set (below.mono le₁.vars) (Nat.le_refl _) _) rfl ?_
    rw [wordOf_bool, show result x st = _ from same]
    simp [Ir.Expr.eval, Ir.Op2.eval, Ir.Vars.set, lit, BitVec.lt_def, Nat.mod_eq_of_lt small,
      Nat.pos_iff_ne_zero]
  · intro st hold x hx
    exact ⟨hold.1 x hx, hold.2 _ _ (by simp only [Stmt.run, hx]; rfl)⟩
  · intro st _
    simp only [Stmt.run]
    cases a₁.eval S.ctx <;> rfl

end Omegyu.Compile.Sim.Setting
