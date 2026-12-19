import Omegyu.Compile.Law.Lower.RawCall
import Omegyu.Compile.Law.Lower.Buffer

/-!
# Raw read-only calls

The callee determines the success bit and the exact bytes, including
failure data. The two results are copied into fresh caller-owned memory
before evaluating the continuation.

In isolated mutations with a passing control, switching to CALL,
starting at the length header or always returning true each broke
`readCall_sat`. Returning zero bytes, writing a zero length and using
nonzero padding each broke `returnBytes_sat` at the memory lemma.
-/

namespace Omegyu.Compile.Sim.Setting

open LowerM

variable {S : Setting} {ι : Operand} {Γ : Pairs Ty.denote Words} {g : Lowering} {use : Use}

private abbrev Reply := Ty.tuple [.bool, .bytes]

variable {P : Reply.denote → State → Prop}
  {K : Reply.denote → State → Except Failure (S.β × State)}

theorem returnBytes_sat (flag : Ir.Expr) (flagReads : Reads g.nextVar [flag])
    (below : Below Γ g.nextVar) (ok : S.UseOk (τ := Reply) Γ g use P K)
    (yes : Bool) (v : List UInt8) (small : v.length < 2 ^ 64) :
    Sat (returnBytes flag use) g fun code g' =>
      S.RunsOn (fun m => m.returned = ⟨v.toArray⟩) (⟨.bool, yes, [flag]⟩ :: Γ)
        g'.scratch code (P (yes, v, ())) (K (yes, v, ())) := by
  let size := Ir.Expr.var g.nextVar
  let g₀ := { g with nextVar := g.nextVar + 1 }
  have le₀ : g.Le g₀ := le_fresh g
  have reads : Reads g₀.nextVar [size] := Reads.var (Nat.lt_succ_self _)
  let n := 32 * Codec.chunks v.length + 32
  let vs := (yes, v, ())
  let inputs : Pairs Ty.denote Words := ⟨.bool, yes, [flag]⟩ :: Γ
  have low : Below inputs g.nextVar := Below.cons flagReads below
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c inputs s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
    P vs st ∧ S.Active s.joins s.next m ∧ m.returned = ⟨v.toArray⟩ ∧
    size.eval S.c s.vars = BitVec.ofNat 256 v.length
  let post (st : State) (g' : Lowering) (out : Ir.Outcome) :=
    g'.scratch ≤ S.lo → Final S.ok out (K vs st)
  have stable (st) : Codec.Stable g₀.nextVar (pre st) := by
    rintro s m u w later ⟨env, heap, world, hold, active, out, len⟩
    exact ⟨env.set (low.mono le₀.vars) later w, heap, world, hold, active, out,
      Codec.Stable.eval reads _ s m u w later len⟩
  unfold returnBytes
  refine Sat.bind (Sat.freshVar' (Sat.bind ((Sat.forall (default : State) fun st =>
    Codec.allocate_does (c := S.c) (post := post st) (Codec.span size) n S.lo _ g₀
      (pre st) (stable st) (Codec.Reads.span reads) (fun s m hp => ?_)
      (fun _ _ _ exceeds _ _ => .inl exceeds) (fun p g₁ le rp => ?_)).mono
        fun _ _ each => Sat.pure' ?_)))
  · exact ⟨Codec.span_eval _ _ _ _ hp.2.2.2.2.2.2 (by omega), by unfold n; omega,
      by unfold n Codec.chunks; omega, hp.2.1⟩
  · refine Sat.bind ((ok [flag, p] g₁ (le₀.trans le)
      (Codec.Reads.cons.mpr ⟨flagReads.mono (le₀.trans le).vars, rp⟩)).mono
        fun rest _ runs => Sat.pure' ?_)
    rintro s m ⟨m₀, ⟨env, heap, world, hold, active, out, len⟩, _, grow, same, ptr, top⟩ bound
    have high := grow.high
    rw [top] at high
    have eq : m = {m₀ with heap := m₀.heap + n} :=
      grow.rest.trans (by rw [same, top])
    have filled := fill_buffer false (k := rest)
      (fun cl h => Nat.le_trans (S.cells_le_floor cl h) heap.top.low) ptr len small heap.high out
    simp only [Bool.false_eq_true, ↓reduceIte] at filled
    rw [eq, filled]
    obtain ⟨grown, text⟩ := filledText_ok v heap.top.low high
    refine (runs vs).fresh (s := s) bound env.tail heap world hold active grown ?_
    have flagEq := (env.word (τ := .bool) rfl List.mem_cons_self).trans (wordOf_bool yes)
    change flag.eval S.c s.vars = Ir.ofBool yes at flagEq
    refine ⟨?_, ⟨⟨_, rfl, ?_⟩, rfl⟩⟩
    · exact congrArg (fun w => [w]) (flagEq.trans (wordOf_bool yes).symm)
    · simp only [ptr, Codec.toNat_lit (by have := heap.high; omega : m₀.heap < 2 ^ 256)]
      exact text
  · intro bound s st m env heap world hold active out
    rw [Ir.Code.run]
    refine each st _ _ ⟨env.set low (Nat.le_refl _) _, heap, world, hold, active, out, ?_⟩ bound
    simp [size, Ir.Expr.eval, Ir.Vars.set, out, ByteArray.size]

theorem static_called {gas : CallGas} {st : State} {m : Ir.Machine} (world : World S.l S.used S.models st m)
    (a : Address) (data : List UInt8)
    (covered : Inspects (World S.l S.used S.models) S.ctx S.c.call a data st gas) :
    let result := S.ctx.oracle.staticCall ⟨S.ctx.toEnv, gas⟩ a data st
    ∃ after, m.called S.c ⟨.static, gas⟩ a 0 ⟨data.toArray⟩ =
      (result.1, ⟨result.2.toArray⟩, after) ∧ World S.l S.used S.models st after := by
  have agree := covered.2 m world
  simp only [Machine.called_eq, Ir.CallKind.noTransfer, ↓reduceIte]
  cases hc : S.c.call ⟨.static, gas⟩ a 0 ⟨data.toArray⟩ m <;> simp only [hc] at agree
  · exact ⟨_, by rw [agree.1, agree.2.1], agree.2.2⟩
  · exact ⟨m, by rw [agree.1, agree.2], world⟩

/-- Raw calls pass exactly the payload of the input buffer. The flag and
the result pointer are fresh and every existing variable stays live. -/
theorem readCall_sat {gas : CallGas} {to : Ir.Expr} {inputs : List Ir.Expr} {a : Address} {data : List UInt8}
    (mt : ⟨.address, a, [to]⟩ ∈ Γ) (md : ⟨.bytes, data, inputs⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk (τ := Reply) Γ g use P K) :
    Sat (readCall gas to inputs use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => let r := S.ctx.oracle.staticCall ⟨S.ctx.toEnv, gas⟩ a data st
                   Inspects (World S.l S.used S.models) S.ctx S.c.call a data st gas ∧
                   P (r.1, r.2, ()) st)
        (fun st => let r := S.ctx.oracle.staticCall ⟨S.ctx.toEnv, gas⟩ a data st
                   K (r.1, r.2, ()) st) := by
  unfold readCall
  refine Sat.bind (oneWord_sat fun p hd => ?_)
  subst hd
  refine Sat.bind (Sat.freshVar_le fun g₁ le₁ _ =>
    Sat.bind (Sat.freshVar_le fun g₂ le₂ next₂ =>
      Sat.bind ((Sat.forall false fun yes =>
        Sat.forall (ι := {v : List UInt8 // v.length < 2 ^ 64}) ⟨[], by decide⟩ fun v =>
          returnBytes_sat (.var g₁.nextVar) (Reads.var (by rw [next₂]; exact Nat.lt_succ_self _))
            (below.mono (le₁.trans le₂).vars) (ok.mono (le₁.trans le₂)) yes v.val v.property).mono
              fun code _ runs => Sat.pure' ?_)))
  apply Runs.withLength md below
  intro bound s st m env heap world hold active
  have text := text_at env.tail md
  have clear := fun cl h => Nat.le_trans (S.cells_le_floor cl h) text.1
  have clear' := fun cl h => Nat.le_trans (clear cl h) (Nat.le_add_right _ 32)
  have offset : ((plus p 32).eval S.c s.vars).toNat = (p.eval S.c s.vars).toNat + 32 := by
    rw [Codec.eval_plus, BitVec.toNat_add, Codec.toNat_lit (by decide),
      Nat.mod_eq_of_lt (by have := text.2.1; have := heap.high; omega)]
  have target := env.tail.word rfl mt
  have length := (env.word (τ := .u256) rfl List.mem_cons_self).trans (wordOf_u256 _)
  obtain ⟨after, called, related⟩ := static_called world a data hold.1
  let r := S.ctx.oracle.staticCall ⟨S.ctx.toEnv, gas⟩ a data st
  have empty (output : ByteArray) : output.extract 0 (min 0 output.size) = .empty := by
    apply ByteArray.ext; simp
  have zero : (lit 0).eval S.c s.vars = 0 := rfl
  have low := text.2.1
  have high := heap.high
  simp only [Ir.Code.run, offset, length, hit_above clear', Bool.false_eq_true, ↓reduceIte,
    target, zero, setWidth_wordOf_address, Codec.toNat_lit (show data.length < 2 ^ 256 by omega),
    Text.bytes text, called]
  simp only [show (0 : U256).toNat = 0 from rfl, empty, ByteArray.size_empty,
    Bool.false_eq_true, ↓reduceIte, Ir.Cells.hit_zero, Ir.Memory.write_empty]
  refine runs r.1 ⟨r.2, hold.1.1⟩ bound _ _ _ ?_ (heap.machine rfl)
    (related.machine rfl rfl rfl rfl rfl) hold.2 active rfl
  refine Env.machine (m := m) ?_ rfl rfl
  rw [← wordOf_bool]
  exact env.tail.fresh (below.mono le₁.vars) rfl _

/-- Only reached reads need agreement with the oracle. Argument failures
propagate before STATICCALL. -/
theorem staticCall_ok {gas : CallGas} {Γ : Pairs Ty.denote Words} {xs₁ : Args Ty.denote [.address, .bytes]}
    {xs₂ : Args Words [.address, .bytes]} (rel : Args.Related Γ xs₁ xs₂)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.staticCall xs₁ gas) (.staticCall xs₂ gas) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  refine (args_sat rel Γ' sub g _
    (fun vs st => let r := S.ctx.oracle.staticCall ⟨S.ctx.toEnv, gas⟩ vs.1 vs.2.1 st
                  Inspects (World S.l S.used S.models) S.ctx S.c.call vs.1 vs.2.1 st gas ∧
                  P (r.1, r.2, ()) st)
    (fun vs st => let r := S.ctx.oracle.staticCall ⟨S.ctx.toEnv, gas⟩ vs.1 vs.2.1 st
                  K (r.1, r.2, ()) st)
    ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
  · intro Γ'' each vs g₁ sub' le₁ below₁ each'
    cases each'
    rename_i ts _ a mt _ rest
    cases rest
    rename_i inputs _ data md _ rest
    cases rest
    dsimp only
    refine Sat.bind (oneWord_sat fun to ht => ?_)
    subst ht
    exact (readCall_sat mt md below₁ ((ok.mono le₁).weaken sub')).mono fun _ _ runs =>
      runs.conv (fun _ hold => hold.2) (fun _ _ => rfl)
  · intro st hold vs hvs
    obtain ⟨to, data, _⟩ := vs
    refine ⟨hold.1 to data hvs, hold.2 _ _ ?_⟩
    rw [Stmt.run, hvs]
    rfl
  · intro st _
    rw [Stmt.run]
    cases xs₁.values S.ctx <;> rfl

end Omegyu.Compile.Sim.Setting
