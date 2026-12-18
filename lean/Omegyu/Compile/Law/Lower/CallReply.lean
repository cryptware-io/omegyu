import Omegyu.Compile.Law.Lower.CallWorld
import Omegyu.Compile.Law.Codec.Memory
import Omegyu.Compile.Law.Lower.CopiedValues

/-!
# External replies

For a static reply the caller decodes the prefix copied to scratch.
For a dynamic reply it copies the returned bytes into a fresh buffer.
A zero-word result needs no bytes, so the caller checks the account
for code before calling it.

Mutations in isolated copies of the definitions. The controls passed.

| Change | Rejected by |
|---|---|
| Accept every static encoding or decode the words backwards | `received_read` |
| Lower the reply threshold by one word or exchange the branches | `reply_static` |
| Reject an empty result unconditionally | `reply_static` |
| Read from byte 32 or reserve no scratch | `reply_static` |
| Read constructor bytes, reverse the leaves or stop after decoding | `reply_sat` |
| Set the CALL output length to the static width for all types | `invoke_sat` |
| Guard one word instead of zero, or inspect address zero | `invoke_sat` using `guard_call` |
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- A full sequence of words has no partial last word. -/
theorem read_wordBytes (τs : List Ty) (ws : List U256) :
    Values.read τs (wordBytes ws) 0 = Values.decode τs ws := by
  have read : bytesWords (wordBytes ws) 0 ws.length = ws := by
    simpa using bytesWords_append .empty ws
  simp only [Values.read, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, size_wordBytes,
    Nat.mul_div_cancel_left _ (by decide : 0 < 32), read]

/-- The standalone result check and decoding a one-element ABI sequence
agree, including any trailing words. -/
theorem received_read (τ : Ty) (ws : List U256) (small : 32 * ws.length < 2 ^ 256) :
    received τ ws =
      match Values.read [τ] (wordBytes ws) 0 with
      | some (v, ()) => .ok v
      | none => .error .refused := by
  rw [read_wordBytes]
  unfold received
  split
  · rfl
  next h =>
    have static := Bool.eq_false_iff.mpr h
    have st : Values.dynamic [τ] = false := by simp [Values.dynamic, static]
    have enc (v : τ.denote) : Values.encode [τ] (v, ()) = τ.encode v := by
      rw [Values.encode_of_static _ _ st]
      simp [Values.words]
    cases read : Values.decode [τ] ws with
    | some vs =>
      obtain ⟨v, _⟩ := vs
      obtain ⟨rest, eq⟩ := Values.decode_sound read
      rw [enc] at eq
      have len := Ty.length_encode τ v static
      rw [eq, ← len, List.take_left, Ty.decode_encode τ v (Ty.fits_of_static τ v static)]
      simp [Ty.valid, len, Ty.decode_encode τ v (Ty.fits_of_static τ v static)]
    | none =>
      split
      · next valid =>
        simp only [Ty.valid, Bool.and_eq_true, beq_iff_eq] at valid
        let vs : Values [τ] := (τ.decode (ws.take τ.size), ())
        have same : Values.encode [τ] vs = ws.take τ.size := (enc _).trans valid.2
        have found := Values.decode_encode [τ] vs (ws.drop τ.size)
          (Codec.sizedAll_of_static _ st) (by rw [same, List.length_take]; omega)
        rw [same, List.take_append_drop, read] at found
        contradiction
      · rfl

namespace Setting

variable {S : Setting}

/-- If a zero-word call sees an empty code-size word, the oracle
refuses the method without data. An unaffordable payment also refuses. -/
theorem no_code {gas : CallGas} {a : Address} {e : U256} {sig : Sig} {args : List U256} {st : State}
    {m : Ir.Machine} (world : World S.l S.used S.models st m)
    (covered : Interacts (World S.l S.used S.models) S.ctx S.c.toChildren
      (.call ⟨a, e, .method sig args⟩ gas) st)
    (zero : sig.result.size = 0) (absent : BitVec.ofNat 256 (m.codeSize a) = 0) :
    ∃ f, callNext gas S.ctx sig a e args st = .error f ∧ f.data = .empty := by
  cases view : sig.view
  · rcases (world.record (.call ⟨a, e, .method sig args⟩ gas)).pay a e with
      ⟨paid, made, mp, sp, w⟩ | ⟨_, sp⟩
    · have agree := covered made (by
        simp only [mode, Ir.CallKind.ofView, view, Bool.false_eq_true, ↓reduceIte,
          Ir.CallKind.noTransfer, State.calling]
        exact sp)
      obtain ⟨f, ho, data⟩ := agree.noCode paid w
        (by simp only [MissingCode, zero, ↓reduceIte, pay_codeSize mp, absent])
      exact ⟨f, by simp [callNext, State.calling, view, sp, ho, bind, Except.bind], data⟩
    · exact ⟨.refused, by simp [callNext, State.calling, view, sp, bind, Except.bind], rfl⟩
  · have agree := covered st (by
      simp [mode, Ir.CallKind.ofView, view, Ir.CallKind.noTransfer, State.calling])
    obtain ⟨f, ho, data⟩ := agree.noCode m world
      (by simp only [MissingCode, zero, ↓reduceIte, absent])
    exact ⟨f, by simp [callNext, State.calling, view, ho, bind, Except.bind], data⟩

/-- The code-size check guards just those calls that cannot use the
return data length to rule out an absent account. -/
theorem guard_call {gas : CallGas} {Γ : Pairs Ty.denote Words} {g : Lowering} (below : Below Γ g.nextVar)
    (sig : Sig) (to : Ir.Expr) (called : Ir.Code) (a : Address) (e : U256) (args : List U256)
    (K : sig.result.denote → State → Except Failure (S.β × State)) :
    Sat (if sig.result.size = 0 then do
        let code ← freshVar
        return Ir.Code.extcodesize code to (.branch (.var code) called revertEmpty)
      else pure called) g fun code g' =>
      g'.scratch = g.scratch ∧ ∀ s st m, Env S.c Γ s.vars m S.floor →
        World S.l S.used S.models st m →
        Interacts (World S.l S.used S.models) S.ctx S.c.toChildren
          (.call ⟨a, e, .method sig args⟩ gas) st →
        (to.eval S.c s.vars).setWidth 160 = a →
        (∀ ρ, Env S.c Γ ρ m S.floor → (∀ v < g.nextVar, ρ v = s.vars v) →
          (sig.result.size = 0 → BitVec.ofNat 256 (m.codeSize a) ≠ 0) →
          Final S.ok (called.run S.c { s with vars := ρ } m)
            ((callNext gas S.ctx sig a e args st).bind fun r => K r.1 r.2)) →
        Final S.ok (code.run S.c s m)
          ((callNext gas S.ctx sig a e args st).bind fun r => K r.1 r.2) := by
  refine Sat.ite' ?_ ?_
  · intro zero
    refine Sat.bind (Sat.freshVar' (Sat.pure' ⟨rfl, ?_⟩))
    intro s st m env world covered target cont
    simp only [Ir.Code.run, target, Ir.Expr.eval, Ir.Vars.set, ↓reduceIte]
    split
    · next present =>
      exact cont _ (env.set below (Nat.le_refl _) _)
        (fun v lt => by simp [Ir.Vars.set, Nat.ne_of_lt lt]) (fun _ => present)
    · next missing =>
      obtain ⟨f, h, data⟩ := no_code (S := S) (args := args) (e := e) world covered zero
        (by simpa using missing)
      rw [run_revertEmpty, h]
      exact .inr data.symm
  · intro nonzero
    exact Sat.pure' ⟨rfl, fun s _ _ env _ _ _ cont => cont s.vars env (fun _ _ => rfl)
      (fun h => False.elim (nonzero h))⟩

/-- A reply supplies one value to the continuation. -/
theorem UseOk.single {Γ : Pairs Ty.denote Words} {g : Lowering} {τ : Ty} {use : Use}
    {P : τ.denote → State → Prop} {K : τ.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) (Γ' : Pairs Ty.denote Words) (each : List (List Ir.Expr))
    (vs : Values [τ]) (g₁ : Lowering) (sub : ∀ q ∈ Γ, q ∈ Γ') (le : g.Le g₁)
    (below : Below Γ' g₁.nextVar) (parts : Each Γ' [τ] each vs) :
    Sat (use each.flatten) g₁ fun code g₂ => S.Runs Γ' g₂.scratch code (P vs.1) (K vs.1) := by
  cases parts with
  | cons mem rest =>
    cases rest
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ((ok.weaken sub).mono le).apply (below _ mem) (fun _ _ env => env _ mem)

theorem RunsOn.received_of_read {Γ : Pairs Ty.denote Words} {n : Nat} {code : Ir.Code}
    {τ : Ty} {P : τ.denote → State → Prop} {K : τ.denote → State → Except Failure (S.β × State)}
    {M : Ir.Machine → Prop} {data : ByteArray} {ws : List U256}
    (runs : S.RunsOn M Γ n code (fun st => ∀ vs, Values.read [τ] data 0 = some vs → P vs.1 st)
      fun st => Codec.readOr [τ] data 0 (fun vs => K vs.1 st))
    (read : received τ ws =
      match Values.read [τ] data 0 with
      | some (v, ()) => .ok v
      | none => .error .refused) :
    S.RunsOn M Γ n code (fun st => ∀ v, received τ ws = .ok v → P v st)
      fun st => (received τ ws).bind (K · st) := by
  refine runs.conv ?_ ?_
  · rintro s hold ⟨v, _⟩ eq
    exact hold v (by rw [read, eq])
  · intro s _
    unfold Codec.readOr
    rw [read]
    cases Values.read [τ] data 0 with
    | none => rfl
    | some vs => obtain ⟨v, _⟩ := vs; rfl

/-- Decode the prefix of a successful external reply. Malformed words
revert even if the reply has enough bytes. -/
theorem read_reply {τ : Ty} (static : τ.dynamic = false) {Γ : Pairs Ty.denote Words}
    {g : Lowering} (below : Below Γ g.nextVar) {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K)
    (reserved : 32 * τ.size ≤ g.scratch) :
    Sat (Codec.components (Codec.memory (lit 0) (lit (32 * τ.size))) (lit 0) [τ] 0
      (lit (32 * τ.size)) fun each => use each.flatten) g fun code g' =>
      ∀ ws : List U256, 32 * ws.length < 2 ^ 64 → 32 * τ.size ≤ (wordBytes ws).size →
      S.RunsOn (fun m => Codec.Holds m.memory 0 ((wordBytes ws).extract 0 (32 * τ.size)))
        Γ g'.scratch code (fun st => ∀ v, received τ ws = .ok v → P v st)
        fun st => (received τ ws).bind (K · st) := by
  have st : Values.dynamic [τ] = false := by simp [Values.dynamic, static]
  have size : Values.size [τ] = τ.size := by simp [Values.size]
  let Data := {d : ByteArray // 32 * τ.size ≤ d.size}
  let sample : Data := ⟨wordBytes (List.replicate τ.size 0), by simp [size_wordBytes]⟩
  have all := Sat.forall sample fun data =>
    Codec.componentsOk_memory S [τ] st data.val (by rw [size]; exact data.property)
      Γ g (fun each => use each.flatten) (fun vs => P vs.1) (fun vs => K vs.1)
      (by rw [size]; exact reserved) below fun Γ' each vs g₁ sub le below' parts =>
        (ok.single Γ' each vs g₁ sub le below' parts).mono fun _ _ runs => runs.on _
  rw [size] at all
  refine all.mono fun code g' runs ws few long => ?_
  have room : 32 * Values.size [τ] < 2 ^ 256 := by
    rw [size]; rw [size_wordBytes] at long; omega
  let data : Data := ⟨(wordBytes ws).extract 0 (32 * τ.size), by
    simp only [ByteArray.size_extract]; omega⟩
  have read : received τ ws =
      match Values.read [τ] data.val 0 with
      | some (v, ()) => .ok v
      | none => .error .refused := by
    rw [received_read τ ws (by omega)]
    have same := Codec.read_extract _ st (wordBytes ws) _ (by simp [size]) long room
    rw [show Values.read [τ] data.val 0 = _ from same]
  exact (runs data).received_of_read read

/-- The result decoder requires only the bytes copied by CALL, together
with the actual return data. -/
def ReplyOk (S : Setting) (Γ : Pairs Ty.denote Words) (n : Nat) (code : Ir.Code) (τ : Ty)
    (P : τ.denote → State → Prop) (K : τ.denote → State → Except Failure (S.β × State)) : Prop :=
  replyBytes τ ≤ n ∧
  ∀ ws : List U256, 32 * ws.length < 2 ^ 64 →
    S.RunsOn (fun m => m.returned = wordBytes ws ∧ Codec.Holds m.memory 0
      ((wordBytes ws).extract 0 (min (replyBytes τ) (wordBytes ws).size)))
      Γ n code (fun st => ∀ v, received τ ws = .ok v → P v st)
      fun st => (received τ ws).bind (K · st)

/-- The length test compares byte counts without truncation. -/
theorem short_test (c : Ir.Context) (s : Ir.Scope) (v : Ir.Var) (n k : Nat)
    (small : n < 2 ^ 256) (fits : k < 2 ^ 256) :
    (Ir.Expr.bin .lt (.var v) (lit k)).eval c (s.vars.set v (BitVec.ofNat 256 n)) ≠ 0 ↔
      n < k := by
  simp only [Ir.Expr.eval, Ir.Vars.set, ↓reduceIte, lit, Ir.Op2.eval, ofBool_ne_zero,
    decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt fits]

/-- Static replies include zero words, multiple words and nested sums. -/
theorem reply_static {τ : Ty} (static : τ.dynamic = false) {Γ : Pairs Ty.denote Words}
    {g : Lowering} (below : Below Γ g.nextVar) {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (reply τ use) g fun code g' => S.ReplyOk Γ g'.scratch code τ P K := by
  let g₀ := { g with nextVar := g.nextVar + 1 }
  let g₁ := { g₀ with scratch := max g.scratch (32 * τ.size) }
  have le : g.Le g₁ := (le_fresh g).trans (le_reserve g₀ _)
  have room : 32 * τ.size ≤ g₁.scratch := Nat.le_max_right _ _
  simp only [reply, ReplyOk, replyBytes, static, Bool.false_eq_true, ↓reduceIte]
  refine Sat.bind (Sat.freshVar' (Sat.bind (Sat.reserve' (Sat.bind
    ((sat_withLe (read_reply static (below.mono le.vars) (ok.mono le) room)).mono ?_)))))
  rintro read g' ⟨more, runs⟩
  have reserved := Nat.le_trans room more.scratch
  refine Sat.pure' ⟨reserved, ?_⟩
  · rintro ws few bound s st m env heap world hold scope ⟨returned, copied⟩
    have fits : 32 * τ.size < 2 ^ 256 := by have := heap.high; have := heap.low; omega
    by_cases zero : τ.size = 0
    · have long : 32 * τ.size ≤ (wordBytes ws).size := by omega
      rw [Nat.min_eq_left long] at copied
      rw [ite_eq_left zero]
      exact runs ws few long bound s st m env heap world hold scope copied
    rw [ite_eq_right zero, Ir.Code.run, Ir.Code.run, returned]
    have test := short_test S.c s g.nextVar (wordBytes ws).size (32 * τ.size)
      (by rw [size_wordBytes]; omega) fits
    by_cases long : 32 * τ.size ≤ (wordBytes ws).size
    · rw [ite_eq_right (mt test.mp (Nat.not_lt.mpr long))]
      rw [Nat.min_eq_left long] at copied
      exact runs ws few long bound _ st m (env.set below (Nat.le_refl _) _) heap world
        hold scope copied
    · rw [ite_eq_left (test.mpr (Nat.lt_of_not_ge long)), run_revertEmpty]
      rw [size_wordBytes] at long
      have invalid : τ.valid (ws.take τ.size) = false := by
        simp only [Ty.valid, List.length_take, Nat.min_eq_right (show ws.length ≤ τ.size by omega),
          beq_eq_false_iff_ne.mpr (show ws.length ≠ τ.size by omega), Bool.false_and]
      simp only [received, static, invalid, Bool.false_eq_true, ↓reduceIte]
      exact .inr rfl

/-- A dynamic result uses the same bounded memory decoder as constructor
input. The output area of CALL has length zero. -/
theorem reply_sat {τ : Ty} {Γ : Pairs Ty.denote Words} {g : Lowering}
    (below : Below Γ g.nextVar) {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (reply τ use) g fun code g' => S.ReplyOk Γ g'.scratch code τ P K := by
  cases dyn : τ.dynamic
  · exact reply_static dyn below ok
  simp only [reply, dyn, ↓reduceIte, ReplyOk, replyBytes]
  refine (Sat.forall ([] : List U256) fun ws =>
    copied_ok (S := S) .returnData (wordBytes ws) [τ] Γ g (fun each => use each.flatten)
      (fun vs => P vs.1) (fun vs => K vs.1) below ok.single).mono ?_
  rintro code g' runs
  refine ⟨Nat.zero_le _, ?_⟩
  rintro ws few bound s st m env heap world hold scope ⟨returned, _⟩
  exact (runs ws).received_of_read (received_read τ ws (by omega))
    bound s st m env heap world hold scope ⟨by rw [size_wordBytes]; exact few, returned⟩

end Setting
end Omegyu.Compile.Sim
