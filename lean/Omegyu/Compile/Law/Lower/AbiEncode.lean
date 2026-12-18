import Omegyu.Compile.Law.Lower.Allocate
import Omegyu.Compile.Law.Codec.Encoded

/-! # Retaining the ABI encoding of an arbitrary tuple in memory

In isolated runs with a passing control, reversing the payload broke
`abi_static`. Overwriting the header with the first dynamic word or
storing zero as the length broke `abi_dynamic`.
-/

namespace Omegyu

theorem Bytes.pack_unpack (ws : List U256) : Bytes.pack (Bytes.unpack ws) = ws := by
  apply List.ext_getElem (by rw [length_pack, length_unpack]; omega)
  intro i _ hi
  simp only [pack, List.getElem_map, List.getElem_range]
  rw [drop_unpack, List.drop_eq_getElem_cons hi, unpack, List.flatMap_cons, toWord_ofWord_append]

namespace Compile.Sim.Setting

open LowerM

variable {S : Setting} {Γ : Pairs Ty.denote Words} {g : Lowering} {use : Use}
  {ts : List Ty} {xs : Values ts} {ws : List Ir.Expr}
  {P : Ty.bytes.denote → State → Prop}
  {K : Ty.bytes.denote → State → Except Failure (S.β × State)}

private theorem stored {m m' : Ir.Machine} {out : List U256}
    (heap : Heap S.c S.lo m) (grown : Codec.Grown m m')
    (top : m'.heap = m.heap + (32 + 32 * out.length))
    (header : m'.memory.loadWord m.heap = BitVec.ofNat 256 (32 * out.length))
    (payload : wordsAt m'.memory (m.heap + 32) out.length = out) :
    Leaves m'.memory S.floor m'.heap .bytes (Bytes.unpack out) [BitVec.ofNat 256 m.heap] := by
  refine ⟨_, rfl, ?_⟩
  rw [Codec.toNat_lit (by have := heap.high; omega)]
  unfold Text
  rw [Bytes.length_unpack, Bytes.pack_unpack,
    show (32 * out.length + 31) / 32 = out.length by omega]
  exact ⟨heap.top.low, by omega, grown.high, header, payload⟩

private theorem abi_static (mem : ⟨.tuple ts, xs, ws⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) (stat : Values.dynamic ts = false) :
    Sat (buffer (32 * ws.length) ws use) g fun code g' =>
      S.Runs Γ g'.scratch code (P (Bytes.unpack (Values.encode ts xs)))
        (K (Bytes.unpack (Values.encode ts xs))) := by
  refine buffer_sat _ below ok ?_
  intro ρ m m' env heap grown top header payload
  have vals : ws.map (·.eval S.c ρ) = Values.encode ts xs := by
    rw [Values.encode_of_static _ _ stat]
    exact Codec.encodeAll_of_leaves ts stat xs _ (env _ mem)
  have len := congrArg List.length vals
  rw [List.length_map] at len
  rw [len, vals] at payload
  rw [len] at top header
  exact stored heap grown top header payload

private theorem abi_dynamic (mem : ⟨.tuple ts, xs, ws⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) (dyn : Values.dynamic ts = true) :
    Sat (abiBuffer ts ws use) g fun code g' =>
      S.Runs Γ g'.scratch code (P (Bytes.unpack (Values.encode ts xs)))
        (K (Bytes.unpack (Values.encode ts xs))) := by
  let out := Values.encode ts xs
  let bytes := Bytes.unpack out
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
      P bytes st ∧ S.Active s.joins s.next m
  let post (st : State) (g' : Lowering) (o : Ir.Outcome) :=
    g'.scratch ≤ S.lo → Final S.ok o (K bytes st)
  have stable (st : State) : Codec.Stable g.nextVar (pre st) :=
    fun s m v w le ⟨env, rest⟩ => ⟨env.set below le w, rest⟩
  simp only [abiBuffer, dyn, ↓reduceIte]
  refine (Sat.forall (default : State) fun st =>
    Codec.outputBuffer_does (S := S) (post := post st) _ _ (Codec.measureMembersLaw .abi ts xs) _
      (fun _ _ exceeds _ => .inl exceeds) (stable st) (below _ mem)
      (fun _ _ hp => ⟨hp.2.1, hp.1 _ mem⟩) ?_).mono
    fun _ _ d bound s st m env heap world hold scope =>
      d st s m ⟨env, heap, world, hold, scope⟩ bound
  intro p g₁ le rp
  let start (u : Nat × List U256) (s : Ir.Scope) (m : Ir.Machine) :=
    pre st s m ∧ m.heap = u.1 ∧ ws.map (·.eval S.c s.vars) = u.2 ∧
    p.eval S.c s.vars = BitVec.ofNat 256 m.heap ∧
    (abiBounded ts = true ∨ m.heap + 32 + 32 * out.length < 2 ^ 64)
  have reads := (below _ mem).mono le.vars
  have stable₁ (u) : Codec.Stable g₁.nextVar (start u) := by
    rintro s m v w hv ⟨h, at_, ls, ptr, room⟩
    exact ⟨(stable st).mono le.vars s m v w hv h, at_,
      Codec.Stable.evals reads _ s m v w hv ls, Codec.Stable.eval rp _ s m v w hv ptr, room⟩
  have smallSize {s m u} (small : Values.small ts = true) (h : start u s m) :
      32 * out.length + 32 < 2 ^ 192 := by
    rcases h.2.2.2.2 with bound | measured
    · simp only [abiBounded, decide_eq_true_eq] at bound
      have held : LeavesAll m.memory S.floor m.heap ts xs (ws.map (·.eval S.c s.vars)) :=
        h.1.1 _ mem
      have tails := Codec.tailsAll_bound ts small xs _ held
      unfold out
      rw [Values.encode, List.length_append, Codec.length_heads,
        Codec.length_tails]
      omega
    · omega
  refine (Sat.forall (ι := Nat × List U256) (0, []) fun u =>
    Codec.encode_does (c := S.c) (post := post st) ts ws (plus p 32) xs u.2 (u.1 + 32)
      S.floor _ g₁ (start u) (stable₁ u) reads (Codec.Reads.plus rp _) ?_ ?_).mono
    fun _ _ each s m ⟨hp, ptr, room⟩ =>
      each (m.heap, ws.map (·.eval S.c s.vars)) s m ⟨hp, rfl, rfl, ptr, room⟩
  · intro small s m h
    have heap := h.1.2.1
    have limit := smallSize small h
    have high := heap.high
    rw [← h.2.1, ← h.2.2.1]
    exact ⟨by rw [Codec.eval_plus, h.2.2.2.1, ← BitVec.ofNat_add], rfl,
      h.1.1 _ mem, S.cells_le_floor, heap.top.low, high, Nat.le_add_right _ _,
      by change m.heap + 32 + 32 * out.length < _; omega⟩
  · intro small size g₂ le₂ rs
    let done := Codec.WroteEncoding S.c (start u) (u.1 + 32) out size
    have stable₂ : Codec.Stable g₂.nextVar done := by
      rintro s m v w hv ⟨m₀, h, wrote, payload, count, fits⟩
      exact ⟨m₀, (stable₁ u).mono le₂.vars s m₀ v w hv h, wrote, payload,
        Codec.Stable.eval rs _ s m v w hv count, fits⟩
    refine Codec.allocate_does (c := S.c) (post := post st) _ (32 * out.length + 32)
      S.lo _ g₂ done stable₂ (Codec.Reads.plus rs _) ?_ (fun _ _ _ exceeds _ _ => .inl exceeds) ?_
    · rintro s m ⟨m₀, h, wrote, _, count, _⟩
      refine ⟨by rw [Codec.eval_plus, count, ← BitVec.ofNat_add], by omega, ?_, ?_⟩
      · exact smallSize small h
      · rw [wrote.rest]
        exact h.1.2.1.machine rfl
    · intro base g₃ le₃ rb
      refine Sat.bind ((ok [base] g₃ ((le.trans le₂).trans le₃) rb).mono
        fun code _ runs => Sat.pure' ?_)
      rintro s m₂ ⟨m₁, ⟨m, h, wrote, payload, count, _⟩, _, grown, same, ptr, top⟩ bound
      obtain ⟨⟨env, heap, world, hold, scope⟩, at_, _, _, _⟩ := h
      have heq : m₁.heap = m.heap := by rw [wrote.rest]
      rw [heq] at ptr top
      rw [← at_] at payload wrote
      have addr : (base.eval S.c s.vars).toNat = m.heap := by
        rw [ptr, Codec.toNat_lit (by have := heap.high; omega)]
      simp only [Ir.Code.run, addr, hit_above heap.guarded, Bool.false_eq_true, ↓reduceIte, count]
      let m' := {m₂ with memory := m₂.memory.storeWord m.heap (BitVec.ofNat 256 (32 * out.length))}
      have extended : Codec.Grown m m' := by
        refine ⟨by unfold m'; dsimp; omega, grown.high, ?_, ?_⟩
        · intro i lt
          unfold m'
          simp only [Ir.Memory.storeWord, Ir.Memory.write_apart _ (.inl lt), same]
          exact (wrote.keep i (fun h => by have := h.1; omega)).symm
        · unfold m'
          rw [grown.rest, wrote.rest]
      refine (runs bytes).fresh (s := s) (m' := m') bound env heap world hold scope extended ?_
      simp only [Rep, List.map_cons, List.map_nil, ptr]
      refine stored heap extended (by rw [Nat.add_comm 32 (32 * _)]; exact top)
        (loadWord_storeWord_self _ _ _) ?_
      refine Eq.trans (Codec.wordsAt_agree ?_) payload
      intro i low _
      unfold m'
      simp only [Ir.Memory.storeWord, same]
      exact Ir.Memory.write_apart _ (.inr (by rw [U256.size_toBytes]; exact low))

theorem abiEncode_sat (mem : ⟨.tuple ts, xs, ws⟩ ∈ Γ) (below : Below Γ g.nextVar)
    (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.abiEncode (ts := ts)) ws use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (UnOp.abiEncode (ts := ts)).eval xs = .ok v → P v st)
        fun st => ((UnOp.abiEncode (ts := ts)).eval xs).bind (K · st) := by
  simp only [unOp]
  suffices built : Sat (abiBuffer ts ws use) g fun code g' =>
      S.Runs Γ g'.scratch code (P (Bytes.unpack (Values.encode ts xs)))
        (K (Bytes.unpack (Values.encode ts xs))) from
    built.mono fun _ _ runs => runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  cases dyn : Values.dynamic ts with
  | true => exact abi_dynamic mem below ok dyn
  | false =>
    rw [abiBuffer, ite_eq_right (by simp [dyn])]
    exact abi_static mem below ok dyn

end Compile.Sim.Setting
end Omegyu
