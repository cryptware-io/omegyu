import Omegyu.Compile.Law.Lower.StoredCode
import Omegyu.Compile.Law.Lower.StoredRoute
import Omegyu.Compile.Law.Codec.Read
import Omegyu.Compile.Law.Codec.Load
import Omegyu.Compile.Law.Lower.HashSerial

/-!
# The slot of a stored value

`slotOf_route`: from a slot that is a source variable's value,
the steps reach the slot `Slot.reach` gives of the way's trace. A mapping
hashes the key followed by the slot so far. Static keys use scratch memory
and dynamic keys use space above the heap. Members and alternatives shift the slot by their
offset. A list hashes its slot, then advances by the index times the span
of one element.

Mutations the proofs reject, on 2026-12-13, each made to copies of the
definitions with the proofs' text unchanged (the copies unchanged pass):

| Change | Rejected by |
|---|---|
| `hashed` writes the words of a key of several words in reverse order | `slotOf_route` |
| Advance a literal list base by one after hashing | `elements_sat` |
| Write a runtime slot at 32 or hash only 31 bytes | `elements_sat` |
| Use stride one or truncate the stride to 128 bits | `slotOf_route` |
-/

namespace Omegyu.Compile.Sim

open LowerM

theorem storeWords_snoc (e : Ir.Expr) (rest : Ir.Code) :
    ∀ (offset : Nat) (ws : List Ir.Expr), storeWords offset (ws ++ [e]) rest =
      storeWords offset ws (.mstore (lit (offset + 32 * ws.length)) e rest)
  | offset, [] => by simp [storeWords]
  | offset, w :: ws => by
    simp only [List.cons_append, storeWords, List.length_cons]
    rw [storeWords_snoc e rest (offset + 32) ws,
      show offset + 32 + 32 * ws.length = offset + 32 * (ws.length + 1) by omega]

namespace Setting

variable {S : Setting}

/-- Words written to scratch memory and hashed: the hash of their values,
in a fresh variable, with the words in memory below `lo`. -/
theorem run_hashWords {s : Ir.Scope} {m : Ir.Machine} {xs : List Ir.Expr} {v : Ir.Var}
    {code : Ir.Code} (bound : 32 * xs.length ≤ S.lo) (heap : Heap S.c S.lo m) :
    (storeWords 0 xs (.keccak v (lit 0) (lit (32 * xs.length)) code)).run S.c s m =
      code.run S.c { s with vars := s.vars.set v (keccakWords (xs.map (·.eval S.c s.vars))) }
        { m with memory := m.memory.write 0 (wordBytes (xs.map (·.eval S.c s.vars))) } := by
  have lt : 32 * xs.length < 2 ^ 256 := by have := heap.low; have := heap.high; omega
  rw [run_storeWords S.c s _ 0 xs m (by omega)
    fun cells found => by have := S.guard cells found; omega]
  have miss : Ir.Cells.hit S.c.cells 0 (32 * xs.length) = false :=
    Ir.Cells.hit_below (fun cells found => S.guard cells found) (by omega)
  have read : (m.memory.write 0 (wordBytes (xs.map (·.eval S.c s.vars)))).read 0
      (32 * xs.length) = wordBytes (xs.map (·.eval S.c s.vars)) := by
    have := Ir.Memory.read_write_self m.memory 0 (wordBytes (xs.map (·.eval S.c s.vars)))
    rwa [size_wordBytes, List.length_map] at this
  simp only [Ir.Code.run, lit, Ir.Expr.eval]
  rw [show (BitVec.ofNat 256 0).toNat = 0 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, miss]
  simp only [Bool.false_eq_true, ↓reduceIte, read]
  rfl

/-- Computing the start of the elements of a storage list. The compiler
can hash a literal slot at compile time. Otherwise the slot is hashed
in scratch memory. Both give the same word. -/
theorem elements_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {slot : Ir.Expr} {start : U256}
    {use : Ir.Expr → LowerM Ir.Code} {P : State → Prop}
    {R : State → Except Failure (S.β × State)} (ready : S.Ready g)
    (mem : ⟨.u256, start, [slot]⟩ ∈ Γ) (below : Below Γ g.nextVar)
    (cont : ∀ first g₁, g.Le g₁ →
      Below (⟨.u256, keccakWords [start], [first]⟩ :: Γ) g₁.nextVar →
      Sat (use first) g₁ fun code g₂ =>
        S.Runs (⟨.u256, keccakWords [start], [first]⟩ :: Γ) g₂.scratch code P R) :
    Sat (elements slot use) g fun code g' => S.Runs Γ g'.scratch code P R := by
  unfold elements
  split
  · next w =>
    refine (cont _ g (.refl _) (Below.cons (Reads.lit _ _) below)).mono fun _ _ runs =>
      runs.weaken fun ρ m env => env.known rfl ?_
    have eq : w = start := (env.word rfl mem).trans (wordOf_u256 _)
    rw [wordOf_u256, keccakWords, wordBytes_cons, wordBytes_nil, ByteArray.append_empty, eq]
    rfl
  · refine Sat.bind (Sat.freshVar' (Sat.bind ?_))
    refine (sat_withLe (cont _ _ (le_fresh g)
      (Below.cons (Reads.var (Nat.lt_succ_self _)) (below.mono (le_fresh g).vars)))).mono
      fun code g' ⟨le, runs⟩ => Sat.pure' ?_
    intro bound s st m env heap world hold active
    have room : 32 ≤ S.lo := by
      have := ready.scratch
      have h : g.scratch ≤ g'.scratch := le.scratch
      omega
    have hash := run_hashWords (S := S) (s := s) (v := g.nextVar) (code := code)
      (xs := [slot]) (by simpa using room) heap
    simp only [storeWords, List.length_singleton, Nat.mul_one] at hash
    rw [hash]
    have val := (env.word rfl mem).trans (wordOf_u256 _)
    simp only [List.map_cons, List.map_nil, val]
    have agree : ∀ i, S.floor ≤ i →
        m.memory i = (m.memory.write 0 (wordBytes [start])) i := fun i h =>
      (Ir.Memory.write_apart _ (.inr (by
        rw [size_wordBytes, List.length_singleton]
        have := S.scratch_le_floor
        omega))).symm
    have fresh := (env.scratch agree).fresh below (τ := .u256) rfl (keccakWords [start])
    rw [wordOf_u256] at fresh
    exact runs bound _ st _ fresh (heap.machine rfl) (world.machine rfl rfl rfl rfl rfl)
      hold (active.later (Retains.scratch agree rfl))

/-- The stride is an EVM word. Arbitrarily large source strides and
index products reduce modulo the word width at the final address. -/
theorem item_offset (c : Ir.Context) (ρ : Ir.Vars) (i : Ir.Expr) (span : Nat) :
    (times i (span % 2 ^ 256)).eval c ρ =
      BitVec.ofNat 256 ((i.eval c ρ).toNat * span) := by
  apply BitVec.eq_of_toNat_eq
  rw [eval_times _ _ _ (Nat.mod_lt _ (by decide)), BitVec.toNat_ofNat,
    Nat.mul_mod (i.eval c ρ).toNat span, Nat.mod_eq_of_lt (i.eval c ρ).isLt]

/-- Steps toward a place compute its slot: from a slot that is a source
variable's value, the one `Slot.reach` gives of the way's trace. -/
theorem slotOf_route {Γ : Pairs Ty.denote Words} {σ ρ : Shape} {ks : List (Toward Words)}
    {way : List Step} (tw : Route Γ σ ks way ρ) :
    ∀ (Γ' : Pairs Ty.denote Words), (∀ q ∈ Γ, q ∈ Γ') → ∀ (e : Ir.Expr) (start : U256)
      (g : Lowering) (use : Ir.Expr → LowerM Ir.Code) (P : State → Prop)
      (R : State → Except Failure (S.β × State)), S.Ready g → ⟨.u256, start, [e]⟩ ∈ Γ' →
      Below Γ' g.nextVar →
      (∀ e' g₁, g.Le g₁ →
        Below (⟨.u256, Slot.reach keccakWords start (σ.trace way 0), [e']⟩ :: Γ') g₁.nextVar →
        Sat (use e') g₁ fun code g₂ =>
          S.Runs (⟨.u256, Slot.reach keccakWords start (σ.trace way 0), [e']⟩ :: Γ')
            g₂.scratch code P R) →
      Sat (slotOf e ks use) g fun code g' => S.Runs Γ' g'.scratch code P R := by
  -- Where the steps end, the slot is the start.
  have here : ∀ {σ : Shape} (Γ' : Pairs Ty.denote Words) (e : Ir.Expr) (start : U256)
      (g : Lowering) (use : Ir.Expr → LowerM Ir.Code) (P : State → Prop)
      (R : State → Except Failure (S.β × State)), ⟨.u256, start, [e]⟩ ∈ Γ' →
      Below Γ' g.nextVar →
      (∀ e' g₁, g.Le g₁ →
        Below (⟨.u256, Slot.reach keccakWords start (σ.trace [] 0), [e']⟩ :: Γ') g₁.nextVar →
        Sat (use e') g₁ fun code g₂ =>
          S.Runs (⟨.u256, Slot.reach keccakWords start (σ.trace [] 0), [e']⟩ :: Γ')
            g₂.scratch code P R) →
      Sat (slotOf e [] use) g fun code g' => S.Runs Γ' g'.scratch code P R := by
    intro σ Γ' e start g use P R mem below cont
    simp only [slotOf]
    rw [Shape.trace_nil, Slot.reach_nil] at cont
    refine (cont e g (.refl g) (Below.cons (below _ mem) below)).mono fun code g' runs => ?_
    exact runs.weaken fun ρ m env => env.cons (env _ mem)
  induction tw with
  | nil =>
    intro Γ' _ e start g use P R _ mem below cont
    exact here Γ' e start g use P R mem below cont
  | tag =>
    intro Γ' _ e start g use P R _ mem below cont
    exact here Γ' e start g use P R mem below cont
  | count =>
    intro Γ' _ e start g use P R _ mem below cont
    exact here Γ' e start g use P R mem below cont
  | @item shape ρ i ws ks way idx _ ih =>
    intro Γ' sub e start g use P R ready mem below cont
    have trace : Slot.reach keccakWords start ((Shape.list shape).trace (.item i :: way) 0) =
        Slot.reach keccakWords (keccakWords [start] + BitVec.ofNat 256 (i.toNat * shape.span))
          (shape.trace way 0) := by
      simp only [Shape.trace]
      rw [Slot.reach_hop, Slot.reach_shift]
      rfl
    rw [trace] at cont
    simp only [slotOf]
    refine Sat.bind (oneWord_sat fun index h => ?_)
    subst ws
    refine elements_sat ready mem below fun first g₁ le₁ below₁ => ?_
    let offset := times index (shape.span % 2 ^ 256)
    let addr := sum first offset
    let base := keccakWords [start] + BitVec.ofNat 256 (i.toNat * shape.span)
    have reads : Reads g₁.nextVar [addr] := Codec.Reads.sum (below₁ _ List.mem_cons_self)
      (Codec.Reads.times ((below _ (sub _ idx)).mono le₁.vars) _)
    refine (ih (⟨.u256, base, [addr]⟩ :: Γ') (fun q m => List.mem_cons_of_mem _ (sub q m))
      addr base g₁ use P R (ready.mono le₁) List.mem_cons_self
      (Below.cons reads (below.mono le₁.vars)) ?_).mono
      fun _ _ runs => runs.weaken fun vars m env => env.tail.known rfl ?_
    · intro e' g₂ le₂ below₂
      refine (cont e' g₂ (le₁.trans le₂) fun q m => ?_).mono
        fun _ _ runs => runs.weaken fun vars m env => env.tail.tail.cons (env _ List.mem_cons_self)
      rcases List.mem_cons.mp m with rfl | m
      · exact below₂ _ List.mem_cons_self
      · exact below₂ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    · have hash : first.eval S.c vars = keccakWords [start] :=
        (env.word rfl List.mem_cons_self).trans (wordOf_u256 _)
      have value : index.eval S.c vars = i :=
        (env.tail.word rfl (sub _ idx)).trans (wordOf_u256 _)
      rw [wordOf_u256, Codec.eval_sum, hash, item_offset, value]
  | @key κ rest ρ k ws ks way memk _ ih =>
    intro Γ' sub e start g use P R ready mem below cont
    have trace : Slot.reach keccakWords start
        ((Shape.map κ rest).trace (.key (κ.encode k) :: way) 0) =
          Slot.reach keccakWords (keccakWords (κ.encode k ++ [start])) (rest.trace way 0) := by
      simp only [Shape.trace]
      rw [Slot.reach_hop]
    rw [trace] at cont
    simp only [slotOf]
    have memk' := sub _ memk
    -- The slot of the entry is a fresh variable, whichever code computes it.
    have next : ∀ g₁ : Lowering, g.Le g₁ → S.Ready { g₁ with nextVar := g₁.nextVar + 1 } →
        Sat (slotOf (.var g₁.nextVar) ks use) { g₁ with nextVar := g₁.nextVar + 1 }
          fun code g' => g₁.scratch ≤ g'.scratch ∧ S.Runs
            (⟨.u256, keccakWords (κ.encode k ++ [start]), [.var g₁.nextVar]⟩ :: Γ') g'.scratch
            code P R := by
      intro g₁ le₁ ready₁
      refine (sat_withLe (ih (⟨.u256, keccakWords (κ.encode k ++ [start]), [.var g₁.nextVar]⟩ ::
        Γ') (fun q m => List.mem_cons_of_mem _ (sub q m)) (.var g₁.nextVar) _ _ use P R ready₁
        List.mem_cons_self (Below.cons (Reads.var (Nat.lt_succ_self _))
          (below.mono (Nat.le_trans le₁.vars (Nat.le_succ _)))) ?_)).mono
        fun code g' ⟨le', runs⟩ => ⟨le'.scratch, runs⟩
      intro e' g₂ le₂ below₂
      refine (cont e' g₂ (le₁.trans ((le_fresh g₁).trans le₂)) fun q m => ?_).mono
        fun code g₃ runs => runs.weaken fun ρ m env q mem' => ?_
      · rcases List.mem_cons.mp m with rfl | m
        · exact below₂ _ List.mem_cons_self
        · exact below₂ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
      · rcases List.mem_cons.mp mem' with rfl | mem'
        · exact env _ List.mem_cons_self
        · exact env _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem'))
    by_cases static : κ.dynamic = false
    case neg =>
      have dyn : κ.dynamic = true := by simpa using static
      simp only [hashed, dyn, ↓reduceIte]
      refine hashSerial_sat (suffix := [start]) memk' dyn ?_ below ?_
      · intro vars m env
        simp only [Option.toList_some, List.map_cons, List.map_nil, env.word rfl mem, wordOf_u256]
      · intro g₁ le
        exact (next g₁ le (ready.mono (le.trans (le_fresh g₁)))).mono fun _ _ h => h.2
    -- The key's words and the slot, hashed, are the entry's slot.
    have hashes : ∀ (v : Ir.Var) (code : Ir.Code) (g' : Lowering),
        32 * (ws.length + 1) ≤ g'.scratch →
        S.Runs (⟨.u256, keccakWords (κ.encode k ++ [start]), [.var v]⟩ :: Γ') g'.scratch code P R →
        Below Γ' v →
        S.Runs Γ' g'.scratch (storeWords 0 (ws ++ [e])
          (.keccak v (lit 0) (lit (32 * (ws ++ [e]).length)) code)) P R := by
      intro v code g' wide runs below' bound s st m env heap world hold scope
      have length : (ws ++ [e]).length = ws.length + 1 := by simp
      rw [run_hashWords (by rw [length]; omega) heap]
      have key : ws.map (·.eval S.c s.vars) = κ.encode k :=
        Codec.encode_of_leaves κ static k _ (env _ memk')
      have slot : e.eval S.c s.vars = start := (env.word rfl mem).trans (wordOf_u256 start)
      have words : (ws ++ [e]).map (·.eval S.c s.vars) = κ.encode k ++ [start] := by
        rw [List.map_append, key]
        simp [slot]
      rw [words]
      have := S.scratch_le_floor
      have agree : ∀ i, S.floor ≤ i →
          m.memory i = (m.memory.write 0 (wordBytes (κ.encode k ++ [start]))) i := fun i le =>
        (Ir.Memory.write_apart _ (Or.inr (by
          rw [size_wordBytes, ← words, List.length_map, length]; omega))).symm
      have fresh := (env.scratch agree).fresh below' (τ := .u256) rfl
        (keccakWords (κ.encode k ++ [start]))
      rw [wordOf_u256] at fresh
      exact runs bound _ st _ fresh (heap.machine rfl) (world.machine rfl rfl rfl rfl rfl) hold
        (scope.later (Retains.scratch agree rfl))
    simp only [hashed, static, Bool.false_eq_true, ↓reduceIte]
    by_cases single : ∃ w, ws = [w]
    · obtain ⟨w, rfl⟩ := single
      simp only [hashedWith]
      refine Sat.bind (Sat.freshVar' (Sat.bind ((next g (.refl g)
        (ready.mono (le_fresh g))).mono fun code g' ⟨grew, runs⟩ => Sat.pure' ?_)))
      exact hashes g.nextVar code g' (Nat.le_trans ready.scratch grew) runs below
    · have other : ∀ w, ws ≠ [w] := fun w same => single ⟨w, same⟩
      split
      · next w => exact absurd rfl (other w)
      · refine Sat.bind (Sat.reserve' (Sat.bind (Sat.freshVar' (Sat.bind ?_))))
        have le := le_reserve g (32 * (ws.length + 1))
        refine (next _ le (ready.mono (le.trans (le_fresh _)))).mono
          fun code g' ⟨grew, runs⟩ => Sat.pure' ?_
        have stored := hashes g.nextVar code g' (Nat.le_trans (Nat.le_max_right _ _) grew) runs
          below
        rwa [storeWords_snoc, List.length_append, List.length_singleton, Nat.zero_add] at stored
  | @fst a b ρ ks way _ ih =>
    intro Γ' sub e start g use P R ready mem below cont
    exact ih Γ' sub e start g use P R ready mem below cont
  | @snd a b ρ ks way _ ih =>
    intro Γ' sub e start g use P R ready mem below cont
    simp only [slotOf]
    have trace : Slot.reach keccakWords start ((Shape.prod a b).trace (.snd :: way) 0) =
        Slot.reach keccakWords (start + BitVec.ofNat 256 a.span) (b.trace way 0) := by
      simp only [Shape.trace]
      exact Slot.reach_shift _ _ _ _
    rw [trace] at cont
    exact skip_sat ih sub ready mem below cont
  | @alt alts a ρ ks way m _ ih =>
    intro Γ' sub e start g use P R ready mem below cont
    simp only [slotOf]
    have trace : Slot.reach keccakWords start ((Shape.sum alts).trace (.alt m.index :: way) 0) =
        Slot.reach keccakWords (start + BitVec.ofNat 256 (1 + Shape.spans (alts.take m.index)))
          (a.trace way 0) := by
      simp only [Shape.trace, Shape.traceAlts_get alts m.index (Shape.Alt.get m),
        Slot.shift_shift]
      exact Slot.reach_shift _ _ _ _
    rw [trace] at cont
    exact skip_sat ih sub ready mem below cont
where
  /-- Steps after a move of `n` slots: the slot moved, a source variable. -/
  skip_sat {Γ : Pairs Ty.denote Words} {σ : Shape} {ks : List (Toward Words)} {way : List Step}
      {n : Nat}
      (ih : ∀ (Γ' : Pairs Ty.denote Words), (∀ q ∈ Γ, q ∈ Γ') → ∀ (e : Ir.Expr) (start : U256)
        (g : Lowering) (use : Ir.Expr → LowerM Ir.Code) (P : State → Prop)
        (R : State → Except Failure (S.β × State)), S.Ready g → ⟨.u256, start, [e]⟩ ∈ Γ' →
        Below Γ' g.nextVar →
        (∀ e' g₁, g.Le g₁ →
          Below (⟨.u256, Slot.reach keccakWords start (σ.trace way 0), [e']⟩ :: Γ') g₁.nextVar →
          Sat (use e') g₁ fun code g₂ =>
            S.Runs (⟨.u256, Slot.reach keccakWords start (σ.trace way 0), [e']⟩ :: Γ')
              g₂.scratch code P R) →
        Sat (slotOf e ks use) g fun code g' => S.Runs Γ' g'.scratch code P R)
      {Γ' : Pairs Ty.denote Words} (sub : ∀ q ∈ Γ, q ∈ Γ') {e : Ir.Expr} {start : U256}
      {g : Lowering} {use : Ir.Expr → LowerM Ir.Code} {P : State → Prop}
      {R : State → Except Failure (S.β × State)} (ready : S.Ready g)
      (mem : ⟨.u256, start, [e]⟩ ∈ Γ') (below : Below Γ' g.nextVar)
      (cont : ∀ e' g₁, g.Le g₁ → Below (⟨.u256, Slot.reach keccakWords
          (start + BitVec.ofNat 256 n) (σ.trace way 0), [e']⟩ :: Γ') g₁.nextVar →
        Sat (use e') g₁ fun code g₂ => S.Runs (⟨.u256, Slot.reach keccakWords
          (start + BitVec.ofNat 256 n) (σ.trace way 0), [e']⟩ :: Γ') g₂.scratch code P R) :
      Sat (slotOf (plus e n) ks use) g fun code g' => S.Runs Γ' g'.scratch code P R := by
    have known : ∀ ρ m, Env S.c Γ' ρ m S.floor →
        Env S.c (⟨.u256, start + BitVec.ofNat 256 n, [plus e n]⟩ :: Γ') ρ m S.floor :=
      fun ρ m env => env.known rfl (by rw [eval_plus, env.word rfl mem, wordOf_u256, wordOf_u256])
    refine (ih (⟨.u256, start + BitVec.ofNat 256 n, [plus e n]⟩ :: Γ')
      (fun q m => List.mem_cons_of_mem _ (sub q m)) (plus e n) _ g use P R ready
      List.mem_cons_self (Below.cons ((below _ mem).plus n) below) ?_).mono
      fun code g' runs => runs.weaken known
    intro e' g₁ le₁ below₁
    refine (cont e' g₁ le₁ fun q m => ?_).mono fun code g₂ runs =>
      runs.weaken fun ρ m env q mem' => ?_
    · rcases List.mem_cons.mp m with rfl | m
      · exact below₁ _ List.mem_cons_self
      · exact below₁ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    · rcases List.mem_cons.mp mem' with rfl | mem'
      · exact env _ List.mem_cons_self
      · exact env _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem'))

end Setting

end Omegyu.Compile.Sim
