import Omegyu.Compile.Law.Codec.Measure
import Omegyu.Compile.Law.Codec.Wire

/-!
# Hashing a serialized value

A mapping appends its slot to the counted key. An indexed compound
argument hashes only the in-place serialization. In both cases the
compiler subtracts the starting address from the end address in bytes.

In a copy of `hashSerial`, reversing the format choice, omitting the
slot write, dropping the slot from the length, or reversing the
subtraction each broke `hashSerial_sat`. Bypassing the size check and
omitting the slot from the measured size also broke the proof. The
unchanged copy checked.
-/

namespace Omegyu.Compile.Sim.Setting

open LowerM

variable {S : Setting} {Γ : Pairs Ty.denote Words}

/-- Append the extra words after the serialized value and hash exactly
the resulting byte range. The machine retains all live input values. -/
theorem run_serial_hash {s : Ir.Scope} {m m₁ : Ir.Machine}
    {buffer stop : Ir.Expr} {out suffix : List U256} {extra : List Ir.Expr}
    (heap : Heap S.c S.lo m) (ptr : buffer.eval S.c s.vars = BitVec.ofNat 256 m.heap)
    (w : Codec.Wrote m m₁ (Codec.Within m.heap (32 * out.length)))
    (words : wordsAt m₁.memory m.heap out.length = out)
    (pos : stop.eval S.c s.vars = BitVec.ofNat 256 (m.heap + 32 * out.length))
    (vals : extra.map (·.eval S.c s.vars) = suffix)
    (fits : m.heap + 32 * (out.length + suffix.length) < 2 ^ 256)
    (v : Ir.Var) (k : Ir.Code) :
    ∃ m₂, m₂ = { m with memory := m₂.memory } ∧ Retains S.floor m m₂ ∧
      (storeAt stop extra (.keccak v buffer
        (.bin .sub (plus stop (32 * extra.length)) buffer) k)).run S.c s m₁ =
        k.run S.c { s with vars := s.vars.set v (keccakWords (out ++ suffix)) } m₂ := by
  let T := m.heap + 32 * out.length
  let m₂ := { m₁ with memory := storedAt m₁.memory T suffix }
  have len := congrArg List.length vals
  rw [List.length_map] at len
  have second := Codec.Wrote.storedAt m₁ T suffix
  have both : Codec.Wrote m m₂ (fun i => m.heap ≤ i) :=
    w.trans second (fun i h => h.1) (fun i h => Nat.le_trans (Nat.le_add_right _ _) h.1)
  refine ⟨m₂, both.rest, fun _ _ _ h =>
    Codec.Leaves.wrote both (fun _ h => h) heap.high h, ?_⟩
  have clear : ∀ cell, S.c.cells = some cell → cell.hi ≤ T :=
    fun cell h => Nat.le_trans (heap.guarded cell h) (Nat.le_add_right _ _)
  rw [run_storeAt S.c s _ _ _ _ T clear (by rw [pos, Codec.toNat_ofNat_lt (by omega)])
    (by unfold T; omega), vals]
  have read : m₂.memory.read m.heap (32 * (out.length + suffix.length)) =
      wordBytes (out ++ suffix) := by
    rw [Codec.read_wordsAt, Codec.wordsAt_append, Codec.wordsAt_wrote second
      (fun i _ lt h => Nat.not_le_of_lt lt h.1), words]
    have last := wordsAt_storedAt m₁.memory T suffix 0 suffix.length (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero, List.take_length] at last
    rw [show wordsAt m₂.memory (m.heap + 32 * out.length) suffix.length = suffix from last]
  have size : ((Ir.Expr.bin .sub (plus stop (32 * extra.length)) buffer).eval S.c s.vars).toNat =
      32 * (out.length + suffix.length) := by
    change ((plus stop (32 * extra.length)).eval S.c s.vars - buffer.eval S.c s.vars).toNat = _
    rw [Codec.eval_plus, pos, ptr, ← BitVec.ofNat_add, len, Nat.add_assoc, ← Nat.mul_add,
      BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, Codec.toNat_ofNat_lt (by omega)]
  have start : (buffer.eval S.c s.vars).toNat = m.heap := by
    rw [ptr, Codec.toNat_ofNat_lt (by omega)]
  change (Ir.Code.keccak _ _ _ _).run S.c s m₂ = _
  simp only [Ir.Code.run, size, start, hit_above heap.guarded, Bool.false_eq_true, ↓reduceIte, read]
  rfl

theorem hashSerial_sat {τ : Ty} {x : τ.denote} {ws : List Ir.Expr}
    {slot : Option Ir.Expr} {suffix : List U256}
    (mem : ⟨τ, x, ws⟩ ∈ Γ) (dyn : τ.dynamic = true)
    (extra : ∀ ρ m, Env S.c Γ ρ m S.floor → slot.toList.map (·.eval S.c ρ) = suffix)
    {g : Lowering} (below : Below Γ g.nextVar)
    {use : Ir.Expr → LowerM Ir.Code} {P : State → Prop} {R : State → Except Failure (S.β × State)}
    (cont : ∀ g₁, g.Le g₁ → Sat (use (.var g₁.nextVar)) { g₁ with nextVar := g₁.nextVar + 1 }
      fun k g₂ => S.Runs
        (⟨.u256, keccakWords (Codec.serialWords slot.isSome τ x ++ suffix), [.var g₁.nextVar]⟩ :: Γ)
        g₂.scratch k P R) :
    Sat (hashSerial slot τ ws use) g fun code g' => S.Runs Γ g'.scratch code P R := by
  let out := Codec.serialWords slot.isSome τ x
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
      P st ∧ S.Active s.joins s.next m
  let post (st : State) (g' : Lowering) (o : Ir.Outcome) :=
    g'.scratch ≤ S.lo → Final S.ok o (R st)
  have stable (st : State) : Codec.Stable g.nextVar (pre st) :=
    fun s m v w le ⟨env, rest⟩ => ⟨env.set below le w, rest⟩
  unfold hashSerial
  let fmt := if slot.isSome then Codec.Format.key else .topic
  refine (Sat.forall (default : State) fun st =>
    Codec.outputBuffer_does (S := S) (post := post st) _ _ (Codec.measureLaw fmt τ x) _
      (fun _ _ exceeds _ => .inl exceeds) (stable st) (below _ mem)
      (fun _ _ hp => ⟨hp.2.1, hp.1 _ mem⟩) ?_).mono
    fun _ _ d bound s st m env heap world hold scope =>
      d st s m ⟨env, heap, world, hold, scope⟩ bound
  intro buffer g₁ le₁ rp
  let start (u : Nat × List U256) (s : Ir.Scope) (m : Ir.Machine) :=
    pre st s m ∧ m.heap = u.1 ∧ ws.map (·.eval S.c s.vars) = u.2 ∧
    buffer.eval S.c s.vars = BitVec.ofNat 256 m.heap ∧
    m.heap + 32 * (out.length + suffix.length) < 2 ^ 256
  have rw₁ := (below _ mem).mono le₁.vars
  have stable₁ (u) : Codec.Stable g₁.nextVar (start u) := by
    rintro s m v w le ⟨h, eq, vals, ptr, fits⟩
    exact ⟨(stable st).mono le₁.vars s m v w le h, eq,
      Codec.Stable.evals rw₁ _ s m v w le vals, Codec.Stable.eval rp _ s m v w le ptr, fits⟩
  refine (Sat.forall (ι := Nat × List U256) (0, []) fun u =>
    Codec.serialLaw slot.isSome τ x (c := S.c) (post := post st) ws buffer u.2 u.1 S.floor _
      g₁ (start u) (stable₁ u) rw₁ rp ?_ ?_).mono fun _ _ each => ?_
  · rintro s m ⟨⟨env, heap, _⟩, at_, vals, ptr, fits⟩
    rw [← at_, ← vals]
    exact ⟨ptr, rfl, env _ mem, S.cells_le_floor, heap.top.low, heap.high,
      Nat.le_refl _, Nat.lt_of_le_of_lt (Nat.add_le_add_left
        (Nat.mul_le_mul_left 32 (Nat.le_add_right _ _)) _) fits⟩
  · intro stop g₂ le₂ _
    have le := le₁.trans le₂
    refine Sat.bind (Sat.freshVar' (Sat.bind ((cont g₂ le).mono fun k _ runs => Sat.pure' ?_)))
    rintro s m₁ ⟨m, ⟨⟨env, heap, world, hold, scope⟩, at_, _, ptr, fits⟩, wrote, words, pos⟩ bound
    rw [← at_] at wrote words pos
    obtain ⟨m₂, rest, keep, result⟩ := run_serial_hash (S := S) (out := out) heap ptr wrote
      words pos (extra _ _ env) fits
      g₂.nextVar k
    rw [result]
    have fresh := (keep.env env).fresh (below.mono le.vars) (τ := .u256) rfl
      (keccakWords (out ++ suffix))
    rw [wordOf_u256] at fresh
    refine runs bound _ st m₂ fresh ?_ ?_ hold (scope.later keep)
    · rw [rest]
      exact heap.machine rfl
    · rw [rest]
      exact world.machine rfl rfl rfl rfl rfl
  · rintro s m ⟨hp, ptr, room⟩
    refine each (m.heap, ws.map (·.eval S.c s.vars)) s m ⟨hp, rfl, rfl, ptr, ?_⟩
    have len : suffix.length = slot.toList.length := by
      rw [← extra _ _ hp.1, List.length_map]
    rw [len]
    rcases room with static | measured
    · exact Codec.serial_fits slot.isSome dyn static (hp.1 _ mem) hp.2.1.high
    · have size : fmt.words τ x = out.length := by
        unfold fmt out Codec.serialWords
        cases slot.isSome <;> rfl
      rw [size] at measured
      omega

end Omegyu.Compile.Sim.Setting
