import Omegyu.Compile.Law.Codec.Copy
import Omegyu.Compile.Law.Lower.CompoundMemory

/-!
# Reading array elements in memory

The codec and expression lowering share element address arithmetic and
the proof that loading fresh variables reads the element's leaves.

Loading one word too many breaks `loadAt_does` in an isolated copy.
The unchanged copy checks.
-/

namespace Omegyu.Compile

namespace Sim

/-- Fresh variables are below the next. -/
theorem reads_range (n k : Nat) : Reads (n + k) ((List.range' n k).map .var) := by
  intro e mem u free
  obtain ⟨w, inn, rfl⟩ := List.mem_map.mp mem
  simp only [Ir.Expr.free, List.mem_singleton] at free
  subst free
  exact (List.mem_range'_1.mp inn).2

end Sim

namespace Codec

open LowerM Sim

/-- A slice of a memory copy holds the corresponding source words. -/
theorem wordsAt_copy_slice (M : Ir.Memory) (t P n skip k : Nat) (le : skip + 32 * k ≤ n) :
    wordsAt (M.write t (M.read P n)) (t + skip) k = wordsAt M (P + skip) k := by
  simp only [wordsAt]
  apply List.map_congr_left
  intro i mem
  simp only [List.mem_range] at mem
  rw [loadWord_wordOf, loadWord_wordOf]
  refine (wordOf_eq_iff _ _ _ _).mpr fun j lt => ?_
  simp only [Ir.Memory.write, Ir.Memory.size_read]
  rw [ite_eq_left (by omega), Ir.Memory.getD_read M (by omega)]
  congr 1
  omega

theorem Reads.times {n : Nat} {e : Ir.Expr} (reads : Sim.Reads n [e]) (k : Nat) :
    Sim.Reads n [times e k] := by
  unfold Compile.times
  split
  · exact Reads.lit _
  · split
    · exact reads
    · split
      · exact Reads.bin.mpr ⟨Reads.lit _, reads⟩
      · exact Reads.bin.mpr ⟨Reads.lit _, reads⟩

theorem Reads.itemAt {n : Nat} {p i : Ir.Expr} (rp : Sim.Reads n [p]) (ri : Sim.Reads n [i])
    (size : Nat) : Sim.Reads n [itemAt p i size] := by
  unfold Compile.itemAt
  split
  · exact Reads.plus rp _
  · exact Reads.bin.mpr ⟨Reads.plus rp _, Reads.times ri _⟩

/-- `times` of a number. -/
theorem times_eval (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) (k N : Nat)
    (at_ : e.eval c ρ = BitVec.ofNat 256 N) (kSmall : k < 2 ^ 256) (nSmall : N < 2 ^ 256)
    (fits : N * k < 2 ^ 256) :
    (times e k).eval c ρ = BitVec.ofNat 256 (N * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [Sim.eval_times c ρ e kSmall, at_, toNat_lit nSmall, toNat_lit fits, Nat.mod_eq_of_lt fits]

/-- The address of the value `I` of an array at `P` of values of `size`
words. -/
theorem itemAt_eval (c : Ir.Context) (ρ : Ir.Vars) (p i : Ir.Expr) (size P I : Nat)
    (hp : p.eval c ρ = BitVec.ofNat 256 P) (hi : i.eval c ρ = BitVec.ofNat 256 I)
    (sizeSmall : 32 * size < 2 ^ 256) (iSmall : I < 2 ^ 256)
    (fits : P + 32 + 32 * size * I < 2 ^ 256) :
    (itemAt p i size).eval c ρ = BitVec.ofNat 256 (P + 32 + 32 * size * I) := by
  unfold itemAt
  split
  · next w =>
    have hw : w.toNat = I := by
      have : (Ir.Expr.lit w).eval c ρ = w := rfl
      rw [this] at hi
      rw [hi, toNat_lit iSmall]
    rw [eval_plus, hp, hw, ← BitVec.ofNat_add, Nat.add_assoc]
  · show (plus p 32).eval c ρ + (times i (32 * size)).eval c ρ = _
    rw [eval_plus, hp, times_eval c ρ i (32 * size) I hi sizeSmall iSmall (by
      rw [Nat.mul_comm]; omega), ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.mul_comm I]

/-- Loading an element binds precisely its words to the fresh variables.
The address can depend on the current loop index. -/
theorem loadAt_does {c : Ir.Context} {Q : Lowering → Ir.Outcome → Prop} (addr : Ir.Expr)
    (k : Nat) (use : Use) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (stable : Stable g.nextVar pre) (reads : Sim.Reads g.nextVar [addr])
    (safe : ∀ s m, pre s m → (addr.eval c s.vars).toNat + 32 * k < 2 ^ 256 ∧
      ∀ cells, c.cells = some cells → cells.hi ≤ (addr.eval c s.vars).toNat)
    (cont : ∀ ws g', g.Le g' → Sim.Reads g'.nextVar ws → Sat (use ws) g' fun code g₂ =>
      Does c code (fun s m => pre s m ∧
        ws.map (·.eval c s.vars) = wordsAt m.memory (addr.eval c s.vars).toNat k) (Q g₂)) :
    Sat (loadAt addr k use) g fun code g₂ => Does c code pre (Q g₂) := by
  refine loadAt_sat k addr fun g' le next => ?_
  let vs := List.range' g.nextVar k
  have len : vs.length = k := List.length_range'
  have above : ∀ v ∈ vs, g.nextVar ≤ v := fun _ mem => (List.mem_range'_1.mp mem).1
  refine (cont (vs.map .var) g' le (by rw [next]; exact reads_range _ _)).mono
    fun code _ does s m hp => ?_
  have keep : ∀ (us : List Ir.Var) (ls : List U256) (s' : Ir.Scope), pre s' m →
      (∀ v ∈ us, g.nextVar ≤ v) → pre { s' with vars := s'.vars.bind us ls } m := by
    intro us
    induction us with
    | nil => exact fun _ _ h _ => h
    | cons v us ih =>
      intro ls s' h fresh
      exact ih ls.tail _ (stable s' m v (ls.headD 0) (fresh _ List.mem_cons_self) h)
        (fun u mem => fresh u (List.mem_cons_of_mem _ mem))
  obtain ⟨fits, clear⟩ := safe s m hp
  rw [run_loadsAt c code vs addr s m _ (fun cells h => .inl (clear cells h))
    reads above rfl (by rwa [len])]
  refine does _ m ⟨keep vs _ s hp above, ?_⟩
  have eq := reads.eval_bind c s.vars above (wordsAt m.memory (addr.eval c s.vars).toNat vs.length)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
  simp only [eq, List.map_map]
  change vs.map (s.vars.bind vs _) = _
  rw [map_bound vs List.nodup_range' (by simp [wordsAt]), len]

/-- A word read from memory into a fresh variable, outside the guarded
cells. -/
theorem does_mload_at {c : Ir.Context} {v : Ir.Var} {a : Ir.Expr} {rest : Ir.Code}
    {pre : Ir.Scope → Ir.Machine → Prop} {post : Ir.Outcome → Prop} (n : Nat) (fresh : n ≤ v)
    (stable : Stable n pre) (reads : Sim.Reads n [a])
    (clear : ∀ s m, pre s m → ∀ g, c.cells = some g → g.hi ≤ (a.eval c s.vars).toNat)
    (k : Does c rest (fun s m => pre s m ∧
      (Ir.Expr.var v).eval c s.vars = m.memory.loadWord (a.eval c s.vars).toNat) post) :
    Does c (.mload v a rest) pre post := by
  intro s m h
  simp only [Ir.Code.run, hit_above (clear s m h), Bool.false_eq_true, ↓reduceIte]
  refine k _ m ⟨stable s m v _ fresh h, ?_⟩
  have same := (Stable.eval reads (a.eval c s.vars)) s m v
    (m.memory.loadWord (a.eval c s.vars).toNat) fresh rfl
  simp only at same
  rw [same]
  simp [Ir.Expr.eval, Ir.Vars.set]

theorem stable_loaded {c : Ir.Context} {n : Nat} {v : Ir.Var} {a : Ir.Expr}
    (readsV : Sim.Reads n [.var v]) (readsA : Sim.Reads n [a]) :
    Stable n fun s m =>
      (Ir.Expr.var v).eval c s.vars = m.memory.loadWord (a.eval c s.vars).toNat := by
  intro s m u w le h
  have hv := (Stable.eval readsV _) s m u w le h
  have ha := (Stable.eval readsA (a.eval c s.vars)) s m u w le rfl
  simp only at hv ha ⊢
  rw [ha]
  exact hv

end Codec

end Omegyu.Compile
