import Omegyu.Compile.Law.Codec.Allocate

/-!
# Allocating memory for an expression

An expression can initialize the new region and pass its pointer to the
continuation. Its inputs, including any earlier dynamic values, remain live
through the allocation and initialization.

On isolated copies of `needsSpace`, accepting a minimum of exactly
2^64 bytes or panicking with 0x11 broke `needsSpace_sat`. The unchanged
copy checks. In `buffer`, incrementing the length word, shifting the
payload one word forward or omitting the header from the allocation
broke the store proof now shared in `initialize_buffer`.
-/

namespace Omegyu.Compile.Sim.Setting

open LowerM

variable {S : Setting} {Γ : Pairs Ty.denote Words} {g : Lowering}
  {P : State → Prop} {R : State → Except Failure (S.β × State)}

theorem needsSpace_sat {n : Nat} {k : LowerM Ir.Code}
    (cont : n < 2 ^ 64 → Sat k g fun code g' => S.Runs Γ g'.scratch code P R) :
    Sat (needsSpace n k) g fun code g' => S.Runs Γ g'.scratch code P R := by
  unfold needsSpace
  split
  · next fits => exact cont (Nat.lt_succ_of_le fits)
  · next over =>
    exact Sat.pure' fun _ _ _ _ _ _ _ _ _ => .inl (Nat.lt_of_not_ge over)

/-- The continuation starts with the old heap as its pointer and an
unchanged memory. The size may depend on the source variables. -/
theorem allocate_sat {size : Ir.Expr} {n : Nat} {k : Ir.Expr → LowerM Ir.Code}
    (below : Below Γ g.nextVar) (reads : Reads g.nextVar [size])
    (eval : ∀ (s : Ir.Scope) m, Env S.c Γ s.vars m S.floor → Heap S.c S.lo m →
      size.eval S.c s.vars = BitVec.ofNat 256 n ∧ n % 32 = 0 ∧ n < 2 ^ 192)
    (cont : ∀ p g₁, g.Le g₁ → Reads g₁.nextVar [p] → Sat (k p) g₁ fun code g₂ =>
      g₂.scratch ≤ S.lo → ∀ (s : Ir.Scope) st m, Env S.c Γ s.vars m S.floor → Heap S.c S.lo m →
      World S.l S.used S.models st m → P st → S.Active s.joins s.next m →
      p.eval S.c s.vars = BitVec.ofNat 256 m.heap → m.heap + n < 2 ^ 64 →
      Final S.ok (code.run S.c s { m with heap := m.heap + n }) (R st)) :
    Sat (allocate size k) g fun code g' => S.Runs Γ g'.scratch code P R := by
  suffices each : Sat (allocate size k) g fun code g' =>
      ∀ st, g'.scratch ≤ S.lo → ∀ (s : Ir.Scope) m, Env S.c Γ s.vars m S.floor → Heap S.c S.lo m →
      World S.l S.used S.models st m → P st → S.Active s.joins s.next m →
      Final S.ok (code.run S.c s m) (R st) from
    each.mono fun _ _ run bound s st => run st bound s
  refine Sat.forall (default : State) fun st => ?_
  let pre (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
    P st ∧ S.Active s.joins s.next m
  let post (g' : Lowering) (o : Ir.Outcome) := g'.scratch ≤ S.lo → Final S.ok o (R st)
  have stable : Codec.Stable g.nextVar pre := by
    rintro s m u v le ⟨env, rest⟩
    exact ⟨env.set below le v, rest⟩
  refine (Codec.allocate_does (c := S.c) (post := post) size n S.lo k g pre stable reads ?_
    (fun _ _ _ exceeds _ _ => .inl exceeds) fun p g₁ le rp => (cont p g₁ le rp).mono ?_).mono
    fun _ _ does bound s m env heap world hold active =>
      does s m ⟨env, heap, world, hold, active⟩ bound
  · rintro s m ⟨env, heap, _⟩
    have ⟨e, aligned, small⟩ := eval s m env heap
    exact ⟨e, aligned, small, heap⟩
  · rintro code g₂ runs s m ⟨m₀, ⟨env, heap, world, hold, active⟩, _, grown, same, ptr, top⟩ bound
    have eq : m = {m₀ with heap := m₀.heap + n} :=
      grown.rest.trans (by rw [same, top])
    rw [eq]
    exact runs bound s st m₀ env heap world hold active ptr (top ▸ grown.high)

/-- Run the continuation after writing a fresh value above the old heap. -/
theorem Runs.fresh {a : Ty} {x : a.denote} {ws : List Ir.Expr} {scratch : Nat} {code : Ir.Code}
    (runs : S.Runs (⟨a, x, ws⟩ :: Γ) scratch code P R) (bound : scratch ≤ S.lo)
    {s : Ir.Scope} {st : State} {m m' : Ir.Machine} (env : Env S.c Γ s.vars m S.floor)
    (heap : Heap S.c S.lo m) (world : World S.l S.used S.models st m)
    (hold : P st) (active : S.Active s.joins s.next m) (grown : Codec.Grown m m')
    (rep : Rep S.c s.vars m' S.floor a x ws) :
    Final S.ok (code.run S.c s m') (R st) :=
  runs bound s st m' ((Codec.Env.grow env grown).cons rep)
    (Codec.Heap.grow heap grown) (Codec.World.grow world grown) hold
    (active.later (grown.retains _))

/-- Header and payload stores initialize the reserved buffer and preserve
all bytes below it. -/
theorem initialize_buffer {c : Ir.Context} {lo : Nat} {s : Ir.Scope} {m : Ir.Machine}
    (n : Nat) (p : Ir.Expr) (ws : List Ir.Expr) (code : Ir.Code)
    (heap : Heap c lo m) (ptr : p.eval c s.vars = BitVec.ofNat 256 m.heap)
    (high : m.heap + (32 + 32 * ws.length) < 2 ^ 64) :
    ∃ m', (Ir.Code.mstore p (lit n) (storeAt (plus p 32) ws code)).run c s
        { m with heap := m.heap + (32 + 32 * ws.length) } = code.run c s m' ∧
      Codec.Grown m m' ∧ m'.heap = m.heap + (32 + 32 * ws.length) ∧
      m'.memory.loadWord m.heap = BitVec.ofNat 256 n ∧
      wordsAt m'.memory (m.heap + 32) ws.length = ws.map (·.eval c s.vars) := by
  let words := ws.map (·.eval c s.vars)
  have addr : (p.eval c s.vars).toNat = m.heap := by rw [ptr, Codec.toNat_lit (by omega)]
  have base : ((plus p 32).eval c s.vars).toNat = m.heap + 32 := by
    rw [Codec.eval_plus, BitVec.toNat_add, addr, Codec.toNat_lit (by decide),
      Nat.mod_eq_of_lt (by omega)]
  simp only [Ir.Code.run, addr, hit_above heap.guarded, Bool.false_eq_true,
    ↓reduceIte, Codec.eval_lit]
  rw [run_storeAt c s code ws _ _ (m.heap + 32)
    (fun cl h => Nat.le_trans (heap.guarded cl h) (Nat.le_add_right _ _)) base (by omega)]
  let header := BitVec.ofNat 256 n
  let m' := { m with
    heap := m.heap + (32 + 32 * ws.length)
    memory := storedAt m.memory m.heap (header :: words)}
  have grown : Codec.Grown m m' := ⟨Nat.le_add_right _ _, high,
    fun i lt => (storedAt_outside _ _ _ _ (.inl lt)).symm, rfl⟩
  refine ⟨m', rfl, grown, rfl, ?_, ?_⟩
  · exact loadWord_storedAt m.memory m.heap (header :: words) 0 (by simp)
  · have payload := wordsAt_storedAt (m.memory.storeWord m.heap header) (m.heap + 32)
      words 0 ws.length (by simp [words])
    simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero, List.take_of_length_le
      (by simp [words] : words.length ≤ ws.length)] at payload
    exact payload

/-- The shared buffer builder stores the count and the payload without
changing anything below the old heap. The caller supplies their meaning. -/
theorem buffer_sat {a : Ty} {x : a.denote} {ws : List Ir.Expr} {use : Use}
    {need : a.denote → State → Prop} {next : a.denote → State → Except Failure (S.β × State)}
    (n : Nat) (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use need next)
    (result : ∀ ρ m m', Env S.c Γ ρ m S.floor → Heap S.c S.lo m →
      Codec.Grown m m' → m'.heap = m.heap + (32 + 32 * ws.length) →
      m'.memory.loadWord m.heap = BitVec.ofNat 256 n →
      wordsAt m'.memory (m.heap + 32) ws.length = ws.map (·.eval S.c ρ) →
      Leaves m'.memory S.floor m'.heap a x [BitVec.ofNat 256 m.heap]) :
    Sat (buffer n ws use) g fun code g' => S.Runs Γ g'.scratch code (need x) (next x) := by
  unfold buffer
  refine needsSpace_sat fun small => ?_
  refine allocate_sat (n := 32 + 32 * ws.length) below (Codec.Reads.lit _)
    (fun _ _ _ _ => ⟨rfl, by omega, by omega⟩) fun p g₁ le rp => ?_
  refine Sat.bind ((ok [p] g₁ le rp).mono fun code _ runs => Sat.pure' ?_)
  intro bound s st m env heap world hold active ptr high
  obtain ⟨m', run, grown, top, header, payload⟩ := initialize_buffer (s := s) n p ws code
    heap ptr high
  rw [run]
  refine (runs x).fresh (s := s) (m' := m') bound env heap world hold active grown ?_
  simp only [Rep, List.map_cons, List.map_nil, ptr]
  exact result _ _ _ env heap grown top header payload

end Omegyu.Compile.Sim.Setting
