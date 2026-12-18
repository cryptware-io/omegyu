import Omegyu.Compile.Law.Codec.PutVector

/-!
# Consecutive writes for hash inputs

A storage key carries lengths and an indexed compound event value omits
them. In either format a writer advances a single cursor. Its input lies
below the initial heap limit and it changes only the output range. These
facts let the next writer read even shared tails of the same input.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- A buffer written from `B` up to the address computed by `stop`. -/
def Serialized (c : Ir.Context) (pre : Ir.Scope → Ir.Machine → Prop) (B : Nat)
    (out : List U256) (stop : Ir.Expr) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  ∃ m₀, pre s m₀ ∧ Wrote m₀ m (Within B (32 * out.length)) ∧
    wordsAt m.memory B out.length = out ∧
    stop.eval c s.vars = BitVec.ofNat 256 (B + 32 * out.length)

variable {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop} {B : Nat}
  {x y : List U256} {mid stop : Ir.Expr} {s : Ir.Scope} {m : Ir.Machine}

theorem Serialized.stable {n : Nat} (stable : Stable n pre) (reads : Sim.Reads n [mid]) :
    Stable n (Serialized c pre B x mid) := by
  rintro s m v w le ⟨m₀, hp, wrote, words, pos⟩
  refine ⟨m₀, stable s m₀ v w le hp, wrote, words, ?_⟩
  rw [eval_set_one reads c s.vars le w, pos]

theorem Serialized.append
    (h : Serialized c (Serialized c pre B x mid) (B + 32 * x.length) y stop s m) :
    Serialized c pre B (x ++ y) stop s m := by
  obtain ⟨m₁, ⟨m₀, hp, first, left, _⟩, second, right, pos⟩ := h
  unfold Within at first second
  refine ⟨m₀, hp, ?_, ?_, ?_⟩
  · refine first.trans second (fun i hi => ?_) (fun i hi => ?_) <;>
      unfold Within <;> rw [List.length_append] <;> omega
  · rw [List.length_append, wordsAt_append, wordsAt_wrote second (fun _ _ _ h => by omega),
      left, right]
  · rw [pos, List.length_append]
    congr 1
    omega

abbrev Writer := List Ir.Expr → Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code

abbrev Representation := Ir.Memory → Nat → Nat → List U256 → Prop

/-- A writer for a given input representation and list of output words. -/
def Writes (writer : Writer) (held : Representation) (out : List U256) : Prop :=
  ∀ ⦃c : Ir.Context⦄ ⦃post : Lowering → Ir.Outcome → Prop⦄ (ws : List Ir.Expr) (to : Ir.Expr)
    (ls : List U256) (B lo : Nat) (use : Ir.Expr → LowerM Ir.Code)
    (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop),
    Stable g.nextVar pre → Sim.Reads g.nextVar ws → Sim.Reads g.nextVar [to] →
    (∀ s m, pre s m → to.eval c s.vars = BitVec.ofNat 256 B ∧
      ws.map (·.eval c s.vars) = ls ∧ held m.memory lo m.heap ls ∧
      (∀ cell, c.cells = some cell → cell.hi ≤ lo) ∧ lo ≤ m.heap ∧ m.heap < 2 ^ 64 ∧
      m.heap ≤ B ∧ B + 32 * out.length < 2 ^ 256) →
    (∀ stop g₁, g.Le g₁ → Sim.Reads g₁.nextVar [stop] →
      Sat (use stop) g₁ fun k g₂ => Does c k (Serialized c pre B out stop) (post g₂)) →
    Sat (writer ws to use) g fun code g' => Does c code pre (post g')

variable {f h : Writer} {p q : Representation}

theorem Writes.adjust (law : Writes f p x)
    (imply : ∀ M lo heap ls, q M lo heap ls → p M lo heap ls ∧ y = x) : Writes f q y := by
  intro c post ws to ls B lo use g pre stable reads dest eval cont
  refine law ws to ls B lo use g pre stable reads dest ?_ fun stop g₁ le r =>
    (cont stop g₁ le r).mono fun _ _ d => d.weaken ?_
  · intro s m hp
    obtain ⟨at_, words, held, clear, low, high, above, fit⟩ := eval s m hp
    obtain ⟨valid, eq⟩ := imply _ _ _ _ held
    exact ⟨at_, words, valid, clear, low, high, above, eq ▸ fit⟩
  · rintro s m done
    obtain ⟨m₀, hp, rest⟩ := done
    rw [(imply _ _ _ _ (eval s m₀ hp).2.2.1).2]
    exact ⟨m₀, hp, rest⟩

theorem Writes.empty (p : Representation) : Writes (fun _ to use => use to) p [] := by
  intro c post ws to ls B lo use g pre _ _ dest eval cont
  exact (cont to g (.refl _) dest).mono fun _ _ d => d.weaken fun s m hp =>
    ⟨m, hp, Wrote.refl m _, rfl, by simpa using (eval s m hp).1⟩

/-- Split the input at a fixed leaf index. The two outputs meet at the
first writer's computed end, which can depend on the value. -/
theorem Writes.seq (n : Nat) (first : Writes f p x) (rest : Writes h q y)
    (keep : ∀ {m m' : Ir.Machine} {lo : Nat} {ls : List U256} {r : Nat → Prop},
      Wrote m m' r → (∀ i, r i → m.heap ≤ i) → m.heap < 2 ^ 64 →
      q m.memory lo m.heap ls → q m'.memory lo m'.heap ls) :
    Writes (fun ws to use => f (ws.take n) to fun t => h (ws.drop n) t use)
      (fun M lo heap ls => p M lo heap (ls.take n) ∧ q M lo heap (ls.drop n)) (x ++ y) := by
  intro c post ws to ls B lo use g pre stable reads dest eval cont
  refine first _ to (ls.take n) B lo _ g pre stable (Reads.take reads n) dest ?_ ?_
  · intro s m hp
    obtain ⟨at_, words, ⟨held, _⟩, clear, low, high, above, fit⟩ := eval s m hp
    rw [List.length_append] at fit
    exact ⟨at_, by rw [List.map_take, words], held, clear, low, high, above, by omega⟩
  · intro t g₁ le rt
    refine rest _ t (ls.drop n) (B + 32 * x.length) lo _ g₁ _
      (Serialized.stable (stable.mono le.vars) rt) ((Reads.drop reads n).mono le.vars) rt ?_
      fun stop g₂ le₂ r => (cont stop g₂ (le.trans le₂) r).mono fun _ _ d =>
        d.weaken fun _ _ done => Serialized.append done
    rintro s m₁ ⟨m, hp, wrote, _, pos⟩
    obtain ⟨_, words, ⟨_, held⟩, clear, low, high, above, fit⟩ := eval s m hp
    have heap : m₁.heap = m.heap := by rw [wrote.rest]
    rw [List.length_append] at fit
    exact ⟨pos, by rw [List.map_drop, words],
      keep wrote (fun i h => Nat.le_trans above h.1) high held, clear,
      by omega, by omega, by omega, by omega⟩

/-- Source representation and wire format for a single value. -/
def SerialLaw (counted : Bool) (τ : Ty) : Prop :=
  ∀ x : τ.denote, Writes (serial counted τ) (fun M lo heap => Leaves M lo heap τ x)
    (if counted then τ.encode x else τ.inPlace x)


theorem Writes.raw (out : List U256) :
    Writes (fun ws to use => named to fun ptr => do
      return storeAt ptr ws (← use (plus ptr (32 * ws.length))))
      (fun _ _ _ ls => ls = out) out := by
  intro c post ws to ls B lo use g pre stable _ dest eval cont
  refine named_does stable dest fun ptr g₁ le rp =>
    Sat.bind ((cont _ g₁ le (Reads.plus rp _)).mono fun k g₂ d => Sat.pure' ?_)
  rintro s m ⟨hp, pos⟩
  obtain ⟨at_, vals, eq, clear, low, _, above, fit⟩ := eval s m hp
  rw [eq] at vals
  have len := congrArg List.length vals
  rw [List.length_map] at len
  rw [run_storeAt c s k ws ptr m B (fun cell h => by have := clear cell h; omega)
    (by rw [pos, at_, toNat_ofNat_lt (by omega)]) (by omega), vals]
  refine d s _ ⟨m, hp, Wrote.storedAt m B out, ?_, ?_⟩
  · simpa using wordsAt_storedAt m.memory B out 0 out.length (by omega)
  · rw [eval_plus, pos, at_, ← BitVec.ofNat_add, len]

/-- A sum's leading word is checked separately before its alternatives. -/
theorem Writes.tag (v : U256) :
    Writes (fun ws to use => do
      let tag ← oneWord "a tag" ws
      named to fun ptr => do return .mstore ptr tag (← use (plus ptr 32)))
      (fun _ _ _ ls => ls = [v]) [v] := by
  intro c post ws to ls B lo use g pre stable reads dest eval cont
  refine Sat.bind (oneWord_sat fun tag same => ?_)
  subst ws
  exact Writes.raw [v] [tag] to ls B lo use g pre stable reads dest eval cont

variable {counted : Bool} {a : Ty}

theorem serialEach_law (one : SerialLaw counted a) (xs : List a.denote) :
    Writes (serialEach (serial counted a) a.size xs.length)
      (fun M lo heap => LeavesSeq M lo heap a xs)
      (if counted then xs.flatMap a.encode else xs.flatMap a.inPlace) := by
  induction xs with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil, ite_self]
    exact Writes.empty _
  | cons x xs ih =>
    have step := (one x).seq a.size ih (fun w above high => LeavesSeq.wrote w above high xs _)
    cases counted <;> simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons] at step ⊢ <;>
      exact step

theorem serial_vector {n : Nat} {pos : 0 < n} (one : SerialLaw counted a) :
    SerialLaw counted (.vector a n pos) := by
  rintro ⟨xs, eq⟩
  have law := serialEach_law one xs
  rw [eq] at law
  exact law.adjust fun _ _ _ _ h => ⟨leavesSeq_of xs _ h.2, rfl⟩

def SerialsLaw (counted : Bool) (τs : List Ty) : Prop :=
  ∀ xs : Values τs, Writes (serials counted τs) (fun M lo heap => LeavesAll M lo heap τs xs)
    (if counted then Values.words τs xs else Values.inPlace τs xs)

theorem serials_nil : SerialsLaw counted [] := by
  intro xs
  simp only [Values.words, Values.inPlace, ite_self]
  exact Writes.empty _

theorem serials_cons {τs : List Ty} (first : SerialLaw counted a)
    (rest : SerialsLaw counted τs) : SerialsLaw counted (a :: τs) := by
  rintro ⟨x, xs⟩
  have step := (first x).seq a.size (rest xs) (fun w above high => LeavesAll.wrote w above high)
  cases counted <;> simp only [Bool.false_eq_true, ↓reduceIte, Values.words, Values.inPlace]
    at step ⊢ <;> exact step

theorem serial_sum {τs : List Ty} {ns : List String} {label : String}
    (rest : SerialsLaw counted τs) : SerialLaw counted (.sum τs ns label) := by
  intro v
  have step := (Writes.tag (BitVec.ofNat 256 (Choice.index τs v))).seq 1
    (rest (Choice.spread τs v)) (fun w above high => LeavesAll.wrote w above high)
  refine step.adjust ?_
  rintro M lo heap ls ⟨⟨head, few⟩, held⟩
  refine ⟨⟨?_, by simpa only [List.drop_one] using held⟩, ?_⟩
  · cases ls with
    | nil => cases head
    | cons w ws =>
      have eq := Option.some.inj head
      rw [eq]
      rfl
  · cases counted <;> simp only [Ty.encode, Ty.inPlace, Ty.tagWords_one few,
      Limbs.ofNat_one, Bool.false_eq_true, ↓reduceIte]

mutual
theorem inPlace_static : (τ : Ty) → τ.dynamic = false → (v : τ.denote) →
    τ.inPlace v = τ.encode v
  | .tuple τs _, h, vs => inPlaceAll_static τs h vs
  | .sum τs _ _, h, v => by
    rw [Ty.inPlace, Ty.encode, inPlaceAll_static τs h]
  | .vector a _ _, h, vs => by
    rw [Ty.inPlace, Ty.encode, funext (inPlace_static a h)]
  | .array _, h, _ | .bytes, h, _ | .string, h, _ => by contradiction
  | .uint _, _, _ | .int _, _, _ | .bool, _, _ | .address, _, _ | .fixed _, _, _
  | .wide _, _, _ => rfl

theorem inPlaceAll_static : (τs : List Ty) → Values.dynamic τs = false → (vs : Values τs) →
    Values.inPlace τs vs = Values.words τs vs
  | [], _, _ => rfl
  | τ :: τs, h, (x, xs) => by
    obtain ⟨first, rest⟩ := Codec.static_cons.mp h
    rw [Values.inPlace, Values.words, inPlace_static τ first, inPlaceAll_static τs rest]
end

end Omegyu.Compile.Codec
