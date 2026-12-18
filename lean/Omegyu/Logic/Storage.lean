import Omegyu.Attr
import Omegyu.Lang.Semantics
import Omegyu.Logic.Encoding

/-!
# Laws of storage

What was written at a place is what is read there, and a write changes no
other place.  Places are distinct when their regions, roots or ways from
the root are.  What a structure holds as a Lean value (`State.view`)
changes under a write inside it in the part written only: one key of a
mapping, one component of a product, one element of a list, the selected
alternative of a sum.

Mutations the proofs reject, each tried as a well-typed change to
`Omegyu/Lang/Semantics.lean`:

* `Place.snd` at the first component's place: `not_within_fst_snd` fails,
  on which `get_set_fst`, `get_set_snd`, `view_set_fst` and `view_set_snd`
  rest.
* `Place.altAt` putting every alternative at the first one's place:
  `view_set_alt` fails.
* `State.viewAlts` selecting the alternative after the tag's index:
  `viewAlts_alt` and `viewAlts_of_le` fail, on which `view_sum`,
  `view_sum_none`, `view_set_select` and `view_set_alt` rest.
* `Place.get` dropping the first word of a key: `view_set_get` fails, and
  `view_set_get_of_fits` (2026-12-13).
* `Place.Within` with the prefix reversed, the outer place's way on the
  inner's (2026-12-13): `ne_of_not_within` fails, with the laws of `Within`.
-/

namespace Omegyu

namespace Place

theorem Within.refl {shape : Shape} (p : Place shape) : p.Within p :=
  ⟨rfl, rfl, List.prefix_refl _⟩

theorem Within.trans {σ a b : Shape} {q : Place σ} {p : Place a} {r : Place b}
    (inner : q.Within p) (outer : p.Within r) : q.Within r :=
  ⟨inner.1.trans outer.1, inner.2.1.trans outer.2.1, outer.2.2.trans inner.2.2⟩

theorem within_get {κ : Ty} {rest : Shape} (p : Place (.map κ rest)) (key : κ.denote) :
    (p.get key).Within p :=
  ⟨rfl, rfl, List.prefix_append _ _⟩

theorem within_fst {a b : Shape} (p : Place (.prod a b)) : p.fst.Within p :=
  ⟨rfl, rfl, List.prefix_append _ _⟩

theorem within_snd {a b : Shape} (p : Place (.prod a b)) : p.snd.Within p :=
  ⟨rfl, rfl, List.prefix_append _ _⟩

theorem within_count {e : Shape} (p : Place (.list e)) : p.count.Within p :=
  ⟨rfl, rfl, List.prefix_refl _⟩

theorem within_item {e : Shape} (p : Place (.list e)) (i : U256) : (p.item i).Within p :=
  ⟨rfl, rfl, List.prefix_append _ _⟩

/-- Nothing is within both structures of a product. -/
theorem not_within_fst_snd {a b σ : Shape} {p : Place (.prod a b)} {q : Place σ}
    (first : q.Within p.fst) (second : q.Within p.snd) : False := by
  have both : p.path ++ [.fst] <+: p.path ++ [.snd] :=
    List.prefix_of_prefix_length_le first.2.2 second.2.2 (by simp)
  have same := both.eq_of_length (by simp)
  simp at same

theorem within_altAt {σ a : Shape} (p : Place σ) (i : Nat) : (p.altAt i : Place a).Within p :=
  ⟨rfl, rfl, List.prefix_append _ _⟩

/-- A place within two places one step past a third took the same step to
both. -/
theorem step_eq_of_within {σ a b c : Shape} {p : Place a} {x : Place b} {z : Place c}
    {q : Place σ} {sx sz : Step} (hx : x.path = p.path ++ [sx]) (hz : z.path = p.path ++ [sz])
    (first : q.Within x) (second : q.Within z) : sx = sz := by
  have f := first.2.2
  have g := second.2.2
  rw [hx] at f
  rw [hz] at g
  have both : p.path ++ [sx] <+: p.path ++ [sz] := List.prefix_of_prefix_length_le f g (by simp)
  simpa using both.eq_of_length (by simp)

/-- A place not within another is in another region or root, or on
another way, than every place on a way through it. -/
theorem ne_of_not_within {σ a : Shape} {q : Place σ} {p : Place a} (outside : ¬q.Within p)
    (rest : List Step) : q.region ≠ p.region ∨ q.name ≠ p.name ∨ q.path ≠ p.path ++ rest := by
  by_cases region : q.region = p.region
  · by_cases name : q.name = p.name
    · exact .inr (.inr fun same => outside ⟨region, name, ⟨rest, same.symm⟩⟩)
    · exact .inr (.inl name)
  · exact .inl region

end Place

namespace State

/-- After words are written at a place, the place holds them. -/
theorem holds_writeWords (mem : Loc → U256) (root : String) (path : List Step)
    (ws : List U256) : Ty.Holds (fun i => writeWords mem root path ws ⟨root, path, i⟩) 0 ws := by
  intro k hk
  simp [writeWords, hk]

/-- What was written at a place is what is read there.  A byte string must
fit a word with its length (`Ty.Fits`), which a static value always does. -/
@[simp, evm_simp] theorem read_write_same (s : State) (r : Region) (root : String)
    (path : List Step) (τ : Ty) (v : τ.denote) (fits : τ.Fits v) :
    (s.write r root path τ v).read r root path τ = v := by
  cases r <;> exact Ty.decodeAt_encode τ v fits (holds_writeWords _ root path _)

@[evm_simp] theorem read_write_of_ne (s : State) (r r' : Region) (root root' : String)
    (keys keys' : List Step) (τ τ' : Ty) (v : τ.denote)
    (h : r' ≠ r ∨ root' ≠ root ∨ keys' ≠ keys) :
    (s.write r root keys τ v).read r' root' keys' τ' = s.read r' root' keys' τ' := by
  cases r <;> cases r' <;> simp [write, read, region, writeWords]
  all_goals
    have h' : ¬(root' = root ∧ keys' = keys) := by
      rintro ⟨rfl, rfl⟩
      simp at h
    simp [h']

/-- A read after a write of the same type: the value written when the place
is the one written, and what was there before otherwise. -/
@[evm_simp] theorem read_write (s : State) (r r' : Region) (root root' : String)
    (keys keys' : List Step) (τ : Ty) (v : τ.denote) (fits : τ.Fits v) :
    (s.write r root keys τ v).read r' root' keys' τ
      = if r' = r ∧ root' = root ∧ keys' = keys then v else s.read r' root' keys' τ := by
  split
  · next h =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [fits]
  · next h =>
    apply read_write_of_ne
    by_cases h₁ : r' = r <;> by_cases h₂ : root' = root <;> simp_all

/-- Writing storage leaves the events as they were. -/
@[simp, evm_simp] theorem logs_write (s : State) (r : Region) (root : String)
    (keys : List Step) (τ : Ty) (v : τ.denote) : (s.write r root keys τ v).logs = s.logs := by
  cases r <;> rfl

/-- Emitting an event leaves storage as it was. -/
@[simp, evm_simp] theorem read_log (s : State) (e : Emitted) (r : Region) (root : String)
    (keys : List Step) (τ : Ty) : (s.log e).read r root keys τ = s.read r root keys τ := by
  cases r <;> rfl

@[simp, evm_simp] theorem logs_log (s : State) (e : Emitted) :
    (s.log e).logs = e :: s.logs := rfl

/-- Recording a call leaves storage and the events as they were. -/
@[simp, evm_simp] theorem read_record (s : State) (i : CallRecord) (r : Region) (root : String)
    (keys : List Step) (τ : Ty) : (s.record i).read r root keys τ = s.read r root keys τ := by
  cases r <;> rfl

@[simp, evm_simp] theorem logs_record (s : State) (i : CallRecord) :
    (s.record i).logs = s.logs := rfl

@[simp, evm_simp] theorem calls_record (s : State) (i : CallRecord) :
    (s.record i).calls = i :: s.calls := rfl

/-- Writing storage and emitting an event leave the calls made as they
were. -/
@[simp, evm_simp] theorem calls_write (s : State) (r : Region) (root : String)
    (keys : List Step) (τ : Ty) (v : τ.denote) : (s.write r root keys τ v).calls = s.calls := by
  cases r <;> rfl

@[simp, evm_simp] theorem calls_log (s : State) (e : Emitted) : (s.log e).calls = s.calls := rfl

/-- Persistent writes, events and recorded calls leave transient storage as
it was. -/
@[simp] theorem transient_write_persistent (s : State) (root : String) (keys : List Step)
    (τ : Ty) (v : τ.denote) : (s.write .persistent root keys τ v).transient = s.transient := rfl

@[simp] theorem transient_log (s : State) (e : Emitted) : (s.log e).transient = s.transient := rfl

@[simp] theorem transient_record (s : State) (i : CallRecord) :
    (s.record i).transient = s.transient := rfl

/-- A place of transient storage reads the same in states with the same
transient storage. -/
theorem read_transient_congr {a b : State} (same : a.transient = b.transient) (root : String)
    (keys : List Step) (τ : Ty) :
    a.read .transient root keys τ = b.read .transient root keys τ := by
  simp only [read, region, same]

/-! ## Ether -/

/-- Writing storage, emitting an event and recording a call leave the
contract's ether as it was. -/
@[simp, evm_simp] theorem balance_write (s : State) (r : Region) (root : String)
    (keys : List Step) (τ : Ty) (v : τ.denote) :
    (s.write r root keys τ v).balance = s.balance := by
  cases r <;> rfl

@[simp, evm_simp] theorem balance_log (s : State) (e : Emitted) :
    (s.log e).balance = s.balance := rfl

@[simp, evm_simp] theorem balance_record (s : State) (i : CallRecord) :
    (s.record i).balance = s.balance := rfl

/-- Moving no ether changes nothing. -/
@[simp, evm_simp] theorem pay_zero (s : State) (self to : Address) : s.pay self to 0 = .ok s := by
  simp [pay]

/-- A payment that goes through was covered, and it leaves storage, the
events and the calls made as they were. -/
theorem pay_keeps {s paid : State} {self to : Address} {amount : U256}
    (ok : s.pay self to amount = .ok paid) :
    amount ≤ s.balance ∧ paid.storage = s.storage ∧ paid.transient = s.transient
      ∧ paid.logs = s.logs ∧ paid.calls = s.calls := by
  unfold pay at ok
  split at ok
  next zero =>
    cases ok
    exact ⟨by simp [zero, BitVec.le_def], rfl, rfl, rfl, rfl⟩
  next =>
    split at ok
    next => cases ok
    next short =>
      have le : amount ≤ s.balance := BitVec.not_lt.mp short
      split at ok <;> cases ok <;> exact ⟨le, rfl, rfl, rfl, rfl⟩

/-! ## Structures within each other -/

/-- A write keeps the value at every place outside the one written. -/
theorem get_set_of_not_within (s : State) {τ σ : Ty} {w : Place (.value τ)} (v : τ.denote)
    {q : Place (.value σ)} (outside : ¬q.Within w) : (s.set w v).get q = s.get q := by
  unfold get set
  apply read_write_of_ne
  by_cases r : q.region = w.region
  · by_cases n : q.name = w.name
    · exact .inr (.inr fun same => outside ⟨r, n, [], by rw [same, List.append_nil]⟩)
    · exact .inr (.inl n)
  · exact .inl r

/-- Writing a value inside one structure of a product keeps every value
inside the other: a field of a record written leaves the other fields. -/
theorem get_set_fst {a b : Shape} {p : Place (.prod a b)} {τ σ : Ty} {w : Place (.value τ)}
    (written : w.Within p.fst) (v : τ.denote) {q : Place (.value σ)} (other : q.Within p.snd)
    (s : State) : (s.set w v).get q = s.get q :=
  get_set_of_not_within s v fun inside => Place.not_within_fst_snd (inside.trans written) other

/-- `get_set_fst` with the two structures the other way round. -/
theorem get_set_snd {a b : Shape} {p : Place (.prod a b)} {τ σ : Ty} {w : Place (.value τ)}
    (written : w.Within p.snd) (v : τ.denote) {q : Place (.value σ)} (other : q.Within p.fst)
    (s : State) : (s.set w v).get q = s.get q :=
  get_set_of_not_within s v fun inside => Place.not_within_fst_snd other (inside.trans written)

/-- A write keeps the value at every place of another way. -/
theorem get_set_of_path_ne (s : State) {τ σ : Ty} {w : Place (.value τ)} (v : τ.denote)
    {q : Place (.value σ)} (apart : q.path ≠ w.path) : (s.set w v).get q = s.get q :=
  read_write_of_ne _ _ _ _ _ _ _ _ _ _ (.inr (.inr apart))

/-- A write keeps the value at every place it is not within. -/
theorem get_set_of_outside (s : State) {τ σ : Ty} {w : Place (.value τ)} (v : τ.denote)
    {q : Place (.value σ)} (outside : ¬w.Within q) : (s.set w v).get q = s.get q := by
  unfold get set
  apply read_write_of_ne
  by_cases r : q.region = w.region
  · by_cases n : q.name = w.name
    · refine .inr (.inr fun same => outside ⟨r.symm, n.symm, ?_⟩)
      rw [same]
      exact List.prefix_refl _
    · exact .inr (.inl n)
  · exact .inl r

/-! ## What a structure holds -/

mutual
/-- A write outside a structure keeps what the structure holds. -/
theorem view_set_of_not_within (s : State) {τ : Ty} {w : Place (.value τ)} (v : τ.denote) :
    {shape : Shape} → (q : Place shape) → ¬w.Within q → (s.set w v).view q = s.view q
  | .gap _, _, _ => rfl
  | .value _, q, outside => get_set_of_outside s v outside
  | .map _ _, q, outside => by
    funext k
    exact view_set_of_not_within s v (q.get k) fun inside =>
      outside (inside.trans (Place.within_get q k))
  | .prod _ _, q, outside => by
    simp only [view]
    rw [view_set_of_not_within s v q.fst fun inside =>
        outside (inside.trans (Place.within_fst q)),
      view_set_of_not_within s v q.snd fun inside =>
        outside (inside.trans (Place.within_snd q))]
  | .list _, q, outside => by
    simp only [view]
    rw [get_set_of_outside s v (q := q.count) outside]
    exact List.map_congr_left fun i _ => view_set_of_not_within s v _ fun inside =>
      outside (inside.trans (Place.within_item q _))
  | .sum alts, q, outside => by
    simp only [view]
    rw [get_set_of_outside s v (q := q.tag) outside]
    exact viewAlts_set_of_not_within s v q _ 0 alts outside

/-- A write outside a sum keeps each of its alternatives. -/
theorem viewAlts_set_of_not_within (s : State) {τ : Ty} {w : Place (.value τ)} (v : τ.denote)
    {σ : Shape} (q : Place σ) (tag : Nat) :
    (i : Nat) → (alts : List Shape) → ¬w.Within q →
      (s.set w v).viewAlts q tag i alts = s.viewAlts q tag i alts
  | _, [], _ => rfl
  | i, a :: as, outside => by
    simp only [viewAlts]
    rw [view_set_of_not_within s v (q.altAt i : Place a) fun inside =>
        outside (inside.trans (Place.within_altAt q i)),
      viewAlts_set_of_not_within s v q tag (i + 1) as outside]
end

/-- The alternative among those from index `i` on whose index is the
tag's. -/
theorem viewAlts_alt (s : State) {σ : Shape} (q : Place σ) {alts : List Shape} {a : Shape} :
    (m : Shape.Alt alts a) → (i : Nat) →
      s.viewAlts q (i + m.index) i alts = some (m.inj (s.view (q.altAt (i + m.index))))
  | .here, i => by simp [viewAlts, Shape.Alt.index, Shape.Alt.inj]
  | .there m, i => by
    have later := viewAlts_alt s q m (i + 1)
    have shift : i + (m.index + 1) = i + 1 + m.index := by omega
    have past : i + 1 + m.index ≠ i := by omega
    simp only [viewAlts, Shape.Alt.index, Shape.Alt.inj, shift, past, ↓reduceIte, later]
    rfl

/-- A sum whose tag is from the number of its alternatives on holds none. -/
theorem viewAlts_of_le (s : State) {σ : Shape} (q : Place σ) (tag : Nat) :
    (i : Nat) → (alts : List Shape) → i + alts.length ≤ tag → s.viewAlts q tag i alts = none
  | _, [], _ => rfl
  | i, _ :: as, le => by
    simp only [List.length_cons] at le
    have past : tag ≠ i := by omega
    simp only [viewAlts, past, ↓reduceIte, viewAlts_of_le s q tag (i + 1) as (by omega)]
    rfl

/-- Two states in which the alternative at the tag's index holds the same
hold the same alternative. -/
theorem viewAlts_congr {s s' : State} {σ : Shape} (q : Place σ) (tag : Nat)
    (same : ∀ {b : Shape}, s'.view (q.altAt tag : Place b) = s.view (q.altAt tag)) :
    (i : Nat) → (alts : List Shape) → s'.viewAlts q tag i alts = s.viewAlts q tag i alts
  | _, [] => rfl
  | i, _ :: as => by
    simp only [viewAlts]
    split
    · next here =>
      subst here
      rw [same]
    · rw [viewAlts_congr q tag same (i + 1) as]

section View

variable {τ : Ty} {w : Place (.value τ)} (v : τ.denote) (s : State)

/-- What a value place holds after a write there is the value written. -/
theorem view_set_same (fits : τ.Fits v) : (s.set w v).view w = v :=
  read_write_same _ _ _ _ _ _ fits

/-- A write inside the first structure of a product changes what the
product holds in that structure only. -/
theorem view_set_fst {a b : Shape} {p : Place (.prod a b)} (inside : w.Within p.fst) :
    (s.set w v).view p = ((s.set w v).view p.fst, s.view p.snd) := by
  simp only [view]
  rw [view_set_of_not_within s v p.snd fun other => Place.not_within_fst_snd inside other]

/-- A write inside the second structure of a product changes what the
product holds in that structure only. -/
theorem view_set_snd {a b : Shape} {p : Place (.prod a b)} (inside : w.Within p.snd) :
    (s.set w v).view p = (s.view p.fst, (s.set w v).view p.snd) := by
  simp only [view]
  rw [view_set_of_not_within s v p.fst fun other => Place.not_within_fst_snd other inside]

/-- A write inside the structure a key maps to changes what the mapping
holds at that key only, when the keys' type is static. -/
theorem view_set_get {κ : Ty} {rest : Shape} {p : Place (.map κ rest)} {k : κ.denote}
    (static : κ.dynamic = false) (inside : w.Within (p.get k)) :
    (s.set w v).view p
      = fun k' => if k' = k then (s.set w v).view (p.get k) else s.view p k' := by
  funext k'
  by_cases same : k' = k
  · subst same
    simp only [↓reduceIte]
    rfl
  · simp only [same, ↓reduceIte]
    refine view_set_of_not_within s v (p.get k') fun other => same ?_
    have step := Place.step_eq_of_within rfl rfl other inside
    simp only [Step.key.injEq] at step
    exact Ty.encode_injective κ (Ty.fits_of_static κ _ static) (Ty.fits_of_static κ _ static) step

/-- A write inside the structure a key maps to changes what the mapping
holds at that key only, among the keys whose words fit (`Ty.Fits`): keys of
any type, as `view_set_get` has it for static ones. -/
theorem view_set_get_of_fits {κ : Ty} {rest : Shape} {p : Place (.map κ rest)} {k : κ.denote}
    (fits : κ.Fits k) (inside : w.Within (p.get k)) (k' : κ.denote) (fits' : κ.Fits k') :
    (s.set w v).view p k' = if k' = k then (s.set w v).view (p.get k) else s.view p k' := by
  by_cases same : k' = k
  · subst same
    simp only [↓reduceIte]
    rfl
  · simp only [same, ↓reduceIte]
    refine view_set_of_not_within s v (p.get k') fun other => same ?_
    have step := Place.step_eq_of_within rfl rfl other inside
    simp only [Step.key.injEq] at step
    exact Ty.encode_injective κ fits' fits step

/-- A write inside the element of a list at an index changes what the list
holds at that index only. -/
theorem view_set_item {e : Shape} {p : Place (.list e)} {j : U256}
    (inside : w.Within (p.item j)) :
    (s.set w v).view p = (s.view p).set j.toNat ((s.set w v).view (p.item j)) := by
  have count : (s.set w v).get p.count = s.get p.count := by
    refine get_set_of_path_ne s v fun same => ?_
    have longer := inside.2.2.length_le
    simp only [Place.item, Place.count, List.length_append, List.length_singleton] at longer same
    rw [same] at longer
    omega
  simp only [view]
  rw [count]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_set]
  have small : i < 2 ^ 256 := by
    simp only [List.length_map, List.length_range] at h₁
    exact Nat.lt_trans h₁ (BitVec.isLt _)
  split
  · next here =>
    subst here
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · next other =>
    refine view_set_of_not_within s v _ fun within => other ?_
    have step := Place.step_eq_of_within rfl rfl inside within
    simp only [Step.item.injEq] at step
    rw [step, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- A sum whose tag is the index of an alternative holds that alternative,
with what it holds. -/
theorem view_sum {alts : List Shape} {a : Shape} (p : Place (.sum alts)) (m : Shape.Alt alts a)
    (tag : (s.get p.tag).toNat = m.index) : s.view p = some (m.inj (s.view (p.alt m))) := by
  have := viewAlts_alt s p m 0
  simp only [Nat.zero_add] at this
  simp only [view, tag, this]
  rfl

/-- A sum whose tag is from the number of its alternatives on holds
none. -/
theorem view_sum_none {alts : List Shape} (p : Place (.sum alts))
    (tag : alts.length ≤ (s.get p.tag).toNat) : s.view p = none := by
  simp only [view]
  exact viewAlts_of_le s p _ 0 alts (by omega)

/-- Setting a sum's tag to an alternative's index selects that
alternative, holding what it last held. -/
theorem view_set_select {alts : List Shape} {a : Shape} (p : Place (.sum alts))
    (m : Shape.Alt alts a) (small : m.index < 2 ^ 256) :
    (s.set p.tag (BitVec.ofNat 256 m.index)).view p = some (m.inj (s.view (p.alt m))) := by
  have tag : ((s.set p.tag (BitVec.ofNat 256 m.index)).get p.tag).toNat = m.index := by
    rw [get, set, read_write_same _ _ _ _ _ _ (Ty.fits_uint _ _)]
    exact Nat.mod_eq_of_lt small
  rw [view_sum _ p m tag]
  refine congrArg (some ∘ m.inj) (view_set_of_not_within s _ (p.alt m) fun inside => ?_)
  have := inside.2.2.length_le
  simp only [Place.tag, Place.alt, Place.altAt, List.length_append, List.length_singleton]
    at this
  omega

/-- A write inside an alternative of a sum changes what the sum holds when
the tag selects that alternative, and nothing otherwise. -/
theorem view_set_alt {alts : List Shape} {a : Shape} {p : Place (.sum alts)}
    {m : Shape.Alt alts a} (inside : w.Within (p.alt m)) :
    (s.set w v).view p
      = if (s.get p.tag).toNat = m.index then some (m.inj ((s.set w v).view (p.alt m)))
        else s.view p := by
  have tag : (s.set w v).get p.tag = s.get p.tag := by
    refine get_set_of_path_ne s v fun same => ?_
    have longer := inside.2.2.length_le
    simp only [Place.alt, Place.altAt, Place.tag, List.length_append, List.length_singleton]
      at longer same
    rw [same] at longer
    omega
  split
  · next selected => exact view_sum _ p m (by rw [tag]; exact selected)
  · next other =>
    simp only [view]
    rw [tag]
    refine viewAlts_congr p _
      (fun {b} => view_set_of_not_within s v _ fun within => other ?_) 0 alts
    have step := Place.step_eq_of_within (p := p) rfl rfl within inside
    simp only [Step.alt.injEq] at step
    exact step

end View

/-- A payment leaves every place of storage as it was. -/
theorem read_pay {s paid : State} {self to : Address} {amount : U256}
    (ok : s.pay self to amount = .ok paid) (r : Region) (root : String) (keys : List Step)
    (τ : Ty) : paid.read r root keys τ = s.read r root keys τ := by
  obtain ⟨_, storage, transient, _, _⟩ := pay_keeps ok
  cases r <;> simp only [read, region, storage, transient]

/-- A payment to another account takes the amount from the contract's
ether. -/
theorem balance_pay {s paid : State} {self to : Address} {amount : U256}
    (ok : s.pay self to amount = .ok paid) (other : to ≠ self) :
    paid.balance = s.balance - amount := by
  unfold pay at ok
  split at ok
  next zero =>
    cases ok
    simp [zero]
  next =>
    split at ok
    next => cases ok
    next =>
      first
        | (cases ok; rfl)
        | (split at ok
           · rename_i same
             exact absurd same other
           · cases ok
             rfl)

end State

/-- The place code names, when its keys and indices compute: its root's,
with the way computed. -/
theorem Ref.eval_ok {shape : Shape} {r : Ref Ty.denote shape} {c : Context} {p : Place shape}
    (ok : r.eval c = .ok p) :
    ∃ path, r.path.eval c = .ok path ∧ p = ⟨r.region, r.name, path⟩ := by
  unfold Ref.eval at ok
  cases h : r.path.eval c with
  | error _ => rw [h] at ok; cases ok
  | ok path =>
    rw [h] at ok
    cases ok
    exact ⟨path, rfl, rfl⟩

end Omegyu
