import Omegyu.Logic.Kept
import Omegyu.Logic.Effect
import Omegyu.Std.Data.List
import Omegyu.Logic.Simp

/-!
# Laws of lists in storage

The values a state holds in a list of values, `contents`, form a Lean list:
one value for each index below the count.  Each law says what an operation
does to that list and what it names, whatever code follows it: `push`
appends, `setAt` replaces the value at an index below the length, `pop`
takes the last value, `getAt` names the value at an index below the length
and fails from the length on, `length` and `toArray` name the length and
the list.  For a list of any shape, `at` names an element's place below the
count and fails from the count on, `grow` and `shrink` change the count and
nothing else, and `fold` with a body that keeps the state names the fold of
its step over the indices.  `setAt`, `push` and `pop` keep the value at
every place outside the list and the events (`State.Kept`).  No operation's
statements write a place of another root (`Stmt.Avoids`, what the frame law
of `Omegyu/Logic/Frame.lean` and the lock ask of code).

The list is the place the code's reference names (`l.eval c = .ok p`): in
either region, at a root or anywhere inside another structure.  The laws
assume of a value written that its words hold it (`Ty.Fits`), and of `push`
and `grow` that the count is below `2 ^ 256 - 1`.

Mutations the proofs reject, each tried as a well-typed change to
`Omegyu/Std/Data/List.lean`:

* `at` admitting the count itself (`i ≤ n`): `at_run` and `at_outOfRange`
  fail.
* `grow` adding two to the count: `grow_run` and `grow_full` fail.
* `pop` leaving the count as it was: `pop_run` fails.
* `shrink` without its check of an empty list: `shrink_empty` fails.
* `fold` stopping one element short: `fold_run` fails.
* `push` also writing a root beside the list: `push_run` (`State.Kept`) and
  `push_avoids` fail.
-/

namespace Omegyu.Std.List

open Omegyu

variable {ι : Operand} {e : Shape} {τ ρ σ : Ty}

/-- The value a state holds at an index of a list of values, whatever the
count. -/
def value (p : Place (.list (.value τ))) (s : State) (i : Nat) : τ.denote :=
  s.get (p.item (BitVec.ofNat 256 i))

/-- The values a state holds in a list, in order. -/
def contents (p : Place (.list (.value τ))) (s : State) : List τ.denote :=
  (List.range (s.get p.count).toNat).map (value p s)

/-- `contents` is what the list holds as a Lean value. -/
theorem view_eq_contents (p : Place (.list (.value τ))) (s : State) : s.view p = contents p s :=
  rfl

/-! ## The values a state holds -/

section Values

variable (r : Region) (n : String) (path : List Step) (s : State)

private theorem value_toNat (j : U256) :
    value (τ := τ) ⟨r, n, path⟩ s j.toNat = s.read r n (path ++ [.item j]) τ := by
  simp only [value, State.get, Place.item, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem length_contents :
    (contents (τ := τ) ⟨r, n, path⟩ s).length = (s.read r n path .u256).toNat := by
  simp only [contents, List.length_map, List.length_range, State.get, Place.count]

private theorem ofNat_length :
    BitVec.ofNat 256 (contents (τ := τ) ⟨r, n, path⟩ s).length = s.read r n path .u256 := by
  rw [length_contents, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem getElem_contents {i : Nat}
    (h : i < (contents (τ := τ) ⟨r, n, path⟩ s).length) :
    (contents (τ := τ) ⟨r, n, path⟩ s)[i] = value (τ := τ) ⟨r, n, path⟩ s i := by
  simp only [contents, List.getElem_map, List.getElem_range]

private theorem count_write_item (j : U256) (v : τ.denote) :
    (s.write r n (path ++ [.item j]) τ v).read r n path .u256 = s.read r n path .u256 :=
  State.read_write_of_ne _ _ _ _ _ _ _ _ _ _ (.inr (.inr (by simp)))

private theorem value_write_count (m : U256) (i : Nat) :
    value (τ := τ) ⟨r, n, path⟩ (s.write r n path .u256 m) i
      = value (τ := τ) ⟨r, n, path⟩ s i :=
  State.read_write_of_ne _ _ _ _ _ _ _ _ _ _ (.inr (.inr (by simp [Place.item])))

private theorem value_write_other (j : U256) (v : τ.denote) {i : Nat} (small : i < 2 ^ 256)
    (other : i ≠ j.toNat) :
    value (τ := τ) ⟨r, n, path⟩ (s.write r n (path ++ [.item j]) τ v) i
      = value (τ := τ) ⟨r, n, path⟩ s i := by
  refine State.read_write_of_ne _ _ _ _ _ _ _ _ _ _ (.inr (.inr fun same => other ?_))
  simp only [Place.item, List.append_cancel_left_eq, List.cons.injEq, Step.item.injEq,
    and_true] at same
  have := congrArg BitVec.toNat same
  simpa [Nat.mod_eq_of_lt small] using this

private theorem value_write_same (j : U256) (v : τ.denote) (fits : τ.Fits v) :
    value (τ := τ) ⟨r, n, path⟩ (s.write r n (path ++ [.item j]) τ v) j.toNat = v := by
  rw [value_toNat, State.read_write_same _ _ _ _ _ _ fits]

private theorem contents_write_count (m : U256) :
    contents (τ := τ) ⟨r, n, path⟩ (s.write r n path .u256 m)
      = (List.range m.toNat).map (value (τ := τ) ⟨r, n, path⟩ s) := by
  have same : (s.write r n path .u256 m).read r n path .u256 = m :=
    State.read_write_same _ _ _ _ _ _ (Ty.fits_uint _ _)
  simp only [contents, State.get, Place.count] at same ⊢
  rw [same]
  exact List.map_congr_left fun i _ => value_write_count r n path s m i

private theorem contents_push (v : τ.denote) (fits : τ.Fits v)
    (room : (s.read r n path .u256).toNat + 1 < 2 ^ 256) :
    contents (τ := τ) ⟨r, n, path⟩ ((s.write r n path .u256 (s.read r n path .u256 + 1)).write
        r n (path ++ [.item (s.read r n path .u256)]) τ v)
      = contents (τ := τ) ⟨r, n, path⟩ s ++ [v] := by
  have succ : (s.read r n path .u256 + 1).toNat = (s.read r n path .u256).toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  have count : ((s.write r n path .u256 (s.read r n path .u256 + 1)).write
      r n (path ++ [.item (s.read r n path .u256)]) τ v).read r n path .u256
        = s.read r n path .u256 + 1 := by
    rw [count_write_item, State.read_write_same _ _ _ _ _ _ (Ty.fits_uint _ _)]
  simp only [contents, State.get, Place.count] at count ⊢
  rw [count, succ, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  simp only [value_write_same r n path _ _ v fits]
  congr 1
  refine List.map_congr_left fun i mem => ?_
  have below := List.mem_range.mp mem
  rw [value_write_other r n path _ _ v (Nat.lt_trans below (BitVec.isLt _)) (Nat.ne_of_lt below),
    value_write_count]

private theorem contents_pop (zero : τ.denote) (positive : 0 < (s.read r n path .u256).toNat) :
    contents (τ := τ) ⟨r, n, path⟩
        ((s.write r n (path ++ [.item (s.read r n path .u256 - 1#256)]) τ zero).write
          r n path .u256 (s.read r n path .u256 - 1#256))
      = (contents (τ := τ) ⟨r, n, path⟩ s).dropLast := by
  have pred : (s.read r n path .u256 - 1#256).toNat = (s.read r n path .u256).toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr positive)
  have drop : (contents (τ := τ) ⟨r, n, path⟩ s).dropLast
      = (List.range ((s.read r n path .u256).toNat - 1)).map (value ⟨r, n, path⟩ s) := by
    obtain ⟨m, hm⟩ : ∃ m, (s.read r n path .u256).toNat = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
    simp only [contents, State.get, Place.count]
    rw [hm, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.dropLast_concat, Nat.add_sub_cancel]
  rw [contents_write_count, pred, drop]
  refine List.map_congr_left fun i mem => value_write_other r n path s _ _ ?_ ?_
  · exact Nat.lt_trans (Nat.lt_of_lt_of_le (List.mem_range.mp mem) (Nat.sub_le _ _))
      (BitVec.isLt _)
  · rw [pred]
    exact Nat.ne_of_lt (List.mem_range.mp mem)

end Values

private theorem length_count (p : Place (.list (.value τ))) (s : State) :
    (contents p s).length = (s.get p.count).toNat := by
  simp only [contents, List.length_map, List.length_range]

theorem foldl_snoc {α β : Type} (g : α → β) :
    ∀ (xs : List α) (acc : List β), xs.foldl (fun acc i => acc ++ [g i]) acc = acc ++ xs.map g
  | [], acc => by simp
  | x :: xs, acc => by simp [foldl_snoc g xs]

/-! ## The operations -/

variable {c : Context} {s : State}

section Any

variable {l : Ref Ty.denote (.list e)} {p : Place (.list e)}

/-- `at` an index below the count names the element's place. -/
theorem at_run (hl : l.eval c = .ok p) {i : Expr Ty.denote .u256} {j : U256}
    (hi : i.eval c = .ok j) (below : j < s.get p.count)
    (k : Ref Ty.denote e → Stmt Ty.denote ι ρ) :
    (l.at i ρ k).run c s = (k (l.item (.var j))).run c s := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  simp only [State.get, Place.count] at below
  simp only [Ref.at, Ref.length, evm_simp, hpath, hi]
  simp only [below, decide_true, ite_true]

/-- `at` an index from the count on fails with Solidity's panic for it. -/
theorem at_outOfRange (hl : l.eval c = .ok p) {i : Expr Ty.denote .u256} {j : U256}
    (hi : i.eval c = .ok j) (above : s.get p.count ≤ j)
    (k : Ref Ty.denote e → Stmt Ty.denote ι ρ) :
    (l.at i ρ k).run c s = .error (.panic 0x32) := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  have ge : ¬j < s.read l.region l.name path .u256 := BitVec.not_lt.mpr above
  simp only [Ref.at, Ref.length, evm_simp, hpath, hi]
  simp only [ge, decide_false, Bool.false_eq_true, ite_false]
  rfl

/-- `grow` adds an element after the last and names its place: the count
is one more, and nothing else changes. -/
theorem grow_run (hl : l.eval c = .ok p) (room : (s.get p.count).toNat + 1 < 2 ^ 256)
    (k : Ref Ty.denote e → Stmt Ty.denote ι ρ) :
    (l.grow ρ k).run c s
      = (k (l.item (.var (s.get p.count)))).run c (s.set p.count (s.get p.count + 1)) := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  have one : (1#256).toNat = 1 := rfl
  simp only [State.get, Place.count] at room ⊢
  simp only [Ref.grow, Ref.length, evm_simp, hpath]
  simp only [one, room, ite_true, Except.ok_bind]
  rfl

/-- `grow` when the count is `2 ^ 256 - 1` fails, the count out of range. -/
theorem grow_full (hl : l.eval c = .ok p) (full : (s.get p.count).toNat + 1 = 2 ^ 256)
    (k : Ref Ty.denote e → Stmt Ty.denote ι ρ) :
    (l.grow ρ k).run c s = .error (.panic 0x11) := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  have one : (1#256).toNat = 1 := rfl
  simp only [State.get, Place.count] at full
  simp only [Ref.grow, Ref.length, evm_simp, hpath]
  simp only [one, full, Nat.lt_irrefl, ite_false, evm_simp]

/-- `shrink` of a list that is not empty takes the last element away: the
count is one less, and nothing else changes. -/
theorem shrink_run (hl : l.eval c = .ok p) (nonempty : s.get p.count ≠ 0)
    (k : Unit → Stmt Ty.denote ι ρ) :
    (l.shrink ρ k).run c s = (k ()).run c (s.set p.count (s.get p.count - 1)) := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  simp only [State.get, Place.count] at nonempty ⊢
  have nonzero : s.read l.region l.name path .u256 ≠ 0#256 := nonempty
  have positive : 0 < (s.read l.region l.name path .u256).toNat := by
    rw [Nat.pos_iff_ne_zero]
    intro zero
    exact nonempty (BitVec.eq_of_toNat_eq zero)
  have one : (1#256).toNat = 1 := rfl
  simp only [Ref.shrink, Ref.length, evm_simp, hpath]
  simp only [nonzero, decide_false, Bool.not_false, ite_true, one, Nat.succ_le_of_lt positive,
    evm_simp]
  rfl

/-- `shrink` of an empty list fails with Solidity's panic for it. -/
theorem shrink_empty (hl : l.eval c = .ok p) (empty : s.get p.count = 0)
    (k : Unit → Stmt Ty.denote ι ρ) : (l.shrink ρ k).run c s = .error (.panic 0x31) := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  simp only [State.get, Place.count] at empty
  simp only [Ref.shrink, Ref.length, evm_simp, hpath, empty]
  rfl

/-- `fold` with a body that keeps the state and names `f acc i` at index
`i` names the fold of `f` over the indices below the count. -/
theorem fold_run (hl : l.eval c = .ok p) {init : Expr Ty.denote σ} {a : σ.denote}
    (hinit : init.eval c = .ok a)
    {body : Ref Ty.denote e → Expr Ty.denote σ → Code Ty.denote ι (Expr Ty.denote σ)}
    (f : σ.denote → Nat → σ.denote)
    (step : ∀ (i : Nat) (acc : σ.denote), i < (s.get p.count).toNat →
      (body (l.item (.var (BitVec.ofNat 256 i))) (.var acc)).toStmt.run c s = .ok (f acc i, s))
    (k : Expr Ty.denote σ → Stmt Ty.denote ι ρ) :
    (l.fold init body ρ k).run c s
      = (k (.var ((List.range (s.get p.count).toNat).foldl f a))).run c s := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  simp only [State.get, Place.count] at step ⊢
  simp only [Ref.fold, Ref.length, evm_simp, hpath, hinit]
  rw [iterate_fold step _ 0 a (by omega)]
  simp only [Except.ok_bind, List.range_eq_range']

end Any

section Values

variable {l : Ref Ty.denote (.list (.value τ))} {p : Place (.list (.value τ))}

/-- `length` names the number of values. -/
theorem length_run (hl : l.eval c = .ok p) (k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ) :
    (l.length ρ k).run c s = (k (.var (BitVec.ofNat 256 (contents p s).length))).run c s := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  simp only [Ref.length, evm_simp, hpath, ofNat_length]

/-- `getAt` an index below the length names the value there. -/
theorem getAt_run (hl : l.eval c = .ok p) {i : Expr Ty.denote .u256} {j : U256}
    (hi : i.eval c = .ok j) (below : j.toNat < (contents p s).length)
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    (l.getAt i ρ k).run c s = (k (.var (contents p s)[j.toNat])).run c s := by
  have lt : j < s.get p.count := by
    rw [BitVec.lt_def, ← length_count]
    exact below
  simp only [Ref.getAt, evm_simp]
  rw [at_run hl hi lt]
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  simp only [evm_simp, hpath, getElem_contents, value_toNat]

/-- `getAt` an index from the length on fails with Solidity's panic for it. -/
theorem getAt_outOfRange (hl : l.eval c = .ok p) {i : Expr Ty.denote .u256} {j : U256}
    (hi : i.eval c = .ok j) (above : (contents p s).length ≤ j.toNat)
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    (l.getAt i ρ k).run c s = .error (.panic 0x32) := by
  have ge : s.get p.count ≤ j := by
    rw [BitVec.le_def, ← length_count]
    exact above
  simp only [Ref.getAt, evm_simp]
  exact at_outOfRange hl hi ge _

/-- `getAt` fails exactly at the indices from the length on. -/
theorem getAt_ok_iff (hl : l.eval c = .ok p) {i : Expr Ty.denote .u256} {j : U256}
    (hi : i.eval c = .ok j) :
    (∃ r, (l.getAt (ι := ι) i).toStmt.run c s = .ok r) ↔ j.toNat < (contents p s).length := by
  by_cases below : j.toNat < (contents p s).length
  · refine iff_of_true ⟨((contents p s)[j.toNat], s), ?_⟩ below
    rw [Code.toStmt, getAt_run hl hi below]
    rfl
  · refine iff_of_false ?_ below
    rintro ⟨r, ok⟩
    rw [Code.toStmt, getAt_outOfRange hl hi (Nat.le_of_not_lt below)] at ok
    cases ok

/-- `setAt` an index below the length replaces the value there, and no
other. -/
theorem setAt_run (hl : l.eval c = .ok p) {i : Expr Ty.denote .u256} {j : U256}
    (hi : i.eval c = .ok j) {x : Expr Ty.denote τ} {v : τ.denote} (hx : x.eval c = .ok v)
    (fits : τ.Fits v) (below : j.toNat < (contents p s).length) (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ s', (l.setAt i x ρ k).run c s = (k ()).run c s'
      ∧ contents p s' = (contents p s).set j.toNat v ∧ State.Kept p s s' := by
  have lt : j < s.get p.count := by
    rw [BitVec.lt_def, ← length_count]
    exact below
  simp only [Ref.setAt, evm_simp]
  rw [at_run hl hi lt]
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  simp only [evm_simp, hpath, hx]
  refine ⟨_, rfl, ?_, State.kept_write _ s (List.prefix_append _ _) τ v⟩
  apply List.ext_getElem
  · simp only [length_contents, count_write_item, List.length_set]
  · intro m h₁ h₂
    have small : m < 2 ^ 256 := by
      rw [List.length_set, length_contents] at h₂
      exact Nat.lt_trans h₂ (BitVec.isLt _)
    rw [List.getElem_set, getElem_contents, getElem_contents]
    split
    · next same =>
      subst same
      exact value_write_same _ _ _ s j v fits
    · next other => exact value_write_other _ _ _ s j v small (Ne.symm other)

/-- `setAt` an index from the length on fails with Solidity's panic for it. -/
theorem setAt_outOfRange (hl : l.eval c = .ok p) {i : Expr Ty.denote .u256} {j : U256}
    (hi : i.eval c = .ok j) (x : Expr Ty.denote τ) (above : (contents p s).length ≤ j.toNat)
    (k : Unit → Stmt Ty.denote ι ρ) :
    (l.setAt i x ρ k).run c s = .error (.panic 0x32) := by
  have ge : s.get p.count ≤ j := by
    rw [BitVec.le_def, ← length_count]
    exact above
  simp only [Ref.setAt, evm_simp]
  exact at_outOfRange hl hi ge _

/-- `push` adds the value after the last, when the count is below
`2 ^ 256 - 1`. -/
theorem push_run (hl : l.eval c = .ok p) {x : Expr Ty.denote τ} {v : τ.denote}
    (hx : x.eval c = .ok v) (fits : τ.Fits v) (room : (contents p s).length + 1 < 2 ^ 256)
    (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ s', (l.push x ρ k).run c s = (k ()).run c s'
      ∧ contents p s' = contents p s ++ [v] ∧ State.Kept p s s' := by
  rw [length_count] at room
  simp only [Ref.push, evm_simp]
  rw [grow_run hl room]
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  simp only [evm_simp, hpath, hx] at room ⊢
  refine ⟨_, rfl, ?_, (State.kept_write _ s (List.prefix_refl _) _ _).trans
    (State.kept_write _ _ (List.prefix_append _ _) τ v)⟩
  exact contents_push _ _ _ s v fits room

/-- `push` when the count is `2 ^ 256 - 1` fails, the count out of range. -/
theorem push_full (hl : l.eval c = .ok p) {x : Expr Ty.denote τ}
    (full : (contents p s).length + 1 = 2 ^ 256) (k : Unit → Stmt Ty.denote ι ρ) :
    (l.push x ρ k).run c s = .error (.panic 0x11) := by
  rw [length_count] at full
  simp only [Ref.push, evm_simp]
  exact grow_full hl full _

/-- `pop` takes the last value away and names it. -/
theorem pop_run (hl : l.eval c = .ok p) (nonempty : contents p s ≠ [])
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    ∃ s', (l.pop ρ k).run c s = (k (.var ((contents p s).getLast nonempty))).run c s'
      ∧ contents p s' = (contents p s).dropLast ∧ State.Kept p s s' := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  have positive : 0 < (s.read l.region l.name path .u256).toNat := by
    rw [← length_contents]
    exact List.length_pos_iff.mpr nonempty
  have nonzero : s.read l.region l.name path .u256 ≠ 0#256 := by
    intro zero
    simp [zero] at positive
  have one : (1#256).toNat = 1 := rfl
  have pred : (s.read l.region l.name path .u256 - 1#256).toNat
      = (s.read l.region l.name path .u256).toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr positive)
  simp only [Ref.pop, Ref.length, evm_simp, hpath]
  simp only [nonzero, decide_false, Bool.not_false, ite_true, one, Nat.succ_le_of_lt positive,
    evm_simp]
  have last : (contents ⟨l.region, l.name, path⟩ s).getLast nonempty
      = s.read l.region l.name
          (path ++ [.item (s.read l.region l.name path .u256 - 1#256)]) τ := by
    rw [List.getLast_eq_getElem, getElem_contents, length_contents, ← pred, value_toNat]
  refine ⟨_, by rw [last], contents_pop _ _ _ s _ positive,
    (State.kept_write _ s (List.prefix_append _ _) _ _).trans
      (State.kept_write _ _ (List.prefix_refl _) _ _)⟩

/-- `pop` of an empty list fails with Solidity's panic for it. -/
theorem pop_empty (hl : l.eval c = .ok p) (empty : contents p s = [])
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    (l.pop ρ k).run c s = .error (.panic 0x31) := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
  have zero : s.read l.region l.name path .u256 = 0#256 := by
    have length := length_contents (τ := τ) l.region l.name path s
    rw [empty, List.length_nil] at length
    exact BitVec.eq_of_toNat_eq length.symm
  simp only [Ref.pop, Ref.length, evm_simp, hpath, zero]
  rfl

/-- `toArray` names the values in order. -/
theorem toArray_run (hl : l.eval c = .ok p)
    (k : Expr Ty.denote (.array τ) → Stmt Ty.denote ι ρ) :
    (l.toArray ρ k).run c s = (k (.var (contents p s))).run c s := by
  rw [Ref.toArray, fold_run hl rfl (fun acc i => acc ++ [value p s i])]
  · rw [foldl_snoc, List.nil_append]
    rfl
  · intro i acc _
    obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hl
    simp only [evm_simp, Expr.push, hpath, value]

/-- `pop` after `push` names the value pushed and leaves the list as it was. -/
theorem pop_push (hl : l.eval c = .ok p) {x : Expr Ty.denote τ} {v : τ.denote}
    (hx : x.eval c = .ok v) (fits : τ.Fits v) (room : (contents p s).length + 1 < 2 ^ 256)
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    ∃ s', ((do l.push x; l.pop : Code Ty.denote ι (Expr Ty.denote τ)) ρ k).run c s
        = (k (.var v)).run c s'
      ∧ contents p s' = contents p s ∧ State.Kept p s s' := by
  obtain ⟨s₁, pushed, grown, kept₁⟩ := push_run hl hx fits room fun _ => l.pop ρ k
  have nonempty : contents p s₁ ≠ [] := by simp [grown]
  obtain ⟨s₂, popped, shrunk, kept₂⟩ := pop_run hl nonempty k
  refine ⟨s₂, ?_, ?_, kept₁.trans kept₂⟩
  · show (l.push x ρ fun _ => l.pop ρ k).run c s = _
    rw [pushed, popped]
    simp only [grown, List.getLast_concat]
  · rw [shrunk, grown, List.dropLast_concat]

end Values

/-! ## Nothing outside the list is written -/

section Avoids

variable (l : Ref Ty.denote (.list e)) {region : Region} {name : String}

/-- `length` writes no place of any root. -/
theorem length_avoids {k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ}
    (rest : ∀ n, (k n).Avoids region name) : (l.length ρ k).Avoids region name :=
  .bind (.load _) fun _ => rest _

/-- `at` writes no place of any root. -/
theorem at_avoids (i : Expr Ty.denote .u256) {k : Ref Ty.denote e → Stmt Ty.denote ι ρ}
    (rest : ∀ r, (k r).Avoids region name) : (l.at i ρ k).Avoids region name := by
  repeat' (first | exact rest _ | intro _ | constructor)

/-- `grow` writes no place of a root but the list's. -/
theorem grow_avoids (apart : l.region ≠ region ∨ l.name ≠ name)
    {k : Ref Ty.denote e → Stmt Ty.denote ι ρ} (rest : ∀ r, (k r).Avoids region name) :
    (l.grow ρ k).Avoids region name := by
  repeat' (first | exact rest _ | exact apart | intro _ | constructor)

/-- `shrink` writes no place of a root but the list's. -/
theorem shrink_avoids (apart : l.region ≠ region ∨ l.name ≠ name)
    {k : Unit → Stmt Ty.denote ι ρ} (rest : ∀ u, (k u).Avoids region name) :
    (l.shrink ρ k).Avoids region name := by
  repeat' (first | exact rest _ | exact apart | intro _ | constructor)

/-- `fold` writes no place of a root its body does not write. -/
theorem fold_avoids (init : Expr Ty.denote σ)
    {body : Ref Ty.denote e → Expr Ty.denote σ → Code Ty.denote ι (Expr Ty.denote σ)}
    (inner : ∀ r acc, (body r acc).toStmt.Avoids region name)
    {k : Expr Ty.denote σ → Stmt Ty.denote ι ρ} (rest : ∀ x, (k x).Avoids region name) :
    (l.fold init body ρ k).Avoids region name :=
  .bind (.load _) fun _ => .bind (.loop fun _ _ => inner _ _) fun _ => rest _

end Avoids

section Avoids

variable (l : Ref Ty.denote (.list (.value τ))) {region : Region} {name : String}

/-- `getAt` writes no place of any root. -/
theorem getAt_avoids (i : Expr Ty.denote .u256) {k : Expr Ty.denote τ → Stmt Ty.denote ι ρ}
    (rest : ∀ x, (k x).Avoids region name) : (l.getAt i ρ k).Avoids region name := by
  repeat' (first | exact rest _ | intro _ | constructor)

/-- `setAt` writes no place of a root but the list's. -/
theorem setAt_avoids (i : Expr Ty.denote .u256) (x : Expr Ty.denote τ)
    (apart : l.region ≠ region ∨ l.name ≠ name) {k : Unit → Stmt Ty.denote ι ρ}
    (rest : ∀ u, (k u).Avoids region name) : (l.setAt i x ρ k).Avoids region name := by
  repeat' (first | exact rest _ | exact apart | intro _ | constructor)

/-- `push` writes no place of a root but the list's. -/
theorem push_avoids (x : Expr Ty.denote τ) (apart : l.region ≠ region ∨ l.name ≠ name)
    {k : Unit → Stmt Ty.denote ι ρ} (rest : ∀ u, (k u).Avoids region name) :
    (l.push x ρ k).Avoids region name := by
  repeat' (first | exact rest _ | exact apart | intro _ | constructor)

/-- `pop` writes no place of a root but the list's. -/
theorem pop_avoids (apart : l.region ≠ region ∨ l.name ≠ name)
    {k : Expr Ty.denote τ → Stmt Ty.denote ι ρ} (rest : ∀ x, (k x).Avoids region name) :
    (l.pop ρ k).Avoids region name := by
  repeat' (first | exact rest _ | exact apart | intro _ | constructor)

/-- `toArray` writes no place of any root. -/
theorem toArray_avoids {k : Expr Ty.denote (.array τ) → Stmt Ty.denote ι ρ}
    (rest : ∀ xs, (k xs).Avoids region name) : (l.toArray ρ k).Avoids region name := by
  repeat' (first | exact rest _ | intro _ | constructor)

end Avoids

end Omegyu.Std.List
