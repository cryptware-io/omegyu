import Omegyu.Logic.Box.Family
import Omegyu.Logic.Box.Repeated
import Omegyu.Logic.Box.Scope
import Omegyu.Dsl.Box
import Omegyu.Std.Storage.Packing.Indexed.Law
import Omegyu.Logic.Simp
import Omegyu.Logic.Effect

/-!
# Induction over postorder nodes

The step premises describe read-only traversals. The result depends
on previously computed values in the same arena.

Mutations tried with a passing control:
* Taking the first result or dropping a node breaks `decode_snoc`.
* Permitting a self edge breaks `child_run`. Using the count as the
  root index breaks `root_run`.
* Reading node zero at every step breaks `walk_run`. Returning result
  zero breaks `fold_run`.
-/

namespace Omegyu.Box

theorem decode_empty {α β : Type} (step : Array α → β → Option α) :
    decode? step [] = none := rfl

theorem decode_snoc {α β : Type} (step : Array α → β → Option α) (nodes : List β)
    (x : β) : decode? step (nodes ++ [x]) =
      (nodes.foldlM (fun xs node => do return xs.push (← step xs node)) #[]).bind
        (fun xs => step xs x) := by
  unfold decode?
  rw [List.foldlM_append]
  simp only [bind_assoc, List.foldlM_cons, List.foldlM_nil]
  congr 1
  funext xs
  cases step xs x <;> simp

variable {ι : Operand} {τ ρ σ : Ty} {s : Source Ty.denote ι τ} {c : Context} {st : State}
  {p : Cursor Ty.denote ι τ} {i : Expr Ty.denote .u256} {a b : U256}

theorem child_run (parent : p.index.eval c = .ok a) (child : i.eval c = .ok b)
    (k : Cursor Ty.denote ι τ → Stmt Ty.denote ι ρ) :
    (p.child i ρ k).run c st =
      if b < a then (k ⟨p.source, i⟩).run c st else .error (.panic invalidTag) := by
  simp only [Cursor.child, evm_simp, parent, child, decide_eq_true_eq]

theorem root_run (size : s.count.eval c = .ok a) (k : Cursor Ty.denote ι τ → Stmt Ty.denote ι ρ) :
    (s.root ρ k).run c st =
      if 0 < a then (k ⟨s, .var (a - 1)⟩).run c st else .error (.panic invalidTag) := by
  simp only [Source.root, evm_simp, size, decide_eq_true_eq]
  split
  · next pos =>
    change 0 < a.toNat at pos
    split
    · rfl
    · next h => exact False.elim (h pos)
  · rfl

/-- The final node determines the sort of the whole value. -/
theorem Source.expect_run {test : Nat → Expr Ty.denote τ → Expr Ty.denote .bool}
    {target : Nat} {v : τ.denote} {expected : Bool} {n : U256}
    (count : s.count.eval c = .ok n) (pos : 0 < n)
    (read : ∀ next : Expr Ty.denote τ → Stmt Ty.denote ι ρ,
      (s.read (.var (n - 1)) ρ next).run c st = (next (.var v)).run c st)
    (accepts : (test target (.var v)).eval c = .ok expected)
    (k : Source Ty.denote ι τ → Stmt Ty.denote ι ρ) :
    (s.expect (some test) target ρ k).run c st =
      if expected then (k s).run c st else .error (.panic invalidTag) := by
  simp only [Source.expect, Code.bind_apply]
  rw [root_run count, ite_eq_left pos, read]
  simp only [evm_simp, accepts]

section Storage

variable (m : Std.Packing.Measured τ) {xs : Ref Ty.denote (.list m.indexed.storage)}
    {loc : m.indexed.Base} {nodes : List τ.denote} {value : Expr Ty.denote (.array τ)}

private theorem memory_read {j : U256} (below : j.toNat < nodes.length)
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    ((memory (τ := τ) (.var nodes)).read (.var j) ρ k).run c st =
      (k (.var nodes[j.toNat])).run c st := by
  simp only [memory, evm_simp, List.getElem?_eq_getElem below]

/-- Installation preserves the entire supplied arena, including shared
and unused nodes. Validation must accept each label without changing
state. Range and length obligations belong to the selected codec. -/
theorem install_run (place : xs.eval c = .ok loc) (input : value.eval c = .ok nodes)
    (present : nodes ≠ []) (small : nodes.length < 2 ^ 256)
    (test : Classifier Ty.denote τ) (target : Nat)
    (validate : Scope Ty.denote ι → Expr Ty.denote τ → Code Ty.denote ι Unit)
    (root : ∀ accepts, test = some accepts →
      (accepts target (.var (nodes.getLast present))).eval c = .ok true)
    (checked : ∀ (i : Nat) (hi : i < nodes.length) (s : State)
      (next : Unit → Stmt Ty.denote ι m.indexed.buffer),
      (validate ((memory (.var nodes)).scope test (.var (BitVec.ofNat 256 i)))
        (.var nodes[i]) m.indexed.buffer next).run c s = (next ()).run c s)
    (valid : ∀ x ∈ nodes, m.indexed.Fits x ∧ m.indexed.Sized x) (s : State) :
    ∃ s', (∀ (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ),
      (install m xs value test target validate ρ k).run c s = (k ()).run c s') ∧
      m.indexed.decode (s'.view loc) = nodes ∧ State.Kept loc s s' := by
  let src := memory (τ := τ) (V := Ty.denote) (ι := ι) (.var nodes)
  let n := BitVec.ofNat 256 nodes.length
  have len : n.toNat = nodes.length := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt small)
  have size : src.count.eval c = .ok n := rfl
  have pos : 0 < n := BitVec.lt_def.mpr (len.symm ▸ List.length_pos_iff.mpr present)
  let get := fun i => do
    let node ← src.read i
    validate (src.scope test i) node
    return node
  let v := fun i : Nat => nodes[i]?.getD τ.zero
  have atIndex (i : Nat) (h : i < nodes.length) : v i = nodes[i] := by
    simp [v, h]
  have produce (i : Nat) (h : i < n.toNat) (st : State)
      (next : Expr Ty.denote τ → Stmt Ty.denote ι m.indexed.buffer) :
      (get (.var (BitVec.ofNat 256 i)) m.indexed.buffer next).run c st =
        (next (.var (v i))).run c st := by
    rw [len] at h
    have eq : (BitVec.ofNat 256 i).toNat = i :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (Nat.lt_trans h small))
    simp only [get, src, Code.bind_apply]
    rw [memory_read (by omega)]
    simp only [eq, atIndex i h, checked i h, Code.pure_apply]
  have fits (i : Nat) (h : i < n.toNat) : m.indexed.Fits (v i) ∧ m.indexed.Sized (v i) := by
    rw [len] at h
    rw [atIndex i h]
    exact valid _ (List.getElem_mem h)
  obtain ⟨s', run, decode, frame⟩ := m.indexed.install_run m.indexed_correct place size get v produce fits s
  refine ⟨s', ?_, ?_, frame⟩
  · intro ρ k
    have expect (next : Source Ty.denote ι τ → Stmt Ty.denote ι ρ) :
        (src.expect test target ρ next).run c s = (next src).run c s := by
      cases test with
      | none => rfl
      | some accepts =>
        have last : (n - 1).toNat = nodes.length - 1 := by
          rw [BitVec.toNat_sub_of_le (show (1 : U256) ≤ n from pos), len]
          rfl
        have lt := List.length_pos_iff.mpr present
        have read (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
            (src.read (.var (n - 1)) ρ k).run c s = (k (.var (nodes.getLast present))).run c s := by
          unfold src
          rw [memory_read (by omega), List.getLast_eq_getElem]
          simp only [last]
        rw [Source.expect_run size pos read (root accepts rfl), ite_eq_left rfl]
    simp only [install, Code.bind_apply, val, Code.stmt, Stmt.run, input, pure, Except.pure, Except.ok_bind]
    erw [root_run size, ite_eq_left pos, expect]
    exact run ρ k
  · rw [decode, len]
    apply List.ext_getElem
    · simp
    · intro i _ h
      simp [atIndex i h]

/-- A cursor read agrees with decoding the node at the logical index,
irrespective of whether the physical word is shared. -/
theorem stored_at (place : xs.eval c = .ok loc) {j : U256}
    (idx : i.eval c = .ok j)
    (below : j.toNat < (m.indexed.decode (st.view loc)).length)
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    ((do (← stored m xs).read i) ρ k).run c st =
      (k (.var (m.indexed.decode (st.view loc))[j.toNat])).run c st := by
  have get := m.indexed.read_at m.indexed_correct place idx below k
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
  simp only [stored, evm_simp, resolved]
  exact get

end Storage

theorem walk_run (size : s.count.eval c = .ok a)
    {init : Expr Ty.denote σ} {v : σ.denote} (start : init.eval c = .ok v)
    {body : Expr Ty.denote σ → Cursor Ty.denote ι τ → Code Ty.denote ι (Expr Ty.denote σ)}
    (f : σ.denote → Nat → σ.denote)
    (step : ∀ i x, i < a.toNat →
      (body (.var x) ⟨s, .var (BitVec.ofNat 256 i)⟩).toStmt.run c st = .ok (f x i, st))
    (k : Expr Ty.denote σ → Stmt Ty.denote ι ρ) :
    (s.walk init body ρ k).run c st =
      (k (.var ((List.range a.toNat).foldl f v))).run c st := by
  simp only [Source.walk, evm_simp, size, start]
  rw [iterate_fold step _ 0 v (by omega)]
  simp only [Except.ok_bind, List.range_eq_range']

private theorem iterate_history {α : Type} {f : Nat → α × State → Except Failure (α × State)}
    {history : Nat → α} {stop : Nat}
    (step : ∀ i, i < stop → f i (history i, st) = .ok (history (i + 1), st)) :
    ∀ n i, i + n = stop →
      iterate f n i (history i, st) = .ok (history stop, st)
  | 0, _, h => by rw [← h]; rfl
  | n + 1, i, h => by
    simp only [iterate, step i (by omega), Except.ok_bind]
    exact iterate_history step n (i + 1) (by omega)

/-- Given the algebra's result at each node using the earlier results,
the structural fold returns the last node's result. The step may inspect
its arguments, but must preserve the state. -/
theorem fold_run (size : s.count.eval c = .ok a) (positive : 0 < a.toNat)
    {step : Expr Ty.denote .u256 → Expr Ty.denote τ → (Expr Ty.denote .u256 → Code Ty.denote ι (Expr Ty.denote σ)) →
      Code Ty.denote ι (Expr Ty.denote σ)}
    (result : Nat → σ.denote)
    (computes : ∀ i, i < a.toNat → ∀ k : Expr Ty.denote σ → Stmt Ty.denote ι (.array σ),
      ((do
        let node ← s.read (.var (BitVec.ofNat 256 i))
        step (.var (BitVec.ofNat 256 i)) node fun j => val (.bin .item (.var ((List.range i).map result)) j))
        (.array σ) k).run c st = (k (.var (result i))).run c st)
    (k : Expr Ty.denote σ → Stmt Ty.denote ι ρ) :
    (s.fold step ρ k).run c st = (k (.var (result (a.toNat - 1)))).run c st := by
  let history : Nat → List σ.denote := fun i => (List.range i).map result
  have steps (i : Nat) (h : i < a.toNat) :
      ((do
        let x ← step (.var (BitVec.ofNat 256 i)) (← s.read (.var (BitVec.ofNat 256 i))) fun j => val (.bin .item (.var (history i)) j)
        return Expr.bin .snoc (.var (history i)) x : Code Ty.denote ι (Expr Ty.denote (.array σ))).toStmt.run c st) = .ok (history (i + 1), st) := by
    specialize computes i h (fun x => .ret (.bin .snoc (.var (history i)) x))
    simp only [Code.toStmt, Code.bind_apply, Code.pure_apply]
    refine (computes).trans ?_
    simp only [evm_simp, history, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  simp only [Source.fold, Code.bind_apply]
  rw [root_run size]
  rw [ite_eq_left (show (0 : U256) < a from positive)]
  simp only [Source.walk, forRange, Expression.exact, Code.stmt, Stmt.run, size, Expr.eval]
  simp only [Except.ok_bind, Except.pure_eq]
  erw [iterate_history (history := history) (st := st) (stop := a.toNat)
    (f := fun i x => (do
      let y ← step (.var (BitVec.ofNat 256 i)) (← s.read (.var (BitVec.ofNat 256 i))) fun j => val (.bin .item (.var x.1) j)
      return Expr.bin .snoc (.var x.1) y : Code Ty.denote ι (Expr Ty.denote (.array σ))).toStmt.run c x.2)
    steps a.toNat 0 (by omega)]
  have last : (a - 1).toNat = a.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (show (1 : U256) ≤ a from positive)]
    rfl
  have bound : a.toNat - 1 < (List.range a.toNat).length := by rw [List.length_range]; omega
  simp only [evm_simp, history, last, List.getElem?_map, List.getElem?_eq_getElem bound,
    List.getElem_range, Option.map_some]

end Omegyu.Box
