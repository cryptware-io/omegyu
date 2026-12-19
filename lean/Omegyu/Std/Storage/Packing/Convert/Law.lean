import Omegyu.Std.Storage.Packing.Convert
import Omegyu.Std.Storage.Packing.Image.Law
import Omegyu.Logic.Kept

/-!
# Compositional store and read laws

Reads observe the decoded view. Writing a representable input updates
that view and preserves every location outside it. Failing a range check
anywhere in a value aborts the write. All lengths must fit the storage
semantics. No premise about the previous contents is required.
-/

namespace Omegyu.Std.Packing.Access

variable {t a b : Ty}

structure Correct (r : Access t) : Prop where
  read : ∀ {c : Context} {xs : Ref Ty.denote r.storage} {p : Place r.storage},
    xs.eval c = .ok p → ∀ (s : State) {ι : Operand} {ρ : Ty}
    (k : Expr Ty.denote t → Stmt Ty.denote ι ρ),
    (r.read xs ρ k).run c s = (k (.var (r.decode (s.view p)))).run c s
  write : ∀ {c : Context} {xs : Ref Ty.denote r.storage} {p : Place r.storage}
    {e : Expr Ty.denote t} {x : t.denote}, xs.eval c = .ok p → e.eval c = .ok x →
    r.Sized x → r.Fits x → ∀ (s : State) (ι : Operand), ∃ s',
    (∀ (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ),
      (r.write xs e ρ k).run c s = (k ()).run c s') ∧
    r.decode (s'.view p) = x ∧ State.Kept p s s'
  refused : ∀ {c : Context} {xs : Ref Ty.denote r.storage} {p : Place r.storage}
    {e : Expr Ty.denote t} {x : t.denote}, xs.eval c = .ok p → e.eval c = .ok x →
    r.Sized x → ¬r.Fits x → ∀ (s : State) {ι : Operand} {ρ : Ty}
    (k : Unit → Stmt Ty.denote ι ρ),
    (r.write xs e ρ k).run c s = .error (.panic 0x11)

theorem raw_correct (t : Ty) : (raw t).Correct where
  read := by
    intro c xs p loc s ι ρ k
    change Ref Ty.denote (.value t) at xs
    obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok loc
    simp only [raw, evm_simp, id, State.view]
    erw [resolved]
    rfl
  write := by
    intro c xs p e x loc input size _ s ι
    change t.Fits x at size
    refine ⟨s.set p x, ?_, State.view_set_same x s size,
      State.kept_write p s (List.prefix_refl _) _ _⟩
    intro ρ k
    change Ref Ty.denote (.value t) at xs
    obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok loc
    simp only [raw, evm_simp, input]
    erw [resolved]
    rfl
  refused := by
    intro c xs p e x loc input size invalid
    exact False.elim (invalid trivial)

theorem Correct.pack (f : Format t) {r : Access f.storage} (h : r.Correct) :
    (pack f r).Correct where
  read := by
    intro c xs p loc s ι ρ k
    simp only [Access.pack, Code.bind_apply]
    rw [h.read loc]
    have unpack (w : f.storage.denote) := f.unpack_eval (c := c) (a := .var w) rfl
    simp only [evm_simp, unpack]
  write := by
    intro c xs p e x loc input size fits s ι
    obtain ⟨s', run, decoded, kept⟩ :=
      h.write loc (e := .var (f.encode x)) rfl size fits.2 s ι
    refine ⟨s', ?_, (congrArg f.decode decoded).trans (f.decode_encode fits.1), kept⟩
    intro ρ k
    simp only [Access.pack, Code.bind_apply]
    rw [f.pack_run fits.1 input, run]
  refused := by
    intro c xs p e x loc input size invalid s ι ρ k
    simp only [Access.pack, Code.bind_apply]
    by_cases ok : f.Fits x
    · rw [f.pack_run ok input]
      exact h.refused loc rfl size (fun good => invalid ⟨ok, good⟩) s k
    · exact f.pack_refused ok input _

private theorem projections {l r : Shape} {c : Context} {xs : Ref Ty.denote (.prod l r)}
    {p : Place (.prod l r)} (loc : xs.eval c = .ok p) :
    xs.fst.eval c = .ok p.fst ∧ xs.snd.eval c = .ok p.snd := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok loc
  simp [Ref.eval, evm_simp, resolved, Place.fst, Place.snd]

theorem Correct.pair (src : Image a b) (whole : ∀ x, src.join (src.fst x) (src.snd x) = x)
    {l : Access a} {r : Access b} (left : l.Correct) (right : r.Correct) :
    (pair src l r).Correct where
  read := by
    intro c xs p loc s ι ρ k
    obtain ⟨fst, snd⟩ := projections loc
    simp only [Access.pair, Code.bind_apply]
    rw [left.read fst, right.read snd]
    have make (x : a.denote) (y : b.denote) :=
      src.make_eval (c := c) (l := .var x) (r := .var y) rfl rfl
    simp only [evm_simp, make, State.view]
  write := by
    intro c xs p e x loc input size fits s ι
    obtain ⟨fst, snd⟩ := projections loc
    obtain ⟨u, run, read, keep⟩ := left.write fst
      (src.left_eval (c := c) (e := .var x) rfl) size.1 fits.1 s ι
    obtain ⟨v, done, tail, frame⟩ := right.write snd
      (src.right_eval (c := c) (e := .var x) rfl) size.2 fits.2 u ι
    refine ⟨v, ?_, ?_, (keep.lift p.within_fst).trans (frame.lift p.within_snd)⟩
    · intro ρ k
      simp only [Access.pair, Code.bind_apply, val, Code.stmt, Stmt.run, input,
        Except.pure_eq, Except.ok_bind]
      rw [run, done]
    · change src.join (l.decode (v.view p.fst)) (r.decode (v.view p.snd)) = x
      rw [frame.view p.fst (fun a b => Place.not_within_fst_snd a b), read, tail, whole]
  refused := by
    intro c xs p e x loc input size invalid s ι ρ k
    obtain ⟨fst, snd⟩ := projections loc
    simp only [Access.pair, Code.bind_apply, val, Code.stmt, Stmt.run, input,
      Except.pure_eq, Except.ok_bind]
    have hx := src.left_eval (c := c) (e := .var x) rfl
    by_cases first : l.Fits (src.fst x)
    · obtain ⟨u, run, _⟩ := left.write fst hx size.1 first s ι
      rw [run]
      exact right.refused snd (src.right_eval rfl) size.2 (fun ok => invalid ⟨first, ok⟩) u k
    · exact left.refused fst hx size.1 first s _

end Omegyu.Std.Packing.Access
