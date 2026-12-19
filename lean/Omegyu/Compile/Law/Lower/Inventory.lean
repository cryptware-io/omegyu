import Omegyu.Compile.Law.Lower.Spec

/-!
# Storage roots used by installed code

Uniform bodies connect the inventory at blank variables with every
storage access during evaluation. Both branches and every loop body
are covered. The layout proof belongs to the contract.

On isolated copies, omitting the constructor from the inventory broke
`ctor_placed`. Skipping the first method or the receiver broke `entry_placed`.
Omitting reads or writes from `Stmt.touched` broke `Stmt.roots_of_related`.
The unchanged copies checked.

A statement reads the value its own constructor installs. Reading another
constructor's result, or reading in the constructor what it has yet to
install, no longer type checks. `Tests/Immutables.lean` keeps the rejected
forms.
-/

namespace Omegyu

/-- The constructor's roots occur before the runtime entries in the inventory. -/
theorem Contract.ctor_placed (C : Contract) :
    Stmt.gather Stmt.touched (Fn.blank C.ctor) ⊆ C.layout.decls := by
  intro root mem
  apply C.placed root
  exact List.mem_eraseDups.mpr (List.mem_append_left _ mem)

/-- The inventory includes every installed entry, including the receiver. -/
theorem Contract.entry_placed (C : Contract) (m : Method C.immutables) (entry : m ∈ C.entries) :
    Stmt.gather Stmt.touched (Fn.blank m.body) ⊆ C.layout.decls := by
  intro root mem
  apply C.placed root
  exact List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, entry, mem⟩))

def Stmt.RootsIn {V : Ty → Type} {ι : Operand} (decls : List FieldDecl) : Stmt V ι τ → Prop
  | .ret _ | .panic _ | .staticCall .. | .rawCall .. | .delegateCall .. | .create _ | .create2 _
  | .transfer .. | .balance _ | .calldata | .hasCode _
  | .emit .. | .revert .. | .call .. | .immutable => True
  | .bind s k => s.RootsIn decls ∧ ∀ y, (k y).RootsIn decls
  | .ite _ t e => t.RootsIn decls ∧ e.RootsIn decls
  | .loop _ _ body => ∀ i a, (body i a).RootsIn decls
  | .load r | .store r _ => r.rootDecl ∈ decls

theorem Stmt.roots_of_related {V : Ty → Type} {ι : Operand} {decls : List FieldDecl}
    {Γ : Pairs V Blank} {τ : Ty} {s : Stmt V ι τ} {b : Stmt Blank ι τ}
    (rel : Stmt.Related Γ s b) (placed : Stmt.gather Stmt.touched b ⊆ decls) :
    s.RootsIn decls := by
  induction rel with
  | ret | panic | staticCall | rawCall | delegateCall | create | create2
  | transfer | calldata | hasCode | balance | emit | revert | call | immutable => trivial
  | bind _ _ ihs ihk =>
    rw [Stmt.gather] at placed
    exact ⟨ihs ((List.subset_append_left _ _).trans placed),
      fun y => ihk y () ((List.subset_append_right _ _).trans placed)⟩
  | ite _ _ _ iht ihe =>
    rw [Stmt.gather] at placed
    exact ⟨iht ((List.subset_append_left _ _).trans placed),
      ihe ((List.subset_append_right _ _).trans placed)⟩
  | loop _ _ _ ihb => exact fun i a => ihb i () a () placed
  | load rr | store rr _ =>
    cases rr
    exact placed List.mem_cons_self

private theorem Path.protect_roots {V : Ty → Type} {ι : Operand} {decls : List FieldDecl}
    {r : Region} {name : String} {top shape : Shape} (info : StorageInfo top) (p : Path V top shape)
    (root : (⟨name, r, top⟩ : FieldDecl) ∈ decls) {k : Stmt V ι τ} (next : k.RootsIn decls) :
    (p.protect r name info k).RootsIn decls := by
  exact p.protect_preserves r name info (P := Stmt.RootsIn decls) next fun _ _ h =>
    ⟨root, fun _ => ⟨h, trivial⟩⟩

theorem Stmt.RootsIn.indexed {V : Ty → Type} {ι : Operand} {decls : List FieldDecl}
    {s : Stmt V ι τ} (h : s.RootsIn decls) : s.indexed.RootsIn decls := by
  induction s with
  | bind _ _ a b => exact ⟨a h.1, fun v => b v (h.2 v)⟩
  | ite _ _ _ a b => exact ⟨a h.1, b h.2⟩
  | loop _ _ _ f => exact fun i a => f i a (h i a)
  | load r => exact r.path.protect_roots r.info (k := .load r) h h
  | store r v => exact r.path.protect_roots r.info (k := .store r v) h h
  | _ => exact h

end Omegyu
