import Omegyu.Compile.Law.Lower.Spec

/-!
# Storage roots used by installed code

Uniform bodies connect the inventory at blank variables with every
storage access during evaluation. Both branches and every loop body
are covered. The layout proof belongs to the contract.

On isolated copies, omitting the constructor from the inventory broke
`ctor_placed`. Skipping the first method or the receiver broke `entry_placed`.
Omitting reads or writes from `Stmt.touched` broke `Stmt.roots_of_related`.
Omitting immutable reads from `Stmt.requested` broke `Stmt.roots_of_related`.
Moving a read to the constructor or changing the constructor's result type
broke `BoundResults` in the contract fixture. The unchanged copies checked.
-/

namespace Omegyu

/-- The constructor's roots occur before the runtime entries in the inventory. -/
theorem Contract.ctor_placed (C : Contract) :
    Stmt.gather Stmt.touched (Fn.blank C.ctor) ⊆ C.layout.decls := by
  intro root mem
  apply C.placed root
  exact List.mem_eraseDups.mpr (List.mem_append_left _ mem)

/-- The inventory includes every installed entry, including the receiver. -/
theorem Contract.entry_placed (C : Contract) (m : Method) (entry : m ∈ C.entries) :
    Stmt.gather Stmt.touched (Fn.blank m.body) ⊆ C.layout.decls := by
  intro root mem
  apply C.placed root
  exact List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, entry, mem⟩))

/-- Every immutable read in any installed entry uses the result of
this constructor. -/
theorem Contract.entry_bound (C : Contract) (m : Method) (entry : m ∈ C.entries)
    {P : Ty → Prop} (result : P C.ctorResult) :
    ∀ τ ∈ Stmt.gather Stmt.requested (Fn.blank m.body), P τ := by
  intro τ mem
  have same := C.bound.2 (List.mem_flatMap.mpr ⟨m, entry, mem⟩)
  exact (List.mem_singleton.mp same).symm ▸ result

def Stmt.RootsIn {V : Ty → Type} (decls : List FieldDecl) (P : Ty → Prop) : Stmt V τ → Prop
  | .ret _ | .panic _ | .staticCall .. | .rawCall .. | .delegateCall .. | .create _ | .create2 _
  | .transfer .. | .balance _ | .calldata | .hasCode _
  | .emit .. | .revert .. | .call .. => True
  | .bind s k => s.RootsIn decls P ∧ ∀ y, (k y).RootsIn decls P
  | .ite _ t e => t.RootsIn decls P ∧ e.RootsIn decls P
  | .loop _ _ body => ∀ i a, (body i a).RootsIn decls P
  | .immutable result => P result
  | .load r | .store r _ => r.rootDecl ∈ decls

theorem Stmt.roots_of_related {V : Ty → Type} {decls : List FieldDecl}
    {Γ : Pairs V Blank} {τ : Ty} {s : Stmt V τ} {b : Stmt Blank τ}
    (rel : Stmt.Related Γ s b) (placed : Stmt.gather Stmt.touched b ⊆ decls)
    {P : Ty → Prop} (bound : ∀ τ ∈ Stmt.gather Stmt.requested b, P τ) :
    s.RootsIn decls P := by
  induction rel with
  | ret | panic | staticCall | rawCall | delegateCall | create | create2
  | transfer | calldata | hasCode | balance | emit | revert | call => trivial
  | immutable result => exact bound result List.mem_cons_self
  | bind _ _ ihs ihk =>
    rw [Stmt.gather] at placed bound
    exact ⟨ihs ((List.subset_append_left _ _).trans placed)
      (fun τ h => bound τ (List.mem_append_left _ h)),
      fun y => ihk y () ((List.subset_append_right _ _).trans placed)
        (fun τ h => bound τ (List.mem_append_right _ h))⟩
  | ite _ _ _ iht ihe =>
    rw [Stmt.gather] at placed bound
    exact ⟨iht ((List.subset_append_left _ _).trans placed)
      (fun τ h => bound τ (List.mem_append_left _ h)),
      ihe ((List.subset_append_right _ _).trans placed)
        (fun τ h => bound τ (List.mem_append_right _ h))⟩
  | loop _ _ _ ihb => exact fun i a => ihb i () a () placed bound
  | load rr | store rr _ =>
    cases rr
    exact placed List.mem_cons_self

private theorem Path.protect_roots {V : Ty → Type} {decls : List FieldDecl} {P : Ty → Prop}
    {r : Region} {name : String} {top shape : Shape} (info : StorageInfo top) (p : Path V top shape)
    (root : (⟨name, r, top⟩ : FieldDecl) ∈ decls) {k : Stmt V τ} (next : k.RootsIn decls P) :
    (p.protect r name info k).RootsIn decls P := by
  exact p.protect_preserves r name info (P := Stmt.RootsIn decls P) next fun _ _ h =>
    ⟨root, fun _ => ⟨h, trivial⟩⟩

theorem Stmt.RootsIn.indexed {V : Ty → Type} {decls : List FieldDecl} {P : Ty → Prop}
    {s : Stmt V τ} (h : s.RootsIn decls P) : s.indexed.RootsIn decls P := by
  induction s with
  | bind _ _ a b => exact ⟨a h.1, fun v => b v (h.2 v)⟩
  | ite _ _ _ a b => exact ⟨a h.1, b h.2⟩
  | loop _ _ _ f => exact fun i a => f i a (h i a)
  | load r => exact r.path.protect_roots r.info (k := .load r) h h
  | store r v => exact r.path.protect_roots r.info (k := .store r v) h h
  | _ => exact h

end Omegyu
