import Omegyu.Compile.Law.Lower.Inventory
import Omegyu.Compile.Law.Lower.Inspect
import Omegyu.Compile.Law.Lower.ImmutableRead
import Omegyu.Compile.Law.Lower.Expressions
import Omegyu.Compile.Law.Lower.Merge
import Omegyu.Compile.Law.Lower.Loop
import Omegyu.Compile.Law.Lower.Event
import Omegyu.Compile.Law.Lower.Stored
import Omegyu.Compile.Law.Lower.CallMethod
import Omegyu.Compile.Law.Lower.Create
import Omegyu.Compile.Law.Lower.StaticCall

/-!
# Lowering every statement

The induction over related readings of a statement uses the individual
effect lemmas directly. It generalises over the setting because branches
and loop bodies run in their own scope.
-/

namespace Omegyu.Compile.Sim.Setting

/-- The code of a statement runs as the statement does,
in every setting with the given storage declarations. -/
theorem stmt_ok {decls : List FieldDecl} {ι : Operand}
    {Γ : Pairs Ty.denote Words} {τ : Ty} {s₁ : Stmt Ty.denote ι τ} {s₂ : Stmt Words ι τ}
    (rel : Stmt.Related Γ s₁ s₂) :
    ∀ (S : Setting), S.l.decls = decls → ReadsInstalled S.ctx S.c ι → ∀ {tail : Bool},
      s₁.RootsIn decls →
      ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.StmtOk Γ' s₁ s₂ tail := by
  induction rel with
  | ret rel =>
    intro S _ _ tail _ Γ' sub
    exact ret_ok (expr_ok rel Γ' sub) tail
  | bind _ _ ihs ihk =>
    intro S same reads tail roots Γ' sub
    obtain ⟨ss, sk⟩ := roots
    exact bind_ok (fun Γ'' sub' => ihs S same reads ss Γ'' sub')
      (fun x y Γ'' sub' => ihk x y S same reads (sk x) Γ'' sub') Γ' sub
  | ite rc _ _ iht ihe =>
    intro S same reads tail roots Γ' sub
    obtain ⟨st, se⟩ := roots
    exact ite_ok
      (fun Γ'' sub' => expr_ok rc Γ'' sub')
      (fun sc n b Γ'' sub' => iht (S.rescope sc n b) same reads st Γ'' sub')
      (fun sc n b Γ'' sub' => ihe (S.rescope sc n b) same reads se Γ'' sub') Γ' sub
  | loop rn ri _ ihb =>
    intro S same reads tail roots Γ' sub
    exact loop_ok
      (fun Γ'' sub' => expr_ok rn Γ'' sub') (fun Γ'' sub' => expr_ok ri Γ'' sub')
      (fun N i x acc y Γ'' sub' =>
        ihb i x acc y (S.looping N) same reads (roots i acc) Γ'' sub')
      Γ' sub tail
  | load r =>
    intro S same _ tail roots Γ' sub
    subst decls
    exact loads_stored r roots Γ' sub tail
  | store r v =>
    intro S same _ tail roots Γ' sub
    subst decls
    exact stores_stored r v roots Γ' sub tail
  | revert e xs =>
    intro S _ _ tail _ Γ' sub
    exact reverts_ok e xs Γ' sub tail
  | panic code =>
    intro S _ _ tail _ Γ' sub
    exact panic_ok code tail
  | emit e xs =>
    intro S _ _ tail _ Γ' sub
    exact emits_ok e xs Γ' sub tail
  | staticCall rel =>
    intro S _ _ tail _ Γ' sub
    exact staticCall_ok rel Γ' sub tail
  | rawCall rel =>
    intro S _ _ tail _ Γ' sub
    exact rawCall_ok rel Γ' sub tail
  | delegateCall rel =>
    intro S _ _ tail _ Γ' sub
    exact delegateCall_ok rel Γ' sub tail
  | create rel =>
    intro S _ _ tail _ Γ' sub
    exact create_ok rel Γ' sub tail
  | create2 rel =>
    intro S _ _ tail _ Γ' sub
    exact create2_ok rel Γ' sub tail
  | transfer rt ra =>
    intro S _ _ tail _ Γ' sub
    exact transfer_ok rt ra Γ' sub tail
  | immutable =>
    intro S _ reads tail _ Γ' _
    exact immutable_ok reads Γ' tail
  | calldata =>
    intro S _ _ tail _ Γ' _
    exact calldata_ok Γ' tail
  | hasCode ra =>
    intro S _ _ tail _ Γ' sub
    exact hasCode_ok ra Γ' sub tail
  | balance ra =>
    intro S _ _ tail _ Γ' sub
    exact balance_ok ra Γ' sub tail
  | call sig rt re rxs =>
    intro S _ _ tail _ Γ' sub
    exact call_ok rt re rxs Γ' sub tail

end Omegyu.Compile.Sim.Setting
