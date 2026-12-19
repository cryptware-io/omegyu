import Omegyu.Std.Security.Ownable.Law

/-!
# Optional methods and their authorization

Choose capabilities at assembly. An omitted extension contributes no
selector, body, flag or dynamic branch. A guard carries evidence that
passing it leaves the state unchanged.
-/

namespace Omegyu

def Module.optional {ι : Operand} {α : Type _} (option : Option α) (install : α → Module ι) :
    Module ι :=
  option.elim (Module.ofMethods []) install

namespace Std

structure Authority where
  check : Action [] Unit
  passive : ∀ {ι : Operand}, (check (ι := ι) (V := Ty.denote)).IsCheck

def Authority.anyone : Authority := ⟨pure (), Code.IsCheck.pure⟩

def Authority.owner (o : StoreOf Ownable.State) : Authority :=
  ⟨Ownable.onlyOwner o, Ownable.onlyOwner_isCheck o⟩

/-- Run the authorization as a closed statement, so its success is
independent of the protected operation. -/
def Authority.authorize (a : Authority) : Action [] Unit := Code.block a.check

end Std
end Omegyu
