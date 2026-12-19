import Omegyu.Std.ERC.ERC20.Law
import Omegyu.Check
import Tests.Unit

/-! A fixed initial supply with holder burning and no public mint. -/

namespace Tests.Capability

open Omegyu Omegyu.Std Omegyu.Dsl Omegyu.Check

def token : StoreOf ERC20.State := Store.root _

def init : Action [] Unit := ERC20.mint token caller 100

def burnable : Contract :=
  (ERC20.module token { burn := some .anyone }).deployed "Burnable" init

theorem routes : burnable.methods.map Method.sig = IERC20.interface ++ IBurn.interface ∧
    burnable.receive = none := ⟨rfl, rfl⟩

theorem burned (amount : U256) (c : Context) (s post : State)
    (ok : (IBurn.burn.sig.implement (ι := .unit) (ERC20.burnOwn token .anyone)).call
      (amount, ()) c s =
      .ok ((), post)) :
    ERC20.Burned s post (Root.of ERC20.State).place c.caller amount :=
  (ERC20.burnOwn_ok token .anyone c s post amount rfl ok).2

def scenario : Test :=
  { name := "holder burns only their own tokens and mint is absent"
    check := do
      let a : Address := 0xa11ce
      let b : Address := 0xb0b
      let target : Address := 0x100
      let net ← Net.new.deploy burnable a target ()
      let (net, _) ← net.call a target IERC20.approve.sig (b, 90, ())
      let (net, denied) ← net.call b target IBurn.burn.sig (10, ())
      expect "allowance gives no burn right" denied
        (.reverted (Failure.error ERC20.Error.ERC20InsufficientBalance.decl [b.toWord, 0, 10]).data)
      let (net, absent) ← net.call b target IMint.mint.sig (b, 30, ())
      expect "mint absent" absent (.reverted .empty)
      let (net, ok) ← net.call a target IBurn.burn.sig (10, ())
      expect "own burn" ok (.returned .empty)
      let (net, amount) ← net.call a target IERC20.balanceOf.sig (a, ())
      expect "balance" amount (.returned (wordBytes [90]))
      let (_, supply) ← net.call a target IERC20.totalSupply.sig ()
      expect "supply" supply (.returned (wordBytes [90])) }

end Tests.Capability
