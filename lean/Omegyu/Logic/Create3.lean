import Omegyu.Dsl.Creation
import Omegyu.Logic.AbiEncode
import Omegyu.Logic.Simp

/-! # Typed init code and the two deterministic addresses

For a registered relay and a factory with installed code,
`Deployment.installed` in Create3World connects `deployed` to the
actual child constructor. The fixed relay's machine execution is in
Relay. External code agreement, gas and address availability remain
execution premises.

With passing controls, removing the arguments broke `initCode_ok`,
changing the RLP header broke `target_ok` and changing the CREATE2
prefix broke `atSalt_ok`. Sending zero, reversing either code check
or fixing the salt at one broke `deployed`. Dropping the forwarded
value broke `forwarded` in the installation proof.
-/

namespace Omegyu

theorem Blueprint.initCode_ok {c : Contract} (b : Blueprint c)
    (args : Args Ty.denote c.ctorParams) (ctx : Context) :
    (b.initCode args).eval ctx = (args.values ctx).map fun xs =>
      (b.code.creation ++ wordBytes (Values.encode c.ctorParams xs)).data.toList := by
  simp only [initCode, HAppend.hAppend, Append.append, Expr.eval, abiEncode_ok]
  cases args.values ctx <;> rfl

namespace Create3

variable {c : Context}

theorem independent (factory : Address) (salt : U256) (nonce : BitVec 64) (init : ByteArray) :
    Evm.Creation.address (Evm.Creation.address factory nonce ⟨relay.toArray⟩ (some salt))
      1 init none = predict factory salt := rfl

private theorem bytes_address (x : Address) :
    (x.toWord.toBytes.extract 12 32).data.toList =
      Bytes.bigEndian (n := 160) x (by decide) := by
  rw [ByteArray.data_extract, Array.toList_extract, U256.toList_toBytes]
  rfl

private theorem address_ok {e : Expr Ty.denote .bytes} {bytes : ByteArray}
    (ok : e.eval c = .ok bytes.data.toList) :
    (addressOf e).eval c = .ok (Address.ofWord (U256.ofBytes (Keccak.hash bytes))) := by
  simp only [addressOf, Expr.resize, Expr.asWord, Expr.keccak, Expr.eval, ok, evm_simp]
  simp [Address.ofWord]

theorem target_ok {e : Expr Ty.denote .address} {a : Address} (ok : e.eval c = .ok a) :
    (target e).eval c = .ok (child a) := by
  refine address_ok (bytes := Evm.Creation.preimage a 1 .empty none) ?_
  simp only [HAppend.hAppend, Append.append, Expr.eval, ok, Expr.packBE, raw, evm_simp]
  rw [Evm.Creation.preimage, ByteArray.data_append, ByteArray.data_append, Array.toList_append,
    Array.toList_append, bytes_address]
  rfl

theorem atSalt_ok {f : Expr Ty.denote .address} {a : Address}
    {k : Expr Ty.denote .u256} {salt : U256}
    (sender : f.eval c = .ok a) (key : k.eval c = .ok salt) :
    (atSalt f k).eval c = .ok (predict a salt) := by
  apply target_ok
  refine address_ok (bytes := Evm.Creation.preimage a 0 ⟨relay.toArray⟩ (some salt)) ?_
  simp only [HAppend.hAppend, Append.append, Expr.eval, sender, key, Expr.packBE, raw, evm_simp]
  simp only [Evm.Creation.preimage, ByteArray.data_append, Array.toList_append, bytes_address,
    U256.toList_toBytes]
  rfl

def request (salt : U256) : CreationRequest := ⟨0, relay, some salt⟩

/-- The relay creation returned an address, the destination had no code
and the exact requested bytes and endowment produced code there. -/
structure Deployment (c : Context) (s : State) (data : Bytes) (salt value : U256)
    (a : Address) (post : State) : Prop where
  live : a ≠ 0
  code : c.oracle.hasCode a (post.account c.self a)
  sent : ∃ r middle, c.oracle.create c.toEnv (request salt) (s.record (.create (request salt))) =
    (r, middle) ∧ r ≠ 0 ∧ a = child r ∧
    c.oracle.hasCode a (middle.account c.self a) = false ∧
    Stmt.rawResult c.toEnv c.oracle middle (r, value, data, ()) = (true, post)

theorem deployed {s post : State} {ι : Operand} {ρ : Ty} {z : ρ.denote}
    {init : Expr Ty.denote .bytes} {k v : Expr Ty.denote .u256}
    {data : Bytes} {salt value : U256} {use : Expr Ty.denote .address → Stmt Ty.denote ι ρ}
    (input : init.eval c = .ok data) (key : k.eval c = .ok salt) (paid : v.eval c = .ok value)
    (ok : (create3 init k v ρ use).run c s = .ok (z, post)) :
    ∃ a after, Deployment c s data salt value a after ∧
      (use (.var a)).run c after = .ok (z, post) := by
  have targetVar (r : Address) : (target (Expr.var r)).eval c = .ok (child r) := target_ok rfl
  simp only [create3, evm_simp, raw, hasCode, key, input, paid, targetVar] at ok
  simp at ok
  obtain ⟨r, middle, ⟨_, made⟩, live, ⟨nonzero, free⟩, sent, code, rest⟩ := ok
  let outcome := Stmt.rawResult c.toEnv c.oracle middle (r, value, data, ())
  refine ⟨child r, outcome.2, ⟨nonzero, code, r, middle, Prod.ext made.1 made.2, live, rfl, free, ?_⟩, rest⟩
  exact Prod.ext sent rfl

end Create3
end Omegyu
