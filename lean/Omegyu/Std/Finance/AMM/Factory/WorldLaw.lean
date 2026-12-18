import Omegyu.Std.Finance.AMM.Factory.Law
import Omegyu.Lang.World
import Omegyu.Logic.Abi

/-! # CREATE3 for the registered pool constructor -/

namespace Omegyu.Std.AMM.Factory

def parameters (p : Pair) := wordBytes (Values.encode [Ty.of Pair] (toVal p, ()))

private theorem read_pair (p : Pair) :
    Values.read [Ty.of Pair] (parameters p) 0 = some (toVal p, ()) := by
  let ws := Values.encode [Ty.of Pair] (toVal p, ())
  have bytes : bytesWords (wordBytes ws) 0 ws.length = ws := by
    simpa using bytesWords_append .empty ws
  have length : ws.length = 5 := rfl
  have small : 32 * ws.length < 2 ^ 256 := by rw [length]; decide
  have read := Values.decode_encode [Ty.of Pair] (toVal p, ()) [] (by decide) small
  change Values.read _ (wordBytes ws) 0 = _
  rw [Values.read, ite_eq_right (Nat.not_lt_zero _), size_wordBytes, Nat.sub_zero,
    Nat.mul_div_cancel_left _ (by decide), bytes]
  simpa using read

private theorem installed {c : Context} {p : Pair} {s after : State}
    (paid : c.callvalue = 0)
    (ok : AMM.contract.deploy c (parameters p) s = .ok after) :
    p.curve.Valid ∧ p.tokenX < p.tokenY ∧ p.tokenX ≠ 0 ∧
      after = { s with immutables := (Ty.of Pair).encode (toVal p) } := by
  have read : Values.read AMM.contract.ctorParams (parameters p) 0 = some (toVal p, ()) :=
    read_pair p
  simp only [Contract.deploy, paid, ne_eq, not_true_eq_false, decide_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, read] at ok
  simp [evm_simp] at ok
  obtain ⟨bound, done, run, rfl⟩ := ok
  obtain ⟨sorted, live, valid, _, _, rfl, rfl⟩ := created _ _ _ _ _ run
  exact ⟨valid, sorted, live, rfl⟩

def Recognized (w : World) (image : Blueprint AMM.contract) : Prop :=
  ∀ p : Pair, ∀ found, w.image ⟨(initCode image p).toArray⟩ = some found →
    found = ContractImage.ofContract AMM.contract (parameters (canonical p))

theorem creates {c : Context} {w : World} {image : Blueprint AMM.contract} {depth : Nat}
    (oracle : c.oracle = w.oracle (depth + 2)) (factoryCode : (w.code c.self).isSome)
    (relay : Create3.Registered w) (known : Recognized w image) : Creates c image := by
  constructor
  intro p start child after ready
  obtain ⟨address, apart, found, ctx, before, done, seen, self, _, paid, _, _, same,
    ran, kept, account⟩ := ready.installed oracle factoryCode relay
  rw [known p found seen] at ran
  obtain ⟨valid, sorted, active, rfl⟩ := installed paid ran
  refine ⟨address, ?_, apart, valid, sorted, active, ?_⟩
  · simp only [State.account, apart, ↓reduceIte] at kept same
    exact kept.trans same
  · rw [account]

/-- ABI encoding does not alias distinct pairs or parameters. Hash
separation is needed only after this stage. -/
theorem payload_injective {p q : Pair} (eq : payload p = payload q) : p = q := by
  have same : parameters p = parameters q := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [parameters, parameters, toList_wordBytes, toList_wordBytes]
    exact eq
  have read := read_pair p
  rw [same, read_pair q] at read
  have val : toVal q = toVal p := congrArg Prod.fst (Option.some.inj read)
  exact congrArg (fun x => (ofVal x : Pair)) val.symm

def digest (data : List UInt8) := U256.ofBytes (Keccak.hash ⟨data.toArray⟩)

theorem distinct_keys {p q : Pair} (different : canonical p ≠ canonical q)
    (binding : digest (payload (canonical p)) = digest (payload (canonical q)) →
      payload (canonical p) = payload (canonical q)) :
    key p ≠ key q := by
  intro eq
  exact different (payload_injective (binding eq))

end Omegyu.Std.AMM.Factory
