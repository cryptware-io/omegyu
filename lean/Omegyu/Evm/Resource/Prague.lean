import Omegyu.Evm.Resource.Analysis

/-!
# Prague instruction ceilings

A stack abstraction supplies only upper bounds on operands. The same
calculation covers every warmth set, initial value, account existence,
refund and amount of available gas. Expansion is accounted for separately.
-/

namespace Omegyu.Evm.Prague.Upper

open Gas

/-- The part of the price independent of memory expansion. -/
def work (b floor : Nat) (x : Nat → Nat) : Nat :=
  match b with
  | 0x0a => 1610
  | 0x20 => 30 + 6 * words (x 1)
  | 0x31 | 0x3b | 0x3f => 2600
  | 0x37 | 0x39 | 0x3e | 0x5e => 3 * (1 + words (x 2))
  | 0x3c => 2600 + 3 * words (x 3)
  | 0x54 => 2100
  | 0x55 => 22100
  | 0xa0 => floor + 8 * x 1
  | 0xf0 => 32000 + 2 * words (x 2)
  | 0xf5 => 32000 + 8 * words (x 2)
  | 0xf1 | 0xf2 =>
    if x 2 = 0 then 5200 else if b = 0xf1 then 36600 else 14200
  | 0xf4 | 0xfa => 5200
  | 0xff => 32600
  | _ => floor

def grants (b : Nat) (x : Nat → Nat) : Option Nat :=
  match b with
  | 0xf1 | 0xf2 => some (x 0 + if x 2 = 0 then 0 else 2300)
  | 0xf4 | 0xfa => some (x 0)
  | 0xf0 | 0xf5 => none
  | _ => some 0

def region (offset length : Nat) : Nat :=
  if length = 0 then 0 else offset + length

/-- Highest byte end requested before rounding. Empty ranges never
expand memory, even with an unknown offset. -/
def reach (b : Nat) (x : Nat → Nat) : Nat :=
  match b with
  | 0x20 | 0xf3 | 0xfd | 0xa0 => region (x 0) (x 1)
  | 0x37 | 0x39 | 0x3e => region (x 0) (x 2)
  | 0x3c => region (x 1) (x 3)
  | 0x51 | 0x52 => x 0 + 32
  | 0x53 => x 0 + 1
  | 0x5e => max (region (x 1) (x 2)) (region (x 0) (x 2))
  | 0xf0 | 0xf5 => region (x 1) (x 2)
  | 0xf1 | 0xf2 => max (region (x 3) (x 4)) (region (x 5) (x 6))
  | 0xf4 | 0xfa => max (region (x 2) (x 3)) (region (x 4) (x 5))
  | _ => 0

def consumes : Op → Bool
  | .call | .callcode | .delegatecall | .staticcall => true
  | _ => false

def estimate (op : Op) (height : Nat) (upper : Nat → Nat) : Estimate :=
  let b := category op.opcode.toNat
  ⟨work b (base op) upper, height, words (reach b upper), grants b upper,
    consumes op || op == .create || op == .create2⟩

variable {x : Nat → U256} {u : Nat → Nat} {f : Frame} {j : Journal} {w : World}

private theorem access_le (j : Journal) (a : Address) : access j a ≤ 2600 := by
  unfold access
  split <;> decide

theorem lookup_le (w : World) (j : Journal) (a : Address) : lookupCost w j a ≤ 2600 := by
  unfold lookupCost
  split <;> first | decide | split <;> decide

/-- A new-account charge and a delegation lookup cannot coincide. -/
theorem empty_lookup (w : World) (j : Journal) (a : Address) (dead : empty (w.account a)) :
    lookupCost w j a = 0 := by
  simp only [lookupCost, delegationTarget, dead.2.1, show (0 : Nat) ≠ 23 by decide,
    false_and, ↓reduceIte]

private theorem write_le (o c v : U256) : write o c v ≤ 20000 := by
  unfold write
  split <;> first | decide | split <;> decide

private theorem exp_le (v : U256) :
    (if v.toNat = 0 then 0 else (v.toNat.log2 + 8) / 8) ≤ 32 := by
  split
  · decide
  · rename_i nz
    have := (Nat.log2_lt nz).mpr (show v.toNat < 2^256 from v.isLt)
    omega

theorem charge_le (b floor : Nat) (bound : ∀ i, (x i).toNat ≤ u i) :
    charge b floor x w j f ≤ work b floor u := by
  have vacant := empty_lookup f.world j (destination (x 1))
  have u1 := bound 1
  have u2 := bound 2
  have u3 := bound 3
  have zero : u 2 = 0 → x 2 = 0 := by
    intro h
    apply BitVec.eq_of_toNat_eq
    simpa [h] using bound 2
  unfold charge
  dsimp only
  split
  all_goals try (simp only [work, rounded, words]; omega; done)
  all_goals try (apply access_le; done)
  all_goals try (have := exp_le (x 1); change 10 + 50 * _ ≤ 1610; omega; done)
  all_goals try (have := access_le j (destination (x 0)); simp only [work, rounded, words]; omega; done)
  all_goals try (have := write_le (original w j f.msg.self (x 0)) (f.world.sload f.msg.self (x 0)) (x 1)
                 simp only [work]; split <;> omega; done)
  all_goals try (have := access_le j (destination (x 1)); have := lookup_le f.world j (destination (x 1)); simp [work]; grind; done)
  all_goals simp [work] <;> grind

theorem reach_le (b old reply : Nat) (static : Bool) (bound : ∀ i, (x i).toNat ≤ u i) :
    high old (ranges b x static reply) ≤ max old (reach b u) := by
  have ends (i k : Nat) : endOf (interval (x i) (x k)) ≤ region (u i) (u k) := by
    have := bound i
    have := bound k
    by_cases zero : x k = 0
    · simp [endOf, interval, zero]
    have pos : (x k).toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
    have nonzero : u k ≠ 0 := by omega
    rw [interval, ite_eq_right zero, endOf, region, ite_eq_right nonzero, ite_eq_right pos]
    omega
  have first := bound 0
  unfold ranges
  split
  all_goals simp only [high, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  all_goals try (simp [reach, endOf]; omega; done)
  all_goals try (split <;> simp [reach] <;> grind)
  all_goals simp [reach] <;> grind

theorem grant_le (b available limit : Nat) (bound : ∀ i, (x i).toNat ≤ u i)
    (ok : grants b u = some limit) :
    (match action b x with
      | .call asked value => min (available - available / 64) asked + if value then 2300 else 0
      | .create _ => available - available / 64
      | _ => 0) ≤ limit := by
  have h := bound 0
  have zero : u 2 = 0 → x 2 = 0 := by
    intro h
    apply BitVec.eq_of_toNat_eq
    simpa [h] using bound 2
  unfold grants at ok
  split at ok <;> simp_all [action] <;> grind

/-- Memory expansion telescopes independently of the model used for
the instruction price. The SSTORE sentry still constrains admission. -/
theorem work_bound {n : Nat} (charge : price w j f ≤ n)
    (minimumOk : (if classOf f = 0x55 then 2301 else 0) ≤ n) :
    max (Fork.prague.spec.debit w j f) (Fork.prague.spec.minimum w j f) +
      Memory.price (active f) ≤ n + Memory.price (Fork.prague.spec.memory f) := by
  change max (debit w j f) (if classOf f = 0x55 then 2301 else 0) +
      Memory.price (active f) ≤ n + Memory.price (words (peakBytes f))
  have expand : f.memory.bytes.size ≤ peakBytes f :=
    (high_le.mp (Nat.le_refl (peakBytes f))).1
  have paid : Memory.price (active f) ≤ Memory.price (words (peakBytes f)) :=
    Memory.monotone (by unfold active words; omega)
  have exactPrice (n : Nat) : cost n = Memory.price (words n) := by
    simp [cost, Memory.price, words, Nat.pow_two]
  unfold debit
  rw [exactPrice, exactPrice]
  unfold active at *
  omega

/-- Covers the independent byte specification at every admitted
height and every world, including cold and clean first writes. -/
theorem priced {op : Op} {height : Nat}
    (found : opcode f = op) (stack : f.stack.length ≤ height)
    (bound : ∀ i, (word f.stack i).toNat ≤ u i)
    (ready : op.takes ≤ f.stack.length)
    (valid : Fork.fault .prague f (step f limits) = false) :
    Reserved .prague w j f (estimate op height u) := by
  subst op
  unfold estimate
  rw [(decoded f).1, (decoded f).2.2.2]
  refine ⟨⟨stack, (Fork.prague.arguments f).mp ready, valid, ?_, ?_⟩, ?_⟩
  · have range := reach_le (classOf f) f.memory.bytes.size f.returndata.size
      f.msg.static bound
    change words (high f.memory.bytes.size (ranges (classOf f) _ _ _)) ≤
      max (words f.memory.bytes.size) (words (reach (classOf f) u))
    unfold words
    omega
  · apply work_bound
    · exact charge_le _ _ bound
    · change (if classOf f = 0x55 then 2301 else 0) ≤ work (classOf f) (minimum (byte f)) u
      split
      · rename_i eq
        rw [eq]
        change 2301 ≤ 22100
        decide
      · exact Nat.zero_le _
  · intro available k grant
    exact grant_le (classOf f) available k bound grant

end Omegyu.Evm.Prague.Upper
