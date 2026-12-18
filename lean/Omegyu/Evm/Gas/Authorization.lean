import Omegyu.Evm.Machine

/-!
# EIP-7702 authorizations

Signature recovery and chain checks happen at admission. Keep one entry
per tuple, including skipped tuples, because each one pays intrinsic gas.
A recovered authority is warm even if the state checks subsequently fail.
-/

namespace Omegyu.Evm.Gas

structure Authorization where
  authority : Address
  target : Address
  nonce : BitVec 64

namespace Authorization

structure Result where
  accounts : Std.TreeMap Address Account
  refund : Nat := 0

/-- Each tuple sees the account left by the preceding tuple. The sender
has already consumed its transaction nonce. -/
def apply (s : Result) (item : Option Authorization) : Result :=
  match item with
  | none => s
  | some a =>
    let acct := s.accounts.getD a.authority {}
    if a.nonce ≠ -1 ∧ acct.nonce = a.nonce ∧
        (acct.code.size = 0 ∨ (delegationTarget acct.code).isSome) then
      let next := { acct with nonce := acct.nonce + 1, code := delegationCode a.target }
      { accounts := s.accounts.insert a.authority next
        refund := s.refund + if s.accounts.contains a.authority then 12500 else 0 }
    else s

/-- An installed contract whose first byte is allowed by EIP-3541
retains its entire account through any sequence of authorizations. -/
theorem protected_account (xs : List (Option Authorization)) (s : Result) (addr : Address)
    (present : (s.accounts.getD addr {}).code.size ≠ 0)
    (ordinary : (s.accounts.getD addr {}).code.data[0]? ≠ some 0xef) :
    (xs.foldl apply s).accounts.getD addr {} = s.accounts.getD addr {} := by
  induction xs generalizing s with
  | nil => rfl
  | cons item xs ih =>
    have same : (apply s item).accounts.getD addr {} = s.accounts.getD addr {} := by
      cases item with
      | none => rfl
      | some a =>
        by_cases eq : a.authority = addr
        · have no : delegationTarget (s.accounts.getD addr {}).code = none := by
            unfold delegationTarget
            exact ite_eq_right (fun h => ordinary h.2.1)
          simp only [apply, eq, no, Option.isSome_none, Bool.false_eq_true,
            or_false, and_false, present, ↓reduceIte]
        · simp only [apply]
          split
          · simp [Std.TreeMap.getD_insert, eq]
          · rfl
    rw [List.foldl_cons, ih _ (by rwa [same]) (by rwa [same]), same]

end Authorization
end Omegyu.Evm.Gas
