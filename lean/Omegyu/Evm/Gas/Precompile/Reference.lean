import Omegyu.Evm.Gas.Precompile.Law

/-!
# Comparing the requested and actual budgets of a native invocation

Both machines use the same input decoder, result convention and crypto
witness. Only the meter can distinguish a missing witness from an
invalid result. The agreement law therefore starts with a settled bill.
-/

namespace Omegyu.Evm.Gas.Precompile

def Quote.reference (budget : Option Nat) (fetch : Unit → Option Result) : Quote → Option ByteArray
  | .malformed => none
  | .charge fee rule =>
    if fee ≤ budget.getD fee then do
      let .output bs ← rule.resolve fetch | none
      return bs
    else none

/-- The cap and the actual grant must agree about crossing the tariff.
When both are short the host need not provide a witness or a size bound. -/
def Quote.Covered (budget : Option Nat) (grant : Nat) : Quote → Prop
  | .malformed => True
  | .charge fee rule =>
    (fee ≤ budget.getD fee ↔ fee ≤ grant) ∧ (fee ≤ grant → rule.limit < 2^64)

theorem Quote.short_reference {fee n : Nat} (rule : Rule) (fetch : Unit → Option Result)
    (short : n < fee) :
    (Quote.charge fee rule).reference (some n) fetch = none := by
  simp [reference, Nat.not_le.mpr short]

variable {fork : Fork} {g : Nat}

/-- Register precisely the fork's native addresses. Invalid optional
results (e.g. ECRECOVER) still return success with zero bytes. -/
def Table.reference (t : Table fork) (host : Host) (a : Address) : Option Native :=
  (t.entries.lookup a).map fun tariff => Native.checked fun budget bytes =>
    let data : ByteArray := ⟨bytes.toArray⟩
    ((tariff data).reference budget fun _ => host a data).map (·.data.toList)

theorem Table.absent (t : Table fork) (host : Host) {a : Address}
    (inactive : a ∉ fork.system.precompiles) : t.reference host a = none := by
  have missing := (t.active a .empty).mpr inactive
  simpa [reference] using (show t.entries.lookup a = none by simpa [quote] using missing)

theorem Table.agreement {t : Table fork} {host : Host} {a : Address}
    {budget : Option Nat} {q : Quote} {r : Request g fork} {out : Reply g}
    (target : r.msg.codeAddress = some a) (registered : r.msg.tx.precompiles a = t.reference host a)
    (priced : t.quote a r.msg.data = some q) (covered : q.Covered budget g)
    (done : t.oracle host r = some out) :
    r.msg.noCode budget = out.result.visible ∧ out.result.world r.world = r.world := by
  simp only [oracle, target, bind, Option.bind, priced] at done
  simp only [quote, Option.map_eq_some_iff] at priced
  obtain ⟨tariff, hit, eq⟩ := priced
  simp only [Message.noCode, target, Option.bind, registered, reference, hit, Option.map,
    Native.checked, Array.toArray_toList, eq]
  cases q with
  | malformed =>
    cases done
    exact ⟨rfl, rfl⟩
  | charge fee rule =>
    obtain ⟨threshold, small⟩ := covered
    by_cases funded : fee ≤ g
    · have admitted := threshold.mpr funded
      specialize small funded

      cases found : rule.resolve (fun _ => host a r.msg.data) with
      | none => simp [Quote.answer, funded, found] at done
      | some res =>
        cases res with
        | invalid =>
          rw [rejected funded found] at done
          cases done
          simp [Quote.reference, admitted, found, Exit.visible, Exit.world]
        | output bytes =>
          have fits : bytes.size < 18446744073709551616 := Nat.lt_of_le_of_lt (Rule.size found) small
          rw [returned funded found] at done
          cases done
          simp [Quote.reference, admitted, found, fits, Exit.visible, Exit.world, bind, Option.bind]
    · have denied := mt threshold.mp funded
      rw [short (Nat.lt_of_not_ge funded)] at done
      cases done
      simp [Quote.reference, denied, Exit.visible, Exit.world]

end Omegyu.Evm.Gas.Precompile
