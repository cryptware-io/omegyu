import Omegyu.Evm.Resource.Stack
import Omegyu.Evm.Resource.Boundary
import Omegyu.Evm.Prague.Precompile.Law

/-!
# Static estimates for native destinations

A forwarded grant and a child debit have different bounds. Rejection
can burn the whole grant on a checked operation. A hash or identity
invocation can spend no more than the input tariff even if short.
-/

namespace Omegyu.Evm.Gas.Stack

open Gas.Precompile Prague.Precompile Replay

/-- Bounds when only the input length and grant ceilings are known. -/
def nativeCost (a : Address) (n k : Nat) : Option Allowance :=
  if a = 1 then some ⟨min k 3000, 32⟩
  else if a = 2 then some ⟨min k (60 + 12 * words n), 32⟩
  else if a = 3 then some ⟨min k (600 + 120 * words n), 32⟩
  else if a = 4 then some ⟨min k (15 + 3 * words n), n⟩
  else if a = 5 then some ⟨k, limit k⟩
  else if a = 6 then some ⟨k, 64⟩
  else if a = 7 then some ⟨k, 64⟩
  else if a = 8 then some ⟨k, 32⟩
  else if a = 9 then some ⟨k, 64⟩
  else if a = 10 then some ⟨k, 64⟩
  else if a = 11 then some ⟨k, 128⟩
  else if a = 12 then some ⟨k, 128⟩
  else if a = 13 then some ⟨k, 256⟩
  else if a = 14 then some ⟨k, 256⟩
  else if a = 15 then some ⟨k, 32⟩
  else if a = 16 then some ⟨k, 128⟩
  else if a = 17 then some ⟨k, 256⟩
  else none

variable {a : Address} {n k g : Nat} {cap : Allowance} {input : ByteArray}

def Covers (q : Precompile.Quote) (g : Nat) (cap : Allowance) : Prop :=
  q.maximum g ≤ cap.spent ∧
  ∀ fee rule, q = .charge fee rule → fee ≤ g → rule.limit ≤ cap.output

private theorem nativeBranch {p : Prop} [Decidable p] {x y : Option Allowance} :
    (if p then x else y) = some cap ↔ (p ∧ x = some cap) ∨ (¬p ∧ y = some cap) := by
  split <;> simp_all

set_option maxHeartbeats 1200000 in
theorem nativeCost_sound (known : nativeCost a n k = some cap) (size : input.size ≤ n)
    (amount : g ≤ k) : ∃ q, table.quote a input = some q ∧ Covers q g cap := by
  unfold nativeCost at known
  simp only [nativeBranch] at known
  repeat' rcases known with ⟨eq, value⟩ | ⟨_, known⟩
  all_goals try contradiction
  all_goals subst a; cases value
  · refine ⟨ecRecover input, rfl, ?_⟩
    dsimp only [ecRecover]
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega
  · refine ⟨_, (words_price input).1, ?_⟩
    simp [Covers, Quote.maximum, Rule.limit, words]; omega
  · refine ⟨_, (words_price input).2.1, ?_⟩
    simp [Covers, Quote.maximum, Rule.limit, words]; omega
  · refine ⟨_, (words_price input).2.2, ?_⟩
    simp [Covers, Quote.maximum, Rule.limit, words]; omega
  · refine ⟨modExp input, rfl, ?_⟩
    unfold modExp
    dsimp only
    split
    · simp [Covers, Quote.maximum, Rule.limit]; omega
    · simp only [Covers, Quote.maximum, Quote.charge.injEq, Rule.limit]
      refine ⟨by omega, ?_⟩
      rintro _ _ ⟨rfl, rfl⟩ paid
      exact modulus_fits (Nat.le_trans paid amount)
  · exact ⟨_, (curves input).1, amount, by rintro _ _ h _; cases h; exact Nat.le_refl _⟩
  · exact ⟨_, (curves input).2, amount, by rintro _ _ h _; cases h; exact Nat.le_refl _⟩
  · refine ⟨pairing input, rfl, ?_⟩
    unfold pairing
    repeat' split
    all_goals simp [Covers, Quote.maximum, Rule.limit] <;> first | omega | exact ⟨by omega, fun _ => by decide +kernel⟩
  · refine ⟨blake2f input, rfl, ?_⟩
    unfold blake2f
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega
  · refine ⟨pointEvaluation input, rfl, ?_⟩
    unfold pointEvaluation
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega

  · refine ⟨fixed 256 128 g1AddCost input, rfl, ?_⟩
    unfold fixed
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega
  · refine ⟨batch 160 128 (msmCost .g1) input, rfl, ?_⟩
    unfold batch
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega
  · refine ⟨fixed 512 256 g2AddCost input, rfl, ?_⟩
    unfold fixed
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega
  · refine ⟨batch 288 256 (msmCost .g2) input, rfl, ?_⟩
    unfold batch
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega
  · refine ⟨batch 384 32 blsPairingCost input, rfl, ?_⟩
    unfold batch
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega
  · refine ⟨fixed 64 128 mapFpCost input, rfl, ?_⟩
    unfold fixed
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega
  · refine ⟨fixed 128 256 mapFp2Cost input, rfl, ?_⟩
    unfold fixed
    split <;> simp [Covers, Quote.maximum, Rule.limit] <;> omega

variable {oracle : Oracle} {r : Request g} {out : Answer g 0}

theorem native_bill (bills : table.Bills oracle) (known : nativeCost a n k = some cap)
    (target : r.msg.codeAddress = some a) (size : r.msg.data.size ≤ n)
    (amount : g ≤ k) (child : Fork.Child oracle r out) :
    g - out.left ≤ cap.spent ∧ out.result.visible.outputSize ≤ cap.output := by
  obtain ⟨q, priced, spent, room⟩ := nativeCost_sound known size amount
  have active : r.native := by
    simp only [Request.native, target, decide_eq_true_eq]
    apply Classical.byContradiction
    intro miss
    rw [(table.active _ _).mpr miss] at priced
    contradiction
  unfold Fork.Child at child
  cases done : oracle r with
  | none =>
    simp only [done] at child
    have source := Fork.source child
    rw [Fork.Source, ite_eq_left active] at source
    obtain ⟨reply, eq, _⟩ := source
    simp only [done] at eq
    contradiction
  | some reply =>
    have eq : out = reply.answer a := by simpa [done, target] using child
    rw [eq]
    obtain ⟨host, paid⟩ := bills r done
    simp only [Table.oracle, target, bind, Option.bind, priced] at paid
    refine ⟨Nat.le_trans (settlement paid).1 spent, ?_⟩
    rcases (settlement paid).2 with ⟨why, rfl⟩ | ⟨fee, rule, bs, charge, ok, bound, _, rfl⟩
    · exact Nat.zero_le _
    · exact Nat.le_trans bound (room fee rule charge ok)

def native? (op : Op) (vs : Values) (k : Nat) : Option Allowance :=
  if Prague.Upper.consumes op then
    match get vs 1 with
    | .const to => nativeCost (Address.ofWord to) (get vs (lengthIndex op)).upper k
    | _ => none
  else none

/-- All providers certified against this table share the same analysis. -/
def Replies.prague (bills : table.Bills oracle) : Replies oracle where
  bound op vs k :=
    (native? op vs k).getD ((ofBound (bills.output fun host => reply_bound host)).bound op vs k)
  sound := by
    intro op vs w d f sub warm o u j' l xs gas k decoded related after le settled
    cases native : native? op vs k with
    | none =>
      rw [Option.getD_none]
      exact (ofBound (bills.output fun host => reply_bound host)).sound decoded related after le settled
    | some cap =>
      rw [Option.getD_some]
      subst op
      unfold native? at native
      split at native <;> try contradiction
      rename_i ordinary
      split at native <;> try contradiction
      rename_i to target
      have addr := related.words 1
      rw [target] at addr
      change Prague.word f.stack 1 = to at addr
      obtain ⟨⟨a, site⟩, action⟩ := message_boundary ordinary after
      have whereFrom := site.target
      rw [site.address, addr] at whereFrom
      have size := (related.words (lengthIndex (opcode f))).upper
      rw [← site.length] at size
      simp only [Gas.enter, action] at settled
      split at settled
      · cases settled
        exact ⟨by simp, Nat.zero_le _⟩
      · cases settled with
        | completed priced => exact native_bill bills native whereFrom size le priced

end Omegyu.Evm.Gas.Stack
