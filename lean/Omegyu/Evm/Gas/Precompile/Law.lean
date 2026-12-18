import Omegyu.Evm.Gas.Precompile
import Omegyu.Evm.Resource.Output

/-! # Native execution conserves the frame and charges only the specified bill -/

namespace Omegyu.Evm.Gas.Precompile

variable {fork : Fork} {g fee : Nat} {r : Request g fork} {rule : Rule}
  {fetch : Unit → Option Result} {out : Reply g} {bs : ByteArray}

theorem Table.active (t : Table fork) (a : Address) (input : ByteArray) :
    t.quote a input = none ↔ a ∉ fork.system.precompiles := by
  rw [← t.complete.mem_iff]
  simp [Table.quote, List.lookup_eq_none_iff, List.mem_map]
  grind

theorem Rule.size (found : rule.resolve fetch = some (.output bs)) :
    bs.size ≤ rule.limit := by
  cases rule <;> simp [resolve, limit, bind, Option.bind] at found ⊢
  all_goals grind [ByteArray.size_empty]

theorem Rule.invalid (bad : rule.resolve fetch = some .invalid) :
    ∃ n, rule = .checked n := by
  cases rule <;> simp [resolve, bind, Option.bind] at bad ⊢
  all_goals split at bad <;> simp_all <;> grind

theorem optional_empty {n : Nat} (invalid : fetch () = some .invalid) :
    (Rule.optional n).resolve fetch = some (.output .empty) := by
  simp [Rule.resolve, invalid]

theorem short (lt : g < fee) :
    (Quote.charge fee rule).answer r fetch = some ⟨0, .failed .outOfGas, Nat.zero_le g⟩ := by
  simp [Quote.answer, Nat.not_le.mpr lt, burn]

theorem malformed :
    Quote.malformed.answer r fetch = some ⟨0, .failed .native, Nat.zero_le g⟩ := rfl

theorem rejected (funded : fee ≤ g) (bad : rule.resolve fetch = some .invalid) :
    (Quote.charge fee rule).answer r fetch = some ⟨0, .failed .native, Nat.zero_le g⟩ := by
  simp [Quote.answer, funded, bad, burn]

theorem returned (funded : fee ≤ g) (found : rule.resolve fetch = some (.output bs)) :
    (Quote.charge fee rule).answer r fetch =
      some ⟨g - fee, .returned bs r.world r.journal, Nat.sub_le g fee⟩ := by
  simp [Quote.answer, funded, found]

/-- A native answer either burns its entire grant on exception, or
pays exactly the tariff and leaves the world and journal untouched. -/
theorem settlement {q : Quote} (done : q.answer r fetch = some out) :
    g - out.left ≤ q.maximum g ∧
    ((∃ why, out = burn g why) ∨
      ∃ fee rule bs, q = .charge fee rule ∧ fee ≤ g ∧ bs.size ≤ rule.limit ∧
        g - out.left = fee ∧ out = paid r fee bs) := by
  cases q with
  | malformed =>
    simp [Quote.answer] at done
    subst out
    exact ⟨Nat.sub_le _ _, .inl ⟨_, rfl⟩⟩
  | charge fee rule =>
    by_cases funded : fee ≤ g
    · cases h : rule.resolve fetch with
      | none => simp [Quote.answer, funded, h] at done
      | some res =>
        cases res with
        | invalid =>
          rw [rejected funded h] at done
          obtain ⟨n, rfl⟩ := Rule.invalid h
          cases done
          exact ⟨Nat.sub_le _ _, .inl ⟨_, rfl⟩⟩
        | output bytes =>
          rw [returned funded h] at done
          cases done
          refine ⟨?_, .inr ⟨fee, rule, bytes, rfl, funded, Rule.size h, ?_, rfl⟩⟩
          · cases rule <;> simp [Quote.maximum] <;> omega
          · simp; omega
    · rw [short (Nat.lt_of_not_ge funded)] at done
      cases done
      refine ⟨?_, .inl ⟨_, rfl⟩⟩
      cases rule <;> simp [Quote.maximum] <;> omega

/-- The observed debit is one of the two quoted prices, including on
failure. No host witness can choose an intermediate amount. -/
theorem billed {q : Quote} (done : q.answer r fetch = some out) :
    g - out.left = q.minimum g ∨ g - out.left = q.maximum g := by
  rcases (settlement done).2 with ⟨why, rfl⟩ | ⟨p, u, bytes, rfl, ok, _, cost, _⟩
  · have le := (settlement done).1
    cases q with
    | malformed => exact .inl rfl
    | charge _ u =>
      right
      cases u <;> simp [Quote.maximum, burn] at le ⊢ <;> omega
  · exact .inl (cost.trans (Nat.min_eq_right ok).symm)

/-- The pricing decision is for the account providing code, including
DELEGATECALL, and for the exact bytes received by that account. -/
theorem Table.billed {t : Table fork} {host : Host} {a : Address}
    (whereFrom : r.msg.codeAddress = some a)
    (done : t.oracle host r = some out) :
    ∃ q, t.quote a r.msg.data = some q ∧
      (g - out.left = q.minimum g ∨ g - out.left = q.maximum g) := by
  simp only [oracle, whereFrom, bind, Option.bind_eq_some_iff] at done
  obtain ⟨_, ha, q, hq, price⟩ := done
  cases ha
  exact ⟨q, hq, Precompile.billed price⟩

/-- A bound on successful output shapes suffices even in the presence
of malformed inputs, missing crypto witnesses and underfunded calls. -/
theorem Table.output {t : Table .prague} {limit : Nat → Nat}
    (fits : ∀ a input fee rule k, t.quote a input = some (.charge fee rule) →
      fee ≤ k → rule.limit ≤ limit k) (host : Host) :
    Fork.ReplyBound (t.oracle host) limit := by
  intro g k r reply le done
  simp only [oracle, bind, Option.bind_eq_some_iff] at done
  obtain ⟨a, _, q, eq, done⟩ := done
  rcases (settlement done).2 with ⟨why, rfl⟩ | ⟨fee, rule, bs, rfl, funded, size, _, rfl⟩
  · exact Nat.zero_le _
  · exact Nat.le_trans size (fits a _ fee rule k eq (Nat.le_trans funded le))

/-- Every supplied reply follows this fork's tariff on this request.
The witness may depend on the entire execution context. Missing answers
never stand in for a successful invocation or a cryptographic rejection. -/
def Table.Bills (t : Table fork) (oracle : Oracle fork) : Prop :=
  ∀ {g : Nat} (request : Request g fork) {reply}, oracle request = some reply →
    ∃ host, t.oracle host request = some reply

theorem Table.Bills.fixed {t : Table fork} (host : Host) : t.Bills (t.oracle host) := by
  intro g request reply ok
  exact ⟨host, ok⟩

theorem Table.Bills.registered {t : Table fork} : t.Bills t.registered := by
  intro g request reply ok
  exact ⟨registry request.msg.tx, ok⟩

/-- Transfer any result bound proved for every fixed witness to a
provider which chooses its witnesses per request. -/
theorem Table.Bills.output {t : Table .prague} {oracle : Oracle} {limit : Nat → Nat}
    (bills : t.Bills oracle) (bounded : ∀ host, Fork.ReplyBound (t.oracle host) limit) :
    Fork.ReplyBound oracle limit := by
  intro g k request reply le done
  obtain ⟨host, paid⟩ := bills request done
  exact bounded host request le paid

end Omegyu.Evm.Gas.Precompile
