import Omegyu.Logic.Simp
import Omegyu.Std.Finance.Settlement
import Omegyu.Logic.Derive

/-!
# Exact payments and token balance changes

In isolated runs with passing controls, charging self, paying the caller,
zeroing the amount or accepting false broke `pay_ok`. Collecting to the
caller broke `collect_ok`. Inverting membership broke `permitted`.
`Faithful` is an explicit premise about external code. The balance laws
compose such payments, including accounts participating in both.

With a passing control, allowing the host to be the asset broke
`Payments.faithful`.
-/

namespace Omegyu.Std.Settlement

open Dsl

structure Payment where
  source : Source
  asset : Address
  recipient : Address
  amount : U256

def Payment.sender (p : Payment) (c : Context) : Address :=
  match p.source with
  | .caller => c.caller
  | .contract => c.self

def Payment.order (p : Payment) (c : Context) : Interaction :=
  let request : Request := match p.source with
    | .caller => .method IERC20.transferFrom.sig (Values.encode IERC20.transferFrom.sig.params
        (c.caller, p.recipient, p.amount, ()))
    | .contract => .method IERC20.transfer.sig (Values.encode IERC20.transfer.sig.params
        (p.recipient, p.amount, ()))
  ⟨p.asset, 0, request⟩

def Acknowledged (p : Payment) (c : Context) (s post : State) : Prop :=
  ∃ words, c.oracle.respond c.toEnv (p.order c) (s.record (.call (p.order c))) =
    .ok (words, post) ∧ received .bool words = .ok true

section
attribute [-evm_simp] received

@[evm_simp] theorem pay_ok {ι : Operand} (src : Source)
    (asset recipient : Expr Ty.denote .address)
    (amount : Expr Ty.denote .u256) (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ)
    (c : Context) (s post : State) (v : ρ.denote) :
    (pay src asset recipient amount ρ k).run c s = .ok (v, post) ↔
    ∃ a r n after, asset.eval c = .ok a ∧ recipient.eval c = .ok r ∧ amount.eval c = .ok n ∧
      Acknowledged ⟨src, a, r, n⟩ c s after ∧ (k ()).run c after = .ok (v, post) := by
  cases src <;> simp only [pay, evm_simp] <;> simp
  all_goals
    refine exists_congr fun a => and_congr_right fun _ =>
      exists_congr fun r => and_congr_right fun _ =>
      exists_congr fun n => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨out, after, response, yes, ran⟩
      exact ⟨after, ⟨out, response, yes⟩, ran⟩
    · rintro ⟨after, ⟨out, response, yes⟩, ran⟩
      exact ⟨out, after, response, yes, ran⟩

theorem collect_ok {ι : Operand} (asset : Address) (amount : U256) (c : Context)
    (s post : State) :
    (collect (ι := ι) (.var asset) (.var amount)).toUnit.run c s = .ok ((), post) ↔
    Acknowledged ⟨.caller, asset, c.self, amount⟩ c s post := by
  unfold collect Code.toUnit
  rw [pay_ok]
  simp [evm_simp]

theorem permitted (assets : List Address) (a : Address) (v : U256) (sig : Sig) :
    (surface assets).methodsAllowed a v sig ↔
      a ∈ assets ∧ v = 0 ∧ (sig = IERC20.transferFrom.sig ∨ sig = IERC20.transfer.sig) := by
  simp [surface]

end

/-- The balance observation of an external token. The ledger can restrict
attention to supported tokens by assigning zero to all other addresses. -/
abbrev Ledger := Address → Account → Address → Nat

def Payment.debit (p : Payment) (c : Context) (token who : Address) : Nat :=
  if token = p.asset ∧ who = p.sender c then p.amount.toNat else 0

def Payment.credit (p : Payment) (token who : Address) : Nat :=
  if token = p.asset ∧ who = p.recipient then p.amount.toNat else 0

/-- Net change at every external token and holder, including the host.
The same equation covers self transfers and recipients shared by legs. -/
def Balances (book : Ledger) (c : Context) (s post : State) (payments : List Payment) : Prop :=
  ∀ token who, book token (post.others token) who +
      (payments.map fun p => p.debit c token who).sum =
    book token (s.others token) who + (payments.map fun p => p.credit token who).sum

/-- Trust required of a token. A successful transfer preserves the
protected host storage, charges a funded sender and moves the exact
amount without fees or unrelated changes to balances in the ledger. -/
structure Faithful (book : Ledger) (c : Context) (asset : Address) : Prop where
  external : asset ≠ c.self
  transfer : ∀ (p : Payment) (s post : State), p.asset = asset → Acknowledged p c s post →
    post.storage = s.storage ∧ post.transient = s.transient ∧
    p.amount.toNat ≤ book asset (s.others asset) (p.sender c) ∧
    Balances book c s post [p]

/-- The payment guarantee used by a caller. `keeps` describes what
survives a transfer in the token account, for example zero allowances.
The law starts at the actual call boundary and applies to any caller. -/
def Payments (asset : Address) (book : Ledger)
    (keeps : Address → Account → Account → Prop) (o : Oracle) : Prop :=
  ∀ (p : Payment) (c : Context) (s post : State) (out : List U256),
    c.self ≠ asset → p.asset = asset →
    o.respond c.toEnv (p.order c) s = .ok (out, post) → received .bool out = .ok true →
    post.storage = s.storage ∧ post.transient = s.transient ∧
      p.amount.toNat ≤ book asset (s.others asset) (p.sender c) ∧ Balances book c s post [p] ∧
      keeps c.self (s.others asset) (post.others asset)

/-- Reuse any existing payment law that asks for a faithful token. -/
theorem Payments.faithful {asset : Address} {book : Ledger}
    {keeps : Address → Account → Account → Prop} {c : Context}
    (pays : Payments asset book keeps c.oracle) (apart : c.self ≠ asset) :
    Faithful book c asset := by
  refine ⟨Ne.symm apart, ?_⟩
  rintro p s post eq ⟨out, done, yes⟩
  obtain ⟨storage, transient, funded, effect, _⟩ := pays p c _ post out apart eq done yes
  exact ⟨storage, transient, funded, effect⟩

/-- Project a reserve from the token's persistent fields. The guard
records the authority needed to keep other holders from spending it. -/
structure Reserve where
  balance : (Loc → U256) → Address → Nat
  guard : Address → (Loc → U256) → Prop

def Reserve.book (r : Reserve) (asset : Address) : Ledger :=
  fun a acc who => if a = asset then r.balance acc.storage who else 0

def Reserve.keeps (r : Reserve) (holder : Address) (before after : Account) : Prop :=
  r.guard holder before.storage → r.guard holder after.storage

def Reserve.Pays (r : Reserve) (asset : Address) : Oracle → Prop :=
  Payments asset (r.book asset) r.keeps

variable {book : Ledger} {c : Context} {s mid post : State} {p q : Payment}

theorem Balances.append {ps qs : List Payment} (first : Balances book c s mid ps)
    (second : Balances book c mid post qs) : Balances book c s post (ps ++ qs) := by
  intro t a
  have l := first t a
  have r := second t a
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
  omega

theorem Balances.frame {ps : List Payment} {before after : State}
    (law : Balances book c s post ps) (start : before.others = s.others)
    (finish : after.others = post.others) : Balances book c before after ps := by
  unfold Balances
  rw [start, finish]
  exact law

/-- In a two-token exchange the first payment has to be funded before
the second. The other token's balance remains available throughout. -/
theorem exchange (first : Acknowledged p c s mid) (second : Acknowledged q c mid post)
    (a : Faithful book c p.asset) (b : Faithful book c q.asset) (apart : p.asset ≠ q.asset) :
    post.storage = s.storage ∧ post.transient = s.transient ∧
    p.amount.toNat ≤ book p.asset (s.others p.asset) (p.sender c) ∧
    q.amount.toNat ≤ book q.asset (s.others q.asset) (q.sender c) ∧
    Balances book c s post [p, q] := by
  obtain ⟨sa, ta, funded, paid⟩ := a.transfer p s mid rfl first
  obtain ⟨sb, tb, ready, sent⟩ := b.transfer q mid post rfl second
  have still := paid q.asset (q.sender c)
  simp [Payment.debit, Payment.credit, Ne.symm apart] at still
  exact ⟨sb.trans sa, tb.trans ta, funded, still ▸ ready, paid.append sent⟩

end Omegyu.Std.Settlement
