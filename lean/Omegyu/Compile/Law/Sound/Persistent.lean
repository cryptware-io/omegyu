import Omegyu.Compile.Law.Sound.Deployment

/-!
# Passing storage from one transaction to the next

The only carried source data are the immutable words and the persistent
storage function. At each entry the EVM supplies balances and the nonce,
the external model supplies other accounts, and both logs and transient
storage start empty.

With passing controls, keeping a gas payer's balance broke `reserved`.
Adding a wei broke `credit_account`. Dropping the tip broke
`finalized_account`. Keeping the entire account unchanged broke `finalize`.
Ignoring call value broke `payment`. Requiring fresh transient storage
before reservation broke `enter`.

With passing controls, equating physical slots with zero instead of the
frame broke `of_frame`. Discarding the final store broke `persistent`.
-/

namespace Omegyu.Compile

open Evm.Gas

variable {c : Contract} {p : Compiled} {t : Envelope} {b : Evm.Block} {addr : Address}
  {w next : Evm.World} {used : Slot.Footprint} {words : List U256}
  {st : State} {storage : Loc → U256} {r : Receipt t}

/-- The assumptions an external implementation may need about its own
accounts. No premise here concerns the representation of our storage. -/
structure Outside (addr : Address) (w : Evm.World) where
  models : Sim.Models addr
  accounts : Address → Account
  valid : models.rel accounts w

/-- A minimal model available for every world. -/
def Outside.balances (addr : Address) (w : Evm.World) : Outside addr w where
  accounts a := { balance := (w.account a).balance }
  models := {
    rel := fun o u => ∀ a, a ≠ addr → (o a).balance = (u.account a).balance
    balance := fun _ _ h => h
    credit := by
      intro o u a amount ne h x diff
      rw [Evm.World.credit, Evm.World.account_insert]
      by_cases same : a = x
      · subst x
        simp [h _ ne]
      · simp [same, Ne.symm same, h _ diff] }
  valid _ _ := rfl

def Outside.state (outside : Outside addr w) (storage : Loc → U256) (words : List U256) : State :=
  { storage, immutables := words, balance := (w.account addr).balance,
    nonce := (w.account addr).nonce, others := outside.accounts }

/-- The source storage remains canonical and matches the committed
physical slots. The zero transient region represents a fresh transaction. -/
structure Persistent (c : Contract) (used : Slot.Footprint) (addr : Address)
    (storage : Loc → U256) (w : Evm.World) : Prop where
  kept : Sim.Kept c.layout used { storage } { storage := w.sload addr }
  canonical : Sim.Canonical c.layout { storage }

theorem Persistent.of_frame {m : Ir.Machine} (valid : Sim.Canonical c.layout st)
    (kept : Sim.Kept c.layout used st m) (slots : ∀ key, w.sload addr key = m.storage key) :
    Persistent c used addr st.storage w := by
  constructor
  · intro p mem path τ direct t x cell tracked
    cases reg : p.decl.region with
    | persistent =>
      have same : State.read { storage := st.storage } p.decl.region p.decl.name path τ =
          st.read p.decl.region p.decl.name path τ := by rw [reg]; rfl
      rw [same] at cell
      have held := kept p mem path τ direct t x cell tracked
      rw [reg] at held
      exact (slots _).trans held
    | transient =>
      rw [reg] at cell
      have zero := Sim.kept_zeros c.layout used (st := {}) (m := {})
        (by intro r loc; cases r <;> rfl) (by intro r key; cases r <;> rfl)
        p mem path τ direct t x (by rw [reg]; exact cell) tracked
      rw [reg] at zero
      exact zero
  · intro p mem path τ direct
    cases reg : p.decl.region with
    | persistent =>
      have valid := valid p mem path τ direct
      rw [reg] at valid
      exact valid
    | transient =>
      have valid := Sim.canonical_zeros c.layout {} (by intro r loc; cases r <;> rfl)
        p mem path τ direct
      rw [reg] at valid
      exact valid

theorem Represents.persistent {R : Sim.Models addr} (rep : Represents c used R st w) :
    Persistent c used addr st.storage w := by
  obtain ⟨m, model, ⟨slots, _⟩⟩ := rep
  exact Persistent.of_frame model.canonical model.kept slots

theorem Persistent.move (h : Persistent c used addr storage w)
    (same : (next.account addr).storage = (w.account addr).storage) :
    Persistent c used addr storage next := by
  have eq : next.sload addr = w.sload addr := by funext; simp only [Evm.World.sload, same]
  exact ⟨by rw [eq]; exact h.kept, h.canonical⟩

structure Fresh (w : Evm.World) (addr : Address) : Prop where
  present : w.accounts.contains addr = true
  transient : w.transient = {}
  logs : w.logs = #[]

theorem Persistent.entry (h : Persistent c used addr storage w) (fresh : Fresh w addr)
    (outside : Outside addr w) (words : List U256) :
    Represents c used outside.models (outside.state storage words) w := by
  let m : Ir.Machine := { world := w, balance := (w.account addr).balance, storage := w.sload addr }
  refine ⟨m, ⟨h.kept, h.canonical, rfl, outside.valid, rfl, rfl⟩,
    ⟨fun _ => rfl, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl,
      rfl, ?_⟩⟩
  · intro key
    simp only [Evm.World.tload, fresh.transient]
    rfl
  · intro a
    by_cases same : a = addr <;> simp [Ir.Machine.holds, same, m]
  · intro a
    by_cases same : a = addr <;> simp [same, fresh.present, m]
  · simp [fresh.logs, m]

theorem Deployment.Opens.initial {rollback start : Evm.World}
    (opened : Deployment.Opens t b w rollback start) :
    Fresh start (t.target w) ∧ Persistent c used (t.target w) (fun _ => 0) start := by
  simp only [Deployment.Opens, Evm.World.beginCreation] at opened
  repeat' first | contradiction | split at opened
  rename_i paid moved _
  cases opened
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, Sim.canonical_zeros _ _ (by intro region loc; cases region <;> rfl)⟩⟩
  · simp [Evm.World.newborn]
  · simp only [Evm.World.transfer] at moved
    split at moved <;> cases moved
    rfl
  · simp only [Evm.World.transfer] at moved
    split at moved <;> cases moved
    rfl
  · apply Sim.kept_zeros _ _ (by intro region loc; cases region <;> rfl)
    intro region slot
    cases region
    · simp only [Sim.region, Evm.World.sload, Evm.World.newborn, Evm.World.account_insert, ↓reduceIte]
      rfl
    · rfl

/-- The installed image and its persistent slots, independent of ether,
nonce and the representation of other accounts. -/
structure Resident (c : Contract) (p : Compiled) (used : Slot.Footprint)
    (addr : Address) (words : List U256) (storage : Loc → U256) (w : Evm.World) : Prop where
  installed : Installed c p addr words w
  slots : Persistent c used addr storage w

namespace Resident

/-- A checkpoint is independent of fee credits and the order in which
other accounts are removed from the transaction journal. -/
structure Preserved (addr : Address) (w next : Evm.World) : Prop where
  code : (next.account addr).code = (w.account addr).code
  slots : (next.account addr).storage = (w.account addr).storage

theorem move (h : Resident c p used addr words storage w)
    (kept : Preserved addr w next) : Resident c p used addr words storage next := by
  have code := kept.code.trans h.installed.account.code
  refine ⟨⟨h.installed.compiled, h.installed.typed, code, .inr ?_⟩, h.slots.move kept.slots⟩
  rw [code, ByteArray.size_append]
  have := p.nonempty
  omega

namespace Preserved

theorem trans {u : Evm.World} (h : Preserved addr w next) (k : Preserved addr next u) :
    Preserved addr w u :=
  ⟨k.code.trans h.code, k.slots.trans h.slots⟩

private theorem update (a : Address) (account : Evm.Account)
    (code : account.code = (w.account a).code)
    (storage : account.storage = (w.account a).storage) :
    Preserved addr w { w with accounts := w.accounts.insert a account } := by
  constructor <;> rw [Evm.World.account_insert] <;> split
  all_goals first | rfl | subst a; assumption

theorem reserved (t : Envelope) (b : Evm.Block) (installed : Installed c p addr words w) :
    Preserved addr w (t.reserved b w) ∧
    (t.sender ≠ addr → ((t.reserved b w).account addr).balance = (w.account addr).balance) := by
  have nonempty : (w.account addr).code.size ≠ 0 := by
    rw [installed.account.code, ByteArray.size_append]
    have := p.nonempty
    omega
  have ok := t.protected_account b w addr .prague nonempty
    (by rw [installed.account.code]; exact p.ordinary _)
  exact ⟨⟨ok.1, ok.2.1⟩, ok.2.2⟩

theorem transfer {a target : Address} {v : U256}
    (moved : w.transfer a target v = some next) : Preserved addr w next := by
  simp only [Evm.World.transfer] at moved
  split at moved
  · contradiction
  cases moved
  exact (update (addr := addr) (w := w) a { w.account a with balance :=
    (w.account a).balance - v } rfl rfl).trans (update target _ rfl rfl)

private theorem deletions (xs : List Address) (m : Std.TreeMap Address Evm.Account) :
    (xs.foldl (fun m a => m.erase a) m).getD addr {} =
      if addr ∈ xs then {} else m.getD addr {} := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, ih, Std.TreeMap.getD_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases same : a = addr
    · subst a; simp
    · simp [same, Ne.symm same]

/-- Refunds go to the payer and tips to the block beneficiary. An account
can receive both. Count the credits in wei before conversion to words. -/
def credits (r : Receipt t) (addr : Address) : Nat :=
  (if t.sender = addr then (t.gas - r.gasUsed) * t.tx.gasPrice.toNat else 0) +
  (if r.block.coinbase = addr then
    r.gasUsed * (t.tx.gasPrice.toNat - r.block.basefee.toNat) else 0)

private theorem credit_account (w : Evm.World) (a addr : Address) (n : Nat) :
    (w.credit a (BitVec.ofNat 256 n)).account addr =
      { w.account addr with
        balance := (w.account addr).balance + BitVec.ofNat 256 (if a = addr then n else 0) } := by
  by_cases eq : a = addr <;> simp [Evm.World.credit, Evm.World.account_insert, eq]

/-- Settlement deletes the account or adds exactly the applicable credits
modulo the EVM word size. -/
theorem finalized_account (r : Receipt t) (w : Evm.World) (addr : Address) :
    (r.finalize w).account addr =
      if addr ∈ (r.answer.result.journal {}).deletions then {} else
      { w.account addr with
        balance := (w.account addr).balance + BitVec.ofNat 256 (credits r addr) } := by
  let payer := w.credit t.sender (BitVec.ofNat 256 ((t.gas - r.gasUsed) * t.tx.gasPrice.toNat))
  let paid := payer.credit r.block.coinbase
    (BitVec.ofNat 256 (r.gasUsed * (t.tx.gasPrice.toNat - r.block.basefee.toNat)))
  have eq : (r.finalize w).account addr =
      if addr ∈ (r.answer.result.journal {}).deletions then {} else paid.account addr :=
    deletions _ _
  rw [eq]
  simp only [paid, payer, credit_account, credits, BitVec.ofNat_add, BitVec.add_assoc]

theorem finalize (r : Receipt t) (w : Evm.World) (addr : Address) :
    if addr ∈ (r.answer.result.journal {}).deletions then (r.finalize w).account addr = {}
    else Preserved addr w (r.finalize w) := by
  have eq := finalized_account r w addr
  split <;> rename_i h <;> simp only [h, ↓reduceIte] at eq
  · exact eq
  · constructor <;> rw [eq]

end Preserved

/-- The transaction checkpoint precedes the payment, even on revert. -/
theorem payment {oracle : Evm.Gas.Oracle .prague}
    (sent : t.to = some addr) (billed : transact oracle t b w = .ok r) :
    r.rollback = t.reserved b w ∧
    r.rollback.transfer t.sender addr t.value = some r.entered := by
  have tx := Evm.Fork.conformance billed
  rcases tx.origin with ⟨none, _⟩ | ⟨req, init, _⟩
  · rw [sent] at none; contradiction
  have call : t.to.isNone = false := by simp [sent]
  have moved := init.payment call
  have target : t.target w = addr := by simp [Envelope.target, sent]
  rw [target] at moved
  refine ⟨init.reservation call, ?_⟩
  simp only [Receipt.entered, tx.target, target, moved, Option.getD_some]

theorem enter {oracle : Evm.Gas.Oracle .prague} (h : Resident c p used addr words storage w)
    (sent : t.to = some addr) (billed : transact oracle t b w = .ok r) :
    Resident c p used addr words storage r.rollback ∧
    Resident c p used addr words storage r.entered ∧ Fresh r.entered addr := by
  obtain ⟨checkpoint, moved⟩ := payment sent billed
  have back : Resident c p used addr words storage r.rollback := by
    rw [checkpoint]
    exact h.move (Preserved.reserved t b h.installed).1
  refine ⟨back, back.move (.transfer moved), ?_⟩
  generalize r.entered = u at moved ⊢
  rw [checkpoint] at moved
  simp only [Evm.World.transfer] at moved
  split at moved
  · contradiction
  cases moved
  exact ⟨by simp, rfl, rfl⟩

end Resident
end Omegyu.Compile
