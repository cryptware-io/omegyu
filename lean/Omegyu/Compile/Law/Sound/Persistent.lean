import Omegyu.Compile.Law.Sound.Deployment

/-!
# Passing storage from one transaction to the next

The only carried source data are the immutable words and the persistent
storage function. At each entry the EVM supplies balances and the nonce,
the external model supplies other accounts, and both logs and transient
storage start empty.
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

theorem Represents.persistent {R : Sim.Models addr} (rep : Represents c used R st w) :
    Persistent c used addr st.storage w := by
  obtain ⟨m, model, ⟨slots, _⟩⟩ := rep
  constructor
  · intro p mem path τ direct t x cell tracked
    cases reg : p.decl.region with
    | persistent =>
      have same : State.read { storage := st.storage } p.decl.region p.decl.name path τ =
          st.read p.decl.region p.decl.name path τ := by rw [reg]; rfl
      rw [same] at cell
      have held := model.kept p mem path τ direct t x cell tracked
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
      have valid := model.canonical p mem path τ direct
      rw [reg] at valid
      exact valid
    | transient =>
      have valid := Sim.canonical_zeros c.layout {} (by intro r loc; cases r <;> rfl)
        p mem path τ direct
      rw [reg] at valid
      exact valid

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

private theorem trans {u : Evm.World} (h : Preserved addr w next) (k : Preserved addr next u) :
    Preserved addr w u :=
  ⟨k.code.trans h.code, k.slots.trans h.slots⟩

private theorem update (a : Address) (account : Evm.Account)
    (code : account.code = (w.account a).code)
    (storage : account.storage = (w.account a).storage) :
    Preserved addr w { w with accounts := w.accounts.insert a account } := by
  constructor <;> rw [Evm.World.account_insert] <;> split
  all_goals first | rfl | subst a; assumption

theorem reserved (t : Envelope) (b : Evm.Block) (installed : Installed c p addr words w) :
    Preserved addr w (t.reserved b w) := by
  have nonempty : (w.account addr).code.size ≠ 0 := by
    rw [installed.account.code, ByteArray.size_append]
    have := p.nonempty
    omega
  have ok := t.protected_account b w addr .prague nonempty
    (by rw [installed.account.code]; exact p.ordinary _)
  exact ⟨ok.1, ok.2⟩

private theorem transfer {a target : Address} {v : U256}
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

theorem finalize (r : Receipt t) (w : Evm.World) (addr : Address) :
    if addr ∈ (r.answer.result.journal {}).deletions then (r.finalize w).account addr = {}
    else Preserved addr w (r.finalize w) := by
  let payer := w.credit t.sender (BitVec.ofNat 256 ((t.gas - r.gasUsed) * t.tx.gasPrice.toNat))
  let paid := payer.credit r.block.coinbase
    (BitVec.ofNat 256 (r.gasUsed * (t.tx.gasPrice.toNat - r.block.basefee.toNat)))
  have unchanged : Preserved addr w paid := by
    have first : Preserved addr w payer := update t.sender _ rfl rfl
    exact first.trans (update r.block.coinbase _ rfl rfl)
  have eq : (r.finalize w).account addr =
      if addr ∈ (r.answer.result.journal {}).deletions then {} else paid.account addr :=
    deletions _ _
  split <;> rename_i h <;> simp only [h, ↓reduceIte] at eq
  · exact eq
  · constructor <;> rw [eq]
    · exact unchanged.code
    · exact unchanged.slots

end Preserved

theorem enter {oracle : Evm.Gas.Oracle .prague} (h : Resident c p used addr words storage w)
    (sent : t.to = some addr) (billed : transact oracle t b w = .ok r) :
    Resident c p used addr words storage r.rollback ∧
    Resident c p used addr words storage r.entered ∧ Fresh r.entered addr := by
  have tx := Evm.Fork.conformance billed
  rcases tx.origin with ⟨none, _⟩ | ⟨req, init, _⟩
  · rw [sent] at none; contradiction
  have call : t.to.isNone = false := by simp [sent]
  have checkpoint := init.reservation call
  have back : Resident c p used addr words storage r.rollback := by
    rw [checkpoint]
    exact h.move (.reserved t b h.installed)
  have payment := init.payment call
  have target : t.target w = addr := by simp [Envelope.target, sent]
  rw [target] at payment
  have entered : r.entered = req.world := by
    simp only [Receipt.entered, tx.target, target, payment, Option.getD_some]
  rw [entered]
  refine ⟨back, back.move (.transfer payment), ?_⟩
  rw [checkpoint] at payment
  generalize req.world = u at payment ⊢
  simp only [Evm.World.transfer] at payment
  split at payment
  · contradiction
  cases payment
  exact ⟨by simp, rfl, rfl⟩

end Resident
end Omegyu.Compile
