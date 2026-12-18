import Omegyu.Evm.Fork.Calls
import Omegyu.Evm.Fork.Transaction

/-!
# Transaction resource conformance

The receipt of a metered transaction starts in the specified access
state. Its trace comes from a collision, a native answer or execution
of the actual code at the destination. Every nonempty local frame
begins with a step covered by the instruction and continuation laws.
-/

namespace Omegyu.Evm.Fork

open Gas

variable {fork : Fork} {oracle : Oracle fork} {w : World} {b : Block} {t : Envelope} {g : Nat}

structure Initial (t : Envelope) (b : Block) (w rollback : World) (req : Request (t.budget fork) fork) : Prop where
  snapshot : req.original = w
  block : req.block = b
  depth : req.depth = 0
  target : req.msg.self = t.target w
  destination : req.msg.codeAddress = t.to
  context : req.msg.caller = t.sender ∧ req.msg.origin = t.sender ∧
    req.msg.tx = t.tx ∧ req.msg.value = t.value ∧ req.msg.static = false
  code : req.msg.code = if t.to.isNone then t.data else (t.reserved b w fork).executable (t.target w)
  data : req.msg.data = if t.to.isNone then .empty else t.data
  accounts : ∀ a, a ∈ req.journal.accounts ↔
    a = t.sender ∨ a = t.target w ∨ (fork.fees.warmCoinbase ∧ a = b.coinbase) ∨
    a ∈ fork.system.precompiles ∨
    (∃ keys, (a, keys) ∈ t.access) ∨ a ∈ t.authorities ∨ t.delegation b w fork = some a
  slots : ∀ a k, (a, k) ∈ req.journal.slots ↔ ∃ keys, (a, keys) ∈ t.access ∧ k ∈ keys
  credit : req.journal.refund = 0
  created : req.journal.created = if t.to.isNone then [t.target w] else []
  deletions : req.journal.deletions = []
  transient : req.world.transient = {}
  journal : req.journal = t.warm b w (t.target w) fork
  creation : t.to = none → (t.prepaid b w fork).beginCreation t.sender (t.target w) t.value =
    .enter rollback req.world
  reservation : t.to.isNone = false → rollback = t.reserved b w fork
  payment : t.to.isNone = false →
    rollback.transfer t.sender (t.target w) t.value = some req.world

private theorem fresh_transfer {a c : Address} {v : U256} {u : World}
    (empty : w.transient = {}) (moved : w.transfer a c v = some u) : u.transient = {} := by
  simp only [World.transfer] at moved
  split at moved
  · contradiction
  cases moved
  exact empty

private theorem fresh_creation {a c : Address} {v : U256} {u rollback : World}
    (empty : w.transient = {}) (created : w.beginCreation a c v = .enter rollback u) :
    u.transient = {} := by
  simp only [World.beginCreation] at created
  repeat' first | contradiction | split at created
  rename_i moved _
  cases created
  have fresh := fresh_transfer (by exact empty) moved
  exact fresh

private theorem prepared {p : Prepared t fork} (ok : prepare t b w fork = .ok p) :
    p.target = t.target w ∧
    match p.request with
    | none => t.to = none ∧ (t.prepaid b w fork).beginCreation t.sender (t.target w) t.value = .refused p.rollback
    | some req => Initial t b w p.rollback req := by
  unfold prepare at ok
  have stop (e : Rejection) (k : PUnit → Except Rejection (Prepared t fork)) :
      (throw e >>= k) = .error e := rfl
  simp only [stop] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals first
    | exact ⟨rfl, by simpa using ‹t.to.isNone = true›, by assumption⟩
    | refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
        t.account_access fork b w _, t.slot_access fork b w _, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩
  all_goals first
    | exact fresh_creation rfl (by assumption)
    | exact fresh_transfer rfl (by assumption)
    | (intro; assumption)
    | (intro; rfl)
    | (intro h; simp_all)

/-- Distinguish a supplied native result, a call with no code and
a local execution. A constructor also pays for its returned code. -/
def Source (oracle : Oracle fork) (r : Request g fork) (out : Answer g 0) : Prop :=
  if r.native then
    ∃ reply, oracle r = some reply ∧ out = reply.answer (r.msg.codeAddress.getD r.msg.self)
  else
    ∃ body : Answer g 0,
      out = (if r.msg.codeAddress.isNone then body.deposit fork else body) ∧
      if r.msg.code.size = 0 then
        body.left = g ∧ body.ledger.events = [] ∧ body.result = .returned .empty r.world r.journal
      else
        let f := Frame.enter r.block r.msg r.world fork.isa.decode
        ∃ actual : Answer g (active f),
          run oracle r.original (g + 1) g (Nat.lt_succ_self _) r.depth r.journal f (Nat.zero_le _) =
            .ok actual ∧
          actual.ledger.events = body.ledger.events ∧
          (⟨actual.left, actual.result⟩ : (l : Nat) × Exit l) = ⟨body.left, body.result⟩

private theorem transport {n : Nat} (empty : n = 0) (started : Except Missing (Answer g n))
    (body : Answer g 0) (ok : (empty ▸ started : Except Missing (Answer g 0)) = .ok body) :
    ∃ actual, started = .ok actual ∧ actual.ledger.events = body.ledger.events ∧
      (⟨actual.left, actual.result⟩ : (l : Nat) × Exit l) = ⟨body.left, body.result⟩ := by
  subst n
  exact ⟨body, ok, rfl, rfl⟩

theorem source {r : Request g fork} {out : Answer g 0} (ok : Gas.execute oracle r = .ok out) :
    Source oracle r out := by
  unfold Source Gas.execute at *
  by_cases native : r.native
  · simp only [native, ↓reduceIte, resolve, bind, Except.bind, pure, Except.pure] at *
    split at ok
    · rename_i reply provided
      cases ok
      exact ⟨reply, provided, rfl⟩
    · cases ok
  · simp only [ite_eq_right native, bind, Except.bind, pure, Except.pure] at *
    split at ok
    · contradiction
    rename_i body entered
    cases ok
    refine ⟨body, rfl, ?_⟩
    unfold start at entered
    split <;> rename_i code
    · rw [ite_eq_left code] at entered
      cases entered
      exact ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right code] at entered
      exact transport (entry_empty r.block r.msg r.world fork.isa.decode) _ body entered

/-- The checks made even on a collision, where there is no frame. -/
structure EnvelopeLimits (fork : Fork) (t : Envelope) (b : Block) : Prop where
  gas : t.gas ≤ b.gasLimit.toNat
  header : b.gasLimit.toNat ≤ fork.fees.maxBlockGas
  initCode : t.to = none → t.data.size ≤ 49152
  authorizations : t.to = none → t.authorizations = []

theorem admission {p : Prepared t fork} (ok : prepare t b w fork = .ok p) :
    EnvelopeLimits fork t b := by
  unfold prepare at ok
  have stop (e : Rejection) (k : PUnit → Except Rejection (Prepared t fork)) :
      (throw e >>= k) = .error e := rfl
  simp only [stop] at ok
  split at ok
  · cases ok
  rename_i within
  split at ok
  · cases ok
  rename_i size
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i allowed
  refine ⟨by omega, by omega, fun creation => ?_, fun creation => ?_⟩
  · exact Nat.le_of_not_gt fun large => size (by simp [creation, large])
  · simpa [creation] using allowed

structure Conforms (oracle : Oracle fork) (t : Envelope) (b : Block) (w : World)
    (r : Receipt t fork) : Prop where
  block : r.block = b
  target : r.target = t.target w
  authorization : r.authorizationRefund = (t.authorized b w fork).refund
  admitted : EnvelopeLimits fork t b
  budget : t.budget fork + fork.fees.intrinsic t = t.gas
  floor : fork.fees.floor t ≤ r.gasUsed
  origin :
    (t.to = none ∧ (t.prepaid b w fork).beginCreation t.sender (t.target w) t.value =
      .refused r.rollback ∧ r.answer.left = 0 ∧ failed r.answer.result ∧
      r.events = [.fee (t.budget fork)]) ∨
    ∃ req, Initial t b w r.rollback req ∧ Source oracle req r.answer
  price : r.gasUsed + r.refund =
    fork.fees.intrinsic t + r.events.known + (r.events.external.map External.used).sum +
      r.floorAdjustment
  billing : Billing fork.fees t t.gas r.gasUsed r.answer.left (earned r) r.refund
  fee : r.fee = r.gasUsed * t.tx.gasPrice.toNat +
    fork.fees.blobGas * t.tx.blobHashes.length * b.blobbasefee.toNat
  stack : r.stack ≤ 1024
  memory : 3 * r.memory + r.memory ^ 2 / 512 ≤ r.events.known

/-- Every bill issued by the transaction evaluator has a priced
origin and exact resource accounting. Rejection and an unanswered
native request produce no such bill. -/
theorem conformance {r : Receipt t fork} (ok : transact oracle t b w = .ok r) :
    Conforms oracle t b w r := by
  obtain ⟨price, bill, fee⟩ := receipt r
  obtain ⟨_, height, size, _⟩ := r.answer.resources
  have budget : t.budget fork + fork.fees.intrinsic t = t.gas := by
    rw [← show t.intrinsic fork = fork.fees.intrinsic t from fork.rules.intrinsic_eq t,
      Envelope.budget, Nat.sub_add_cancel r.funded_limits.1]
  have floor : fork.fees.floor t ≤ r.gasUsed := Nat.le_max_left ..
  have memory : 3 * r.memory + r.memory ^ 2 / 512 ≤ r.events.known := by
    rw [Nat.pow_two]
    exact size
  unfold transact at ok
  split at ok
  · simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · contradiction
    rename_i p valid
    obtain ⟨target, initial⟩ := prepared valid
    split at ok <;> rename_i eq <;> rw [eq] at initial
    · cases ok
      exact ⟨rfl, target, rfl, admission valid, budget, floor, .inl ⟨initial.1, initial.2, rfl, rfl, rfl⟩, price, bill, fee, height, memory⟩
    · split at ok
      · cases ok
      rename_i out executed
      cases ok
      exact ⟨rfl, target, rfl, admission valid, budget, floor, .inr ⟨_, initial, source executed⟩, price, bill, fee, height, memory⟩
  · cases ok

/-- Every calldata byte costs at least four gas on Prague. This also
covers creation payloads, even if no constructor was entered. -/
theorem data_size {oracle : Oracle .prague} {r : Receipt t .prague}
    (billed : transact oracle t b w = .ok r) : t.data.size < 2^64 := by
  have tx := conformance billed
  have budget := tx.budget
  change t.budget _ + Prague.intrinsic t = t.gas at budget
  have ceiling : t.gas ≤ 2^63 - 1 := Nat.le_trans tx.admitted.gas tx.admitted.header
  simp only [Prague.intrinsic] at budget
  omega

end Omegyu.Evm.Fork
