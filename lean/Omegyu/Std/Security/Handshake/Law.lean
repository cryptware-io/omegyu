import Omegyu.Std.Security.Handshake
import Omegyu.Logic.Simp
import Omegyu.Logic.Policy
import Omegyu.Logic.Ownership
import Omegyu.Logic.World

/-!
# Authenticated callbacks

Isolated well-typed mutations with a passing control

* Removing sender or terms authentication broke `reject` or `wrong_terms`.
  Moving the invitation bit onto an address bit broke `ticket_eval`.
* Resetting before settlement, sealing as consumed, settling an altered
  amount or storing the terms as the receipt broke `admitted`.
* Skipping the idle check broke `busy` and `opening`. Admitting ordinary
  methods without an idle guard broke `active_callback`, used for both
  `pending_world` and `spent`. Accepting an owner outside the deployed
  inventory broke `admitted_entry`. Replacing the body under another
  channel's guard with a successful constant return broke
  `active_callback`. The earlier panic variant was inconclusive.
* Ignoring the phase or the peer reply, or leaving either word nonzero
  broke `completion`.
* Arming for the caller, arming with zero terms, or sending the request to
  the caller instead of the selected peer broke `request_sound`. Redirecting
  the public request to the caller broke `run_sound`.
* A settlement writing the phase word failed the constructor's
  `separate` obligation.
-/

namespace Omegyu.Std.Handshake

variable (h : Handshake) {ι : Operand} {s s' : State} {c : Context} {τ : Ty}

def invite (a : Address) : U256 := BitVec.ofNat 256 (2 ^ 160) ||| a.setWidth 256

theorem invite_inj {a b : Address} (eq : invite a = invite b) : a = b := by
  have low (x : Address) : (invite x).setWidth 160 = x := by
    rw [invite, BitVec.setWidth_or]
    have zero : (BitVec.ofNat 256 (2 ^ 160)).setWidth 160 = 0 := by decide
    rw [zero]
    simp
  exact (low a).symm.trans ((congrArg (BitVec.setWidth 160) eq).trans (low b))

theorem reserved (a : Address) : invite a ≠ 0 ∧ invite a ≠ 1 ∧ invite a ≠ 2 := by
  have high : (invite a).getLsbD 160 = true := by
    rw [invite, BitVec.getLsbD_or]
    have tag : (BitVec.ofNat 256 (2 ^ 160)).getLsbD 160 = true := by decide
    rw [tag, Bool.true_or]
  constructor
  · intro eq; rw [eq] at high; contradiction
  constructor <;> intro eq <;> rw [eq] at high <;> contradiction

def status (s : State) : U256 := s.get h.frame.place.fst
def data (s : State) : U256 := s.get h.frame.place.snd
def mark (s : State) (v : U256) : State := s.set h.frame.place.fst v
def record (s : State) (v a : U256) : State := h.mark (s.set h.frame.place.snd a) v

@[simp] theorem marked (s : State) (v : U256) : h.status (h.mark s v) = v := by
  simp [status, mark, evm_simp]

@[simp] theorem recorded (s : State) (v a : U256) :
    h.status (h.record s v a) = v ∧ h.data (h.record s v a) = a := by
  refine ⟨h.marked _ _, ?_⟩
  simp [data, record, mark, frame, evm_simp]

theorem ticket_eval {e : Expr Ty.denote .address} {a : Address}
    (ok : e.eval c = .ok a) : (ticket e).eval c = .ok (invite a) := by
  simp only [ticket, evm_simp, ok, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  rfl

theorem reject (t : U256)
    (wrong : h.status s ≠ invite c.caller) :
    (h.callback (ι := ι) (.var t)).toStmt.run c s =
      .error (.error Error.UnauthorizedCallback.decl []) := by
  simp only [callback, ticket_eval (c := c) (e := .env .caller) (a := c.caller) rfl,
    status, frame, evm_simp] at wrong ⊢
  simp only [wrong, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem wrong_terms (t : U256)
    (peer : h.status s = invite c.caller) (wrong : t ≠ h.data s) :
    (h.callback (ι := ι) (.var t)).toStmt.run c s = .error (.error Error.WrongTerms.decl []) := by
  simp only [callback, ticket_eval (c := c) (e := .env .caller) (a := c.caller) rfl,
    status, data, frame, evm_simp] at peer wrong ⊢
  simp [peer, wrong, evm_simp]

theorem admitted (t : U256)
    (peer : h.status s = invite c.caller) (same : t = h.data s) :
    (h.callback (ι := ι) (.var t)).toStmt.run c s =
      ((h.settle (ι := ι) (.var t)).toStmt.run c (h.mark s 1)).map
        (fun r => (r.1, h.record r.2 2 r.1)) := by
  simp only [callback, ticket_eval (c := c) (e := .env .caller) (a := c.caller) rfl,
    status, data, frame, mark, record, evm_simp] at peer same ⊢
  simp [peer, same, evm_simp]
  cases (h.settle (ι := ι) (.var (s.read .transient h.id [.snd] .u256))).toStmt.run c
    (s.write .transient h.id [.fst] .u256 1) <;> rfl

/-- An installed channel accounts for every entry, including a receiver. -/
structure Installed (h : Handshake) (C : Contract) where
  placed : h.frame.decl ∈ C.layout.decls := by derived decide +kernel
  owner : h.reservation ∈ C.claims := by
    derived repeat' first | apply List.Mem.head | apply List.Mem.tail

variable {h} {C : Contract}

theorem busy (h : Handshake) (m : Method ι) (args : Values m.params)
    (active : h.status s ≠ 0) :
    (m.around h.idle).call args c s = .error (.error Error.Busy.decl []) := by
  rw [Method.call_around]
  simp only [status, frame, evm_simp] at active
  cases m.mutability <;>
    simp [Policy.wrap, idle, Wrap.ofCode, guardIdle, whenIdle, frame, evm_simp] <;>
    split <;> first | rfl | exact False.elim (active (by assumption))

/-- The settlement actually returned this word to an authenticated
invocation, from a state in which the permission had already been spent. -/
def Issued (h : Handshake) (peer : Address) (terms result : U256)
    (initial final : Loc → U256) : Prop :=
  ∃ (ctx : Context) (before after : State), ctx.caller = peer ∧
    before.storage = initial ∧ after.storage = final ∧
    h.status before = 1 ∧ h.data before = terms ∧
    (h.settle (ι := ι) (.var terms)).toStmt.run ctx before = .ok (result, after)

def Pending (h : Handshake) (peer : Address) (terms : U256) (initial : Loc → U256)
    (s : State) : Prop :=
  h.status s = invite peer ∧ h.data s = terms ∧ s.storage = initial ∨
  h.status s = 2 ∧ h.Issued (ι := ι) peer terms (h.data s) initial s.storage

private theorem pending_entry (h : Handshake) (peer : Address) (t : U256)
    (prior : Loc → U256) (actual : U256) {c : Context} {s s' : State} {r : U256}
    (initial : h.Pending (ι := ι) peer t prior s)
    (ok : (h.callback (ι := ι) (.var actual)).toStmt.run c s = .ok (r, s')) :
    h.Pending (ι := ι) peer t prior s' := by
  by_cases allowed : h.status s = invite c.caller
  · by_cases same : actual = h.data s
    · rw [h.admitted actual allowed same] at ok
      rcases initial with ⟨armed, terms, original⟩ | ⟨sealed, _⟩
      · have fromPeer := invite_inj (allowed.symm.trans armed)
        have correct := same.trans terms
        subst actual
        cases done : (h.settle (ι := ι) (.var (h.data s))).toStmt.run c (h.mark s 1) with
        | error e => rw [done] at ok; contradiction
        | ok pair =>
          obtain ⟨x, post⟩ := pair
          rw [done] at ok
          cases ok
          have stored := h.recorded post 2 x
          refine .inr ⟨stored.1, ?_⟩
          rw [stored.2]
          subst t
          refine ⟨c, h.mark s 1, post, fromPeer, original, rfl, h.marked _ _, ?_, done⟩
          simp [data, mark, frame, evm_simp]
      · exact False.elim ((reserved c.caller).2.2 (allowed.symm.trans sealed))
    · rw [h.wrong_terms actual allowed same] at ok
      contradiction
  · rw [h.reject actual allowed] at ok
    contradiction

/-- The contract carries the access proof for each actual invocation,
including receiver entry, regardless of the order of composition. -/
theorem admitted_entry (proof : h.Installed C) (m : Method C.immutables) (mem : m ∈ C.entries)
    (args : Values m.params) : h.Admission (Fn.apply m.body args) :=
  C.permitted proof.owner m mem args

private theorem active_callback {τ} {st : Stmt Ty.denote ι τ} (safe : h.Admission st)
    (active : h.status s ≠ 0) {v : τ.denote} (ok : st.run c s = .ok (v, s')) :
    ∃ t result, (h.callback (ι := ι) (.var t)).toStmt.run c s = .ok (result, s') := by
  induction safe with
  | callback t => exact ⟨t, v, ok⟩
  | guarded body safe =>
    simp only [status, frame, evm_simp] at active
    simp [Wrap.ofCode, guardIdle, whenIdle, frame, evm_simp] at ok
    exact False.elim (active ok.1)
  | outer other body ne safe ih =>
    simp only [Wrap.ofCode, guardIdle, whenIdle, evm_simp] at ok
    rcases ok with ⟨_, ⟨x, post⟩, done, eq⟩ | ⟨_, bad⟩
    · cases eq
      exact ih done
    · cases bad

/-- Throughout the external request, only an authenticated settlement
can justify a sealed receipt, at any nesting depth. -/
theorem pending_world (proof : h.Installed C) (w : World) (contracts : w.Contracts)
    {a : Address} (atHost : w.code a = some C.respond) (peer : Address) (t : U256)
    (prior : Loc → U256) (depth : Nat) :
    (w.oracle depth).Keeps a (h.Pending (ι := C.immutables) peer t prior) := by
  refine World.oracle_keeps w contracts atHost
    (Q := fun acct => h.Pending (ι := C.immutables) peer t prior { toAccount := acct })
    (fun _ _ held => held) ?_ depth
  intro m mem args c s v s' _ active ok
  change h.Pending peer t prior s at active
  have ne : h.status s ≠ 0 := by
    rcases active with ⟨status, _⟩ | ⟨status, _⟩
    · rw [status]; exact (reserved peer).1
    · rw [status]; decide
  obtain ⟨actual, result, done⟩ :=
    active_callback (admitted_entry proof m mem args) ne (Method.call_ok ok)
  exact pending_entry h peer t prior actual (s' := s') (c := c) active done

/-- No entry can be called successfully during settlement or between
settlement and completion, including a replay from the authorized peer. -/
theorem spent (proof : h.Installed C) {v : U256} (phase : v = 1 ∨ v = 2) :
    C.All fun m => ∀ args c s, h.status s = v →
      ∃ e, m.call args c s = .error e := by
  intro m mem args c s atPhase
  cases ok : m.call args c s with
  | error e => exact ⟨e, rfl⟩
  | ok pair =>
    obtain ⟨x, post⟩ := pair
    have ne : h.status s ≠ 0 := by rw [atPhase]; rcases phase with rfl | rfl <;> decide
    obtain ⟨actual, _, done⟩ := active_callback (admitted_entry proof m mem args) ne (Method.call_ok ok)
    have refused := h.reject (ι := C.immutables) (c := c) (s := s) actual (by
      rw [atPhase]
      rcases phase with rfl | rfl
      · exact Ne.symm (reserved c.caller).2.1
      · exact Ne.symm (reserved c.caller).2.2)
    rw [refused] at done
    contradiction

theorem spent_world (proof : h.Installed C) (w : World) (contracts : w.Contracts)
    {a : Address} (atHost : w.code a = some C.respond) {v : U256} (phase : v = 1 ∨ v = 2)
    (depth : Nat) : (w.oracle depth).Keeps a (fun s => h.status s = v) := by
  refine World.oracle_keeps w contracts atHost
    (Q := fun acct => h.status { toAccount := acct } = v) (fun _ _ held => held) ?_ depth
  intro m mem args c s result post _ held ok
  obtain ⟨_, refused⟩ := spent proof phase m mem args c s held
  rw [refused] at ok
  contradiction

/-- Both physical words belong to the same transient root. -/
private theorem framed (h : Handshake) (P : U256 → U256 → Prop) :
    Framed .transient h.id (fun s => P (h.status s) (h.data s)) where
  write r root keys τ v apart holds := by
    have other (xs : List Step) : Region.transient ≠ r ∨ h.id ≠ root ∨ xs ≠ keys :=
      apart.elim (fun e => .inl (Ne.symm e)) (fun e => .inr (.inl (Ne.symm e)))
    simpa only [status, data, frame, Place.fst, Place.snd, Root.place, State.get,
      State.read_write_of_ne _ _ _ _ _ _ _ _ _ _ (other _)] using holds
  log _ holds := by simpa only [status, data, State.get, State.read_log] using holds
  record _ holds := by simpa only [status, data, State.get, State.read_record] using holds
  pay _ _ _ paid holds := by simpa only [status, data, State.get, State.read_pay paid] using holds

/-- The protected effect can only call out with the permission consumed.
Changing external answers outside that phase cannot affect settlement. -/
theorem settlement_isolated (proof : h.Installed C) (w : World) (contracts : w.Contracts)
    (atHost : w.code c.self = some C.respond) (depth : Nat) (t : U256)
    (o : Oracle) (agree : (w.oracle depth).AgreeOn o c.self (fun s => h.status s = 1)) :
    (h.settle (ι := ι) (.var t)).toStmt.run (c.within o) (h.mark s 1) =
      (h.settle (ι := ι) (.var t)).toStmt.run (c.within (w.oracle depth)) (h.mark s 1) :=
  ((h.separate t).frame (framed h fun phase _ => phase = 1) c
    (spent_world proof w contracts atHost (.inl rfl) depth) agree _ (h.marked s 1)).1

variable (h)

theorem opening {t : Expr Ty.denote .u256} {terms : U256} (ok : t.eval c = .ok terms)
    (peer : Address) (k : Unit → Stmt Ty.denote ι τ) :
    (h.openFor (.var peer) t τ k).run c s =
      if h.status s = 0 then (k ()).run c (h.record s (invite peer) terms)
      else .error (.error Error.Busy.decl []) := by
  simp only [openFor, whenIdle, ticket_eval (e := .var peer) (c := c) (a := peer) rfl,
    status, frame, record, mark, evm_simp, ok, decide_eq_true_eq]
  rfl

theorem completion (reply : U256) (k : Expr Ty.denote .u256 → Stmt Ty.denote ι τ) :
    (h.finish (.var reply) τ k).run c s =
      if h.status s = 2 then
        if h.data s = reply then (k (.var reply)).run c (h.record s 0 0)
        else .error (.error Error.WrongReceipt.decl [])
      else .error (.error Error.MissingCallback.decl []) := by
  simp only [finish, status, data, frame, record, mark, evm_simp, decide_eq_true_eq]
  split
  · next good =>
    refine Eq.trans ?_ (ite_eq_left (show h.status s = 2 from good)).symm
    split
    · next eq => subst reply; exact (ite_eq_left rfl).symm
    · next wrong => exact (ite_eq_right wrong).symm
  · next bad => exact (ite_eq_right (show s.read .transient h.id [.fst] .u256 ≠ 2 from bad)).symm

variable {h}

/-- The actual outbound interaction used this signature, destination and
argument encoding. The peer saw the open invitation and returned the
receipt. The terms can be a commitment to a larger request. -/
def Contacted (h : Handshake) (ctx : Context) (peer : Address) (terms : U256)
    (sig : Sig) (args : Args Ty.denote sig.params) (receipt : U256) : Prop :=
  ∃ words out before after,
    args.encoded ctx = .ok words ∧
    h.status before = invite peer ∧ h.data before = terms ∧
    ctx.oracle.respond ctx.toEnv ⟨peer, 0, .method sig words⟩ before = .ok (out, after) ∧
    received .u256 out = .ok receipt

/-- Successful return is evidence of an authenticated settlement, even
when the peer makes other calls. The continuation gets the matching
receipt and both transient words have been cleared. -/
private theorem request_sound (proof : h.Installed C) (w : World) (contracts : w.Contracts)
    (atHost : w.code c.self = some C.respond) (depth : Nat) (callee : c.oracle = w.oracle depth)
    {target : Expr Ty.denote .address} {peer : Address} (toPeer : target.eval c = .ok peer)
    {t : Expr Ty.denote .u256} {terms : U256} (expected : t.eval c = .ok terms)
    (sig : Sig) (args : Args Ty.denote sig.params)
    (word : sig.result = .u256) (writes : sig.view = false)
    (k : Expr Ty.denote .u256 → Stmt Ty.denote ι τ) {v : τ.denote}
    (ok : (h.request target t sig args word writes τ k).run c s = .ok (v, s')) :
    h.status s = 0 ∧ ∃ receipt cleared,
      h.Contacted c peer terms sig args receipt ∧
      h.Issued (ι := C.immutables) peer terms receipt s.storage cleared.storage ∧
      h.status cleared = 0 ∧ h.data cleared = 0 ∧
      (k (.var receipt)).run c cleared = .ok (v, s') := by
  obtain ⟨name, params, result, mode, names⟩ := sig
  change result = .u256 at word
  subst result
  simp only [request, Code.bind_apply, val, Code.stmt] at ok
  rw [Stmt.run, Stmt.run, toPeer] at ok
  simp only [Except.ok_bind, Except.pure_eq] at ok
  rw [opening h expected] at ok
  split at ok
  · next free =>
    refine ⟨free, ?_⟩
    rw [Stmt.run] at ok
    obtain ⟨⟨reply, post⟩, sent, done⟩ := (Except.bind_eq_ok _ _ _).mp ok
    change (h.finish (.var reply) τ k).run c post = .ok (v, s') at done
    rw [completion] at done
    split at done
    · next sealed =>
      split at done
      · next same =>
        have keeps : c.oracle.Keeps c.self (h.Pending (ι := C.immutables) peer terms s.storage) := by
          rw [callee]
          exact pending_world proof w contracts atHost peer terms s.storage depth
        let opened := h.record s (invite peer) terms
        have init : h.Pending (ι := C.immutables) peer terms s.storage opened :=
          .inl ⟨(h.recorded _ _ _).1, (h.recorded _ _ _).2, rfl⟩
        have interaction : h.Contacted c peer terms ⟨name, params, .u256, mode, names⟩ args reply ∧
            h.Pending (ι := C.immutables) peer terms s.storage post := by
          simp only [Sig.view] at writes
          simp only [Stmt.run, Expr.eval, Ether.eval, Except.pure_eq, Except.ok_bind,
            State.calling, State.pay, Sig.view, writes, Bool.false_eq_true, ↓reduceIte] at sent
          obtain ⟨words, encoded, sent⟩ := (Except.bind_eq_ok _ _ _).mp sent
          obtain ⟨⟨out, after⟩, answered, sent⟩ := (Except.bind_eq_ok _ _ _).mp sent
          obtain ⟨_, decoded, sent⟩ := (Except.bind_eq_ok _ _ _).mp sent
          cases sent
          refine ⟨?_, keeps _ _ _ _ _ rfl (by exact init) answered⟩
          refine ⟨words, out, _, after, encoded, ?_, ?_, answered, decoded⟩
          · exact (h.recorded s (invite peer) terms).1
          · exact (h.recorded s (invite peer) terms).2
        rcases interaction.2 with ⟨armed, _⟩ | ⟨_, issued⟩
        · exact False.elim ((reserved peer).2.2 (armed.symm.trans sealed))
        · rw [same] at issued
          exact ⟨reply, h.record post 0 0, interaction.1, issued, (h.recorded post 0 0).1,
            (h.recorded post 0 0).2, done⟩
      · contradiction
    · contradiction
  · contradiction

theorem run_sound (proof : h.Installed C) (w : World) (contracts : w.Contracts)
    (atHost : w.code c.self = some C.respond) (depth : Nat) (callee : c.oracle = w.oracle depth)
    {target : Expr Ty.denote .address} {peer : Address} (toPeer : target.eval c = .ok peer)
    {t : Expr Ty.denote .u256} {terms : U256} (expected : t.eval c = .ok terms)
    (sig : Sig) (args : Args Ty.denote sig.params)
    (word : sig.result = .u256) (writes : sig.view = false)
    (k : Expr Ty.denote .u256 → Stmt Ty.denote ι τ) {v : τ.denote}
    (ok : (h.run target t sig args word writes τ k).run c s = .ok (v, s')) :
    h.status s = 0 ∧ ∃ receipt cleared,
      h.Contacted c peer terms sig args receipt ∧
      h.Issued (ι := C.immutables) peer terms receipt s.storage cleared.storage ∧
      h.status cleared = 0 ∧ h.data cleared = 0 ∧
      (k (.var receipt)).run c cleared = .ok (v, s') := by
  rw [run, Code.block_expr, Code.stmt, Stmt.run] at ok
  obtain ⟨⟨receipt, cleared⟩, sent, done⟩ := (Except.bind_eq_ok _ _ _).mp ok
  obtain ⟨idle, reply, post, contacted, issued, free, empty, last⟩ :=
    request_sound proof w contracts atHost depth callee toPeer expected sig args word writes .ret sent
  change Except.ok (reply, post) = Except.ok (receipt, cleared) at last
  cases last
  exact ⟨idle, _, _, contacted, issued, free, empty, done⟩

end Omegyu.Std.Handshake
