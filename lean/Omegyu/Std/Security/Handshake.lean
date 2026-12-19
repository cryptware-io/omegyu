import Omegyu.Dsl.Notation
import Omegyu.Logic.Frame

/-!
# A single-use callback during an ordinary typed call

A channel owns two transient words. The outbound call opens it for
one peer and one terms word. Only the authenticated callback runs the
settlement, with the invitation already consumed. On success it leaves
a receipt for the initiating frame to compare with the peer's reply.
An ordinary external failure bubbles, so the EVM rolls the frame back.

Use a separate ID per operation. Choose the peer and validate the terms
under the application's authorization rules before opening. A terms word
may be a domain-separated commitment. A matching receipt establishes
callback completion, not that the peer performed an economic obligation.
-/

namespace Omegyu.Std

open Dsl

/-- A settlement cannot directly modify its channel, or delegate code
that could. The same check applies to all branches of the handler. -/
structure Handshake where
  id : String
  settle : Action [U256] U256
  separate : ∀ {ι : Operand} (t : U256),
      ((settle (ι := ι) (V := Ty.denote) (.var t)).toStmt).Avoids .transient id := by
    avoids_root
  privateFrame : ∀ {ι : Operand} (t : U256),
      Stmt.Private (Root.decl { name := id, region := .transient :
        Root (.prod (.value .u256) (.value .u256)) })
        (settle (ι := ι) (V := Ty.denote) (.var t)).toStmt := by respect_storage

namespace Handshake

inductive Error where
  | Busy
  | UnauthorizedCallback
  | WrongTerms
  | MissingCallback
  | WrongReceipt
  deriving Errors

variable (h : Handshake) {ι : Operand} {V : Ty → Type}

/-- 0 is idle, 1 consumed and 2 sealed. Invitations have bit 160 set. -/
def frame : Root (.prod (.value .u256) (.value .u256)) :=
  { name := h.id, region := .transient }

def ticket (peer : Expr V .address) : Expr V .u256 :=
  .bin .bitOr (.const (BitVec.ofNat 256 (2 ^ 160)))
    (.un (.cast (.uint 160) (.uint 256)) (.un .addressToUint peer))

def whenIdle : Code V ι Unit := do
  let status ← h.frame.ref.fst.load
  require status == 0 else Error.revert .Busy

def openFor (peer : Expr V .address) (terms : Expr V .u256) : Code V ι Unit := do
  h.whenIdle
  h.frame.ref.snd ≔ terms
  h.frame.ref.fst ≔ ticket peer

def finish (reply : Expr V .u256) : Code V ι (Expr V .u256) := do
  let status ← h.frame.ref.fst.load
  require status == 2 else Error.revert .MissingCallback
  let actual ← h.frame.ref.snd.load
  require actual == reply else Error.revert .WrongReceipt
  h.frame.ref.snd ≔ 0
  h.frame.ref.fst ≔ 0
  return actual

/-- Proves that the peer's method returns a word, the receipt. -/
macro "returns_receipt" : tactic =>
  `(tactic| derived first
    | rfl
    | refuse "The peer answers a request with the receipt of the callback, a `U256`. Name a \
        method of the peer that returns one.")

/-- Proves that the peer's method can call back. -/
macro "calls_back" : tactic =>
  `(tactic| derived first
    | rfl
    | refuse "The peer's method is a view, and a view cannot call back. Name a method that \
        can change state.")

/-- Proves that a signature is a callback's. -/
macro "callback_shape" : tactic =>
  `(tactic| derived first
    | exact ⟨rfl, rfl, rfl⟩
    | refuse "A callback takes the terms and returns the receipt, without ether. Declare it \
        as `accept (terms : U256) : Call U256`.")

/-- The peer is the actual destination. The signature owns its arguments.
The peer must return the callback receipt. -/
def request (peer : Expr V .address) (terms : Expr V .u256) (sig : Sig) (args : Args V sig.params)
    (word : sig.result = .u256 := by returns_receipt)
    (_writes : sig.view = false := by calls_back) : Code V ι (Expr V .u256) := do
  let target ← peer
  h.openFor target terms
  let reply ← Stmt.call target sig .none args
  h.finish (word ▸ reply)

/-- Keep the request as a complete statement. Its continuation runs
outside the channel's permission. -/
def run (peer : Expr V .address) (terms : Expr V .u256) (sig : Sig) (args : Args V sig.params)
    (word : sig.result = .u256 := by returns_receipt)
    (writes : sig.view = false := by calls_back) : Code V ι (Expr V .u256) :=
  Code.block (h.request peer terms sig args word writes)

/-- A callback consumes the invitation before the first settlement effect.
Capture the receipt once before publishing and returning it. -/
def callback : Action [U256] U256 := fun terms => do
  let status ← h.frame.ref.fst.load
  require status == ticket caller else Error.revert .UnauthorizedCallback
  let expected ← h.frame.ref.snd.load
  require terms == expected else Error.revert .WrongTerms
  h.frame.ref.fst ≔ 1
  let actual ← Code.block (h.settle terms)
  h.frame.ref.snd ≔ actual
  h.frame.ref.fst ≔ 2
  return actual

def Callback (sig : Sig) : Prop :=
  sig.params = [.u256] ∧ sig.result = .u256 ∧ sig.mutability = .nonpayable

def guardIdle (body : Code V ι α) : Code V ι α := do
  h.whenIdle
  body

/-- All other entries, including views, refuse to run while active. -/
def idle : Policy ι where
  fields := [h.frame.decl]
  errors := Errors.decls Error
  view := .ofCode h.guardIdle
  write := .ofCode h.guardIdle
  quiet _ holds :=
    .bind (.load _) fun _ => .ite (.bind holds fun _ => .ret _) (.revert _ _)

/-- Only a complete request can borrow the channel from an ordinary method.
An arbitrary continuation is checked separately by `Stmt.Protected.bind`. -/
inductive Borrow (h : Handshake) : Permission where
  | request {ι : Operand} (peer : Expr Ty.denote .address) (terms : Expr Ty.denote .u256)
      (sig : Sig) (args : Args Ty.denote sig.params)
      (word : sig.result = .u256) (writes : sig.view = false) :
      Borrow h (h.request (ι := ι) peer terms sig args word writes).toStmt

/-- An entry is the authenticated callback, an ordinary guarded method,
or one of those beneath the idle check of a different channel. -/
inductive Admission (h : Handshake) : Permission where
  | callback {ι : Operand} (t : U256) : Admission h (h.callback (ι := ι) (.var t)).toStmt
  | guarded {ι τ} (body : Stmt Ty.denote ι τ) :
      Stmt.Protected h.frame.decl h.Borrow body →
      Admission h ((Wrap.ofCode h.guardIdle).apply body)
  | outer {ι τ} (other : Handshake) (body : Stmt Ty.denote ι τ) :
      decide (other.id ≠ h.id) = true → Admission h body →
      Admission h ((Wrap.ofCode other.guardIdle).apply body)

def reservation : Reservation := { root := h.frame.decl, entry := h.Admission }

def entry (port : Sig) : Method ι :=
  { Method.returning port.name [.u256] .u256 h.callback with
    names := port.names, claims := [h.reservation] }

/-- A typed callback port paired with its owner. -/
structure Port where
  channel : Handshake
  sig : Sig
  valid : Callback sig := by callback_shape

def port (sig : Sig) (valid : Callback sig := by callback_shape) : Port :=
  ⟨h, sig, valid⟩

private def guardWith (ports : List Port) (m : Method ι) : Method ι :=
  ports.foldr (fun p inner => inner.around p.channel.idle) m

/-- Each callback is guarded by all the other channels. Each ordinary
method is guarded by every channel. Claims survive method composition. -/
def installAll (ports : List Port) (host : Module ι)
    (_fresh : (ports.map (·.channel.id)).Nodup := by
      derived first
        | decide
        | refuse "Two ports are of one channel. Give each port a channel with an identifier \
            of its own.") : Module ι :=
  { host with methods := host.methods.map (guardWith ports) ++ ports.map fun p =>
      guardWith (ports.filter (·.channel.id != p.channel.id)) (p.channel.entry p.sig) }

def install (sig : Sig) (host : Module ι)
    (valid : Callback sig := by callback_shape) : Module ι :=
  installAll [h.port sig valid] host (by simp)

end Handshake
end Omegyu.Std
