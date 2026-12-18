import Omegyu.Evm.Gas.Call

/-!
# Native pricing shared by root and nested calls

The table belongs to a fork. A tariff decodes the input without running
cryptography. Only a funded request that needs a result consults the host.
The host supplies no gas figures, state or journal.
-/

namespace Omegyu.Evm.Gas.Precompile

/-- A rejected signature can be a successful empty return. An invalid
curve point can instead cost the full grant. -/
inductive Result where
  | output (bytes : ByteArray)
  | invalid

/-- Absence of a witness is distinct from a witnessed cryptographic rejection. -/
abbrev Host := Address → ByteArray → Option Result

def registry (tx : Transaction) : Host := fun a input => do
  let run ← tx.precompiles a
  return match run none input.toList with
    | some bs => .output bs.val.toByteArray
    | none => .invalid

inductive Rule where
  | known (bytes : ByteArray)
  | total (size : Nat)
  | optional (size : Nat)
  | checked (size : Nat)

def Rule.limit : Rule → Nat
  | .known bs => bs.size
  | .total n | .optional n | .checked n => n

/-- Inconsistent host replies leave the request unresolved. -/
def Rule.resolve (rule : Rule) (fetch : Unit → Option Result) : Option Result :=
  match rule with
  | .known bs => some (.output bs)
  | _ => do
    match ← fetch () with
    | .invalid => match rule with
      | .checked _ => some .invalid
      | .optional _ => some (.output .empty)
      | _ => none
    | .output bs =>
      if bs.size = rule.limit ∨ (rule matches .optional _) ∧ bs.size = 0 then
        some (.output bs)
      else none

/-- Invalid encodings always burn the grant. A tariff is the intrinsic
price on a successful invocation, before caller overhead. -/
inductive Quote where
  | malformed
  | charge (price : Nat) (rule : Rule)

/-- The only two possible charges. They coincide unless a funded input
still needs cryptographic validation that can fail exceptionally. -/
def Quote.minimum (grant : Nat) : Quote → Nat
  | .malformed => grant
  | .charge fee _ => min grant fee

def Quote.maximum (grant : Nat) : Quote → Nat
  | .malformed | .charge _ (.checked _) => grant
  | .charge fee _ => min grant fee

variable {fork : Fork} {g : Nat}

def burn (g : Nat) (why : Failure) : Reply g := ⟨0, .failed why, Nat.zero_le _⟩

def paid (r : Request g fork) (fee : Nat) (bs : ByteArray) : Reply g :=
  ⟨g - fee, .returned bs r.world r.journal, Nat.sub_le _ _⟩

def Quote.answer (r : Request g fork) (fetch : Unit → Option Result) : Quote → Option (Reply g)
  | .malformed => some (burn g .native)
  | .charge fee rule =>
    if fee ≤ g then do
      let remaining := g - fee
      match ← rule.resolve fetch with
      | .invalid => some (burn g .native)
      | .output bs => some ⟨remaining, .returned bs r.world r.journal, Nat.sub_le _ _⟩
    else some (burn g .outOfGas)

abbrev Tariff := ByteArray → Quote

/-- Exactly one tariff for each native address. Ordering is irrelevant. -/
structure Table (fork : Fork) where
  entries : List (Address × Tariff)
  unique : (entries.map Prod.fst).Nodup
  complete : (entries.map Prod.fst).Perm fork.system.precompiles

def Table.quote (t : Table fork) (a : Address) (input : ByteArray) : Option Quote :=
  (t.entries.lookup a).map (· input)

/-- Fetch only when the grant covers the charge and the rule needs a
witness. A missing host answer remains unresolved. -/
def Table.oracle (t : Table fork) (host : Host := fun _ _ => none) : Oracle fork := fun r => do
  let a ← r.msg.codeAddress
  let q ← t.quote a r.msg.data
  q.answer r fun _ => host a r.msg.data

/-- Opt in to the transaction's reference-machine witnesses. -/
def Table.registered (t : Table fork) : Oracle fork := fun r => t.oracle (registry r.msg.tx) r

end Omegyu.Evm.Gas.Precompile
