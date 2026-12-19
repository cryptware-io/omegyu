import Omegyu.Dsl.Notation
import Omegyu.Data.Precompile
import Omegyu.Evm.Prague.Precompile.Prices

/-!
# Calling native Ethereum functions

Use `let digest ← Precompile.sha256 data` in any handler. The public
operations select their own destination, encoding and response checks.
Transport errors preserve the native failure bytes. Malformed responses
and invalid arguments have different errors. The target chain must
implement the selected functions at the specified addresses.
-/

namespace Omegyu.Std.Precompile

open Omegyu.Dsl

inductive Error where
  | PrecompileFailed (target : Address) (reason : Bytes)
  | MalformedResponse (target : Address)
  | InvalidSignature
  deriving Errors

variable {ι : Operand} {V : Ty → Type}

namespace Internal

def malformed (t : Target) : Code V ι Empty :=
  Error.revert (.MalformedResponse (.const t.address))

open Evm.Prague.Precompile in
/-- A rejected curve operation can burn its entire grant. Request the
Prague price whenever the wire format determines it at compile time.
Total operations already refund any surplus. -/
def grant (t : Target) (terms : Nat) : CallGas :=
  let priced (n : Nat) := CallGas.request (min n (2^256 - 1)) (by omega)
  match t with
  | .bn254Add => priced bn254AddCost
  | .bn254Mul => priced bn254MulCost
  | .bn254Pairing => priced (bn254PairingCost terms)
  | .pointEvaluation => priced pointEvaluationCost
  | .g1Add => priced g1AddCost
  | .g1Msm => priced (msmCost .g1 terms)
  | .g2Add => priced g2AddCost
  | .g2Msm => priced (msmCost .g2 terms)
  | .blsPairing => priced (blsPairingCost terms)
  | .mapFp => priced mapFpCost
  | .mapFp2 => priced mapFp2Cost
  | .ecRecover | .sha256 | .ripemd160 | .identity | .modExp | .blake2f | .p256Verify => .all

def fetch (t : Target) (data : Expr V .bytes) (terms : Nat := 1) : Code V ι (Expr V .bytes) := do
  let (ok, out) ← staticCall (.const t.address) data (grant t terms)
  require ok else Error.revert (.PrecompileFailed (.const t.address) out)
  return out

def exactBytes (t : Target) (data : Expr V .bytes) (size : Expr V .u256)
    (terms : Nat := 1) : Code V ι (Expr V .bytes) := do
  let out ← fetch t data terms
  require out.length == size else malformed t
  return out

def readWord (t : Target) (data : Expr V .bytes) (terms : Nat := 1) : Code V ι (Expr V .u256) := do
  let out ← exactBytes t data 32 terms
  out.chunk 0

def read160 (t : Target) (word : Expr V .u256) : Code V ι (Expr V .u160) := do
  require word < 0x10000000000000000000000000000000000000000 else malformed t
  val word.resize

end Internal

open Internal

def sha256 : Action [Bytes] Bytes32 := fun data => do
  return (← readWord .sha256 data).asBytes32

def ripemd160 : Action [Bytes] U160 := fun data => do
  read160 .ripemd160 (← readWord .ripemd160 data)

def identity : Action [Bytes] Bytes := fun data => exactBytes .identity data data.length

/-- Three unsigned big-endian byte strings. The response has exactly the
modulus width, including zeros. The active fork decides operand limits. -/
def modExp : Action [Bytes, Bytes, Bytes] Bytes := fun base exponent modulus => do
  let b ← base
  let e ← exponent
  let m ← modulus
  let header := (b.length.packBE ++ e.length.packBE) ++ m.length.packBE
  exactBytes .modExp (header ++ ((b ++ e) ++ m)) m.length

/-- The parity bit selects v = 27 or 28. Reject an invalid signature
and the zero address. Raw recovery does not enforce a low-s policy. -/
def ecRecover : Action [Bytes32, Bool, U256, U256] Address := fun digest odd r s => do
  let v : Expr _ .u256 := if odd then 28 else 27
  let out ← fetch .ecRecover ((digest.asWord.packBE ++ v.packBE) ++ (r.packBE ++ s.packBE))
  require out.length != 0 else Error.revert .InvalidSignature
  require out.length == 32 else malformed .ecRecover
  let signer ← read160 .ecRecover (out.chunk 0)
  require signer != 0 else Error.revert .InvalidSignature
  return .un .uintToAddress signer

/-- EIP-7951 returns an empty string for an invalid signature. On a
pre-Osaka chain a missing precompile can also return empty. -/
def p256Verify : Action [Bytes32, U256, U256, U256, U256] Bool := fun digest r s x y => do
  let data := digest.asWord.packBE ++ ((r.packBE ++ s.packBE) ++ (x.packBE ++ y.packBE))
  let out ← fetch .p256Verify data
  require out.length == 0 || (out.length == 32 && out.chunk 0 == 1) else malformed .p256Verify
  return out.length == 32

end Omegyu.Std.Precompile
