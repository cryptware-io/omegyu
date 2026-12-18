import Omegyu.Dsl.Deriving.Interface
import Omegyu.Dsl.Budgets
import Omegyu.Std.Crypto.Precompile.Core
import Omegyu.Std.Security.Restricted

/-! # A Bitcoin-style double SHA-256, in digest byte order -/

namespace Examples.DoubleHash

open Omegyu Omegyu.Dsl Omegyu.Std

structure IDoubleHash where
  hash256 (message : Bytes) : View Bytes32
  deriving Interface

def impl : IDoubleHash.Impl where
  hash256 message := do
    let digest ← Precompile.sha256 message
    Precompile.sha256 digest.asWord.packBE

def contract : RestrictedContract :=
  impl.module.deployed "DoubleHash"
    |>.restrict fun _ => .readOnly [Precompile.Target.sha256.address]

-- Both hashes contribute to the total. Only the first depends on the input length.
def hashCost (bytes : Nat) : Resources.Limits :=
  let words := Evm.Gas.words bytes
  let memory := 15 + words
  { gas := .total (11_503 + 15 * words + Evm.Gas.Memory.price memory),
    memory, stack := 14 }

-- Cover every message up to the size of a Bitcoin header.
def certified := certify_equations contract [
  .method IDoubleHash.hash256.sig 80 (.limits hashCost) ]

end Examples.DoubleHash
