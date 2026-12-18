import Omegyu.Dsl.Deriving.Interface
import Omegyu.Std.Crypto.Precompile.Mixed

/-! # BLAKE2b on a single block and KZG verification for the zero polynomial -/

namespace Tests.MixedNative

open Omegyu Omegyu.Std.Precompile

structure IMixed where
  compress (word : U64) : View (Vector U64 8)
  verify (versionedHash : Bytes32) : View Bool
  deriving Interface

def impl : IMixed.Impl where
  compress word := do
    let result ← blake2f {
      rounds := 12
      state := #v[0x6a09e667f2bdc948, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
        0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]
      block := #v[word, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      low := 3
      high := 0
      finalBlock := true }
    return Expr.vector [result[0], result[1], result[2], result[3],
      result[4], result[5], result[6], result[7]]
  verify hash := do
    let infinity : Compressed _ := ⟨0xc0000000000000000000000000000000, 0⟩
    pointEvaluation ⟨hash, 0, 0, infinity, infinity⟩
    return true

def contract := impl.module.deployed "MixedNative"

end Tests.MixedNative
