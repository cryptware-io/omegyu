import Omegyu.Std.Crypto.Precompile.Core
import Omegyu.Evm.Prague.Precompile

/-!
# Gas requests for Prague precompiles

A checked request can consume its full grant if the point or proof is
invalid. The typed caller requests the fee for its input shape.
Pricing G1 MSM with one extra term broke `checked_grant`. The control passed.
-/

namespace Omegyu.Std.Precompile.Internal

open Evm.Prague.Precompile Evm.Gas.Precompile

/-- Read the number of terms from the request's byte length. Fixed-size
operations need no count. The tariff checks divisibility. -/
def wireTerms (t : Target) (bytes : Nat) : Nat :=
  match t with
  | .bn254Pairing => bytes / 192
  | .g1Msm => bytes / 160
  | .g2Msm => bytes / 288
  | .blsPairing => bytes / 384
  | _ => 1

/-- The call requests the fee from the Prague table for every checked
operation with the stated arity and a fee that fits the gas operand.
EIP-150 can still reduce the grant in an underfunded frame. -/
theorem checked_grant {t : Target} {terms fee width : Nat} {input : ByteArray}
    (arity : wireTerms t input.size = terms)
    (quote : table.quote t.address input = some (.charge fee (.checked width)))
    (fits : fee < 2^256) : grant t terms = .request fee fits := by
  subst terms
  cases t
  case ecRecover =>
    change some (Evm.Prague.Precompile.ecRecover input) = _ at quote
    dsimp only [Evm.Prague.Precompile.ecRecover] at quote
    split at quote <;> cases quote
  case modExp =>
    change some (Evm.Prague.Precompile.modExp input) = _ at quote
    dsimp only [Evm.Prague.Precompile.modExp] at quote
    split at quote <;> cases quote
  all_goals
    simp (config := { ground := true }) only [Table.quote, table, entries, Target.address,
      List.lookup, Option.map, pairing, pointEvaluation, blake2f, fixed, batch] at quote
  all_goals repeat' split at quote
  all_goals cases quote
  all_goals first | rfl | simp [grant, wireTerms, Nat.min_eq_left (Nat.le_sub_one_of_lt fits)]

end Omegyu.Std.Precompile.Internal
