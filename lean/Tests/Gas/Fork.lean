import Omegyu.Check.Reduction
import Omegyu.Evm.Fork
import Omegyu.Evm.Gas.Usage

/-!
# Selecting a revision

This synthetic revision exercises independent changes together.
It does not describe a named Ethereum fork.
-/

namespace Tests.Gas.Fork

open Omegyu Evm Evm.Gas

def rates : Repricing where
  cost byte old := if byte = 0x5f then 9 else if byte = 0x15 then 80 else old
  positive := by intros; split <;> first | omega | split <;> omega

def floor (t : Envelope) : Nat :=
  21000 + 10 * (t.data.data.toList.map (fun x => if x = 0 then 1 else 4)).sum

def revision : Evm.Fork :=
  let base := (Prague.restrict (· != 0x4a)).reprice rates
  let version := { base.version with
    system := { base.system with precompiles := 42 :: base.system.precompiles, depositPerByte := 17 }
    transactions := { base.fees with maxBlockGas := 30000000, floor, refundQuotient := 2, positive := by decide } }
  ⟨version, ⟨base.isa, base.rules.checked, base.rules.intrinsic, base.rules.intrinsic_eq⟩⟩

private def tx : Envelope := { sender := 21, to := some 22, gas := 100000 }

private def run (fork : Evm.Fork) (code : ByteArray) : Option Usage :=
  measure (simulate fork) tx {} (World.installCode {} 22 code)

theorem price :
    run .prague ⟨#[0x5f,0]⟩ = some { gasUsed := 21002, stack := 1, memory := 0 } ∧
    run revision ⟨#[0x5f,0]⟩ = some { gasUsed := 21009, stack := 1, memory := 0 } := by
  constructor <;> kernel_rfl

theorem nested :
    let caller := World.installCode {} 22 ⟨#[0x5f,0x5f,0x5f,0x5f,0x60,43,0x5a,0xfa,0]⟩
    measure (simulate revision) tx {} (caller.installCode 43 ⟨#[0x5f,0]⟩) =
      some { gasUsed := 23650, stack := 6, memory := 0 } := by
  intro caller
  kernel_rfl

theorem refund :
    run revision ⟨#[0x60,1,0x5f,0x55,0x5f,0x5f,0x55,0]⟩ =
      some { gasUsed := 23330, stack := 2, memory := 0, refund := 19900 } := by
  kernel_rfl

theorem activation :
    run .prague ⟨#[0x4a,0]⟩ = some { gasUsed := 21002, stack := 1, memory := 0 } ∧
    run revision ⟨#[0x4a,0]⟩ =
      some { gasUsed := 100000, stack := 0, memory := 0, success := false } := by
  constructor <;> kernel_rfl

theorem boundaries :
    let code : ByteArray := ⟨#[0x60,0x5b]⟩
    jumpdests code = #[false,false] ∧
    jumpdests code (Prague.restrict (· != 0x60)).isa.decode = #[false,true] := by
  constructor <;> kernel_rfl

theorem deposit :
    measure (simulate revision) { tx with to := none, data := ⟨#[0x60,1,0x60,0,0xf3]⟩ } {} {} =
      some { gasUsed := 53096, stack := 2, memory := 1 } := by
  kernel_rfl

private def admitted (fork : Evm.Fork) (limit : U256) : Bool :=
  (prepare tx {gasLimit := limit} {} fork).isOk

/-- The upper bound belongs to the selected header rules. The
transaction must also fit the gas limit of this particular block. -/
theorem block_limits :
    admitted .prague (2^63 - 1) = true ∧
    admitted .prague (2^63) = false ∧
    admitted .prague 99999 = false ∧
    admitted .prague 100000 = true ∧
    admitted revision 30000001 = false ∧
    admitted .prague 30000001 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

private def dataTx : Envelope := { tx with data := ⟨#[0,1,0,42]⟩ }

theorem admission :
    measure (simulate revision) { dataTx with gas := 21099 } {} {} = none ∧
    measure (simulate revision) { dataTx with gas := 21100 } {} {} =
      some { gasUsed := 21100, stack := 0, memory := 0, floorAdjustment := 60 } := by
  constructor <;> kernel_rfl

/-- GAS, MSTORE, RETURN. The remaining grant seen by GAS pays
intrinsic gas and the GAS opcode, independently of the final floor. -/
theorem remaining :
    let world := World.installCode {} 22 ⟨#[0x5a,0x60,0,0x52,0x60,32,0x60,0,0xf3]⟩
    (match transact (simulate revision) dataTx {} world with
     | .ok r => match r.answer.result with
       | .returned data .. => some (r.gasUsed, r.floorAdjustment, U256.ofBytes data)
       | _ => none
     | _ => none) = some (21100, 43, 78958) := by
  intro world
  kernel_rfl

theorem native :
    decide (42 ∈ (tx.warm {} {} 22 revision).accounts) = true ∧
    (match transact (simulate revision) { tx with to := some 42 } {} {} with
     | .error (.missing m) => some (m.target, m.gas)
     | _ => none) = some (42, 79000) := by
  constructor <;> kernel_rfl

end Tests.Gas.Fork
