import Omegyu.Evm.Prague.Semantics
import Omegyu.Evm.Prague.Law
import Omegyu.Evm.Law.Power
import Omegyu.Evm.Law.Bounds.Memory

/-!
# Agreement with the Prague frame equations

The proof ranges over every decoded operation, stack shape and child
response. The metered machine replaces the unmetered GAS value after
charging the instruction.
-/

namespace Omegyu.Evm.Prague.Semantics

private def actual (f : Frame) (op : Op) : Step :=
  Evm.step f Gas.limits (fun _ _ => op)

private theorem block_hash (b : Block) (n : U256) : b.hashAt n = ancestor b n := by
  simp only [Block.hashAt, ancestor]
  split <;> split <;> first | rfl | omega

private theorem divide (a b : U256) :
    (if b = 0#256 then 0#256 else a / b) = BitVec.ofNat 256 (a.toNat / b.toNat) := by
  split
  · subst b; simp
  · rw [← BitVec.toNat_udiv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem signed (a b : U256) :
    (if b = 0#256 then 0#256 else a.sdiv b) = BitVec.ofInt 256 (a.toInt.tdiv b.toInt) := by
  split
  · subst b; simp
  · rw [← BitVec.toInt_inj, BitVec.toInt_sdiv, BitVec.toInt_ofInt]

private theorem remainder (a b : U256) : a.srem b = BitVec.ofInt 256 (a.toInt.tmod b.toInt) := by
  rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]

private theorem plus (a b : U256) : a + b = BitVec.ofNat 256 (a.toNat + b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem minus (a b : U256) : a - b = BitVec.ofNat 256 (2^256 - b.toNat + a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]

private theorem product (a b : U256) : a * b = BitVec.ofNat 256 (a.toNat * b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]

/-- The unmetered machine's placeholder for GAS. -/
abbrev referenceGas : Nat := 1 <<< 62

local macro "decideStep" : tactic => `(tactic|
  (simp [actual, step, Op.kind, Frame.operate, Frame.advance, Op.takes, Op.size, Op.plan,
    operands?, Limits.perform, Gas.limits, Limits.allows, Limits.overflows, Op.move,
    effect, pop, one, two, push, modular, next, Account.dead, copy, viewBytes, write, fault,
    block_hash, divide, signed, remainder, plus, minus, product, BitVec.umod_def,
    BitVec.slt_eq_decide, BitVec.lt_def, Op.expMod_eq, jumpTo, referenceGas]
   all_goals first | rfl | rw [divide] | rw [signed] | rw [apply_ite (BitVec.ofNat 256)] <;> rfl | skip))

local macro "settleCreation " m:ident n:ident : tactic => `(tactic|
  (cases st : ($m).static <;> by_cases long : 49152 < ($n).toNat <;>
      simp [create, write, Effect.create, st, long, fault]
   generalize World.beginCreation _ _ _ _ = entry
   cases entry <;> congr 2 <;> funext status world <;> cases status
   all_goals first | rfl | (rename_i why; cases why <;> rfl) |
     (unfold Scene.afterCreate created; simp only; split <;> rfl)))

set_option maxHeartbeats 4000000 in
private theorem implementation (f : Frame) (op : Op) :
    actual f op = effect f referenceGas op := by
  rcases f with ⟨s, m, b, d, pc, xs⟩
  cases op
  case stop | address | origin | caller | callvalue | calldatasize
      | codesize | gasprice | returndatasize | coinbase | timestamp | number | prevrandao | gaslimit
      | chainid | selfbalance | basefee | blobbasefee | pc | msize | gas | jumpdest | push | invalid =>
    decideStep
  case iszero | not | balance | calldataload | extcodesize | extcodehash | blockhash
      | blobhash | pop | mload | sload | jump | tload | selfdestruct =>
    rcases xs with _ | ⟨a, xs⟩ <;> decideStep
  case add | mul | sub | div | sdiv | mod | smod | exp | signextend | lt | gt
      | slt | sgt | eq | and | or | xor | byte | shl | shr | sar | keccak256 | mstore | mstore8
      | jumpi | «return» | revert =>
    rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;> decideStep
  case addmod | mulmod | calldatacopy | codecopy =>
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;> decideStep
  case extcodecopy =>
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩ <;> decideStep
  case sstore | tstore =>
    rcases xs with _ | ⟨a, _ | ⟨v, xs⟩⟩ <;> cases st : m.static <;> decideStep
    all_goals simp [st] <;> rfl
  case returndatacopy =>
    rcases xs with _ | ⟨a, _ | ⟨o, _ | ⟨n, xs⟩⟩⟩ <;> decideStep
    by_cases above : s.returndata.size < o.toNat + n.toNat <;>
      simp [above] <;> rfl
  case mcopy =>
    rcases xs with _ | ⟨a, _ | ⟨o, _ | ⟨n, xs⟩⟩⟩ <;> decideStep
    by_cases empty : n = 0#256 <;> simp [empty] <;> rfl
  case dup n =>
    cases atIndex : xs[n.val]? <;> decideStep
    all_goals rw [atIndex]; rfl
  case swap n =>
    rcases xs with _ | ⟨top, tail⟩ <;> decideStep
    cases atIndex : tail[n.val]? <;> simp <;> rfl
  case log n =>
    rcases xs with _ | ⟨o, _ | ⟨len, xs⟩⟩ <;> decideStep
    all_goals simp [emit, pop, write]
    by_cases count : n.val ≤ xs.length <;> cases st : m.static <;> simp [count, next] <;> rfl
  case call =>
    rcases xs with _ | ⟨g, _ | ⟨to, _ | ⟨v, _ | ⟨i, _ | ⟨n, _ | ⟨o, _ | ⟨r, xs⟩⟩⟩⟩⟩⟩⟩ <;> decideStep
    by_cases refused : m.static = true ∧ ¬ v = 0#256
    · simp [message, pop, refused, fault]
    cases paid : s.world.transfer m.self (Address.ofWord to) v <;>
      simp [message, pop, Effect.call, Op.budget, next, refused, paid]
    · simp [Scene.resumed, Nat.add_comm 1] <;> rfl
    congr 2
    funext status world
    cases status <;> rfl
  case callcode =>
    rcases xs with _ | ⟨g, _ | ⟨to, _ | ⟨v, _ | ⟨i, _ | ⟨n, _ | ⟨o, _ | ⟨r, xs⟩⟩⟩⟩⟩⟩⟩ <;> decideStep
    by_cases short : (s.world.account m.self).balance.toNat < v.toNat <;>
      simp [message, pop, Effect.call, Op.budget, next, BitVec.lt_def, short]
    · simp [Scene.resumed, Nat.add_comm 1] <;> rfl
    congr 2
    funext status world
    cases status <;> rfl
  case staticcall | delegatecall =>
    rcases xs with _ | ⟨g, _ | ⟨to, _ | ⟨i, _ | ⟨n, _ | ⟨o, _ | ⟨r, xs⟩⟩⟩⟩⟩⟩ <;> decideStep
    simp only [message, pop, Effect.call]
    congr 2
    funext status world
    cases status <;> rfl
  case create =>
    rcases xs with _ | ⟨v, _ | ⟨i, _ | ⟨n, xs⟩⟩⟩ <;> decideStep
    settleCreation m n
  case create2 =>
    rcases xs with _ | ⟨v, _ | ⟨i, _ | ⟨n, _ | ⟨salt, xs⟩⟩⟩⟩ <;> decideStep
    settleCreation m n

/-- PUSH reads exactly its declared width, including zeroes for any
missing bytes at the end of code. Byte classification uses the table
whose encoding, width, arity and base price are checked by decoded. -/
def read (f : Frame) : Op :=
  Op.ofByte (byte f) fun n =>
    let code := f.msg.code
    U256.ofBytes ⟨((List.range' 0 n).map fun i =>
      if h : f.pc + 1 + i < code.size then code[f.pc + 1 + i] else 0).toArray⟩

theorem decode (f : Frame) : Gas.opcode f = read f := by
  unfold Gas.opcode read
  simp only [Gas.Instructions.prague, Op.decode, slicePadded_data, byte]

def instruction (f : Frame) : Step := effect f referenceGas (read f)

theorem agreement (f : Frame) : Evm.step f Gas.limits = instruction f :=
  (implementation f (Gas.opcode f)).trans (congrArg (effect f referenceGas) (decode f))

end Omegyu.Evm.Prague.Semantics
