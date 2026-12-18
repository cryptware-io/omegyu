import Omegyu.Evm.Fork.Activation
import Omegyu.Evm.Fork.Reprice

/-!
# Certified compiler targets

The emitter and assembly proofs use a common instruction semantics.
A target justifies that semantics where it allows the compiler to emit
code. The condition includes any appended immutable or constructor data.
-/

namespace Omegyu.Compile

open Evm

def CompatibleAt (fork : Fork) (bytes : ByteArray) (pc : Nat) : Prop :=
  ∀ (f : Frame) (rest : ByteArray), f.msg.code = bytes ++ rest → f.pc = pc →
    fork.isa.decode f.msg.code f.pc = Op.decode f.msg.code f.pc ∧
    ∀ limits, step f limits fork.isa.decode fork.isa.plan = step f limits

structure Target where
  fork : Fork
  permits : ByteArray → Nat → Bool
  sound : ∀ bytes pc, permits bytes pc → CompatibleAt fork bytes pc

namespace Target

abbrev prague : Target where
  fork := .prague
  permits _ _ := true
  sound _ _ _ _ _ _ _ := ⟨rfl, fun _ => rfl⟩

/-- Reuse the compiler proof across changes to charges or system
rules that keep the decoder and effect planner. -/
def retarget (t : Target) (fork : Fork) (decode : fork.isa.decode = t.fork.isa.decode)
    (plan : fork.isa.plan = t.fork.isa.plan) : Target where
  fork := fork
  permits := t.permits
  sound bytes pc valid := by
    unfold CompatibleAt
    rw [decode, plan]
    exact t.sound bytes pc valid

def reprice (t : Target) (rates : Repricing) : Target :=
  t.retarget (t.fork.reprice rates) rfl rfl

def restrict (enabled : UInt8 → Bool) : Target where
  fork := Prague.restrict enabled
  permits bytes pc := if h : pc < bytes.size then enabled bytes[pc] else false
  sound bytes pc valid := by
    split at valid
    · rename_i inside
      intro f rest loaded position
      have eq : (Prague.restrict enabled).isa.decode f.msg.code f.pc = Op.decode f.msg.code f.pc := by
        rw [loaded, position]
        simp [Prague.restrict, Fork.isa, ByteArray.getElem_append_left inside, valid]
      refine ⟨eq, ?_⟩
      intro limits
      unfold step
      rw [eq]
      rfl
    · contradiction

end Target
end Omegyu.Compile
