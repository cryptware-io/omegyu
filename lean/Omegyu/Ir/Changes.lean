import Std.Data.ExtTreeMap
import Omegyu.Data.Word

/-!
# Finite storage changes

IR storage is an arbitrary function. Concrete calls also need a finite
world. Record only the bits that differ from the last snapshot, separately
for each region. An update toggles the difference between old and new.
Intermediate values cancel even for a write that restores the original.
-/

namespace Omegyu.Ir

abbrev Changes := Std.ExtTreeMap U256 { d : U256 // d ≠ 0 }

namespace Changes

def bits : Option { d : U256 // d ≠ 0 } → U256
  | none => 0
  | some d => d.val

def nonzero (d : U256) : Option { d : U256 // d ≠ 0 } :=
  if h : d = 0 then none else some ⟨d, h⟩

def delta (p : Changes) (k : U256) : U256 := bits p[k]?

def record (p : Changes) (k old new : U256) : Changes :=
  p.alter k fun d => nonzero (bits d ^^^ old ^^^ new)

/-- The baseline reads are those of the original snapshot. -/
def applyTo {α : Type} (p : Changes) (load : α → U256 → U256)
    (store : α → U256 → U256 → α) (base : α) : α :=
  p.toList.foldr (fun (k, d) s => store s k (load base k ^^^ d.val)) base

end Changes
end Omegyu.Ir
