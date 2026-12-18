import Omegyu.Std.Storage.Packing.Choice
import Omegyu.Std.Storage.Packing.Vector
import Omegyu.Std.Storage.Packing.Image

/-!
# Default value layouts

Keep the public type for computing, calldata and return values. Derive
the physical storage format by structural recursion. A dynamic component
retains the existing typed storage codec and the surrounding record still
packs its scalars. Wide integers already occupy complete words.
-/

namespace Omegyu.Std.Packing

mutual
def layout : (τ : Ty) → Format τ
  | .uint n => .uint n
  | .int n => .int n
  | .address => .address
  | .bool => .bool
  | .tuple ts ns => (layouts ts).tuple ns
  | .sum ts ns l => (layouts ts).sum ns l
  | .vector t n pos => if h : n ≤ 2 ^ 256 then (layout t).vector n pos h else .direct _
  | .fixed n => .fixed n
  | .bytes => .direct .bytes
  | .string => .direct .string
  | .array t => .direct (.array t)
  | .wide n => .direct (.wide n)

def layouts : (ts : List Ty) → Fields ts
  | [] => .nil
  | t :: ts => .cons (layout t) (layouts ts)
end

def scalarWidth : Ty → Option (Fin 257)
  | .uint n | .int n => some n
  | .bool => some 1
  | .fixed n => some (Ty.fixedBits n)
  | .address => some 160
  | _ => none

mutual
/-- If the first nonempty leaf cannot use the current word, the whole
member can be accessed independently from the next word. -/
def firstWidth : Ty → Fin 257
  | .tuple ts _ => firstOf ts
  | .sum ts _ _ =>
    if ts.length ≤ 1 then firstOf ts
    else if h : tagWidth ts.length < 257 then ⟨_, h⟩ else 0
  | .vector t n _ => if n ≤ 2 ^ 256 then firstWidth t else 0
  | t => (scalarWidth t).getD 0

def firstOf : List Ty → Fin 257
  | [] => 0
  | t :: ts => let w := firstWidth t; if w = 0 then firstOf ts else w
end

end Omegyu.Std.Packing
