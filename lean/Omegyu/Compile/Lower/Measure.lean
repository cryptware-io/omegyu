import Omegyu.Compile.Codec

/-!
# Measuring dynamic outputs

If the type alone cannot bound the output, count its bytes before
writing. The cursor starts at the output address. It advances once for
each occurrence of a value, even if several leaves share a pointer.
Only the cursor is threaded through loops. No memory is written.
-/

namespace Omegyu

mutual
/-- Upper bound on the number of ABI tail words of a represented value.
An array can repeat a pointer, so count the whole tail at every use. -/
def Ty.tailBound : Ty → Nat
  | .string | .bytes => 2 ^ 59 - 1
  | .array a =>
    if a.dynamic then 1 + (2 ^ 59 - 2) * (1 + a.tailBound) else 2 ^ 59 - 1
  | .vector a n _ => if a.dynamic then n * (1 + a.tailBound) else 0
  | .tuple τs _ => if Values.dynamic τs then Values.headSize τs + Values.tailBound τs else 0
  | .sum τs _ _ =>
    if Values.dynamic τs then 1 + Values.headSize τs + Values.tailBound τs else 0
  | _ => 0

/-- Total ABI tail bound for the members of a tuple. -/
def Values.tailBound : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.tailBound + Values.tailBound τs
end

/-- Space for a serialization above the heap, including the mapping
slot when present. Static inputs use scratch memory. -/
def Ty.hashFits (τ : Ty) (extra : Nat) : Bool :=
  !τ.dynamic || decide (2 ^ 64 + 32 * (τ.tailBound + extra) ≤ 2 ^ 256)

/-- A sufficient bound for encoding above any heap below 2^64. Static
data uses scratch. A selector, if present, occupies a separate word. -/
def Values.encodable (τs : List Ty) (header : Nat) : Bool :=
  !Values.dynamic τs ||
    decide (2 ^ 64 + 32 * header + 32 * (Values.headSize τs + Values.tailBound τs) ≤ 2 ^ 256)

namespace Compile.Codec

/-- A dynamic ABI component has an offset. Only an indexed event
argument omits the lengths of its arrays and strings. -/
inductive Format where
  | abi
  | key
  | topic

def Format.offset : Format → Bool → Nat
  | .abi, true => 1
  | _, _ => 0

def Format.header : Format → Nat
  | .abi => 2
  | .key => 1
  | .topic => 0

abbrev Cursor := Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code

/-- The incoming address and one memory buffer each fit a word.
Check the new address before any further addition. -/
def advance (bytes : Ir.Expr) : Cursor := fun at_ use => do
  let rest ← named (sum at_ bytes) use
  return .branch (overruns at_ bytes) (.limit .encoding at_ bytes) rest

def advanceWords (n : Nat) : Cursor := fun at_ use =>
  if n = 0 then use at_
  else if 32 * n ≤ heapLimit then advance (lit (32 * n)) at_ use
  else pure (.limit (.minimum (32 * n)) (lit 0) (lit 0))

/-- Load a byte length or element count once for this component. -/
def measureBuffer (what : String) (body : Ir.Expr → Ir.Expr → Cursor)
    (ws : List Ir.Expr) : Cursor := fun at_ use => do
  let p ← oneWord what ws
  let n ← freshVar
  return .mload n p (← body p (.var n) at_ use)

abbrev Measure := List Ir.Expr → Cursor

/-- Add the size of each dynamic element. Static elements take a
fixed number of words even when the count itself is dynamic. -/
def measureArray (fmt : Format) (a : Ty) (elem : Measure) (p n : Ir.Expr) : Cursor :=
  if a.dynamic then fun at_ use =>
    advanceWords fmt.header at_ fun start =>
      repeated n [start]
        (fun i state continue_ => do
          let cursor ← oneWord "a cursor" state
          loadAt (itemAt p i a.size) a.size fun ws =>
            elem ws cursor fun next => continue_ [next])
        fun state => do use (← oneWord "a cursor" state)
  else advance (plus (times n (32 * a.size)) (32 * fmt.header))

mutual
/-- Count the component including its head in its parent. -/
def measure (fmt : Format) : Ty → Measure
  | .bytes | .string => measureBuffer "a byte string" fun _ n =>
      advance (plus (ceil32 n) (32 * fmt.header))
  | .array a => measureBuffer "an array" (measureArray fmt a (measure fmt a))
  | .tuple ts _ => fun ws at_ use =>
    advanceWords (fmt.offset (Values.dynamic ts)) at_ fun start =>
      measureMembers fmt ts ws start use
  | .sum ts _ _ => fun ws at_ use =>
    advanceWords (fmt.offset (Values.dynamic ts) + 1) at_ fun start =>
      measureMembers fmt ts (ws.drop 1) start use
  | .vector a n _ => fun ws at_ use =>
    if a.dynamic then
      advanceWords (fmt.offset true) at_ fun start =>
        eachOut (fun _ => measure fmt a) a.size 0 n ws start use
    else advanceWords (n * a.size) at_ use
  | τ => fun _ => advanceWords τ.size

def measureMembers (fmt : Format) : List Ty → Measure
  | [] => fun _ at_ use => use at_
  | τ :: ts => fun ws at_ use =>
    measure fmt τ (ws.take τ.size) at_ fun next =>
      measureMembers fmt ts (ws.drop τ.size) next use
end


/-- Use the static bound when available. Otherwise include any selector
or slot and measure the actual value from the current heap. -/
def checkOutput (bounded : Bool) (base : Ir.Expr) (extra : Nat) (count : Cursor)
    (k : LowerM Ir.Code) : LowerM Ir.Code :=
  if bounded then k
  else advanceWords extra base fun start => count start fun _ => k
end Compile.Codec

end Omegyu
