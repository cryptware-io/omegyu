import Omegyu.Evm.Opcode

/-!
# Stack shuffles

Runs of `SWAPn` and `POP`: the words they keep and the order they keep them
in, and a run with the same effect that moves each kept word once.

A run's effect names each word by its depth before the run: the run
touches the words above some depth, drops some of them, and leaves the
others on top of the words it did not touch, in some order.  Two runs with
the same effect are interchangeable anywhere.

Two syntheses sort with the top as the only free hand: a kept word on top
is exchanged into the place it must take, and when no kept word on top is
out of place, the word that belongs at the first wrong place is brought
up.  They differ in when the dropped words go: late, every kept word moves
below all the dropped ones, popped at the end (on `SWAP1 POP` repeated `n`
times this gives `SWAPn` and `n` `POP`s); early, a dropped word on top is
popped at once.  The shorter is taken, and checked: a mistake costs bytes,
never correctness.
-/

namespace Omegyu.Compile.Assembly.Shuffle

open Omegyu.Evm (Op)

/-- What a run leaves: the number of words it touches from the top, and the
words it keeps on top, by their depths before it, the top first. -/
structure Effect where
  touched : Nat
  kept : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- Whether an instruction is a `SWAPn` or a `POP`. -/
def isShuffle : Op → Bool
  | .swap _ | .pop => true
  | _ => false

/-- Whether an instruction is a `SWAPn`. -/
def isSwap : Op → Bool
  | .swap _ => true
  | _ => false

/-- Extends the named words until at least so many are on top. -/
def reaching (wanted : Nat) (e : Effect) : Effect :=
  let missing := wanted - e.kept.length
  if missing = 0 then e
  else ⟨e.touched + missing, e.kept ++ List.range' e.touched missing⟩

/-- Exchanges the top word with the one `k` below it. -/
def exchange (k : Nat) (stack : List Nat) : List Nat :=
  match stack.splitAt k with
  | (top :: middle, deep :: rest) => deep :: middle ++ top :: rest
  | _ => stack

/-- Applies one instruction to an effect. -/
def step (e : Effect) : Op → Option Effect
  | .swap n =>
    let k := n.val + 1
    let r := reaching (k + 1) e
    some ⟨r.touched, exchange k r.kept⟩
  | .pop =>
    match reaching 1 e with
    | ⟨n, _ :: rest⟩ => some ⟨n, rest⟩
    | _ => none
  | _ => none

/-- The effect of a run of `SWAPn` and `POP`, or `none` if an instruction is
something else. -/
def effect (run : List Op) : Option Effect := run.foldlM step ⟨0, []⟩

/-- Whether two effects are the same on every stack. -/
def same (a b : Effect) : Bool :=
  let deepest := max a.touched b.touched
  let widened (e : Effect) := e.kept ++ List.range' e.touched (deepest - e.touched)
  widened a == widened b

/-- Cuts a run into maximal pieces that each touch at most so many words. -/
def pieces (limit : Nat) (run : List Op) : List (List Op) :=
  go (2 * run.length + 2) ⟨0, []⟩ [] run
where
  go (fuel : Nat) (e : Effect) (current : List Op) (rest : List Op) : List (List Op) :=
    match fuel, rest with
    | 0, _ => if current.isEmpty && rest.isEmpty then [] else [current.reverse ++ rest]
    | _, [] => if current.isEmpty then [] else [current.reverse]
    | fuel + 1, o :: more =>
      match step e o with
      | some e' =>
        if e'.touched ≤ limit then go fuel e' (o :: current) more
        else if current.isEmpty then [o] :: go fuel ⟨0, []⟩ [] more
        else current.reverse :: go fuel ⟨0, []⟩ [] (o :: more)
      | none =>
        if current.isEmpty then [o] :: go fuel ⟨0, []⟩ [] more
        else current.reverse :: go fuel ⟨0, []⟩ [] (o :: more)

/-- When a synthesis pops the words it drops. -/
inductive Popping where
  | late
  | early
  deriving DecidableEq

/-- The swaps and pops that turn a stack of words, the top first, into the
kept words of an effect, after the instructions `acc` holds in reverse. -/
def shuffle (timing : Popping) (target : Effect) : Nat → List Nat → List Op → Option (List Op)
  | 0, _, _ => none
  | fuel + 1, stack, acc =>
    let remaining := (stack.filter (!target.kept.contains ·)).length
    let swapped (k : Nat) : Option (List Op) :=
      if h : 1 ≤ k ∧ k ≤ 16 then
        shuffle timing target fuel (exchange k stack) (.swap ⟨k - 1, by omega⟩ :: acc)
      else none
    let settle : Option (List Op) :=
      let wanted := List.replicate remaining none ++ target.kept.map some
      let wrong : Nat × Option Nat × Nat → Bool
        | (_, none, s) => target.kept.contains s
        | (_, some k, s) => s != k
      match ((List.range wanted.length).zip (wanted.zip stack)).find?
          fun (p, w, s) => wrong (p, w, s) with
      | some (p, none, _) => swapped p
      | some (_, some w, _) => (stack.idxOf? w).bind swapped
      | none => some (acc.reverse ++ List.replicate remaining .pop)
    match stack with
    | top :: rest =>
      if timing == .early && !target.kept.contains top then
        shuffle timing target fuel rest (.pop :: acc)
      else match target.kept.idxOf? top with
        | some i => if remaining + i != 0 then swapped (remaining + i) else settle
        | none => settle
    | [] => settle

/-- The shortest of the two syntheses of an effect that have it, or `none`
when a word lies deeper than a swap reaches. -/
def synthesis (target : Effect) : Option (List Op) :=
  if target.touched > 17 then none
  else
    let build (timing : Popping) :=
      shuffle timing target (2 * target.touched + 2) (List.range target.touched) []
    let valid (run : List Op) := (effect run).any (same target)
    match ([build .late, build .early].filterMap id).filter valid with
    | [] => none
    | run :: runs => some (runs.foldl (fun a b => if b.length < a.length then b else a) run)

/-- A shorter run with the same effect as a run of `SWAPn` and `POP`, or
`none` when no piece of it gets shorter.  Every run with an effect has as
many `POP`s, one per dropped word, so only its swaps can go: a piece with
one swap loses it when its pops alone have the same effect, and a piece
with more is synthesised. -/
def shorten (run : List Op) : Option (List Op) :=
  let cut := pieces 17 run
  let best (piece : List Op) : List Op :=
    match (piece.filter isSwap).length with
    | 0 => piece
    | 1 =>
      let pops := piece.filter (!isSwap ·)
      match effect piece, effect pops with
      | some a, some b => if same a b then pops else piece
      | _, _ => piece
    | _ =>
      match (effect piece).bind synthesis with
      | some shorter => if shorter.length < piece.length then shorter else piece
      | none => piece
  let chosen := cut.map best
  if (chosen.zip cut).any (fun (a, b) => a != b) then some chosen.flatten else none

end Omegyu.Compile.Assembly.Shuffle
