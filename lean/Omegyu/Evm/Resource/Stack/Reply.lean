import Omegyu.Evm.Resource.Stack.Replay

/-!
# Conditional prices for replies and memory requests

The same fold accepts two measures in words. One bounds return buffers.
The other bounds the memory requests and copy or hash widths reached
in the frame. The child bill is independent of either measure.
Reducing the copy rate from three gas to two broke `workspace_priced`.
The control passed.
-/

namespace Omegyu.Evm.Gas

/-- Given a word limit `r`, work is bounded by `fixed + rate * r`.
Memory reaches at most `max memory (offset + r)` words. Its price is paid
once. The caller's stack is independent of reply length. -/
structure ReplyCost where
  fixed : Nat := 0
  rate : Nat := 0
  memory : Nat := 0
  offset : Nat := 0
  stack : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace ReplyCost

def eval (a : ReplyCost) (r : Nat) : Estimate :=
  { work := a.fixed + a.rate * r, memory := max a.memory (a.offset + r)
    stack := a.stack, calls := none, invokes := true }

def seq (a b : ReplyCost) : ReplyCost :=
  ⟨a.fixed + b.fixed, a.rate + b.rate, max a.memory b.memory, max a.offset b.offset,
    max a.stack b.stack⟩

def join (a b : ReplyCost) : ReplyCost :=
  ⟨max a.fixed b.fixed, max a.rate b.rate, max a.memory b.memory, max a.offset b.offset,
    max a.stack b.stack⟩

theorem eval_seq (a b : ReplyCost) (r : Nat) :
    (a.seq b).eval r = (a.eval r).seq (b.eval r) := by
  simp only [eval, seq, Estimate.seq, Nat.add_mul, Option.bind_none, Bool.true_or,
    Estimate.mk.injEq]
  refine ⟨?_, trivial, ?_, trivial, trivial⟩ <;> omega

private theorem weaken {a b : ReplyCost} {r initial d : Nat} {xs : History} {bad : Bool}
    (covers : (a.eval r).Covers initial d xs bad)
    (base : a.fixed ≤ b.fixed) (rate : a.rate ≤ b.rate) (floor : a.memory ≤ b.memory)
    (start : a.offset ≤ b.offset) (height : a.stack ≤ b.stack) :
    (b.eval r).Covers initial d xs bad := by
  have space : max initial (a.eval r).memory ≤ max initial (b.eval r).memory := by
    simp only [eval]; omega
  refine ⟨Nat.le_trans covers.debit (Nat.add_le_add
    (Nat.add_le_add base (Nat.mul_le_mul_right r rate)) (Memory.monotone space)), ?_, ?_⟩
  · intro k h; contradiction
  · exact fun e mem => ⟨Nat.le_trans (covers.peak e mem).1 height,
      Nat.le_trans (covers.peak e mem).2 space⟩

end ReplyCost

namespace Stack

open Prague

variable {oracle : Oracle} {image : Image} {replies : Replies oracle} {s : Tracked}
  {w : World} {d g r : Nat} {j : Journal} {f : Frame} {a : Estimate}

/-- Only the size operand may depend on the current reply. Other
operands retain their ordinary upper bounds. -/
private def scaled (s : Tracked) (a : Estimate) (i fixed rate : Nat) : ReplyCost :=
  match get s.values i with
  | .reply _ => { fixed, rate, offset := words (s.upper 0), stack := a.stack }
  | _ => { fixed := a.work, memory := a.memory, stack := a.stack }

def replyPrice (image : Image) (s : Tracked) (a : Estimate) : ReplyCost :=
  let op := image.read s.pc
  match op with
  | .calldatacopy | .codecopy | .returndatacopy => scaled s a 2 3 3
  | .«return» | .revert => scaled s a 1 0 0
  | _ => { fixed := a.work, memory := a.memory, stack := a.stack }

/-- A word bound on the reply buffer or on the caller's requested memory
and variable-width operations. Both include requests on failing paths. -/
inductive Measure where
  | replies
  | workspace
  deriving Repr, DecidableEq

private def width (op : Op) (xs : List U256) : Nat :=
  match op with
  | .calldatacopy | .codecopy | .returndatacopy | .mcopy => words (word xs 2).toNat
  | .keccak256 => words (word xs 1).toNat
  | _ => 0

def Measure.observe (v : Measure) (f : Frame) : Nat :=
  match v with
  | .replies => words f.returndata.size
  | .workspace => max (Fork.prague.spec.memory f) (width (opcode f) f.stack)

private def variableWidth (s : Tracked) (a : Estimate) (i fixed rate : Nat) : ReplyCost :=
  match get s.values i with
  | .const _ => { fixed := a.work, stack := a.stack }
  | _ => { fixed, rate, stack := a.stack }

private def workspacePrice (op : Op) (s : Tracked) (a : Estimate) : ReplyCost :=
  match op with
  | .calldatacopy | .codecopy | .returndatacopy | .mcopy => variableWidth s a 2 3 3
  | .keccak256 => variableWidth s a 1 30 6
  | _ => { fixed := a.work, stack := a.stack }

def Measure.price (v : Measure) (image : Image) (s : Tracked) (a : Estimate) : ReplyCost :=
  match v with
  | .replies => replyPrice image s a
  | .workspace => workspacePrice (image.read s.pc) s a

def Measure.algebra (v : Measure) (image : Image) : Analysis.Algebra Tracked ReplyCost where
  empty := {}
  join := ReplyCost.join
  prepend s _ a := (v.price image s a).seq

def Measure.analyze (v : Measure) (image : Image) (replies : Replies oracle)
    (fuel : Nat) (s : Tracked) : Option ReplyCost :=
  (checked image replies).fold (v.algebra image) fuel s

abbrev replyAlgebra := Measure.algebra .replies

abbrev byReply (image : Image) (replies : Replies oracle) := Measure.analyze .replies image replies

private theorem constant (h : Priced oracle w j f a) (r : Nat) :
    Priced oracle w j f ((ReplyCost.mk a.work 0 a.memory 0 a.stack).eval r) := by
  refine ⟨⟨h.stack, h.ready, h.valid, Nat.le_trans h.memory
    (by simp only [ReplyCost.eval]; omega), ?_⟩, ?_⟩
  · simpa [ReplyCost.eval] using h.work
  · intro _ _ _ _ _ _ _ _ _ _ _ _ eq; contradiction

private def ceiling (s : Tracked) (i r j : Nat) : Nat :=
  if i = j then 32 * r else s.upper j

private theorem recost {op : Op} {i fixed rate : Nat} (h : Priced oracle w j f a)
    (rel : Related f.returndata.size s.values f.stack) (found : opcode f = op)
    (bound : words f.returndata.size ≤ r)
    (work : (Upper.estimate op a.stack (ceiling s i r)).work ≤ fixed + rate * r)
    (space : (Upper.estimate op a.stack (ceiling s i r)).memory ≤ words (s.upper 0) + r) :
    Priced oracle w j f ((scaled s a i fixed rate).eval r) := by
  unfold scaled
  split
  · rename_i _ eq
    have upper : ∀ k, (word f.stack k).toNat ≤ ceiling s i r k := by
      intro k
      have hx := rel.words k
      unfold ceiling
      split
      · rename_i same
        subst k
        rw [eq] at hx
        have small := hx.1
        unfold words at bound
        omega
      · exact hx.upper
    have ready : op.takes ≤ f.stack.length := by
      rw [← found]
      exact (Fork.prague.arguments f).mpr h.ready
    have price := Upper.priced found h.stack upper ready h.valid (w := w) (j := j)
    refine ⟨⟨h.stack, h.ready, h.valid,
      Nat.le_trans price.memory (by simp only [ReplyCost.eval]; omega),
      Nat.le_trans price.work (Nat.add_le_add_right work _)⟩, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ eq; contradiction
  · exact constant h _

private theorem priced {next : List Tracked}
    (rep : (checked image replies).holds s w d j f)
    (ok : (checked image replies).inspect s = some (a, next))
    (h : Priced oracle w j f a) (bound : words f.returndata.size ≤ r) :
    Priced oracle w j f ((replyPrice image s a).eval r) := by
  have decode : opcode f = image.read s.pc := by
    simp only [checked] at ok
    split at ok <;> try contradiction
    rename_i valid
    simp only [replayable, Bool.and_eq_true, decide_eq_true_eq] at valid
    change Op.decode f.msg.code f.pc = _
    rw [rep.1.pc]
    exact rep.1.code.decode _ valid.1.1
  unfold replyPrice
  dsimp only
  split
  all_goals try exact constant h _
  all_goals
    rename_i op
    refine recost h rep.1.stack (decode.trans op) bound ?_ ?_
    · first | change 3 * (1 + words (32 * r)) ≤ 3 + 3 * r | change 0 ≤ 0 + 0 * r
      first | exact Nat.zero_le _ | (unfold words; omega)
    · change words (Upper.region (s.upper 0) (32 * r)) ≤ _
      unfold Upper.region words
      split <;> omega

private theorem workspace_priced {op : Op} (found : opcode f = op)
    (h : Priced oracle w j f a) (bound : Measure.workspace.observe f ≤ r) :
    Priced oracle w j f ((workspacePrice op s a).eval r) := by
  have mem := (Nat.max_le.mp bound).1
  have size : width op f.stack ≤ r := found ▸ (Nat.max_le.mp bound).2
  have ready : op.takes ≤ f.stack.length := by
    rw [← found]
    exact (Fork.prague.arguments f).mpr h.ready
  have work := (Upper.priced found h.stack (u := fun i => (word f.stack i).toNat)
    (fun _ => Nat.le_refl _) ready h.valid (w := w) (j := j)).work
  have fixed : Priced oracle w j f ((ReplyCost.mk a.work 0 0 0 a.stack).eval r) := by
    refine ⟨⟨h.stack, h.ready, h.valid, ?_, ?_⟩, ?_⟩
    · simp only [ReplyCost.eval]; omega
    · simpa [ReplyCost.eval] using h.work
    · intro _ _ _ _ _ _ _ _ _ _ _ _ eq; contradiction
  unfold workspacePrice
  split
  all_goals try exact fixed
  all_goals
    unfold variableWidth
    split
    · exact fixed
    · refine ⟨⟨h.stack, h.ready, h.valid, ?_, Nat.le_trans work ?_⟩, ?_⟩
      · simp only [ReplyCost.eval]; omega
      · apply Nat.add_le_add_right
        first
        | change 3 * (1 + words (word f.stack 2).toNat) ≤ 3 + 3 * r
          change words (word f.stack 2).toNat ≤ r at size
          omega
        | change 30 + 6 * words (word f.stack 1).toNat ≤ 30 + 6 * r
          change words (word f.stack 1).toNat ≤ r at size
          omega
      · intro _ _ _ _ _ _ _ _ _ _ _ _ eq; contradiction

private theorem Measure.priced (v : Measure) {next : List Tracked}
    (rep : (checked image replies).holds s w d j f)
    (ok : (checked image replies).inspect s = some (a, next))
    (h : Priced oracle w j f a) (bound : v.observe f ≤ r) :
    Priced oracle w j f ((v.price image s a).eval r) := by
  cases v with
  | replies => exact Stack.priced rep ok h bound
  | workspace =>
    apply workspace_priced _ h bound
    simp only [checked] at ok
    split at ok <;> try contradiction
    rename_i valid
    simp only [replayable, Bool.and_eq_true, decide_eq_true_eq] at valid
    change Op.decode f.msg.code f.pc = _
    rw [rep.1.pc]
    exact rep.1.code.decode _ valid.1.1

variable {v : Measure}

private theorem member {solve : Tracked → Option ReplyCost} {states : List Tracked}
    {result : ReplyCost} {xs : History} {before : Nat} {bad : Bool}
    (ok : ∀ {b}, solve s = some b → (b.eval r).Covers before d xs bad)
    (all : (v.algebra image).collect solve states = some result) (mem : s ∈ states) :
    (result.eval r).Covers before d xs bad := by
  induction states generalizing result with
  | nil => contradiction
  | cons first rest ih =>
    obtain ⟨l, head, suffix⟩ := Option.bind_eq_some_iff.mp all
    obtain ⟨u, tail, eq⟩ := Option.bind_eq_some_iff.mp suffix
    cases eq
    rcases List.mem_cons.mp mem with rfl | later
    · exact ReplyCost.weaken (ok head) (Nat.le_max_left ..) (Nat.le_max_left ..)
        (Nat.le_max_left ..) (Nat.le_max_left ..) (Nat.le_max_left ..)
    · exact ReplyCost.weaken (ih tail later) (Nat.le_max_right ..) (Nat.le_max_right ..)
        (Nat.le_max_right ..) (Nat.le_max_right ..) (Nat.le_max_right ..)

variable {initial : Nat} {journal : Journal} {root : Frame} {result : ReplyCost}

/-- Bound the chosen observation at each reached instruction. Include
the final request even when the instruction runs out of gas. -/
def Measure.Limit (v : Measure) (oracle : Oracle) (w : World) (d initial : Nat)
    (journal : Journal) (root : Frame) (r : Nat) : Prop :=
  ∀ {g j f budget}, Replay.Visit @oracle w d initial journal root g j f budget →
    v.observe f ≤ r

abbrev ReplyLimit := Measure.Limit .replies

private theorem visits {fuel : Nat} {budget : Option Nat}
    (limit : v.Limit oracle w d initial journal root r)
    (rep : (checked image replies).holds s w d j f)
    (found : v.analyze image replies fuel s = some result)
    (here : Replay.Visit @oracle w d initial journal root g j f budget)
    {h : Height f} {out : Answer g (active f)}
    (done : run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out) :
    (result.eval r).Covers (active f) d out.ledger.events (Fork.failed out.result) := by
  induction fuel generalizing s g j f budget result with
  | zero => contradiction
  | succ n ih =>
    rw [Measure.analyze, Analysis.fold] at found
    obtain ⟨⟨a, next⟩, chosen, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, all, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_, price, follow⟩ := (checked image replies).sound rep h chosen
    have stepPrice := v.priced rep chosen price (limit here)
    have cont {j' t k b} (reach : Follows oracle w d j f j' t)
        (visit : Replay.Visit @oracle w d initial journal root k j' t b) :
        PartitionedAt oracle w d j' t k (fun _ => some (tail.eval r)) := by
      intro room value ran
      obtain ⟨x, mem, nextState⟩ := follow reach
      exact ⟨_, rfl, member (fun solved => ih nextState solved visit ran) all mem⟩
    have call := (checked_local (replies := replies) (image := image) rep chosen).2
    obtain ⟨b, hit, covered⟩ := stepPrice.partitionAt
      (cost := fun _ => some (tail.eval r)) ⟨_, rfl⟩ (fun _ _ => ⟨_, rfl⟩)
      (fun adm after access => cont (.next after access _) (here.next adm after access))
      (fun adm after access settled => cont (.call after access _ settled)
        (here.call ⟨adm, after, (call _ after).2, _, access, _, settled⟩)) done
    cases hit
    change (ReplyCost.eval (ReplyCost.seq _ tail) r).Covers _ _ _ _
    rw [ReplyCost.eval_seq]
    exact covered

/-- The same coefficients apply to every word limit. The actual child
bill is charged separately by `Estimate.Covers.holds`. -/
theorem Measure.sound (v : Measure) {fuel : Nat} (rep : (checked image replies).holds s w d j f)
    (found : v.analyze image replies fuel s = some result)
    (limit : v.Limit oracle w d g j f r)
    {h : Height f} {out : Answer g (active f)}
    (done : run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out) :
    (result.eval r).Covers (active f) d out.ledger.events (Fork.failed out.result) :=
  visits limit rep found .start done

theorem byReply_sound {fuel : Nat} (rep : (checked image replies).holds s w d j f)
    (found : byReply image replies fuel s = some result)
    (limit : ReplyLimit oracle w d g j f r)
    {h : Height f} {out : Answer g (active f)}
    (done : run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out) :
    (result.eval r).Covers (active f) d out.ledger.events (Fork.failed out.result) :=
  Measure.sound .replies rep found limit done

end Stack
end Omegyu.Evm.Gas
