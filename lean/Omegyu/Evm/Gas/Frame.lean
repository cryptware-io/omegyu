import Omegyu.Evm.Gas.Call

/-!
# Executing frames under a certified hardfork

The budget decreases on every continuation and on entry to every
child. An instruction first checks its operands and pays for all
memory expansion. Only then can the shared machine perform the effect.
-/

namespace Omegyu.Evm.Gas

variable {fork : Fork} {f t : Frame} {w : World} {j : Journal} {g : Nat}

/-- GAS observes the residual after paying for itself. All other
instructions leave the shared machine's successor unchanged. -/
def observe (op : Op) (gas : Nat) (t : Frame) : Frame :=
  if op = .gas then { t with stack := t.stack.set 0 (BitVec.ofNat 256 gas) } else t

theorem observe_height (h : Height t) (op : Op) (gas : Nat) : Height (observe op gas t) := by
  unfold observe Height
  split <;> simpa using h

theorem observe_active (op : Op) (gas : Nat) (t : Frame) : active (observe op gas t) = active t := by
  unfold observe
  split <;> rfl

def abort (g depth : Nat) (h : Height f) (why : Failure) : Answer g (active f) :=
  ⟨0, .failed why, .record depth f.pc f.stack.length g h (Nat.le_add_right _ _)
    (Nat.add_zero _) (.empty 0 (active f))⟩

structure Paid (g : Nat) (w : World) (j : Journal) (f : Frame) (fork : Fork := .prague)
    extends Quote w j f fork.isa where
  height : Height f
  affordable : toQuote.required ≤ g

/-- Just the information needed to bill a predecessor. Retaining a paid
frame here would keep every intermediate world and memory image alive. -/
structure Charge (gas start after size : Nat) where
  depth : Nat
  pc : Nat
  stack : Nat
  cost : Nat
  height : stack ≤ 1024
  covered : Memory.price size ≤ Memory.price start + cost
  balance : cost + after = gas

def Charge.apply (c : Charge gas startMem after size) (rest : Answer after size) :
    Answer gas startMem :=
  ⟨_, rest.result, .record c.depth c.pc c.stack c.cost c.height c.covered c.balance rest.ledger⟩

namespace Paid

variable (p : Paid g w j f fork)
include p

theorem enough : p.own ≤ g := by
  have h := (p.within p.affordable).1
  unfold Quote.upfront at h
  omega

def stop (depth : Nat) (out : Exit (g - p.own)) : Answer g (active f) :=
  ⟨_, out, .record depth f.pc f.stack.length p.own p.height
    (by have := p.expansion.paid; unfold active Quote.own; omega)
    (Nat.add_sub_of_le p.enough) (.empty _ p.expansion.size)⟩

def halt (depth : Nat) (out : Outcome) : Answer g (active f) :=
  match p.terms.action with
  | .destroy target =>
    if f.msg.static then abort g depth p.height (.instruction .staticWrite)
    else
      let (world, journal) := destroy f.world p.terms.journal f.msg.self target fork
      p.stop depth (.returned .empty world journal)
  | _ =>
    match out with
    | .failed fault => abort g depth p.height (.instruction fault)
    | .returned bytes => p.stop depth (.returned bytes f.world p.terms.journal)
    | .reverted bytes => p.stop depth (.reverted bytes)

/-- Add the current instruction to a continuation after its child
has settled. The memory equality comes from the actual successor. -/
def charge {after n : Nat} (depth : Nat) (balance : p.own + after = g)
    (size : Memory.price (active f) + p.expansion.gas = Memory.price n) :
    Charge g (active f) after n :=
  ⟨depth, f.pc, f.stack.length, p.own, p.height, by unfold Quote.own; omega, balance⟩

end Paid

/-- The evaluator recurs exclusively on a smaller gas budget. An
unresolved native call propagates out of the entire computation. -/
abbrev Smaller (g : Nat) :=
  (remaining : Nat) → remaining < g → (depth : Nat) → Journal →
    (f : Frame) → Height f → Except Missing (Answer remaining (active f))

theorem entry_empty (b : Block) (msg : Message) (world : World) (decode : Decoder := Op.decode) :
    active (Frame.enter b msg world decode) = 0 := by
  simp [active, Frame.enter, words]

def start (run : Smaller g) {gas : Nat} (less : gas < g) (r : Request gas fork) :
    Except Missing (Answer gas 0) :=
  if r.msg.code.size = 0 then
    .ok ⟨gas, .returned .empty r.world r.journal, .empty gas 0⟩
  else
    entry_empty r.block r.msg r.world fork.isa.decode ▸
      run gas less r.depth r.journal (.enter r.block r.msg r.world fork.isa.decode) (Nat.zero_le _)

/-- Obtain the execution before a possible creation deposit. The
oracle can supply it or leave ordinary code for local execution. -/
def resolve (oracle : Oracle fork) (run : Smaller g) {gas : Nat} (less : gas < g)
    (r : Request gas fork) : Except Missing (Answer gas 0) := do
  match oracle r with
  | some reply => return reply.answer (r.msg.codeAddress.getD r.msg.self)
  | none =>
    if r.native then
      throw ⟨r.msg.codeAddress.getD r.msg.self, gas, r.msg.data⟩
    start run less r

/-- The successor is entered only with a smaller gas budget. A child
has already settled when the parent resumes. -/
inductive Move (gas size : Nat) where
  | halt (answer : Answer gas size)
  | next (after : Nat) (less : after < gas) (journal : Journal) (frame : Frame)
      (height : Height frame) (bill : Answer after (active frame) → Answer gas size)

def Charge.joinChild {start held grant unused size : Nat}
    (c : Charge g start (held + grant) size) (entry : Admission) (child : Ledger grant unused 0)
    (rest : Answer (held + unused) size) : Answer g start :=
  c.apply ⟨rest.left, rest.result, child.child entry rest.ledger⟩

/-- Settle a call or creation from the paid instruction and the actual
subcall produced by the machine. -/
def invoke (oracle : Oracle fork) (run : Smaller g) (depth : Nat)
    (p : Paid g w j f fork) (sub : Subcall) (stepEq : step f limits fork.isa.decode fork.isa.plan = .call sub) :
    Except Missing (Move g (active f)) := do
  have pos : 0 < p.own := by
    apply Nat.pos_of_ne_zero
    intro z
    obtain ⟨out, h⟩ := Fork.progress (fork := fork) p.toQuote z
    rw [stepEq] at h
    contradiction
  let s := splitGas g p.own p.terms.action (p.within p.affordable).1
  have valid : Successors f p.expansion.gas (.call sub) := stepEq ▸ Fork.successors (fork := fork) p.toQuote p.height
  let requested := match p.terms.action with
    | .call requested _ => some requested
    | _ => none
  let resume (initial : Journal) (exhausted : Bool) (o : Outcome) (u : World) (journal : Journal) (left : Nat)
      (bill : Ledger s.grant left 0) : Except Missing (Move g (active f)) := do
    let t := sub.resume o u
    have ok := valid o u
    let c := p.charge (after := s.held + s.grant) depth (by have := s.paid; omega) ok.2
    return .next (s.held + left) (s.resume_lt pos bill.remaining) journal t ok.1
      (c.joinChild (held := s.held)
        ⟨opcode f fork.isa, requested, sub.msg, initial, exhausted⟩ bill)
  match enter s.grant w depth f p.terms.journal p.terms.action sub fork with
  | .refused =>
    resume p.terms.journal false (.failed .callDepth) f.world p.terms.journal s.grant (.empty _ _)
  | .collision warm =>
    resume warm false (.reverted .empty) f.world warm 0 (.fee (Nat.zero_le _))
  | .run r rollback =>
    let out ← resolve oracle run (s.grant_lt pos) r
    let done := if r.msg.codeAddress.isNone then out.deposit fork else out
    resume r.journal done.result.exhausted done.result.visible
      (done.result.world f.world) (done.result.journal rollback)
      done.left done.ledger

def advance (oracle : Oracle fork) (original : World) (gas : Nat) (run : Smaller gas)
    (depth : Nat) (j : Journal) (f : Frame) (height : Height f) :
    Except Missing (Move gas (active f)) := do
  if ready : Ready f fork.isa then
    let q := quote original j f ready
    if affordable : q.required ≤ gas then
      let p : Paid gas original j f fork := ⟨q, height, affordable⟩
      match eq : step f limits fork.isa.decode fork.isa.plan with
      | .halt out => return .halt (p.halt depth out)
      | .next next =>
        have pos : 0 < p.own := by
          apply Nat.pos_of_ne_zero
          intro z
          obtain ⟨out, h⟩ := Fork.progress (fork := fork) p.toQuote z
          rw [eq] at h
          contradiction
        have ok : Successors f p.expansion.gas (.next next) := eq ▸ Fork.successors (fork := fork) p.toQuote height
        let remaining := gas - p.own
        let t := observe (opcode f fork.isa) remaining next
        let c := p.charge (n := active t) depth (Nat.add_sub_of_le p.enough)
          (by unfold t; rw [observe_active]; exact ok.2)
        return .next remaining (by unfold remaining; have := p.enough; omega)
          p.terms.journal t (observe_height ok.1 _ _) c.apply
      | .call sub => invoke oracle run depth p sub eq
    else return .halt (abort gas depth height .outOfGas)
  else return .halt (abort gas depth height (.instruction .stackUnderflow))

/-- Complete one move with the caller's continuation, adding its charge
only after the rest of the frame has settled. -/
def Move.finish {size : Nat} (run : Smaller g) (depth : Nat)
    (move : Except Missing (Move g size)) : Except Missing (Answer g size) :=
  match move with
  | .error err => .error err
  | .ok (.halt out) => .ok out
  | .ok (.next after lt journal t h bill) => (run after lt depth journal t h).map bill

def tick (oracle : Oracle fork) (original : World) (gas : Nat) (run : Smaller gas)
    (depth : Nat) (j : Journal) (f : Frame) (height : Height f) :
    Except Missing (Answer gas (active f)) :=
  Move.finish run depth (advance oracle original gas run depth j f height)

/-- Structural induction on an upper bound. No evaluation can stop
because of this index. Its zero case requires gas strictly below zero. -/
def run (oracle : Oracle fork) (original : World) : (bound : Nat) → Smaller bound
  | 0, gas, less => False.elim (Nat.not_lt_zero gas less)
  | n + 1, gas, less =>
    tick oracle original gas fun budget lower =>
      run oracle original n budget (Nat.lt_of_lt_of_le lower (Nat.le_of_lt_succ less))

/-- Defunctionalize the pending additions to the ledger. Both walking the
frame and applying its charges are tail recursive. EVM calls still nest. -/
private inductive Trail (gas size : Nat) : Nat → Nat → Type where
  | empty : Trail gas size gas size
  | push {g n next m : Nat} (prev : Trail gas size g n)
      (bill : Answer next m → Answer g n) : Trail gas size next m

private def Trail.finish {initial startMem : Nat} :
    {gas size : Nat} → Trail initial startMem gas size → Answer gas size → Answer initial startMem
  | _, _, .empty, out => out
  | _, _, .push prev bill, out => prev.finish (bill out)

private def loop (oracle : Oracle fork) (original : World) :
    (bound gas : Nat) → gas < bound → Nat → Journal → (f : Frame) → Height f →
    {initial startMem : Nat} → Trail initial startMem gas (active f) →
    Except Missing (Answer initial startMem)
  | 0, gas, less, _, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero gas less)
  | n + 1, gas, less, d, journal, f, height, _, _, trail =>
    let child : Smaller gas := fun budget lower depth j t h =>
      loop oracle original n budget (Nat.lt_of_lt_of_le lower (Nat.le_of_lt_succ less))
        depth j t h .empty
    match advance oracle original gas child d journal f height with
    | .error err => .error err
    | .ok (.halt out) => .ok (trail.finish out)
    | .ok (.next after lt j t h bill) =>
      loop oracle original n after (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ less))
        d j t h (.push trail bill)

private theorem loop_eq (oracle : Oracle fork) (w : World) (bound gas : Nat)
    (less : gas < bound) (d : Nat) (j : Journal) (f : Frame) (height : Height f)
    {initial startMem : Nat} (trail : Trail initial startMem gas (active f)) :
    loop oracle w bound gas less d j f height trail =
      (run oracle w bound gas less d j f height).map trail.finish := by
  induction bound generalizing gas d j f initial startMem with
  | zero => omega
  | succ n ih =>
    have child : (fun budget (lower : budget < gas) depth jr t h =>
        loop oracle w n budget (Nat.lt_of_lt_of_le lower (Nat.le_of_lt_succ less))
          depth jr t h .empty) =
        (fun budget (lower : budget < gas) =>
          run oracle w n budget (Nat.lt_of_lt_of_le lower (Nat.le_of_lt_succ less))) := by
      funext budget lower depth jr t h
      rw [ih]
      cases run oracle w n budget _ depth jr t h <;> rfl
    rw [loop, run, tick, Move.finish.eq_def]
    simp only [child]
    split <;> rename_i heq <;> rw [heq]
    · rfl
    · rfl
    · rw [ih]
      dsimp only
      cases run oracle w n _ _ _ _ _ _ <;> rfl

private def runLoop (oracle : Oracle fork) (w : World) (bound : Nat) : Smaller bound :=
  fun gas less depth j f h => loop oracle w bound gas less depth j f h .empty

/-- For every fork, oracle and well-sized initial frame, the compiled loop
preserves the entire result, including missing requests and the event list. -/
@[csimp] theorem run_eq_loop : @run = @runLoop := by
  funext fork oracle w bound gas less d j f h
  unfold runLoop
  rw [loop_eq]
  cases run oracle w bound gas less d j f h <;> rfl

/-- Enter a frame, charging the code deposit on successful creation.
Only a native root requires the oracle. Calls from the root can be
priced externally or executed recursively. -/
def execute (oracle : Oracle fork) (r : Request g fork) : Except Missing (Answer g 0) := do
  let eval := run oracle r.original (g + 1)
  if r.native then return ← resolve oracle eval (Nat.lt_succ_self g) r
  let out ← start eval (Nat.lt_succ_self g) r
  return if r.msg.codeAddress.isNone then out.deposit fork else out

end Omegyu.Evm.Gas
