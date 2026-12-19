import Omegyu.Compile.Law.Lower.Stmt
import Omegyu.Compile.Law.Lower.Static

/-!
# Loops: the invariant, the state's variables and the turn's setting

`turns_good`, the loop invariant: a property of what continuing a loop
does, held by the code after it and kept by each turn, holds of the whole
loop.  `LoopNext` is that property for a lowered loop: from the words of a
value and a state where the rest of the loop's precondition holds
(`LoopPre`, from `Stmt.Covered`'s `turnsHold`), continuing ends as the rest
of the loop and the code after it do (`LoopRest`, from `Stmt.run`'s
`iterate`).

A turn runs in `S.looping N`: the join points of `S`'s scope, and a next
turn that does as `N` says.  The variables of a loop's state are bound to
the words of a value (`rep_bind`, `Leaves.length` in `Static.lean`).
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- The loop invariant: a property of what continuing does with `n` turns
left from turn `i`, held by the code after the loop and kept by a turn,
holds of the loop. -/
theorem turns_good {turn : U256 → List U256 → Ir.Target → Ir.Machine → Ir.Outcome}
    {after : Ir.Target} (Good : Nat → Nat → Ir.Target → Prop) (last : ∀ i, Good 0 i after)
    (step : ∀ n i T, Good n (i + 1) T →
      Good (n + 1) i fun vals m => turn (BitVec.ofNat 256 i) vals T m) :
    ∀ n i, Good n i (Ir.turns turn after n i)
  | 0, i => last i
  | n + 1, i => step n i _ (turns_good Good last step n (i + 1))

/-! ### The setting of a turn -/

namespace Setting

/-- The setting of a loop's turn: the join points as `S`'s scope has them,
and a next turn that does as `N` says. -/
def looping (S : Setting) (N : Ir.Target → Ir.Machine → Prop) : Setting :=
  { S with
    scope := fun J T m => (∃ T₀, S.scope J T₀ m) ∧ N T m
    bounded := fun J J' _ m same held =>
      ⟨held.1.elim fun T₀ h => ⟨T₀, S.bounded J J' T₀ m same h⟩, held.2⟩ }

variable (S : Setting) {ι : Operand} {σ : Ty}
  (body : Ty.denote .u256 → σ.denote → Stmt Ty.denote ι σ)

/-- What `n` turns of a loop from turn `i` need of the value and the state
they start from: each turn has coverage, and `P` holds of
the value and state they end with. -/
def LoopPre (P : σ.denote → State → Prop) (n i : Nat) (acc : σ.denote) (st : State) : Prop :=
  turnsHold (fun i acc s => (body (BitVec.ofNat 256 i) acc).Covered (Places S.l S.used)
      (Interacts (World S.l S.used S.models) S.ctx S.c.toChildren) S.ctx s)
      (fun i (acc, s) => (body (BitVec.ofNat 256 i) acc).run S.ctx s) n i (acc, st) ∧
    ∀ v st', iterate (fun i (acc, s) => (body (BitVec.ofNat 256 i) acc).run S.ctx s) n i
      (acc, st) = .ok (v, st') → P v st'

/-- How `n` turns of a loop from turn `i`, then `K`, end. -/
def LoopRest (K : σ.denote → State → Except Failure (S.β × State)) (n i : Nat)
    (acc : σ.denote) (st : State) : Except Failure (S.β × State) :=
  (iterate (fun i (acc, s) => (body (BitVec.ofNat 256 i) acc).run S.ctx s) n i (acc, st)).bind
    fun r => K r.1 r.2

/-- What continuing a loop with `n` turns left from turn `i` does: from
the words of a value and a state where the rest of the loop's precondition
holds, it ends as the rest of the loop and then `K` do. -/
def LoopNext (P : σ.denote → State → Prop) (K : σ.denote → State → Except Failure (S.β × State))
    (n i : Nat) (T : Ir.Target) (m : Ir.Machine) : Prop :=
  ∀ vals acc st, Leaves m.memory S.floor m.heap σ acc vals → Heap S.c S.lo m →
    World S.l S.used S.models st m → S.LoopPre body P n i acc st →
      Final S.ok (T vals m) (S.LoopRest body K n i acc st)

variable {S body}

/-- After the last turn, the precondition is `P`'s. -/
theorem LoopPre.last {P : σ.denote → State → Prop} {i : Nat} {acc : σ.denote} {st : State}
    (pre : S.LoopPre body P 0 i acc st) : P acc st :=
  pre.2 acc st rfl

/-- After the last turn, the loop goes on as `K`. -/
theorem LoopRest.last (K : σ.denote → State → Except Failure (S.β × State)) (i : Nat)
    (acc : σ.denote) (st : State) : S.LoopRest body K 0 i acc st = K acc st := rfl

/-- A turn's precondition: it has coverage, and the rest of the loop's
precondition holds of what it ends with. -/
theorem LoopPre.turn {P : σ.denote → State → Prop} {n i : Nat} {acc : σ.denote} {st : State}
    (pre : S.LoopPre body P (n + 1) i acc st) :
    S.Pre (body (BitVec.ofNat 256 i) acc) (S.LoopPre body P n (i + 1)) st := by
  refine ⟨pre.1.1, fun v st' run => ⟨pre.1.2 (v, st') run, fun v' st'' rest => ?_⟩⟩
  refine pre.2 v' st'' ?_
  simp only [iterate, bind, Except.bind, run]
  exact rest

/-- A turn, then the rest of the loop. -/
theorem LoopRest.turn (K : σ.denote → State → Except Failure (S.β × State)) (n i : Nat)
    (acc : σ.denote) (st : State) :
    S.LoopRest body K (n + 1) i acc st =
      ((body (BitVec.ofNat 256 i) acc).run S.ctx st).bind fun r =>
        S.LoopRest body K n (i + 1) r.1 r.2 := by
  simp only [LoopRest, iterate, bind, Except.bind]
  cases (body (BitVec.ofNat 256 i) acc).run S.ctx st <;> rfl

/-- What a loop needs of the state it starts from, for its count and
start. -/
theorem LoopPre.start {n : Expr Ty.denote .u256} {init : Expr Ty.denote σ}
    {P : σ.denote → State → Prop} {st : State} (pre : S.Pre (.loop n init body) P st)
    {count : Ty.denote .u256} (hn : n.eval S.ctx = .ok count) {start : σ.denote}
    (hi : init.eval S.ctx = .ok start) : S.LoopPre body P count.toNat 0 start st := by
  refine ⟨pre.1 count start hn hi, fun v st' run => pre.2 v st' ?_⟩
  simp only [Stmt.run, hn, hi, bind, Except.bind]
  exact run

/-- A loop ends as its turns from its start do. -/
theorem LoopRest.start (n : Expr Ty.denote .u256) (init : Expr Ty.denote σ)
    (K : σ.denote → State → Except Failure (S.β × State)) (st : State) :
    ((Stmt.loop n init body).run S.ctx st).bind (fun r => K r.1 r.2) =
      (n.eval S.ctx).bind fun count =>
        (init.eval S.ctx).bind fun start => S.LoopRest body K count.toNat 0 start st := by
  simp only [Stmt.run, LoopRest, bind, Except.bind]
  cases n.eval S.ctx with
  | error => rfl
  | ok count =>
    cases init.eval S.ctx with
    | error => rfl
    | ok start => rfl

end Setting

end Omegyu.Compile.Sim
