import Omegyu.Logic.Abi
import Omegyu.Logic.Derive
import Omegyu.Logic.Wire

/-!
# A call through an interface runs the method built for it

A contract routes a call through a signature to the first method with its
name and parameter types.  `Contract.answer_method`: a call through the
signature of a method the contract routes it to, with the arguments
encoded, runs that method.  `Contract.call_method` says the same of the
bytes on the wire, and `World.respond_method` of a call from another
contract in a world where the contract is installed: the callee's method
runs in the callee's account, its caller the contract that called.

Switching to the host's constructor words or entering the implementation's
storage on delegation broke `World.delegate_implementation` in isolated
copies. The unchanged control passed.

`Contract.call_implemented` is the main law: a contract that declares an
interface routes each signature of it to a method with exactly that
signature, which a call through the signature's selector runs.  The view
premise of `Contract.call_answer` is discharged by the declaration; the
selector premise stays: selectors are four bytes of a hash, and a method
of another name and the same selector would answer the call on the wire.

The premises on the arguments are those of `Values.decode_encode`: sized
types, and an encoding shorter than `2 ^ 256` words.

Changes to the definitions that these proofs reject, each made and undone
on 2026-12-13:

| Change | Rejected by |
|---|---|
| `World.oracle` makes the origin, not the calling contract, the caller | `World.respond_method` |
| `Contract.answer` returns no words | `Contract.call_answer` (`Logic/Wire.lean`), first |
| `Sig.AnsweredBy` compares names only | `Interface.ImplementedBy.map`, first |

The last two are caught before this file is checked; no change to them
that type-checks the files before it was found.

With passing controls, forwarding the previous caller broke
`World.respond_method`. Leaving the callee as the active account
broke `World.called`.
-/

namespace Omegyu

namespace Contract

private theorem view_reaches {ι : Operand} (m : Method ι) :
    (m.sig.view && decide (m.mutability ≠ .view)) = false := by
  cases mutability : m.mutability <;> simp [Method.sig, Sig.view, mutability]

/-- A contract answers a call through the signature of a method it routes
that signature to, with the arguments encoded, by running the method. -/
theorem answer_method (C : Contract) (m : Method C.immutables)
    (routed : C.methods.find? m.sig.reaches = some m)
    (args : Values m.params) (sized : Values.sized m.params = true)
    (small : 32 * (Values.encode m.params args).length < 2 ^ 256) (c : Context) (s : State) :
    C.answer m.sig (Values.encode m.params args) c s =
      if !m.payable && c.callvalue ≠ 0 then .error .refused
      else (m.call args
          {c with input := (Request.method m.sig (Values.encode m.params args)).data} s).map fun (r, s') =>
        (Values.encode [m.result] (r, ()), s') := by
  have decoded := Values.decode_encode m.params args [] sized small
  rw [List.append_nil] at decoded
  simp only [answer, routed, view_reaches, Bool.false_eq_true, ↓reduceIte, decoded]
  split
  · rfl
  · cases m.call args {c with input := (Request.method m.sig (Values.encode m.params args)).data} s <;> rfl

/-- On the wire, a contract runs a method it routes the method's signature
to, sent the method's selector and the arguments encoded, when no other
method has its selector. -/
theorem call_method (C : Contract) (m : Method C.immutables)
    (routed : C.methods.find? m.sig.reaches = some m)
    (distinct : ∀ m' ∈ C.methods, m'.selector = m.selector → m.sig.reaches m')
    (args : Values m.params) (sized : Values.sized m.params = true)
    (small : 32 * (Values.encode m.params args).length < 2 ^ 256) (c : Context) (s : State) :
    C.call c (selectorBytes m.name m.params ++ wordBytes (Values.encode m.params args)) s =
      if !m.payable && c.callvalue ≠ 0 then .error .refused
      else (m.call args
          {c with input := (Request.method m.sig (Values.encode m.params args)).data} s).map fun (r, s') =>
        (wordBytes (Values.encode [m.result] (r, ())), s') := by
  have view : ∀ m' ∈ C.methods.find? m.sig.reaches, m.sig.view → m'.mutability = .view := by
    intro m' found asked
    rw [routed] at found
    cases found
    revert asked
    cases mutability : m.mutability <;> simp [Method.sig, Sig.view, mutability]
  rw [show selectorBytes m.name m.params = selectorBytes m.sig.name m.sig.params from rfl,
    C.call_answer m.sig _ c s distinct view, answer_method C m routed args sized small]
  split
  · rfl
  · cases m.call args {c with input := (Request.method m.sig (Values.encode m.params args)).data} s <;> rfl

/-- A contract that implements an interface routes each of its signatures
to a method with exactly that signature. -/
theorem routes_implemented {ι : Operand} {methods : List (Method ι)} {I : Interface}
    (implements : I.ImplementedBy methods) {sig : Sig} (named : sig ∈ I) :
    ∃ m, methods.find? sig.reaches = some m ∧ m.sig = sig := by
  have answered := implements.answered sig named
  unfold Sig.AnsweredBy at answered
  cases found : methods.find? sig.reaches with
  | none => rw [found] at answered; cases answered
  | some m => rw [found] at answered; exact ⟨m, rfl, Option.some.inj answered⟩

/-- A contract that declares an interface runs, sent the selector of one
of its signatures and arguments encoded, the method with exactly that
signature it routes the signature to, when no other method has the
selector. -/
theorem call_implemented (C : Contract) {I : Interface} (declared : I ∈ C.interfaces) {sig : Sig}
    (named : sig ∈ I)
    (distinct : ∀ m ∈ C.methods, m.selector = selector sig.name sig.params → sig.reaches m) :
    ∃ m, C.methods.find? sig.reaches = some m ∧ m.sig = sig ∧
      ∀ (args : Values m.params) (c : Context) (s : State), Values.sized m.params = true →
        32 * (Values.encode m.params args).length < 2 ^ 256 →
        C.call c (selectorBytes sig.name sig.params ++ wordBytes (Values.encode m.params args)) s =
          if !m.payable && c.callvalue ≠ 0 then .error .refused
          else (m.call args
              {c with input := (Request.method m.sig (Values.encode m.params args)).data} s).map fun (r, s') =>
            (wordBytes (Values.encode [m.result] (r, ())), s') := by
  obtain ⟨m, routed, same⟩ := routes_implemented (C.implements declared) named
  subst same
  exact ⟨m, routed, rfl, fun args c s sized small =>
    call_method C m routed distinct args sized small c s⟩

end Contract

/-- In a world where a contract is installed at an address, a call from
another contract through the signature of a method the contract routes it
to runs the method in the callee's account, with the caller as its caller
and the ether sent as its value, one call deeper. -/
theorem World.respond_method (w : World) (depth : Nat) (C : Contract) (a : Address)
    (m : Method C.immutables)
    (routed : C.methods.find? m.sig.reaches = some m) (args : Values m.params)
    (sized : Values.sized m.params = true)
    (small : 32 * (Values.encode m.params args).length < 2 ^ 256) (env : Dispatch) (value : U256)
    (s : State) (installed : w.lookup a (s.account env.self a) = some C.respond) :
    (w.oracle (depth + 1)).respond env ⟨a, value, .method m.sig (Values.encode m.params args)⟩ s =
      if !m.payable && value ≠ 0 then .error .refused
      else
        match m.call args
          ({ env with self := a, caller := env.self, callvalue := value
                      oracle := w.oracle depth
                      input := (Request.method m.sig (Values.encode m.params args)).data
                      immutables := (s.account env.self a).immutables } : Context)
            (s.enter env.self a) with
        | .ok (r, s') => .ok (Values.encode [m.result] (r, ()), s'.enter a env.self)
        | .error failure => .error failure := by
  have enter : (s.enter env.self a).account a a = s.account env.self a := by
    simp [State.account, State.enter]
  simp only [World.oracle, World.child, Option.map, Option.or, World.run, enter, installed, Contract.respond]
  rw [Contract.answer_method C m routed args sized small]
  by_cases paid : (!m.payable && decide (value ≠ 0)) = true
  · simp only [paid, ↓reduceIte]
  · simp only [paid, Bool.false_eq_true, ↓reduceIte]
    cases m.call args _ (s.enter env.self a) <;> rfl

/-- Invert a successful typed call. The target's installed handler ran
on the callee's account one depth lower. The caller sees that result
after switching frames back, with the same return words. -/
theorem World.called {w : World} {depth : Nat} {C : Contract} {a : Address}
    (known : w.code a = some C.respond) (m : Method C.immutables)
    (routed : C.methods.find? m.sig.reaches = some m) (args : Values m.params)
    (sized : Values.sized m.params = true)
    (small : 32 * (Values.encode m.params args).length < 2 ^ 256)
    {env : Dispatch} {value : U256} {s post : State} {out : List U256}
    (ok : (w.oracle depth).respond env ⟨a, value, .method m.sig (Values.encode m.params args)⟩ s =
      .ok (out, post)) :
    ∃ d, ∃ (v : m.result.denote) (after : State), depth = d + 1 ∧
      m.call args { env with self := a, caller := env.self, callvalue := value
                             oracle := w.oracle d
                             input := (Request.method m.sig (Values.encode m.params args)).data
                             immutables := (s.account env.self a).immutables }
        (s.enter env.self a) = .ok (v, after) ∧
      out = Values.encode [m.result] (v, ()) ∧ post = after.enter a env.self := by
  cases depth with
  | zero => contradiction
  | succ d =>
    rw [w.respond_method d C a m routed args sized small env value s
      (by simp [lookup, known])] at ok
    split at ok
    · contradiction
    split at ok
    · rename_i v after ran
      cases ok
      exact ⟨d, v, after, rfl, ran, rfl, rfl⟩
    · contradiction

/-- Delegation dispatches the implementation with its own constructor
result, using the host's address, sender, value and state. -/
theorem World.delegate_implementation (w : World) (depth : Nat) (C : Contract)
    (target : Address) (data : List UInt8) (env : Env) (s : State)
    (installed : w.lookup target (s.account env.self target) = some C.respond) :
    (w.oracle (depth + 1)).delegate env target data s =
      (C.dispatch { env with oracle := w.oracle depth
                             immutables := (s.account env.self target).immutables }
        ⟨data.toArray⟩ s).map Prod.snd := by
  simp only [World.oracle, World.child, Option.map, Option.or, World.run, installed, Contract.respond]

/-- In a world where a contract that declares an interface is installed, a
call from another contract through a signature of the interface runs the
method with exactly that signature, in the contract's account, its caller
the contract that called. -/
theorem World.respond_implemented (w : World) (depth : Nat) (C : Contract) (a : Address)
    {I : Interface} (declared : I ∈ C.interfaces)
    {sig : Sig} (named : sig ∈ I) :
    ∃ m, C.methods.find? sig.reaches = some m ∧ m.sig = sig ∧
      ∀ (args : Values m.params) (env : Env) (value : U256) (s : State),
        w.lookup a (s.account env.self a) = some C.respond →
        Values.sized m.params = true → 32 * (Values.encode m.params args).length < 2 ^ 256 →
        (w.oracle (depth + 1)).respond env ⟨a, value, .method sig (Values.encode m.params args)⟩ s =
          if !m.payable && value ≠ 0 then .error .refused
          else
            match m.call args
              ({ env with self := a, caller := env.self, callvalue := value
                          oracle := w.oracle depth
                          input := (Request.method m.sig (Values.encode m.params args)).data
                          immutables := (s.account env.self a).immutables } : Context)
                (s.enter env.self a) with
            | .ok (r, s') => .ok (Values.encode [m.result] (r, ()), s'.enter a env.self)
            | .error failure => .error failure := by
  obtain ⟨m, routed, same⟩ := Contract.routes_implemented (C.implements declared) named
  subst same
  exact ⟨m, routed, rfl, fun args env value s installed sized small =>
    World.respond_method w depth C a m routed args sized small env value s installed⟩

end Omegyu
