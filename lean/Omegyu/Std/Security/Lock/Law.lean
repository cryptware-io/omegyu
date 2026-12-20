import Omegyu.Logic.Invariant
import Omegyu.Std.Security.Lock
import Omegyu.Logic.Frame
import Omegyu.Logic.Simp
import Omegyu.Logic.Policy
import Omegyu.Logic.World

/-!
# Laws of the entry lock

What the lock does around a statement, then the same for every method of a
module or a contract under the lock's policies.  The laws are about the
policy, so they hold of whatever it is applied to, and a contract needs no
proof of its own that each of its methods is covered.

Three kinds of law: what happens at entry while the lock is held, what
happens at entry while it is free and at return, and what happens in
between.  The last is the frame law of `Omegyu/Logic/Frame.lean` at "the
lock is held": a body that writes no place of the lock's root calls out
only with the lock held, so it does the same in any two worlds that keep
the lock held and answer alike while it is held.  That the world keeps the
lock held is the frame law's premise; `world_keeps` proves it of a world
of contracts in which every way into the contract keeps the lock held, as
`all` and `mutations` make every method do.

Mutations the proofs reject, each tried as a well-typed change:

* `Stmt.Avoids.store` without its condition on the root
  (`Omegyu/Lang/Effect.lean`): `Stmt.Avoids.frame` fails at a write.

* `holding` without `whenFree` (`Omegyu/Std/Security/Lock.lean`): `holding_held`
  fails, the code running instead of reverting.
* `holding` without the release after the body: `holding_free` fails, the
  call ending with the lock held.
* `all` leaving views unwrapped: `all_refused` fails for a view.
* `Module.around` leaving the first method unwrapped
  (`Omegyu/Lang/Policy.lean`): `Module.all_around` and
  `Module.interface_around` fail.
* `world_keeps` asking its premise of `C.methods` only, leaving out ether
  sent alone: it fails, the receiver being free to release the lock.
* Omitting the receiver from the refusal hypothesis broke `world_frozen`.
  The unchanged control passed.

With a passing control, using a persistent lock broke `preserves_mutations`.
-/

namespace Omegyu.Std.Lock

open Omegyu

variable {ι : Operand} {τ : Ty} (lock : Root (.value .bool))

/-- While the lock is held, code that holds it reverts with `Reentered`. -/
theorem holding_held (body : Stmt Ty.denote ι τ) (c : Context) (s : State)
    (held : s.get lock.place = true) :
    ((Wrap.ofCode (holding lock)).apply body).run c s
      = .error (.error Error.Reentered.decl []) := by
  simp only [Wrap.ofCode, holding, whenFree, Root.ref, Root.place, evm_simp] at held ⊢
  simp [held, evm_simp]

/-- While the lock is free, code that holds it runs with the lock held and
ends with the lock free. -/
theorem holding_free (body : Stmt Ty.denote ι τ) (c : Context) (s : State)
    (free : s.get lock.place = false) :
    ((Wrap.ofCode (holding lock)).apply body).run c s
      = (body.run c (s.set lock.place true)).map
          fun result => (result.1, result.2.set lock.place false) := by
  simp only [Wrap.ofCode, holding, whenFree, Root.ref, Root.place, evm_simp] at free ⊢
  simp only [free, evm_simp]
  cases body.run c (s.write lock.region lock.name [] .bool true) <;> rfl

/-- While the lock is held, code that needs it free reverts with
`Reentered`. -/
theorem unheld_held (body : Stmt Ty.denote ι τ) (c : Context) (s : State)
    (held : s.get lock.place = true) :
    ((Wrap.ofCode (unheld lock)).apply body).run c s
      = .error (.error Error.Reentered.decl []) := by
  simp only [Wrap.ofCode, unheld, whenFree, Root.ref, Root.place, evm_simp] at held ⊢
  simp [held, evm_simp]

/-- While the lock is free, code that needs it free runs as it would
alone. -/
theorem unheld_free (body : Stmt Ty.denote ι τ) (c : Context) (s : State)
    (free : s.get lock.place = false) :
    ((Wrap.ofCode (unheld lock)).apply body).run c s = body.run c s := by
  simp only [Wrap.ofCode, unheld, whenFree, Root.ref, Root.place, evm_simp] at free ⊢
  simp only [free, evm_simp]
  cases body.run c s <;> rfl

/-! ## Every method under the policies -/

/-- What a call does while the lock is held: it reverts with `Reentered`. -/
def Refused (m : Method ι) : Prop :=
  ∀ (args : Values m.params) (c : Context) (s : State), s.get lock.place = true →
    m.call args c s = .error (.error Error.Reentered.decl [])

/-- Under `all`, a method wrapped by the policy is refused while the lock
is held, whatever the method. -/
theorem all_refused (m : Method ι) : Refused lock (m.around (all lock)) := by
  intro args c s held
  refine (Method.call_around (all lock) m args c s).trans ?_
  cases mutability : m.mutability
  · exact unheld_held lock _ c s held
  · exact holding_held lock _ c s held
  · exact holding_held lock _ c s held

/-- Under `mutations`, a method that may write is refused while the lock is
held. -/
theorem mutations_refused (m : Method ι) (writes : m.mutability ≠ .view) :
    Refused lock (m.around (mutations lock)) := by
  intro args c s held
  refine (Method.call_around (mutations lock) m args c s).trans ?_
  cases mutability : m.mutability
  · exact absurd mutability writes
  · exact holding_held lock _ c s held
  · exact holding_held lock _ c s held

/-- While the lock is free, a method that may write, under either policy,
does what it does alone from the state with the lock held, and ends with
the lock free. -/
theorem holding_call (p : Policy ι) (held : p.write = .ofCode (holding lock)) (m : Method ι)
    (writes : m.mutability ≠ .view) (args : Values m.params) (c : Context) (s : State)
    (free : s.get lock.place = false) :
    (m.around p).call args c s
      = (m.call args c (s.set lock.place true)).map
          fun result => (result.1, result.2.set lock.place false) := by
  rw [Method.call_around]
  cases mutability : m.mutability
  · exact absurd mutability writes
  · simp only [Policy.wrap, held]; exact holding_free lock _ c s free
  · simp only [Policy.wrap, held]; exact holding_free lock _ c s free

/-- A transient entry lock leaves every protocol's persistent observation
unchanged. Check the underlying methods once, before wrapping them. -/
theorem preserves_mutations (temp : lock.region = .transient)
    {P : Stores → Prop} {allow : Context → Prop} {m : Method ι}
    (law : Stores.Preserves P allow m) :
    Stores.Preserves P allow (m.around (mutations lock)) := by
  by_cases view : m.mutability = .view
  · exact Stores.Preserves.view view
  intro args c s v post allowed prior ok
  have same (t : State) (b : Bool) : (t.set lock.place b).stores c.self = t.stores c.self := by
    simp only [State.set, State.write, Root.place, temp]
    funext a
    simp only [State.stores, State.account]
    split <;> rfl
  cases free : s.get lock.place
  · rw [holding_call lock _ rfl m view args c s free] at ok
    cases ran : m.call args c (s.set lock.place true) with
    | error => rw [ran] at ok; contradiction
    | ok result =>
      rw [ran] at ok
      cases ok
      rw [same]
      exact law args c _ _ _ allowed (by rw [same]; exact prior) ran
  · rw [mutations_refused lock m view args c s free] at ok
    contradiction

/-- Invert a successful installed write without assuming entry was free. -/
theorem all_write (m : Method ι) (writes : m.mutability ≠ .view)
    {args : Values m.params} {c : Context} {s post : State} {value : m.result.denote}
    (ok : (m.around (all lock)).call args c s = .ok (value, post)) :
    s.get lock.place = false ∧ post.get lock.place = false ∧
    ∃ after, m.call args c (s.set lock.place true) = .ok (value, after) ∧
      post = after.set lock.place false := by
  cases free : s.get lock.place
  · rw [holding_call lock (all lock) rfl m writes args c s free] at ok
    cases h : m.call args c (s.set lock.place true) with
    | error e => rw [h] at ok; contradiction
    | ok pair =>
      rw [h] at ok
      cases ok
      exact ⟨rfl, by simp [evm_simp], pair.2, rfl, rfl⟩
  · rw [all_refused lock m args c s free] at ok
    contradiction

theorem all_view (m : Method ι) (view : m.mutability = .view)
    (args : Values m.params) (c : Context) (s : State) (free : s.get lock.place = false) :
    (m.around (all lock)).call args c s = m.call args c s := by
  rw [Method.call_around]
  simp only [Policy.wrap, view]
  exact unheld_free lock _ c s free

/-! ## Between entry and return -/

/-- The lock is held. -/
def Held (s : State) : Prop := s.get lock.place = true

/-- Only a write of the lock's root can release the lock. -/
theorem held_framed : Framed lock.region lock.name (Held lock) where
  write r root keys τ v apart holds := by
    have other : lock.region ≠ r ∨ lock.name ≠ root ∨ ([] : List Step) ≠ keys :=
      apart.elim (fun h => .inl (Ne.symm h)) (fun h => .inr (.inl (Ne.symm h)))
    simpa only [Held, Root.place, State.get, State.read_write_of_ne _ _ _ _ _ _ _ _ _ _ other]
      using holds
  log e holds := by simpa only [Held, State.get, State.read_log] using holds
  record i holds := by simpa only [Held, State.get, State.read_record] using holds
  pay self to amount paid holds := by
    simpa only [Held, State.get, State.read_pay paid] using holds

/-- Code under the lock that writes no place of the lock's root does the
same in any two worlds that keep the lock held and answer alike while it is
held.  What a world does to a contract whose lock is free, entering it
again among other things, does not matter to code under the lock. -/
theorem holding_isolated (body : Stmt Ty.denote ι τ)
    (avoids : body.Avoids lock.region lock.name)
    {o o' : Oracle} (c : Context) (keeps : o.Keeps c.self (Held lock))
    (agree : o.AgreeOn o' c.self (Held lock)) (s : State) (free : s.get lock.place = false) :
    ((Wrap.ofCode (holding lock)).apply body).run (c.within o') s
      = ((Wrap.ofCode (holding lock)).apply body).run (c.within o) s := by
  have held : Held lock (s.set lock.place true) := by
    simp only [Held, Root.place, State.get, State.set, State.read_write_same, Ty.fits_bool]
  rw [holding_free lock body (c.within o') s free, holding_free lock body (c.within o) s free,
    (avoids.frame (held_framed lock) c keeps agree _ held).1]

/-- The same for a method that may write, under a policy that holds the
lock around it. -/
theorem call_isolated (p : Policy ι) (held : p.write = .ofCode (holding lock)) (m : Method ι)
    (writes : m.mutability ≠ .view)
    (avoids : Fn.All (Stmt.Avoids lock.region lock.name) (m.body (V := Ty.denote)))
    {o o' : Oracle} (c : Context) (keeps : o.Keeps c.self (Held lock))
    (agree : o.AgreeOn o' c.self (Held lock)) (args : Values m.params) (s : State)
    (free : s.get lock.place = false) :
    (m.around p).call args (c.within o') s = (m.around p).call args (c.within o) s := by
  refine (Method.call_around p m args (c.within o') s).trans ?_
  refine Eq.trans ?_ (Method.call_around p m args (c.within o) s).symm
  cases mutability : m.mutability
  · exact absurd mutability writes
  · simp only [Policy.wrap, held]
    exact holding_isolated lock _ (avoids.apply args).indexed c keeps agree s free
  · simp only [Policy.wrap, held]
    exact holding_isolated lock _ (avoids.apply args).indexed c keeps agree s free

/-- No method of a module under `all` runs while the lock is held. -/
theorem module_all_refused (M : Module ι) : (M.around (all lock)).All (Refused lock) :=
  Module.all_around fun m _ => all_refused lock m

/-- No method of a contract under `all` runs while the lock is held. -/
theorem contract_all_refused (C : Contract) {emits raises uniform ownership}
    (extra : Layout.For (all lock).fields)
    (fresh : ∀ a ∈ C.layout.placed, ∀ b ∈ extra.layout.placed, a.Distinct b)
    (apart : ∀ a ∈ C.layout.placed, ∀ b ∈ extra.layout.placed, a.Apart b)
    (placed : ∀ root ∈ gathered Stmt.touched C.ctor
        (Omegyu.entered (C.methods.map (·.around (all lock)))
          (C.receive.map (·.around (all lock)))),
      root ∈ (C.layout.append extra.layout apart fresh).decls) :
    (C.around (all lock) extra fresh apart placed emits raises uniform ownership).All
      (Refused lock) :=
  Contract.all_around fun m _ => all_refused lock m

/-- No method of a module under `mutations` that may write runs while the
lock is held. -/
theorem module_mutations_refused (M : Module ι) :
    (M.around (mutations lock)).All fun m => m.mutability ≠ .view → Refused lock m :=
  Module.all_around fun m _ writes => mutations_refused lock m writes

/-! ## In a world of contracts -/

/-- A method refused while the lock is held keeps the lock held. -/
theorem refused_keeps (m : Method ι) (refused : Refused lock m) : m.Keeps (Held lock) := by
  intro args c s v s' _ held ok
  rw [refused args c s held] at ok
  cases ok

/-- Every method under `mutations` keeps the lock held: one that may write
is refused, and a view changes nothing. -/
theorem mutations_keeps (m : Method ι) : (m.around (mutations lock)).Keeps (Held lock) := by
  by_cases view : m.mutability = .view
  · exact Method.keeps_view _ view
  · exact refused_keeps lock _ (mutations_refused lock m view)

/-- Every way into a contract under `all` keeps the lock held. -/
theorem contract_all_keeps (C : Contract) {emits raises uniform ownership}
    (extra : Layout.For (all lock).fields)
    (fresh : ∀ a ∈ C.layout.placed, ∀ b ∈ extra.layout.placed, a.Distinct b)
    (apart : ∀ a ∈ C.layout.placed, ∀ b ∈ extra.layout.placed, a.Apart b)
    (placed : ∀ root ∈ gathered Stmt.touched C.ctor
        (Omegyu.entered (C.methods.map (·.around (all lock)))
          (C.receive.map (·.around (all lock)))),
      root ∈ (C.layout.append extra.layout apart fresh).decls) :
    (C.around (all lock) extra fresh apart placed emits raises uniform ownership).All
      fun m => m.Keeps (Held lock) :=
  Contract.all_around fun m _ => refused_keeps lock _ (all_refused lock m)

/-- In a world of contracts, the world keeps a contract's lock held for the
calls the contract makes, when every way into the contract keeps it held:
under `all` or `mutations`, or writing no place of the lock's root
(`Method.keeps_avoids`).  Other contracts cannot write the lock, and a call
back into the contract, at any depth, finds it held. -/
theorem world_keeps (w : World) (contracts : w.Contracts) {a : Address} {C : Contract}
    (installed : w.code a = some C.respond) (entries : C.All fun m => m.Keeps (Held lock))
    (depth : Nat) : (w.oracle depth).Keeps a (Held lock) :=
  World.oracle_keeps w contracts installed (Q := fun account => Held lock { toAccount := account })
    (fun _ _ held => held) entries depth

/-- Calls made under the lock preserve the caller's persistent storage.
A callback into any entry must fail while the lock is held. -/
def Frozen (a : Address) (o : Oracle) : Prop :=
  ∀ (env : Dispatch) asked out (s post : State), env.self = a → Held lock s →
    o.respond env asked s = .ok (out, post) → post.storage = s.storage

/-- An external frame cannot spend the caller's remaining ether while
the lock is held. The incoming state already reflects the call's value.
This is a separate assumption from storage isolation. -/
def NoDebit (a : Address) (o : Oracle) : Prop :=
  ∀ (env : Dispatch) asked out (s post : State), env.self = a → Held lock s →
    o.respond env asked s = .ok (out, post) → s.balance.toNat ≤ post.balance.toNat

/-- Derive storage isolation for every callback depth in a DSL world.
Foreign frames can still credit ether to the account. -/
theorem world_frozen (w : World) (contracts : w.Contracts) {a : Address} {C : Contract}
    (installed : w.code a = some C.respond) (entries : C.All (Refused lock))
    (depth : Nat) : Frozen lock a (w.oracle depth) := by
  intro env asked out s post here held ok
  let Q (acc : Account) := Held lock { toAccount := acc } ∧ acc.storage = s.storage
  have kept := World.oracle_keeps w contracts installed (Q := Q) (fun _ _ h => h)
    (by
      intro m mem args ctx before v after _ h run
      rw [entries m mem args ctx before h.1] at run
      contradiction) depth
  exact (kept env asked out s post here ⟨held, rfl⟩ ok).2

end Omegyu.Std.Lock
