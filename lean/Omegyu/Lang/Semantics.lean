import Omegyu.Lang.Abi
import Omegyu.Lang.Stmt

/-!
# What statements mean

A statement denotes a Lean function of the call's context and the contract's
state, which fails or returns a value and a new state.  A failure carries no
state: a revert undoes every change of the call.

Storage is a function of abstract locations, a named root with the way
into its structures, not of the hashed slots the compiled contract uses.
Distinct locations are distinct by construction here, where on chain they
are distinct only as far as Keccak-256 does not collide; proofs about a
contract rest on this model, and the compiler's layout on that assumption.
-/

namespace Omegyu

/-- How a call ends: a failure, or a value and the state after it. -/
abbrev Result (α : Type) := Except Failure (α × State)

/-- A place of storage whose keys and indices are values: what a law reads,
where code names a place by expressions. -/
structure Place (shape : Shape) where
  region : Region
  name : String
  path : List Step := []

/-- The place a reference names once the keys on its way are computed. -/
def Ref.toPlace (r : Ref V shape) (path : List Step) : Place shape :=
  { region := r.region, name := r.name, path }

/-- The place of a root given as a value. -/
def Root.place (r : Root shape) : Place shape := { region := r.region, name := r.name }

namespace Place

/-- The place a key maps to. -/
def get (p : Place (.map κ rest)) (key : κ.denote) : Place rest :=
  ⟨p.region, p.name, p.path ++ [.key (κ.encode key)]⟩

/-- The first structure of a product. -/
def fst (p : Place (.prod a b)) : Place a := ⟨p.region, p.name, p.path ++ [.fst]⟩

/-- The second structure of a product. -/
def snd (p : Place (.prod a b)) : Place b := ⟨p.region, p.name, p.path ++ [.snd]⟩

/-- The count of a list, kept at the list's place. -/
def count (p : Place (.list e)) : Place (.value .u256) := ⟨p.region, p.name, p.path⟩

/-- The element of a list at an index. -/
def item (p : Place (.list e)) (i : U256) : Place e := ⟨p.region, p.name, p.path ++ [.item i]⟩

/-- The tag of a sum, kept at the sum's place. -/
def tag (p : Place (.sum alts)) : Place (.value .u256) := ⟨p.region, p.name, p.path⟩

/-- The structure of the alternative at an index of a sum. -/
def altAt (p : Place σ) (i : Nat) : Place a := ⟨p.region, p.name, p.path ++ [.alt i]⟩

/-- An alternative of a sum. -/
def alt (p : Place (.sum alts)) (m : Shape.Alt alts a) : Place a := p.altAt m.index

/-- A place inside a structure: in the same root, on a way through the
structure's place. -/
def Within (q : Place σ) (p : Place shape) : Prop :=
  q.region = p.region ∧ q.name = p.name ∧ p.path <+: q.path

end Place

namespace State

/-- The value at a place. -/
def get (s : State) (p : Place (.value τ)) : τ.denote := s.read p.region p.name p.path τ

/-- A write below a storage root preserves every outside leaf and
the state unrelated to storage. -/
structure Kept {e : Shape} (p : Place e) (s u : State) : Prop where
  places : ∀ {σ : Ty} (q : Place (.value σ)), ¬q.Within p → u.get q = s.get q
  logs : u.logs = s.logs
  calls : u.calls = s.calls
  balance : u.balance = s.balance

/-- The state with a value written at a place. -/
def set (s : State) (p : Place (.value τ)) (v : τ.denote) : State :=
  s.write p.region p.name p.path τ v

mutual
/-- What the structure at a place holds, as a Lean value: the value there,
the structure at every key, both components, the elements below the
count, or the alternative the tag selects. -/
def view (s : State) : {shape : Shape} → Place shape → shape.denote
  | .gap _, _ => ()
  | .value _, p => s.get p
  | .map _ _, p => fun k => s.view (p.get k)
  | .prod _ _, p => (s.view p.fst, s.view p.snd)
  | .list _, p => (List.range (s.get p.count).toNat).map fun i =>
    s.view (p.item (BitVec.ofNat 256 i))
  | .sum alts, p => s.viewAlts p (s.get p.tag).toNat 0 alts

/-- The alternative of a sum at `p` whose index is `tag`, among those from
index `i` on, with what it holds; nothing when none has the index. -/
def viewAlts (s : State) (p : Place σ) (tag : Nat) :
    Nat → (alts : List Shape) → Option (Shape.Alts alts)
  | _, [] => none
  | i, _ :: as =>
    if tag = i then some (.inl (s.view (p.altAt i))) else (s.viewAlts p tag (i + 1) as).map .inr
end

end State

namespace Args

/-- The words of evaluated arguments, in order. -/
def eval : {τs : List Ty} → Args Ty.denote τs → Context → Except Failure (List U256)
  | [], _, _ => pure []
  | τ :: _, (x, xs), c => do
    let v ← x.eval c
    let rest ← eval xs c
    return τ.encode v ++ rest

/-- The values of evaluated arguments, in order. -/
def values : {τs : List Ty} → Args Ty.denote τs → Context → Except Failure (Values τs)
  | [], _, _ => pure ()
  | _ :: _, (x, xs), c => do
    let v ← x.eval c
    let rest ← values xs c
    return (v, rest)

/-- The ABI's encoding of evaluated arguments: what an event, an error or
a call carries.  Static arguments are their words in order, which is what
the encoding of a tuple without a tail is. -/
def encoded {τs : List Ty} (xs : Args Ty.denote τs) (c : Context) :
    Except Failure (List U256) :=
  if Values.dynamic τs then (xs.values c).map (Values.encode τs) else xs.eval c

end Args

/-- The steps of a way into storage, its keys and indices computed from the
root on. -/
def Path.eval {top : Shape} : {shape : Shape} → Path Ty.denote top shape → Context →
    Except Failure (List Step)
  | _, .here, _ => pure []
  | _, .key (κ := κ) p k, c => do
    let path ← p.eval c
    let v ← k.eval c
    return path ++ [.key (κ.encode v)]
  | _, .fst p, c => do return (← p.eval c) ++ [.fst]
  | _, .snd p, c => do return (← p.eval c) ++ [.snd]
  | _, .count p, c => p.eval c
  | _, .item p i, c => do
    let path ← p.eval c
    let v ← i.eval c
    return path ++ [.item v]
  | _, .tag p, c => p.eval c
  | _, .alt p m, c => do return (← p.eval c) ++ [.alt m.index]

/-- The place code names, its keys and indices computed. -/
def Ref.eval (r : Ref Ty.denote shape) (c : Context) : Except Failure (Place shape) := do
  return ⟨r.region, r.name, ← r.path.eval c⟩

/-- Runs `f` for the indices below `n` in order from `i`, threading a value. -/
def iterate [Monad m] (f : Nat → σ → m σ) : (n i : Nat) → σ → m σ
  | 0, _, acc => pure acc
  | n + 1, i, acc => do iterate f n (i + 1) (← f i acc)

/-- The value another account returned, when what it returned starts with
the encoding of a value of the type; the call fails otherwise.  For a
static type that is Solidity's check; for a dynamic one it is stricter, as
`Values.decode` is. -/
def received (τ : Ty) (out : List U256) : Except Failure τ.denote :=
  if τ.dynamic then
    match Values.decode [τ] out with
    | some (v, ()) => .ok v
    | none => .error .refused
  else if τ.valid (out.take τ.size) then .ok (τ.decode (out.take τ.size)) else .error .refused

/-- The ether a call carries, in wei. -/
def Ether.eval {m : Mutability} : Ether Ty.denote m → Context → Except Failure U256
  | .none, _ => pure 0
  | .some amount _, c => amount.eval c

/-- The flag form forgets the payload and restores the pre-call state
on failure. Argument evaluation happens outside this operation. -/
def CallStatus.finish (s : State) (r : Except Failure (List U256 × State)) :
    (status : CallStatus) → optParam (State → State) (fun post => post) →
      Except Failure (status.result.denote × State)
  | .bubble, resume => do
    let (_, after) ← r
    return ((), resume after)
  | .flag, resume => match r with
    | .ok (_, after) => .ok (true, resume after)
    | .error _ => .ok (false, resume s)

namespace Stmt

/-- A failed raw call rolls back payment and all callee effects. The
caller continues with the flag and ignores any response bytes. -/
def rawResult (env : Dispatch) (oracle : Oracle) (s : State)
    (xs : Values [.address, .u256, .bytes]) : Bool × State :=
  let (to, sent, data, ()) := xs
  let i : Interaction := ⟨to, sent, .raw data⟩
  match s.calling false env.self i env.gas with
  | .error _ => (false, s)
  | .ok made =>
    match oracle.respond env i made with
    | .error _ => (false, s)
    | .ok (_, after) => (true, after)

/-- Delegation retains the sender and value. Failure rolls back all
effects, including the record of the delegated frame. -/
def delegateResult (env : Dispatch) (oracle : Oracle) (s : State) (xs : Values [.address, .bytes]) :
    Bool × State :=
  let (to, data, ()) := xs
  match oracle.delegate env to data (s.record (.delegate to data env.gas)) with
  | .error _ => (false, s)
  | .ok after => (true, after)

/-- Reject oversize inputs before attempting creation. The address and
the effects of the attempt include a zero result with a consumed nonce. -/
def createResult (c : Context) (s : State) (req : CreationRequest)
    (resume : State → U256 → State → State := fun _ _ post => post) :
    Except Failure (Address × State) :=
  if req.init.length > 49152 then .error .refused
  else
    let (a, after) := c.oracle.create c.toEnv req (s.record (.create req))
    .ok (a, resume s 0 after)

/-- What a statement does in a context from a state.  A call to another
account first moves the ether it carries, which fails when the contract
holds less, then asks the context's oracle; a call of a view keeps the
state, as a static call does.  The expressions of a statement are computed
in the order it lists them. In a static frame an attempted effect aborts
the frame after its operands have been evaluated. A child receiving zero
value can still run and fail independently. During metered replay, the
resume function advances the local cursor after each attempted child.
It receives the initial state, required payment and settled state. -/
def run : Stmt Ty.denote ι τ → Context → State → optParam Bool false →
    optParam (State → U256 → State → State) (fun _ _ post => post) →
    Except Failure (τ.denote × State)
  | ret e, c, s, _, _ => do return (← e.eval c, s)
  | bind x k, c, s, static, resume => do
    let (v, s) ← x.run c s static resume
    (k v).run c s static resume
  | ite b t e, c, s, static, resume => do
    let chosen : Bool ← b.eval c
    if chosen then t.run c s static resume else e.run c s static resume
  | load (τ := τ) r, c, s, _, _ => do
    let path ← r.path.eval c
    return (s.read r.region r.name path τ, s)
  | store (τ := τ) r v, c, s, static, _ => do
    let path ← r.path.eval c
    let x ← v.eval c
    match static with
    | true => throw .refused
    | false => return ((), s.write r.region r.name path τ x)
  | revert e xs, c, _, _, _ => do throw (Failure.error e (← xs.encoded c))
  | panic code, _, _, _, _ => throw (.panic code)
  | emit e xs, c, s, static, _ => do
    let vs ← xs.values c
    match static with
    | true => throw .refused
    | false => return ((), s.log ⟨e, vs⟩)
  | loop n init body, c, s, static, resume => do
    let count : U256 ← n.eval c
    let start ← init.eval c
    iterate (fun i (acc, s) => (body (BitVec.ofNat 256 i) acc).run c s static resume) count.toNat 0
      (start, s)
  | call target sig ether xs gas, c, s, static, resume => do
    let to ← target.eval c
    let sent ← ether.eval c
    let ws ← xs.encoded c
    match static, sent != 0 with
    | true, true => throw .refused
    | _, _ => do
      let made ← s.calling sig.view c.self ⟨to, sent, .method sig ws⟩ gas
      let (out, after) ← c.oracle.respond ⟨c.toEnv, gas⟩ ⟨to, sent, .method sig ws⟩ made
      let value ← received sig.result out
      return (value, resume s sent (if sig.view then s else after))
  | staticCall xs gas, c, s, _, resume => do
    let (target, data, ()) ← xs.values c
    let (success, output) := c.oracle.staticCall ⟨c.toEnv, gas⟩ target data s
    return ((success, output, ()), resume s 0 s)
  | rawCall xs gas, c, s, static, resume => do
    let args ← xs.values c
    match static, args.2.1 != 0 with
    | true, true => throw .refused
    | _, _ => do
      let (ok, after) := rawResult ⟨c.toEnv, gas⟩ c.oracle s args
      return (ok, resume s args.2.1 after)
  | delegateCall xs gas, c, s, _, resume => do
    let (ok, after) := delegateResult ⟨c.toEnv, gas⟩ c.oracle s (← xs.values c)
    return (ok, resume s 0 after)
  | create xs, c, s, static, resume => do
    let (init, value, ()) ← xs.values c
    match static with
    | true => throw .refused
    | false => createResult c s ⟨value, init, none⟩ resume
  | create2 xs, c, s, static, resume => do
    let (init, salt, value, ()) ← xs.values c
    match static with
    | true => throw .refused
    | false => createResult c s ⟨value, init, some salt⟩ resume
  | transfer target amount gas status, c, s, static, resume => do
    let to ← target.eval c
    let sent ← amount.eval c
    match static, sent != 0 with
    | true, true => throw .refused
    | _, _ => do
      let i : Interaction := ⟨to, sent, .ether⟩
      status.finish s (s.calling false c.self i gas >>= c.oracle.respond ⟨c.toEnv, gas⟩ i) (resume s sent)
  | immutable, c, s, _, _ => .ok (ι.ty.decode c.immutables, s)
  | calldata, c, s, _, _ => .ok (c.input.data.toList, s)
  | hasCode account, c, s, _, _ => do
    let a ← account.eval c
    return (c.oracle.hasCode a (s.account c.self a), s)
  | balance account, c, s, _, _ => do return (s.holds c.self (← account.eval c), s)

end Stmt
end Omegyu
