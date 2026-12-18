import Omegyu.Ir.Free

/-!
# Checking shared code

`Code.share` keeps what its search returns only when `Outline.valid`
accepts it: a walk of that candidate beside the code it came from, whose
soundness `Omegyu/Ir/Law/Outline.lean` proves.  The search itself is not
proved, and need not be.

The candidate declares procedures around code.  The walk enters a body at
each invocation, the arguments standing for the parameters, and leaves it
at its `yield`, the names bound after the invocation standing for the
results; a stack of frames keeps what each invocation goes on with.  Every
other node must be the original's, up to names: each variable of the
candidate stands for an expression of the original's variables (`Ren`),
each join point for one of the original's, and a loop's next turn for the
original's.  The original declares no procedure, and neither invokes nor
yields.  A body is entered with no join point or loop of the code around
the invocation, and the frames are dropped in the scope of a join point
and in a loop's body, which a run never leaves.
-/

namespace Omegyu.Ir.Outline

/-- What the variables of the candidate are in the original: an expression
of the original's variables for those listed, and for the others, when
`same`, the original's variable of that name unless it is `lost`. -/
structure Ren where
  same : Bool := false
  lost : List Var := []
  map : List (Var × Expr) := []

namespace Ren

/-- Each variable is the original's of the same name. -/
def id : Ren := { same := true }

/-- What a variable of the candidate is in the original, if known. -/
def find (r : Ren) (v : Var) : Option Expr :=
  match r.map.lookup v with
  | some e => some e
  | none => if r.same && !r.lost.contains v then some (.var v) else none

/-- After the original sets a variable. -/
def kill (r : Ren) (a : Var) : Ren :=
  { r with lost := a :: r.lost, map := r.map.filter fun p => !p.2.free.contains a }

/-- After the original binds variables. -/
def kills (r : Ren) (vs : List Var) : Ren := vs.foldl kill r

/-- After the candidate sets a variable to what an expression of the
original is. -/
def push (r : Ren) (v : Var) (e : Expr) : Ren :=
  let map := r.map.filter (·.1 != v)
  if r.same ∧ e = .var v then { r with lost := r.lost.filter (· != v), map }
  else { r with lost := v :: r.lost, map := (v, e) :: map }

/-- After the candidate binds variables to what expressions of the original are. -/
def pushes (r : Ren) : List Var → List Expr → Ren
  | v :: vs, e :: es => (r.push v e).pushes vs es
  | _, _ => r

/-- After both bind variables, pairwise, to the same words. -/
def binds (r : Ren) : List Var → List Var → Ren
  | v' :: vs', v :: vs => ((r.kill v).push v' (.var v)).binds vs' vs
  | _, _ => r

/-- An expression of the candidate as one of the original. -/
def expr (r : Ren) : Expr → Option Expr
  | .lit w => some (.lit w)
  | .var v => r.find v
  | .env e => some (.env e)
  | .input op x => (r.expr x).map (.input op)
  | .un o x => (r.expr x).map (.un o)
  | .bin o x y =>
    match r.expr x, r.expr y with
    | some x, some y => some (.bin o x y)
    | _, _ => none
  | .tern o x y z =>
    match r.expr x, r.expr y, r.expr z with
    | some x, some y, some z => some (.tern o x y z)
    | _, _, _ => none

/-- Expressions of the candidate as the original's. -/
def exprs (r : Ren) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es =>
    match r.expr e, r.exprs es with
    | some x, some xs => some (x :: xs)
    | _, _ => none

end Ren

/-- Whether a join point of the candidate stands for one of the original:
the latest pair that names either names both. -/
def pairs : List (Join × Join) → Join → Join → Bool
  | [], _, _ => false
  | (x, y) :: rest, a, b => if x = a ∨ y = b then x = a ∧ y = b else pairs rest a b

/-- A procedure of the candidate: its name, parameters and body. -/
abbrev Entry := Proc × List Var × Code

/-- The parameters and body of the procedure a name stands for, and the
procedures declared around it. -/
def lookupProc : List Entry → Proc → Option (List Var × Code × List Entry)
  | [], _ => none
  | (p, ps, body) :: rest, q => if p = q then some (ps, body, rest) else lookupProc rest q

/-- What the walk goes on with when a procedure yields: its state at the
invocation, the names of the results and the code after it. -/
structure Frame where
  procs : List Entry
  ren : Ren
  joins : List (Join × Join)
  loop : Bool
  outs : List Var
  rest : Code

/-- The frames after the original binds variables. -/
def killFrames (fs : List Frame) (vs : List Var) : List Frame :=
  fs.map fun f => { f with ren := f.ren.kills vs }

/-- Whether the candidate does what the original does, given the
procedures in scope, the renaming, the pairs of join points, whether both
continue the same loop, and the frames of the invocations the walk is in;
`n` bounds its depth. -/
def walk : Nat → List Entry → Ren → List (Join × Join) → Bool → List Frame → Code → Code → Bool
  | 0, _, _, _, _, _, _, _ => false
  | n + 1, T, r, L, nx, fs, C, O =>
    match C with
    | .invoke q args outs rest =>
      match lookupProc T q, r.exprs args with
      | some (ps, body, T'), some es =>
        ps.length = es.length &&
          walk n T' (Ren.pushes {} ps es) [] false (⟨T, r, L, nx, outs, rest⟩ :: fs) body O
      | _, _ => false
    | .yield results =>
      match fs, r.exprs results with
      | f :: fs, some es =>
        f.outs.length = es.length &&
          walk n f.procs (f.ren.pushes f.outs es) f.joins f.loop fs f.rest O
      | _, _ => false
    | .let_ v' e' rest' =>
      match O with
      | .let_ v e rest =>
        r.expr e' = some e && walk n T (r.binds [v'] [v]) L nx (killFrames fs [v]) rest' rest
      | _ => false
    | .sload v' g' k' rest' =>
      match O with
      | .sload v g k rest =>
        g' = g && r.expr k' = some k &&
          walk n T (r.binds [v'] [v]) L nx (killFrames fs [v]) rest' rest
      | _ => false
    | .sstore g' k' w' rest' =>
      match O with
      | .sstore g k w rest =>
        g' = g && r.exprs [k', w'] = some [k, w] && walk n T r L nx fs rest' rest
      | _ => false
    | .mload v' o' rest' =>
      match O with
      | .mload v o rest =>
        r.expr o' = some o && walk n T (r.binds [v'] [v]) L nx (killFrames fs [v]) rest' rest
      | _ => false
    | .mstore o' w' rest' =>
      match O with
      | .mstore o w rest => r.exprs [o', w'] = some [o, w] && walk n T r L nx fs rest' rest
      | _ => false
    | .mstore8 o' w' rest' =>
      match O with
      | .mstore8 o w rest => r.exprs [o', w'] = some [o, w] && walk n T r L nx fs rest' rest
      | _ => false
    | .mcopy a' b' k' rest' =>
      match O with
      | .mcopy a b k rest => r.exprs [a', b', k'] = some [a, b, k] && walk n T r L nx fs rest' rest
      | _ => false
    | .calldatacopy a' b' k' rest' =>
      match O with
      | .calldatacopy a b k rest =>
        r.exprs [a', b', k'] = some [a, b, k] && walk n T r L nx fs rest' rest
      | _ => false
    | .codecopy a' b' k' rest' =>
      match O with
      | .codecopy a b k rest =>
        r.exprs [a', b', k'] = some [a, b, k] && walk n T r L nx fs rest' rest
      | _ => false
    | .returndatacopy a' b' k' rest' =>
      match O with
      | .returndatacopy a b k rest =>
        r.exprs [a', b', k'] = some [a, b, k] && walk n T r L nx fs rest' rest
      | _ => false
    | .returndatasize v' rest' =>
      match O with
      | .returndatasize v rest => walk n T (r.binds [v'] [v]) L nx (killFrames fs [v]) rest' rest
      | _ => false
    | .alloc v' k' rest' =>
      match O with
      | .alloc v k rest =>
        r.expr k' = some k && walk n T (r.binds [v'] [v]) L nx (killFrames fs [v]) rest' rest
      | _ => false
    | .keccak v' o' k' rest' =>
      match O with
      | .keccak v o k rest =>
        r.exprs [o', k'] = some [o, k] &&
          walk n T (r.binds [v'] [v]) L nx (killFrames fs [v]) rest' rest
      | _ => false
    | .log ts' o' k' rest' =>
      match O with
      | .log ts o k rest =>
        r.exprs (o' :: k' :: ts') = some (o :: k :: ts) && walk n T r L nx fs rest' rest
      | _ => false
    | .call ok' st' t' w' o' k' out' size' rest' =>
      match O with
      | .call ok st t w o k out size rest =>
        st' = st && r.exprs [t', w', o', k', out', size'] = some [t, w, o, k, out, size] &&
          walk n T (r.binds [ok'] [ok]) L nx (killFrames fs [ok]) rest' rest
      | _ => false
    | .create v' w' o' len' salt' rest' =>
      match O with
      | .create v w o len salt rest =>
        r.exprs (w' :: o' :: len' :: salt'.toList) = some (w :: o :: len :: salt.toList) &&
          walk n T (r.binds [v'] [v]) L nx (killFrames fs [v]) rest' rest
      | _ => false
    | .extcodesize v' a' rest' =>
      match O with
      | .extcodesize v a rest =>
        r.expr a' = some a && walk n T (r.binds [v'] [v]) L nx (killFrames fs [v]) rest' rest
      | _ => false
    | .balance v' a' rest' =>
      match O with
      | .balance v a rest =>
        r.expr a' = some a && walk n T (r.binds [v'] [v]) L nx (killFrames fs [v]) rest' rest
      | _ => false
    | .branch b' x' y' =>
      match O with
      | .branch b x y =>
        r.expr b' = some b && walk n T r L nx fs x' x && walk n T r L nx fs y' y
      | _ => false
    | .join j' ps' body' scope' =>
      match O with
      | .join j ps body scope =>
        ps'.length = ps.length && walk n T (r.binds ps' ps) L nx (killFrames fs ps) body' body &&
          walk n T r ((j', j) :: L) nx [] scope' scope
      | _ => false
    | .jump j' args' =>
      match O with
      | .jump j args => pairs L j' j && r.exprs args' = some args
      | _ => false
    | .loop k' i' st' init' body' after' =>
      match O with
      | .loop k i st init body after =>
        r.exprs (k' :: init') = some (k :: init) && st'.length = st.length &&
          walk n T ((r.binds [i'] [i]).binds st' st) L true [] body' body &&
          walk n T (r.binds st' st) L nx (killFrames fs st) after' after
      | _ => false
    | .continue_ xs' =>
      match O with
      | .continue_ xs => nx && r.exprs xs' = some xs
      | _ => false
    | .proc .. => false
    | .stop =>
      match O with
      | .stop => true
      | _ => false
    | .ret o' k' =>
      match O with
      | .ret o k => r.exprs [o', k'] = some [o, k]
      | _ => false
    | .revert o' k' =>
      match O with
      | .revert o k => r.exprs [o', k'] = some [o, k]
      | _ => false
    | .limit b' p' n' =>
      match O with
      | .limit b p n => b' = b && r.exprs [p', n'] = some [p, n]
      | _ => false
    | .panic code' =>
      match O with
      | .panic code => code' = code
      | _ => false
    | .bubble =>
      match O with
      | .bubble => true
      | _ => false
    | .deploy =>
      match O with
      | .deploy => true
      | _ => false

/-- Whether the candidate, its procedures declared around its code, does
what the original does, the procedures `T` declared around both. -/
def top (n : Nat) (T : List Entry) : Code → Code → Bool
  | .proc q ps body scope, O => top n ((q, ps, body) :: T) scope O
  | C, O => walk n T Ren.id [] true [] C O

/-- The nodes of code. -/
def nodes : Code → Nat
  | .let_ _ _ r | .sload _ _ _ r | .sstore _ _ _ r | .mload _ _ r | .mstore _ _ r
  | .mstore8 _ _ r | .mcopy _ _ _ r | .calldatacopy _ _ _ r | .codecopy _ _ _ r
  | .returndatacopy _ _ _ r | .returndatasize _ r | .alloc _ _ r | .keccak _ _ _ r
  | .log _ _ _ r | .call _ _ _ _ _ _ _ _ r | .create _ _ _ _ _ r
  | .extcodesize _ _ r | .balance _ _ r
  | .invoke _ _ _ r => 1 + nodes r
  | .branch _ a b | .join _ _ a b | .loop _ _ _ _ a b | .proc _ _ a b => 1 + nodes a + nodes b
  | _ => 1

/-- Whether code with procedures does what the original does.  A path of
the walk passes each node of the original at most once, and between two
leaves and enters at most twice as many bodies as there are procedures,
when every body passes a node of the original before it yields, as those
the search makes do: the bound is above that. -/
def valid (original candidate : Code) : Bool :=
  top ((nodes original + 1) * (nodes candidate + 1)) [] candidate original

end Omegyu.Ir.Outline
