import Omegyu.Logic.Handler
import Omegyu.Std.Finance.AMM.Factory
import Omegyu.Std.Finance.AMM.CoreLaw
import Omegyu.Logic.Create3World

/-! # Canonical CREATE3 pools and permanent registration

The deployed address uses only the factory, the canonical pair key and
fixed relay. `Factory.creates` discharges the deployment premise in a
world with the factory installed, registered relay and recognized images.
Distinct keys additionally rely on hash binding for the two encodings.

With a passing control, using a constant deployment salt, inverting the
duplicate guard, storing the caller or exchanging event tokens broke
`deployed`. Keeping scales in place broke `ordered`. A constant getter
broke `routes` and a constant lookup key broke `lookup`. Zeroing the salt
for nonzero token X broke `salt_ok`.
-/

namespace Omegyu.Std.AMM.Factory

def payload (p : Pair) : List UInt8 :=
  Bytes.unpack (Values.encode [Ty.of Pair] (toVal p, ()))

def key (p : Pair) : U256 := U256.ofBytes (Keccak.hash ⟨(payload (canonical p)).toArray⟩)

def initCode (image : Blueprint AMM.contract) (p : Pair) :=
  image.code.creation.data.toList ++ payload (canonical p)

def predict (creator : Address) (p : Pair) := Create3.predict creator (key p)

def atKey (s : State) (i : U256) : Address := (s.root Registry).pools i

theorem unordered (p : Pair) (distinct : p.tokenX ≠ p.tokenY) :
    canonical (reverse p) = canonical p := by
  unfold canonical reverse
  dsimp
  split <;> split <;> first | rfl | bv_omega

theorem identity (p : Pair) (distinct : p.tokenX ≠ p.tokenY) (creator : Address) :
    key (reverse p) = key p ∧ predict creator (reverse p) = predict creator p := by
  simp only [predict, key, unordered p distinct, and_self]

variable {ι : Operand} {c : Context} {s post : State} {ρ : Ty} {z : ρ.denote}
  {p : Pair} {image : Blueprint AMM.contract}

theorem salt_ok :
    (saltOf (V := Ty.denote) (.var (toVal p))).eval c =
      .ok (U256.ofBytes (Keccak.hash ⟨(payload p).toArray⟩)) := rfl

theorem ordered {k : Pair.Expr Ty.denote → Stmt Ty.denote ι ρ} :
    (order (.var (toVal p)) ρ k).run c s =
      (k (.var (toVal (canonical p)))).run c s := by
  simp only [order, pure]
  simp only [Pair.Expr.mk, Pair.Expr.tokenX, Pair.Expr.tokenY, Pair.Expr.curve,
    Curve.Expr.mk, Curve.Expr.scaleX, Curve.Expr.scaleY, Curve.Expr.amplification, evm_simp,
    Values.get]
  simp only [decide_eq_true_eq]
  split <;> rename_i h
  · rw [canonical, ite_eq_left (show p.tokenX < p.tokenY from h)]
    rfl
  · rw [canonical, ite_eq_right (show ¬p.tokenX < p.tokenY from h)]
    rfl

theorem routes (image : Blueprint AMM.contract) :
    (factory image).entries =
      [IFactory.getPool.sig.implement getPool,
       IFactory.createPool.sig.implement (createPool image)].map
        (·.around Lock.all) ∧ (factory image).receive = none ∧
      (factory image).calls = [.create2, .raw] ∧ (factory image).pays = false := by
  exact ⟨rfl, rfl, of_decide_eq_true rfl, rfl⟩

theorem refused (image : Blueprint AMM.contract) :
    (factory image).All (Lock.Refused Lock.default) := by
  intro m installed
  rw [(routes image).1] at installed
  obtain ⟨method, _, rfl⟩ := List.mem_map.mp installed
  exact Lock.all_refused Lock.default method

theorem lookup (image : Blueprint AMM.contract) (p : Pair) (free : s.get Lock.default.place = false) :
    ((factory image).handler IFactory.getPool.sig).run (toVal p) c s = .ok (atKey s (key p), s) := by
  refine (Lock.all_view Lock.default (IFactory.getPool.sig.implement getPool) rfl
    (toVal p, ()) c s free).trans ?_
  change (getPool (.var (toVal p))).toStmt.run c s = _
  simp only [getPool, Code.toStmt, bind]
  erw [ordered]
  simp only [salt_ok, registry, evm_simp]
  rfl

/-- Bind the creation images used by this instance to their source
constructors. A missing registration makes that creation fail. -/
structure Creates (c : Context) (image : Blueprint AMM.contract) : Prop where
  deploy : ∀ (p : Pair) (start : State) (child : Address) (after : State),
    Create3.Deployment c start (initCode image p) (key p) 0 child after →
    child = predict c.self p ∧ after.storage = start.storage ∧
      c.self ≠ child ∧ (canonical p).curve.Valid ∧
      (canonical p).tokenX < (canonical p).tokenY ∧ (canonical p).tokenX ≠ 0 ∧
      (after.others child).immutables = (Ty.of Pair).encode (toVal (canonical p))

theorem readKey (s : State) (i : U256) :
    atKey s i = s.get ((Root.of Registry).place.get i) := rfl

theorem key_frame {a b : State} (same : a.storage = b.storage) (j : U256) :
    atKey a j = atKey b j := by
  simp [readKey, evm_simp, State.read, State.region, same]

def announced (p : Pair) (child : Address) : Emitted :=
  let pair := canonical p
  ⟨Event.PoolCreated.decl, (pair.tokenX, pair.tokenY, child,
    pair.curve.amplification, pair.curve.scaleX, pair.curve.scaleY, ())⟩

theorem deployed {child : Address} (trust : Creates c image)
    (ok : ((factory image).handler IFactory.createPool.sig).run (toVal p) c s = .ok (child, post)) :
    atKey s (key p) = 0 ∧ child ≠ 0 ∧ child = predict c.self p ∧
    atKey post (key p) = child ∧
    (∀ j, j ≠ key p → atKey post j = atKey s j) ∧
    c.oracle.hasCode child (post.others child) ∧ (canonical p).curve.Valid ∧
    (canonical p).tokenX < (canonical p).tokenY ∧ (canonical p).tokenX ≠ 0 ∧
    (post.others child).immutables = (Ty.of Pair).encode (toVal (canonical p)) ∧
    post.logs.head? = some (announced p child) ∧ post.get Lock.default.place = false := by
  obtain ⟨_, released, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IFactory.createPool.sig.implement (createPool image)) (by exact of_decide_eq_true rfl)
    (args := (toVal p, ())) (value := child) ok
  change (createPool image (.var (toVal p))).toStmt.run c _ = .ok (child, mid) at ran
  simp only [createPool, Code.toStmt, bind, pure] at ran
  rw [ordered] at ran
  simp only [salt_ok, registry, evm_simp] at ran
  simp at ran
  obtain ⟨fresh, run⟩ := ran
  have encoded : (image.initCode (V := Ty.denote) (.var (toVal (canonical p)), ())).eval c =
      .ok (initCode image p) := rfl
  simp only [Blueprint.create3] at run
  obtain ⟨a, after, dep, tail⟩ := Create3.deployed encoded
    (k := .var (key p)) (v := .const 0) rfl rfl run
  obtain ⟨address, frame, apart, valid, sorted, token, bound⟩ := trust.deploy p _ _ _ dep
  have code := dep.code
  rw [State.account, ite_eq_right (Ne.symm apart)] at code
  simp only [Pair.Expr.tokenX, Pair.Expr.tokenY, Pair.Expr.curve, Curve.Expr.amplification,
    Curve.Expr.scaleX, Curve.Expr.scaleY, evm_simp, Values.get] at tail
  simp at tail
  obtain ⟨rfl, rfl⟩ := tail
  refine ⟨fresh, dep.live, address, ?_, ?_, code, valid, sorted, token, bound, rfl, released⟩
  · simp [readKey, key, evm_simp]
  · intro j ne
    simp [key] at ne
    simp [readKey, evm_simp, ne]
    exact key_frame (b := s) frame j

/-- Every installed method preserves every previously assigned slot. -/
theorem permanent (trust : Creates c image)
    (m : Method (factory image).immutables) (installed : m ∈ (factory image).entries)
    (args : Values m.params)
    (v : m.result.denote) (ok : m.call args c s = .ok (v, post))
    (i : U256) (taken : atKey s i ≠ 0) : atKey post i = atKey s i := by
  rw [(routes image).1] at installed
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at installed
  rcases installed with rfl | rfl
  · rw [Method.view_state _ rfl ok]
  · obtain ⟨⟨x, y, ⟨a, sx, sy, _⟩, _⟩, _⟩ := args
    let request : Pair := ⟨x, y, ⟨a, sx, sy⟩⟩
    obtain ⟨fresh, _, _, _, other, _⟩ := deployed (p := request) trust ok
    exact other i (fun eq => taken (eq.symm ▸ fresh))

theorem duplicate (p : Pair) (free : s.get Lock.default.place = false)
    (taken : atKey s (key p) ≠ 0) :
    ((factory image).handler IFactory.createPool.sig).run (toVal p) c s =
      .error (.error Error.AlreadyCreated.decl []) := by
  refine (Lock.holding_call Lock.default Lock.all rfl
    (IFactory.createPool.sig.implement (createPool image)) (by exact of_decide_eq_true rfl)
    (toVal p, ()) c s free).trans ?_
  change ((createPool image (.var (toVal p))).toStmt.run c _).map _ = _
  simp only [createPool, Code.toStmt, bind, pure]
  erw [ordered]
  simp only [salt_ok, registry, evm_simp]
  split
  · rename_i found
    exact absurd (of_decide_eq_true found) taken
  · rfl

/-- The linked artifact always embeds exactly the compiler output. -/
theorem linked_code {deployer : Contract} (ok : linked = .ok deployer) :
    ∃ b : Blueprint AMM.contract, deployer = factory b ∧
      Compile.compile AMM.contract = .ok b.code := by
  simp only [linked, Contract.blueprint] at ok
  split at ok
  · rename_i code built
    cases ok
    exact ⟨⟨code, .inl built⟩, rfl, built⟩
  · cases ok

end Omegyu.Std.AMM.Factory
