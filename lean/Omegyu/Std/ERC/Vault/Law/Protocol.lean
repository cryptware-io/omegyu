import Omegyu.Compile.Law.Sound.Launch
import Omegyu.Std.ERC.Vault.Law.Backing
import Omegyu.Std.ERC.Vault.Law.Resources

/-!
# Vault and token transactions

The same registration supplies the payment laws and the linked prices.
Both dispatch tables are open to every sender except the vault itself.
The vault can spend its reserve only through its own handlers.

With passing controls, aliasing the addresses broke `registered` and
`launchVault`. Substituting the host for the asset broke both configuration
proofs. Admitting the vault as a sender broke `entries` and `protocol`.
Removing the registrations broke `protects`. Starting with nonzero storage
or reading the owner's store broke `starts_empty` and `launchToken`.
Dropping the gas requirement or ceiling broke `funding` and `history`.
-/

namespace Omegyu.Std.Vault.Pricing

open Compile Dsl

variable {asset vault : Address} {limits : List MethodLimit} (p : Pricing asset limits)
  {foreign : World}

def assetsNetwork : Network .prague :=
  Network.empty.install asset p.payments.provider.endpoint

/-- Use the constructor address for both the reserve and the price table. -/
def network (vault : Address) : Network .prague :=
  p.assetsNetwork.install vault p.pool

theorem registered (apart : vault ≠ asset) : p.payments.provider.Registered (p.network vault) := by
  change (p.network vault).lookup asset = some p.payments.provider.endpoint
  simp only [network, assetsNetwork, Network.lookup_install, apart, ↓reduceIte]

theorem configured {c : Context} (installed : c.immutables = p.pool.words) :
    underlying c = asset := by
  unfold underlying Context.immutable
  rw [installed]
  let ty := Ty.of Config
  change (ofVal (ty.decode (ty.encode (asset, 24, ()))) : Config).asset = _
  rw [Ty.decode_encode ty _ (Ty.fits_of_static _ _ rfl)]
  rfl

private theorem entries {w : World} (apart : vault ≠ asset) (amount : U256)
    (pays : w.Provides p.payments.provider.promise) :
    contract.All (Stores.Preserves (Backed (Token.reserve amount) vault asset) fun c =>
      c.self = vault ∧ c.immutables = p.pool.words ∧ (∃ d, c.oracle = w.oracle d) ∧
      c.caller ≠ vault) := by
  intro m mem args c s v post cfg prior ok
  obtain ⟨host, words, ⟨depth, oracle⟩, other⟩ := cfg
  have exactPay : (Token.reserve amount).Pays asset c.oracle := by
    rw [oracle]
    exact pays depth amount
  exact backing m mem args c s v post
    ⟨host, p.configured words, host ▸ apart, host ▸ Ne.symm other, exactPay⟩ prior ok

/-- A protocol that uses this vault can in turn rely on backing after
any successful call. Its only dependency is the asset's payment law. -/
def provider (apart : vault ≠ asset) : Provider .prague where
  address := vault
  endpoint := p.pool
  needs := p.payments.provider.promise
  promise o := ∀ amount, Provider.Protects vault p.pool.words (· ≠ vault)
    (Backed (Token.reserve amount) vault asset) o
  prove _ known children depth amount :=
    Provider.protects (e := p.pool) (allow := (· ≠ vault))
      (P := Backed (Token.reserve amount) vault asset) known (p.entries apart amount children) depth

/-- Use the same linked table when pricing a call from a third contract. -/
def method (apart : vault ≠ asset) (sig : Sig)
    (installed : sig ∈ contract.methods.map Method.sig := by decide +kernel) :
    (p.provider apart).Method sig (p.payments.bind sig) :=
  ⟨p.table.get sig installed⟩

/-- Any enclosing network can use both providers. No assumption about
payment behavior remains when both registrations are present. -/
theorem protects {net : Network .prague} (apart : vault ≠ asset)
    (pool : (p.provider apart).Registered net)
    (token : p.payments.provider.Registered net) :
    (net.source foreign).Provides (p.provider apart).promise :=
  (p.provider apart).provides pool (p.payments.provider.provides token)

/-- Prove the joint invariant for every installed entry at either
address. The foreign world is arbitrary. -/
theorem protocol (apart : vault ≠ asset) (amount : U256) :
    (p.network vault).Preserves foreign (fun c => c.caller ≠ vault)
      (Backed (Token.reserve amount) vault asset) := by
  have pays := p.payments.provider.provides (foreign := foreign) (p.registered apart)
  intro a ep hit
  rw [network, Network.lookup_install, assetsNetwork, Network.lookup_install] at hit
  split at hit
  · rename_i eq
    subst a
    cases hit
    exact p.entries apart amount pays
  split at hit
  · rename_i eq
    subst a
    cases hit
    intro m mem args c s v post cfg prior ok
    obtain ⟨host, _, _, other⟩ := cfg
    rw [host, Backed, State.stores_self, State.stores_other _ apart] at prior ⊢
    obtain ⟨guard, noLoss, outside⟩ := Token.independent (info := ⟨"Token", "TKN", 18⟩)
      (amount := amount) m mem (Ne.symm other) prior.guard ok
    rw [outside]
    exact ⟨prior.shares, Nat.le_trans prior.covered noLoss, guard⟩
  · simp [Network.lookup, Network.empty] at hit

/-- The constructor only queries metadata. Even a pre-funded address
starts with no shares or accounted assets and all other stores intact. -/
theorem starts_empty {c : Context} {s post : Omegyu.State} {data : ByteArray}
    (fresh : s.storage = fun _ => 0) (ok : contract.deploy c data s = .ok post) :
    post.storage = (fun _ => 0) ∧ post.others = s.others := by
  obtain ⟨args, v, after, _, run, rfl⟩ := Contract.deploy_entry ok
  have quiet : (Fn.apply contract.ctor args).ReadOnly := by
    obtain ⟨a, _⟩ := args
    exact .bind (.call _ _ _ _ rfl) (fun _ => .ret _)
  have same := quiet.indexed.state _ _ _ _ run
  subst after
  exact ⟨fresh, rfl⟩

theorem configured_by_constructor {c : Context} {s post : Omegyu.State} {data : ByteArray}
    (token : Values.read [.address] data 0 = some (asset, ()))
    (source : ∃ depth, c.oracle = (p.assetsNetwork.source foreign).oracle depth)
    (ok : contract.deploy c data s = .ok post) :
    post.immutables = p.pool.words := by
  obtain ⟨args, v, after, read, run, rfl⟩ := Contract.deploy_entry ok
  rw [show Values.read contract.ctorParams data 0 = some (asset, ()) from token] at read
  cases read
  have called := Stmt.indexed_ok _ run
  change (init (.var asset) _ Stmt.ret).run _ _ = _ at called
  simp only [init, evm_simp] at called
  simp at called
  obtain ⟨depth, oracle⟩ := source
  rw [oracle] at called
  have known : (p.assetsNetwork.source foreign).code asset = some Token.contract.respond :=
    Network.source_known (e := p.payments.provider.endpoint) (by
      simp only [assetsNetwork, Network.lookup_install, ↓reduceIte])
  let m := Token.contract.handler IERC20Metadata.decimals.sig
  obtain ⟨_, before, called⟩ := (Except.bind_eq_ok ..).mp called
  cases before
  obtain ⟨⟨out, next⟩, answered, rest⟩ := (Except.bind_eq_ok ..).mp called
  obtain ⟨_, decimals, _, _, executed, reply, _⟩ := World.called (C := Token.contract) known m rfl
    () rfl (by change 32 * 0 < 2 ^ 256; decide) answered
  have expected : decimals = (18 : U8) := by cases executed; rfl
  rw [reply, expected] at rest
  cases rest
  rfl

open Network

variable {used : Domain} {start first last : Position} {x : Launch} {amount : U256}
  {domain : Invocation.Continuation .prague}

/-- The first creation establishes custody for every future vault
address. The supply is read from the actual constructor payload. -/
theorem launchToken (ok : x.Admitted Network.empty used foreign start asset p.payments.token)
    (size : p.payments.provider.endpoint.code.size < 2^256) :
    Deployment.Holds p.payments.token.deployment x.receipt ∧
    ∃ (initial : Position) (issued : U256), initial.world = x.receipt.settled ∧
      Values.read [.u256] x.args 0 = some (issued, ()) ∧
      p.assetsNetwork.RepresentsAll used initial.stores initial.world ∧
      ∀ owner, Token.Custody owner issued { storage := initial.stores asset } := by
  have prior : (Network.empty (calls := .prague)).RepresentsAll used start.stores start.world := by
    constructor <;> intro a ep hit <;> simp [Network.lookup, Network.empty] at hit
  obtain ⟨bound, s, post, fresh, _, ran, install⟩ := Launch.sound prior ok
  obtain ⟨issued, read, safe⟩ := Token.initial fresh ran
  have words : post.immutables = p.payments.provider.endpoint.words := by
    obtain ⟨_, _, _, _, _, rfl⟩ := Contract.deploy_entry ran
    rfl
  refine ⟨bound, x.advance asset post, issued, rfl, read, install () words size, fun owner => ?_⟩
  simp only [Launch.advance, State.stores_self]
  exact ⟨(safe owner).fixed, (safe owner).total, (safe owner).safe⟩

/-- A successful vault deployment establishes exact share accounting
and coverage, even if the vault already owns some of the supply. -/
theorem launchVault (apart : vault ≠ asset)
    (prior : p.assetsNetwork.RepresentsAll used start.stores start.world)
    (safe : Token.Custody vault amount { storage := start.stores asset })
    (ok : x.Admitted p.assetsNetwork used foreign start vault p.vault)
    (token : Values.read [.address] x.args 0 = some (asset, ()))
    (size : p.pool.code.size < 2^256) :
    Deployment.Holds p.vault.deployment x.receipt ∧
    ∃ initial : Position, initial.world = x.receipt.settled ∧
      (p.network vault).RepresentsAll used initial.stores initial.world ∧
      Backed (Token.reserve amount) vault asset initial.stores := by
  obtain ⟨bound, s, post, fresh, other, ran, install⟩ := Launch.sound prior ok
  have words := p.configured_by_constructor (foreign := foreign) token ⟨x.depth, rfl⟩ ran
  obtain ⟨empty, kept⟩ := starts_empty fresh ran
  refine ⟨bound, x.advance vault post, rfl, install (asset, 24, ()) words size, ?_⟩
  change Backed _ _ _ (post.stores vault)
  rw [backed_here apart, empty, kept, other]
  exact ⟨Totals.empty (fun _ => rfl), Nat.zero_le _, safe⟩

/-- A registered vault call uses the certified price for the selected
signature. A transaction still has to satisfy the child requirements. -/
def request (vault : Address) (sig : Sig) (installed : sig ∈ contract.methods.map Method.sig)
    (block : Evm.Block) {tx : Evm.Gas.Envelope} (receipt : Evm.Gas.Receipt tx) :
    Network.Event (p.network vault) where
  address := vault
  endpoint := p.pool
  registered := by simp only [network, Network.lookup_install, ↓reduceIte]
  block := block
  tx := tx
  receipt := receipt
  budget := (p.table.get sig installed).price.budget

theorem funding (sig : Sig) (installed : sig ∈ contract.methods.map Method.sig)
    {block : Evm.Block} {tx : Evm.Gas.Envelope} {receipt : Evm.Gas.Receipt tx} {w : Evm.World}
    (selected : (Resources.Route.method sig).Selects tx.data)
    (backed : Dependency.Assumes (p.payments.bind sig) (entry p.pool block w vault receipt))
    (enough : (p.table.get sig installed).price.bound.total.gas ≤ tx.budget .prague) :
    (p.request vault sig installed block receipt).Funding w :=
  .linked (p.table.get sig installed) selected (rule := (p.vault.plan.ruleFor tx.data).val)
    rfl rfl backed enough

/-- Across any admitted sequence at either address the reserve covers
all recorded assets, both ledgers account for every unit and the sum
of billed gas stays within the sum of the transaction ceilings. -/
theorem history (apart : vault ≠ asset)
    (closed : (p.network vault).Closed used domain)
    (installed : (p.network vault).RepresentsAll used first.stores first.world)
    (initial : Backed (Token.reserve amount) vault asset first.stores)
    {xs : List (Network.Event (p.network vault))}
    (run : ((p.network vault).system used domain foreign (fun c => c.caller ≠ vault)
      first).Run first xs last) :
    (p.network vault).RepresentsAll used last.stores last.world ∧
    Backed (Token.reserve amount) vault asset last.stores ∧
    (∀ x ∈ xs, x.budget.Holds 0 x.receipt.events) ∧
    (xs.map fun x => x.receipt.gasUsed).sum ≤ (xs.map Network.Event.ceiling).sum :=
  (p.protocol apart amount).history closed installed initial run

end Omegyu.Std.Vault.Pricing
