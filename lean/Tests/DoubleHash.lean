import Examples.Crypto.DoubleHash
import Omegyu.Compile.Law.Sound.Native

/-!
# DoubleHash compiler regressions

Changing the second read to identity and allowing its address broke
`covered`. Changing the frozen price broke `message_bound`. Lowering the
execution bound by one broke `scheduled`. The controls passed. These proofs
assume the specified behavior of the SHA-256 precompile.
-/

namespace Tests.DoubleHash

open Omegyu Omegyu.Compile Examples.DoubleHash

private def messages := certify_equations contract [
  .method IDoubleHash.hash256.sig 1024 (.limits hashCost) ]

theorem covered {used : Slot.Footprint} {ctx : Context} {st : State}
    {R : Sim.Models ctx.self} {block : Evm.Block} {msg : Evm.Message} {run : Evm.Native}
    (registered : msg.tx.precompiles 2 = some run)
    (host : ∀ input s, ctx.oracle.staticCall ctx.toEnv 2 input s = Evm.Native.inspect run input) :
    contract.Covered used ctx (R.withNatives msg.tx) (machineChildren block msg) msg.data st := by
  have read : ∀ input s, Sim.Interacts (Sim.World contract.layout used (R.withNatives msg.tx))
      {ctx with input := msg.data} (machineChildren block msg) (.staticCall 2 input) s := by
    intro input s
    exact Sim.Inspects.native input registered
      (fun _ h => h.others.2 2 (by rw [registered]; simp)) (host input s)
  constructor
  · intro _ r mem
    change r ∈ (none : Option (Receiver contract.immutables)) at mem
    cases mem
  intro _ m found _ args _
  have mem : m ∈ contract.methods := List.mem_of_find?_eq_some found
  change m ∈ [IDoubleHash.hash256.sig.implement impl.hash256] at mem
  obtain rfl := List.mem_singleton.mp mem
  change Values [.bytes] at args
  obtain ⟨input, _⟩ := args
  change Stmt.Covered _ _ (impl.hash256 (.var input)).toStmt {ctx with input := msg.data} st
  simp only [impl, Std.Precompile.sha256, Std.Precompile.Internal.readWord,
    Std.Precompile.Internal.exactBytes, Std.Precompile.Internal.fetch, Std.Precompile.Internal.grant,
    Std.Precompile.Internal.malformed, Std.Precompile.Target.address,
    Expr.asBytes32, Expr.asWord, Expr.packBE, evm_simp, Stmt.Covered]
  simp at read
  simp [read]

/-- On the canonical wire encoding the selector, offset and length select
the schedule at the actual byte length, for every message in range. -/
theorem message_bound {calls : Compile.Calls} {fuel : Nat} {share : Bool}
    (build : Compile.Symbolic contract IDoubleHash.hash256.sig 1024 hashCost .auto calls fuel share)
    (message : List UInt8) (le : message.length ≤ 1024) :
    let n := (message.length + 31) / 32
    let memory := 15 + n
    build.quote (Request.method IDoubleHash.hash256.sig (Values.encode [.bytes] (message, ()))).data =
      some ⟨.total (11548 + 18 * n + memory * memory / 512), memory, 14⟩ := by
  dsimp only
  refine Eq.trans (b := some (build.atSize message.length)) ?_ ?price
  case price =>
    let n := (message.length + 31) / 32
    change some (Evm.Gas.Budget.mk (.total (11503 + 15 * n + Evm.Gas.Memory.price (15 + n)))
      (15 + n) 14) = _
    unfold Evm.Gas.Memory.price n
    congr 3
    omega
  let m : Resources.Measure := { offset := 36, units := .words, pointers := [(4, 32)] }
  have wire : Values.encode IDoubleHash.hash256.sig.params (message, ()) =
      32 :: BitVec.ofNat 256 message.length :: Bytes.pack message := by
    change Values.encode [.bytes] _ = _
    simp [Values.encode, Values.heads, Values.tails, Ty.dynamic, Ty.abi, Ty.encode]
    rfl
  refine build.quote_inputs (message, ()) (layout := Resources.Layout.single m 1024)
    (xs := [(0, message.length)]) rfl ?_ ?_
  · rw [wire]
    have lo : (1024 : Resources.Span).lo = 0 := rfl
    have hi : (1024 : Resources.Span).hi = 1024 := rfl
    simp [Resources.Layout.single, Resources.Walk.Encodes, Resources.Span.Contains,
      Resources.Measure.WordAt, m, lo, hi]
    omega
  · rw [wire, Request.data, ByteArray.size_append, size_selectorBytes, size_wordBytes]
    simp only [List.length_cons, Bytes.length_pack]
    omega

/-- Every canonical message in the test range selects a route with the
claimed execution, memory and stack limits on the compiled image. -/
theorem scheduled {q} (_ok : messages = .ok q) (message : List UInt8)
    (le : message.length ≤ 1024) :
    let n := (message.length + 31) / 32
    let memory := 15 + n
    let data := (Request.method IDoubleHash.hash256.sig (Values.encode [.bytes] (message, ()))).data
    ∃ route : Resources.Route, route.Selects data ∧
      Bounded contract q.program ⟨route,
        .total (11548 + 18 * n + memory * memory / 512), memory, 14⟩ Compile.Calls.prague.oracle := by
  obtain ⟨build, same⟩ := q.symbolic (sig := IDoubleHash.hash256.sig)
    (sizes := 1024) (price := hashCost) (parameter := .auto) List.mem_cons_self
  obtain ⟨selected, price⟩ := build.quote_iff.mp (message_bound build message le)
  obtain ⟨valid, _, found, fits⟩ := build.inspect selected
  refine ⟨_, valid, ?_⟩
  rw [← same, ← price]
  exact (inspector contract build.program Calls.prague.replies).bounded found fits

end Tests.DoubleHash
