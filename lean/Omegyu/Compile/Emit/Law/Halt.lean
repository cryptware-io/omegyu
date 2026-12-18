import Omegyu.Compile.Emit.Law.Shape

/-!
# Ends the walk recognises by their shape

`walk_panic` and `walk_deploy` prove `WalkOk` for `Panic(code)` and for a
constructor's return of the runtime code; `walk_bubble_short` proves the
revert with the data the last call returned, for data shorter than
`2 ^ 256` bytes, the only data a word can count, and `walk_bubble` takes
that bound from `Base`.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13. Replayed with passing controls on 2026-12-14. Checking
the panic range separately gives a false offset equality for byte 29.

| Mutation | Rejected at |
|---|---|
| `Panic(code)` reverts from byte 29 | `walk_panic` (offset check) |
| a constructor copies the code from one byte past its end | `walk_deploy` |
| `bubble` swaps the revert's offset and size | `walk_bubble_short` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem walk_panic_inv {p : Prog} {ctx : Ctx} {code : Nat} {S : Sym} {recs : List Record}
    (h : walk p ctx (.panic code) S = .ok recs) :
    ∃ S1, terminal p (panicAtoms code) (2 * p.fuel) S = .ok S1 := by
  rw [walk] at h
  obtain ⟨S1, ht, _⟩ := bind_eq_ok h
  exact ⟨S1, ht⟩

theorem walk_bubble_inv {p : Prog} {ctx : Ctx} {S : Sym} {recs : List Record}
    (h : walk p ctx .bubble S = .ok recs) :
    ∃ S1, terminal p bubbleAtoms (2 * p.fuel) S = .ok S1 := by
  rw [walk] at h
  obtain ⟨S1, ht, _⟩ := bind_eq_ok h
  exact ⟨S1, ht⟩

theorem walk_deploy_inv {p : Prog} {ctx : Ctx} {S : Sym} {recs : List Record}
    (h : walk p ctx .deploy S = .ok recs) :
    ∃ S1, terminal p (deployAtoms p.cert.runtimeSize) (2 * p.fuel) S = .ok S1 := by
  rw [walk] at h
  obtain ⟨S1, ht, _⟩ := bind_eq_ok h
  exact ⟨S1, ht⟩

namespace Setting

/-- `Panic(code)`: the selector and the code stored at 0, the 36 bytes from
28 reverted with. -/
theorem walk_panic {E : Setting} (ok : E.Ok) {ctx : Ctx} {code : Nat} {S : Sym}
    {recs : List Record} (h : walk E.prog ctx (.panic code) S = .ok recs) :
    E.WalkOk ctx (.panic code) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ht⟩ := walk_panic_inv h
  obtain ⟨ν1, f1, r1, rel1, sh⟩ := terminal_sound ok _ _ ht rel
  right
  apply r1
  rw [← rel1.pc] at sh
  obtain ⟨⟨a0, g0, t0⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a1, g1, t1⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a2, g2, t2⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a3, g3, t3⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a4, g4, t4⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a5, g5, t5⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a6, g6, t6⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a7, g7, t7⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a8, g8, t8⟩, -⟩ := shaped_cons sh
  obtain ⟨_, rfl⟩ := isPush_true t0
  obtain ⟨_, rfl⟩ := isPush_true t1
  obtain rfl := isOp_true t2
  obtain ⟨_, rfl⟩ := isPush_true t3
  obtain ⟨_, rfl⟩ := isPush_true t4
  obtain rfl := isOp_true t5
  obtain ⟨_, rfl⟩ := isPush_true t6
  obtain ⟨_, rfl⟩ := isPush_true t7
  obtain rfl := isOp_true t8
  refine Good.push (atom_of g0) ?_
  refine Good.push (atom_of g1) ?_
  refine Good.mstore (atom_of g2) rfl ?_
  refine Good.push (atom_of g3) ?_
  refine Good.push (atom_of g4) ?_
  refine Good.mstore (atom_of g5) rfl ?_
  refine Good.push (atom_of g6) ?_
  refine Good.push (atom_of g7) ?_
  refine Good.revert (atom_of g8) rfl (.inr (.inl ⟨?_, rfl⟩))
  simp only [Memory.read_view, Memory.view_write]
  -- Check the revert range before comparing the contents of memory.
  refine Eq.trans (congr (congrArg (Ir.Memory.read _) ?_) ?_) (panic_bytes f1.memory.view code)
  · decide
  · decide

/-- The capacity check has already run. Erasing its operands at the
terminal must yield exactly the allocation panic, with rollback. -/
theorem walk_limit {E : Setting} (ok : E.Ok) {ctx : Ctx} {b : Ir.Bound} {p n : Ir.Expr}
    {S : Sym} {recs : List Record} (h : walk E.prog ctx (.limit b p n) S = .ok recs) :
    E.WalkOk ctx (.limit b p n) S recs := by
  have panic : walk E.prog ctx (.panic 0x41) S = .ok recs := by
    simp only [walk] at h ⊢
    exact h
  intro ν back hidden f m s T rel sc recOk
  have sim := walk_panic ok panic ν back hidden f m s T rel sc recOk
  rcases sim with touched | good
  · cases touched
  right
  intro fuel
  obtain ⟨r, run, ends⟩ := good fuel
  refine ⟨r, run, ?_⟩
  rcases ends with ex | match' | refused
  · exact .inl ex
  · right
    left
    obtain ⟨o, w⟩ := r
    cases o <;> exact match'
  · exact .inr (.inr refused)

/-- A revert with the data the last call returned, when they are fewer than
`2 ^ 256` bytes: `RETURNDATASIZE` counts longer data modulo `2 ^ 256`, and
the revert would drop the rest. -/
theorem walk_bubble_short {E : Setting} (ok : E.Ok) {ctx : Ctx} {S : Sym} {recs : List Record}
    (h : walk E.prog ctx .bubble S = .ok recs) {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {s : Ir.Scope}
    (rel : E.Rel S ν back hidden f m s.vars) (short : m.returned.size < 2 ^ 256) :
    E.Sim f (Ir.Code.bubble.run E.c s m) := by
  obtain ⟨S1, ht⟩ := walk_bubble_inv h
  obtain ⟨ν1, f1, r1, rel1, sh⟩ := terminal_sound ok _ _ ht rel
  right
  apply r1
  rw [← rel1.pc] at sh
  obtain ⟨⟨a0, g0, t0⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a1, g1, t1⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a2, g2, t2⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a3, g3, t3⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a4, g4, t4⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a5, g5, t5⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a6, g6, t6⟩, -⟩ := shaped_cons sh
  obtain rfl := isOp_true t0
  obtain ⟨_, rfl⟩ := isPush_true t1
  obtain ⟨_, rfl⟩ := isPush_true t2
  obtain rfl := isOp_true t3
  obtain rfl := isOp_true t4
  obtain ⟨_, rfl⟩ := isPush_true t5
  obtain rfl := isOp_true t6
  have returned := rel1.base.returned
  have size : (BitVec.ofNat 256 f1.returndata.size).toNat = f1.returndata.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (returned ▸ short)]
  refine Good.returndatasize (atom_of g0) ?_
  refine Good.push (atom_of g1) ?_
  refine Good.push (atom_of g2) ?_
  have fits : (0 : U256).toNat + (BitVec.ofNat 256 f1.returndata.size).toNat ≤
      f1.returndata.size := by
    rw [size]
    exact Nat.le_of_eq (Nat.zero_add _)
  refine Good.returndatacopy (atom_of g3) rfl fits ?_
  refine Good.returndatasize (atom_of g4) ?_
  refine Good.push (atom_of g5) ?_
  refine Good.revert (atom_of g6) rfl (.inr (.inl ⟨?_, rfl⟩))
  simp only [range_zero, size, Memory.read_view, Memory.view_write, slicePadded_eq_padded]
  rw [show BitVec.toNat (0 : U256) = 0 from rfl, padded_self]
  exact (Ir.Memory.read_write_self f1.memory.view 0 f1.returndata).trans returned

/-- A revert with the data the last call returned, which every call on the
machine leaves fewer than `2 ^ 256` bytes of (`Base.short`). -/
theorem walk_bubble {E : Setting} (ok : E.Ok) {ctx : Ctx} {S : Sym} {recs : List Record}
    (h : walk E.prog ctx .bubble S = .ok recs) : E.WalkOk ctx .bubble S recs :=
  fun _ _ _ _ _ _ _ rel _ _ => walk_bubble_short ok h rel rel.base.short

/-- A constructor's end: the runtime code after its own copied to memory
and returned, the world the machine mirrors. -/
theorem walk_deploy {E : Setting} (ok : E.Ok) {ctx : Ctx} {S : Sym} {recs : List Record}
    (h : walk E.prog ctx .deploy S = .ok recs) : E.WalkOk ctx .deploy S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ht⟩ := walk_deploy_inv h
  obtain ⟨ν1, f1, r1, rel1, sh⟩ := terminal_sound ok _ _ ht rel
  right
  apply r1
  rw [← rel1.pc] at sh
  obtain ⟨⟨a0, g0, t0⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a1, g1, t1⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a2, g2, t2⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a3, g3, t3⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a4, g4, t4⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a5, g5, t5⟩, sh⟩ := shaped_cons sh
  obtain ⟨⟨a6, g6, t6⟩, -⟩ := shaped_cons sh
  obtain ⟨_, rfl⟩ := isPush_true t0
  obtain rfl := beq_iff_eq.mp t1
  obtain ⟨_, rfl⟩ := isPush_true t2
  obtain rfl := isOp_true t3
  obtain ⟨_, rfl⟩ := isPush_true t4
  obtain ⟨_, rfl⟩ := isPush_true t5
  obtain rfl := isOp_true t6
  have size : (BitVec.ofNat 256 E.cert.runtimeSize).toNat = E.cert.runtimeSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ok.runtimeSize]
  refine Good.push (atom_of g0) ?_
  refine Good.pushEnd (atom_of g1) ?_
  refine Good.push (atom_of g2) ?_
  refine Good.codecopy (atom_of g3) rfl ?_
  refine Good.push (atom_of g4) ?_
  refine Good.push (atom_of g5) ?_
  refine Good.ret (atom_of g6) rfl (.inr (.inl ⟨?_, rel1.base.world⟩))
  simp only [range_zero, prog_cert, size, Memory.read_view, Memory.view_write,
    slicePadded_eq_padded, rel1.base.msg, Nat.add_zero]
  have written := Ir.Memory.read_write_self f1.memory.view 0
    (Ir.padded E.msg.code (BitVec.ofNat 256 E.codeEnd).toNat E.cert.runtimeSize)
  rw [size_padded] at written
  rw [written, deployed, deployedBytes, slicePadded_eq_padded]

end Setting

end Omegyu.Compile.Emit.Check
