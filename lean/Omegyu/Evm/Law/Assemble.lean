import Omegyu.Evm.Asm.Decode
import Omegyu.Evm.Law.Machine

/-!
# Assembled code runs as its assembly means

Bytes that `decodesBack` accepts for some assembly run on the machine as the
assembly runs (`Omegyu/Evm/Asm/Semantics.lean`), whenever its run is
defined, for every fuel and every limits: `assemble_sound`.  So the bytes
`assembleChecked` returns are `assemble`'s and run so
(`assembleChecked_ok`); nothing is assumed of how `assemble` places labels.

The proof runs both in step (`Asm.run_agrees`).  A frame of assembly and
one of the machine agree (`Asm.Agrees`) when they share the call, block and
scene, the machine's counter is the position of the assembly's atom, its
jump destinations are those of its code, and its stack is the assembly's
with each label replaced by the position `decodesBack` read for it.  An atom
read back from the bytes is the instruction there (`Op.decode_append`),
both sides run it with the machine's own `Op.plan` and `Op.move`, and a
label's position is a `JUMPDEST` the machine marks (`jumpdests_iff`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `Atom.decodesAs` of a label checks the `JUMPDEST`, not its position | `Asm.jump_agrees` [^1] |
| `decodesFrom` reads an instruction past the end of the bytes | `Asm.decodesFrom_at` |
| `decodesBack` accepts more than `2 ^ 256` bytes | `Asm.laid_of_decodesBack` |
| `JUMPI` of assembly jumps on a zero condition (`Asm.step`) | `Asm.step_agrees` |
| a push of the end of assembly pushes one byte more (`Asm.step`) | `Asm.step_agrees` |
| the callees of assembly run without limits (`Asm.run`) | `Asm.run_agrees` |

[^1]: and first at `Atom.decodesAs_label`, which reads the check.
-/

namespace Omegyu.Evm

/-! ## Reading bytes -/

/-- The byte at a position, zero past the end. -/
private def byteAt (bytes : ByteArray) (j : Nat) : UInt8 :=
  if h : j < bytes.size then bytes[j] else 0

private theorem slicePadded_eq (bytes : ByteArray) (start length : Nat) :
    ByteArray.slicePadded bytes start length =
      (List.range' 0 length).foldl (fun out i => out.push (byteAt bytes (start + i)))
        (ByteArray.emptyWithCapacity length) := by
  unfold ByteArray.slicePadded
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range']
  rw [forIn_yield (g := fun i out => out.push (byteAt bytes (start + i)))]
  · simp [Std.Legacy.Range.size]
    rfl
  · intro a b
    rfl

private theorem foldl_push_congr {g g' : Nat → UInt8} :
    ∀ (l : List Nat) (init : ByteArray), (∀ i ∈ l, g i = g' i) →
      l.foldl (fun out i => out.push (g i)) init = l.foldl (fun out i => out.push (g' i)) init
  | [], _, _ => rfl
  | i :: l, init, same => by
    simp only [List.foldl_cons]
    rw [same i List.mem_cons_self]
    exact foldl_push_congr l _ fun j m => same j (List.mem_cons_of_mem _ m)

/-- Bytes within some bytes read the same after more bytes. -/
theorem slicePadded_append {a b : ByteArray} {start length : Nat}
    (within : start + length ≤ a.size) :
    ByteArray.slicePadded (a ++ b) start length = ByteArray.slicePadded a start length := by
  rw [slicePadded_eq, slicePadded_eq]
  apply foldl_push_congr
  intro i mem
  have lt : start + i < a.size := by
    simp [List.mem_range'] at mem
    omega
  simp only [byteAt, dite_eq_left_of_eq_true (eq_true lt), ByteArray.size_append]
  rw [dite_eq_left_of_eq_true (eq_true (by omega)), ByteArray.getElem_append_left lt]

/-- A byte reads as the same instruction with immediates that agree on
the bytes it has. -/
theorem Op.ofByte_congr {b : Nat} {s s' : Nat → U256}
    (same : 0x5f ≤ b ∧ b ≤ 0x7f → s (b - 0x5f) = s' (b - 0x5f)) :
    Op.ofByte b s = Op.ofByte b s' := by
  unfold Op.ofByte
  split
  · next push =>
    dsimp only
    rw [same push]
  · rfl

theorem Op.size_ofByte {b : Nat} {s : Nat → U256} (push : 0x5f ≤ b ∧ b ≤ 0x7f) :
    (Op.ofByte b s).size = 1 + (b - 0x5f) := by
  unfold Op.ofByte
  rw [dite_eq_left_of_eq_true (eq_true push)]
  rfl

/-- An instruction within some bytes reads the same after more bytes. -/
theorem Op.decode_append {a b : ByteArray} {p : Nat} (within : p + (Op.decode a p).size ≤ a.size) :
    Op.decode (a ++ b) p = Op.decode a p := by
  have lt : p < a.size := by have := Op.size_pos (Op.decode a p); omega
  have byte : (if h : p < (a ++ b).size then (a ++ b)[p] else 0) = a[p] := by
    rw [dite_eq_left_of_eq_true (eq_true (by rw [ByteArray.size_append]; omega)),
      ByteArray.getElem_append_left lt]
  unfold Op.decode at within ⊢
  rw [byte, dite_eq_left_of_eq_true (eq_true lt)]
  rw [dite_eq_left_of_eq_true (eq_true lt)] at within
  apply Op.ofByte_congr
  intro push
  rw [Op.size_ofByte push] at within
  rw [slicePadded_append (by omega)]

/-! ## The machine on any values -/

theorem operands?_map {α β : Type} (g : α → β) (n : Nat) (l : List α) :
    operands? n (l.map g) = (operands? n l).map fun (a, b) => (a.map g, b.map g) := by
  unfold operands?
  rw [List.length_map]
  split <;> simp [List.map_take, List.map_drop]

theorem Op.move_map {α β : Type} (g : α → β) (op : Op) (l : List α) :
    op.move (l.map g) = (op.move l).map (List.map g) := by
  cases op <;> try rfl
  · cases l <;> rfl
  · simp only [Op.move, List.getElem?_map, Option.map_map]
    rfl
  · rename_i n
    cases l with
    | nil => rfl
    | cons top rest =>
      simp only [List.map_cons, Op.move, List.getElem?_map, Option.map_map]
      cases rest[n.val]? <;> simp [List.map_set]

theorem Op.kind_jumpi {o : Op} (h : o.kind = .jumpi) : o = .jumpi := by
  cases o <;> first | rfl | cases h

theorem Frame.operate_push (limits : Limits) (f : Frame) (n : Fin 33) (v : U256) :
    f.operate limits (.push n v) =
      f.advance limits (f.pc + (Op.push n v).size) f.toScene (v :: f.stack) := rfl

/-! ## Atoms read back -/

theorem Atom.decodesAs_op {size : Nat} {cert : Label → Option Nat} {q : Nat} {op o : Op}
    (h : (Atom.op o).decodesAs size cert q op = true) : op = o := by
  simpa [Atom.decodesAs] using h

theorem Atom.decodesAs_label {size : Nat} {cert : Label → Option Nat} {q : Nat} {op : Op}
    {l : Label} (h : (Atom.label l).decodesAs size cert q op = true) : op = .jumpdest := by
  simp only [Atom.decodesAs, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem Atom.decodesAs_pushLabel {size : Nat} {cert : Label → Option Nat} {q : Nat} {op : Op}
    {l : Label} (h : (Atom.pushLabel l).decodesAs size cert q op = true) :
    ∃ n v r, op = .push n v ∧ cert l = some r ∧ BitVec.ofNat 256 r = v := by
  simp only [Atom.decodesAs] at h
  split at h
  · rename_i n v r found
    refine ⟨n, v, r, rfl, found, ?_⟩
    rw [← beq_iff_eq.mp h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · cases h

theorem Atom.decodesAs_pushEnd {size : Nat} {cert : Label → Option Nat} {q : Nat} {op : Op}
    {extra : Nat} (h : (Atom.pushEnd extra).decodesAs size cert q op = true) :
    ∃ n, op = .push n (BitVec.ofNat 256 (size + extra)) := by
  simp only [Atom.decodesAs] at h
  split at h
  · next n v =>
    exact ⟨n, by rw [beq_iff_eq.mp h]⟩
  · cases h

namespace Asm

/-! ## Positions -/

/-- The position `i` instructions on from `p` in some bytes. -/
def walkFrom (bytes : ByteArray) : Nat → Nat → Nat
  | p, 0 => p
  | p, i + 1 => walkFrom bytes (p + (Op.decode bytes p).size) i

theorem walkFrom_succ (bytes : ByteArray) (i : Nat) : ∀ p : Nat,
    walkFrom bytes p (i + 1) =
      walkFrom bytes p i + (Op.decode bytes (walkFrom bytes p i)).size := by
  induction i with
  | zero => intro p; rfl
  | succ i ih => intro p; exact ih _

/-- Appended constructor arguments can supply immediate data at a
truncated push. The byte at its start still fixes its width. -/
theorem prefix_boundary {bytes rest : ByteArray} {pc : Nat}
    (h : Boundary (bytes ++ rest) Op.decode pc) (inside : pc < bytes.size) :
    ∃ i, walkFrom bytes 0 i = pc := by
  induction h with
  | start => exact ⟨0, rfl⟩
  | @next p _ _ ih =>
    have lt : p < bytes.size := by omega
    obtain ⟨i, eq⟩ := ih lt
    refine ⟨i + 1, ?_⟩
    rw [walkFrom_succ, eq]
    unfold Op.decode
    have longer : p < (bytes ++ rest).size := by rw [ByteArray.size_append]; omega
    rw [dite_eq_left_of_eq_true (eq_true lt), dite_eq_left_of_eq_true (eq_true longer),
      ByteArray.getElem_append_left lt]
    unfold Op.ofByte
    split <;> rfl

/-- What `decodesFrom` checks of each atom: the instruction at its position
is within the bytes and is the atom. -/
theorem decodesFrom_at {bytes : ByteArray} {cert : Label → Option Nat} :
    ∀ {l : List Atom} {p : Nat}, decodesFrom bytes cert (fun _ => true) l p = true →
    ∀ i (h : i < l.length),
      walkFrom bytes p i + (Op.decode bytes (walkFrom bytes p i)).size ≤ bytes.size ∧
        l[i].decodesAs bytes.size cert (walkFrom bytes p i) (Op.decode bytes (walkFrom bytes p i))
          = true
  | [], _, _, i, h => absurd h (Nat.not_lt_zero i)
  | a :: rest, p, d, i, h => by
    simp only [decodesFrom, Bool.and_eq_true, decide_eq_true_eq] at d
    cases i with
    | zero => exact ⟨d.1.1.2, d.1.2⟩
    | succ i => exact decodesFrom_at d.2 i (by simp at h; omega)

/-- The same scan checks the assembly and the target predicate at
every instruction start, up to the exact end of the byte array. -/
theorem decodesFrom_permitted {bytes : ByteArray} {cert : Label → Option Nat}
    {permits : Nat → Bool} {atoms : List Atom} {p : Nat}
    (valid : decodesFrom bytes cert permits atoms p) :
    decodesFrom bytes cert (fun _ => true) atoms p ∧
      ∀ i, walkFrom bytes p i < bytes.size → permits (walkFrom bytes p i) := by
  induction atoms generalizing p with
  | nil =>
    refine ⟨valid, ?_⟩
    have last : p = bytes.size := by simpa [decodesFrom] using valid
    intro i
    have le : p ≤ walkFrom bytes p i := by
      induction i with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        rw [walkFrom_succ]
        exact Nat.le_trans ih (Nat.le_add_right _ _)
    omega
  | cons a atoms ih =>
    simp only [decodesFrom, Bool.and_eq_true] at valid ⊢
    obtain ⟨rest, later⟩ := ih valid.2
    refine ⟨⟨⟨⟨trivial, valid.1.1.2⟩, valid.1.2⟩, rest⟩, ?_⟩
    intro i inside
    cases i with
    | zero => exact valid.1.1.1
    | succ i => exact later i inside

/-- What `decodesBack` establishes of the bytes of a program, for any
positions of its labels. -/
structure Laid (bytes : ByteArray) (cert : Label → Option Nat) (p : Program) : Prop where
  decodes : decodesFrom bytes cert (fun _ => true) p.atoms 0 = true
  small : bytes.size < 2 ^ 256
  codeEnd : p.codeEnd = bytes.size

theorem Laid.within {bytes : ByteArray} {cert : Label → Option Nat} {p : Program}
    (L : Laid bytes cert p) {i : Nat} (h : i < p.atoms.length) :
    walkFrom bytes 0 i + (Op.decode bytes (walkFrom bytes 0 i)).size ≤ bytes.size :=
  (decodesFrom_at L.decodes i h).1

/-- The position of each atom starts an instruction of the bytes and of
any code they begin. -/
theorem Laid.boundary {bytes : ByteArray} {cert : Label → Option Nat} {p : Program}
    (L : Laid bytes cert p) (rest : ByteArray) :
    ∀ i, i ≤ p.atoms.length → Boundary (bytes ++ rest) Op.decode (walkFrom bytes 0 i)
  | 0, _ => .start
  | i + 1, h => by
    have within := L.within (i := i) (by omega)
    have b := Boundary.next (L.boundary rest i (by omega))
      (show walkFrom bytes 0 i < (bytes ++ rest).size by
        rw [ByteArray.size_append]
        have := Op.size_pos (Op.decode bytes (walkFrom bytes 0 i))
        omega)
    rwa [Op.decode_append within, ← walkFrom_succ] at b

/-! ## Labels as positions -/

/-- The word a value is in bytes whose labels are at `cert`. -/
def Val.embed (cert : Label → Option Nat) : Val → U256
  | .word w => w
  | .label l =>
    match cert l with
    | some q => BitVec.ofNat 256 q
    | none => 0

theorem Val.words_embed (cert : Label → Option Nat) :
    ∀ {args : List Val} {words : List U256}, Val.words args = some words →
      args.map (Val.embed cert) = words
  | [], _, h => by cases h; rfl
  | .word w :: rest, words, h => by
    simp only [Val.words, Option.map_eq_some_iff] at h
    obtain ⟨ws, h, rfl⟩ := h
    simp only [List.map_cons, Val.embed, Val.words_embed cert h]
  | .label _ :: _, _, h => by cases h

/-- A frame of assembly and a frame of the machine running its bytes, then
`rest`, in step: the same call, scene and stack, labels at `cert`. -/
structure Agrees (bytes rest : ByteArray) (cert : Label → Option Nat) (af : Frame)
    (mf : Evm.Frame) : Prop where
  scene : mf.toScene = af.toScene
  msg : mf.msg = af.msg
  block : mf.block = af.block
  code : mf.msg.code = bytes ++ rest
  jumpdests : mf.jumpdests = Evm.jumpdests mf.msg.code
  pc : mf.pc = walkFrom bytes 0 af.pc
  stack : mf.stack = af.stack.map (Val.embed cert)

/-- The frames that start a message agree. -/
theorem Agrees.start {bytes rest : ByteArray} {cert : Label → Option Nat} {block : Block}
    {msg : Message} {world : World} (loaded : msg.code = bytes ++ rest) :
    Agrees bytes rest cert { msg, block, world } (.enter block msg world) :=
  ⟨rfl, rfl, rfl, loaded, rfl, rfl, rfl⟩

/-- An atom's step and the machine's step in step. -/
def StepAgrees (bytes rest : ByteArray) (cert : Label → Option Nat) : Step → Evm.Step → Prop
  | .stuck, _ => True
  | .next af, .next mf => Agrees bytes rest cert af mf
  | .halt o, .halt o' => o' = o
  | .call budget msg world resume, .call sub =>
    sub.budget = budget ∧ sub.msg = msg ∧ sub.world = world ∧
      ∀ o w, Agrees bytes rest cert (resume o w) (sub.resume o w)
  | _, _ => False

/-! ## Simulation -/

section
variable {bytes rest : ByteArray} {cert : Label → Option Nat} {p : Program} {limits : Limits}

theorem advance_agrees {af : Frame} {mf : Evm.Frame} (A : Agrees bytes rest cert af mf) {k : Nat}
    (next : mf.pc + k = walkFrom bytes 0 (af.pc + 1)) (scene : Scene) (stack : List Val) :
    StepAgrees bytes rest cert (af.advance limits scene stack)
      (mf.advance limits (mf.pc + k) scene (stack.map (Val.embed cert))) := by
  unfold Frame.advance Evm.Frame.advance
  rw [List.length_map]
  split
  · exact rfl
  · exact ⟨rfl, A.msg, A.block, A.code, A.jumpdests, next, rfl⟩

theorem operate_agrees {af : Frame} {mf : Evm.Frame} (A : Agrees bytes rest cert af mf) {op : Op}
    (next : mf.pc + op.size = walkFrom bytes 0 (af.pc + 1)) :
    StepAgrees bytes rest cert (af.operate limits op) (mf.operate limits op) := by
  unfold Frame.operate Evm.Frame.operate
  rw [A.stack, operands?_map]
  cases operands? op.takes af.stack with
  | none => exact rfl
  | some q =>
    obtain ⟨args, below⟩ := q
    dsimp only [Option.map]
    cases hw : Val.words args with
    | none => trivial
    | some words =>
      dsimp only
      rw [Val.words_embed cert hw,
        show op.plan mf.msg mf.block mf.toScene = op.plan af.msg af.block af.toScene by
          rw [A.msg, A.block, A.scene]]
      cases limits.perform (op.plan af.msg af.block af.toScene words) with
      | next leaves scene =>
        have := advance_agrees (limits := limits) A next scene (leaves.map .word ++ below)
        rwa [List.map_append, List.map_map, show Val.embed cert ∘ Val.word = id from rfl,
          List.map_id] at this
      | halt o => rfl
      | invoke msg world resume =>
        refine ⟨rfl, rfl, rfl, fun o w => ?_⟩
        exact ⟨rfl, A.msg, A.block, A.code, A.jumpdests, next, rfl⟩

theorem Program.target_at {p : Program} {l : Label} {i : Nat} (found : p.target l = some i) :
    ∃ h : i < p.atoms.length, p.atoms[i] = .label l := by
  unfold Program.target at found
  rw [List.findIdx?_eq_some_iff_getElem] at found
  obtain ⟨h, eq, _⟩ := found
  exact ⟨h, by simpa using eq⟩

/-- A jump of assembly to a label is the machine's jump to its position. -/
theorem jump_agrees (L : Laid bytes cert p) {af : Frame} {mf : Evm.Frame}
    (A : Agrees bytes rest cert af mf) (target : Val) (below : List Val) :
    StepAgrees bytes rest cert (af.jump p target below)
      (if mf.jumpdests.getD (Val.embed cert target).toNat false then
        .next { mf with pc := (Val.embed cert target).toNat, stack := below.map (Val.embed cert) }
      else .halt (.failed .invalidJump)) := by
  unfold Frame.jump
  cases target with
  | word _ => trivial
  | label l =>
    dsimp only
    cases found : p.target l with
    | none => trivial
    | some i =>
      dsimp only
      obtain ⟨h, atom⟩ := Program.target_at found
      have at_ := decodesFrom_at L.decodes i h
      rw [atom] at at_
      simp only [Atom.decodesAs, Bool.and_eq_true, beq_iff_eq] at at_
      obtain ⟨within, isJumpdest, located⟩ := at_
      have lt : walkFrom bytes 0 i < bytes.size := by
        have := Op.size_pos (Op.decode bytes (walkFrom bytes 0 i)); omega
      have word : (Val.embed cert (.label l)).toNat = walkFrom bytes 0 i := by
        simp only [Val.embed, located, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans lt L.small)
      have dest : mf.jumpdests.getD (walkFrom bytes 0 i) false = true := by
        rw [A.jumpdests, A.code, jumpdests_iff]
        refine ⟨L.boundary rest i (Nat.le_of_lt h), ?_, ?_⟩
        · rw [ByteArray.size_append]; omega
        · rw [Op.decode_append within, isJumpdest]
      rw [word, dest]
      exact ⟨A.scene, A.msg, A.block, A.code, A.jumpdests, rfl, rfl⟩

/-- A step of assembly whose bytes decode back takes the machine's step on
them, unless it is stuck. -/
theorem step_agrees (L : Laid bytes cert p) {af : Frame} {mf : Evm.Frame}
    (A : Agrees bytes rest cert af mf) :
    StepAgrees bytes rest cert (step limits p af) (Evm.step mf limits) := by
  unfold step
  cases found : p.atoms[af.pc]? with
  | none => trivial
  | some atom =>
    obtain ⟨h, atom_eq⟩ : ∃ h : af.pc < p.atoms.length, p.atoms[af.pc] = atom := by
      rw [List.getElem?_eq_some_iff] at found
      exact found
    have at_ := decodesFrom_at L.decodes af.pc h
    rw [atom_eq] at at_
    obtain ⟨within, fits⟩ := at_
    have decoded : Op.decode mf.msg.code mf.pc = Op.decode bytes (walkFrom bytes 0 af.pc) := by
      rw [A.code, A.pc, Op.decode_append within]
    have next : mf.pc + (Op.decode bytes (walkFrom bytes 0 af.pc)).size =
        walkFrom bytes 0 (af.pc + 1) := by
      rw [A.pc, walkFrom_succ]
    unfold Evm.step
    rw [decoded]
    cases atom with
    | op o =>
      rw [Atom.decodesAs_op fits] at next ⊢
      dsimp only
      cases kind : o.kind with
      | jump =>
        dsimp only
        rw [A.stack]
        cases af.stack with
        | nil => exact rfl
        | cons target below => exact jump_agrees L A target below
      | jumpi =>
        dsimp only
        rw [Op.kind_jumpi kind] at next
        rw [A.stack]
        rcases af.stack with _ | ⟨target, _ | ⟨condition, below⟩⟩
        · exact rfl
        · exact rfl
        · cases condition with
          | label _ => trivial
          | word w =>
            simp only [List.map_cons, Val.embed]
            by_cases zero : w = 0
            · simp only [zero, ite_true]
              exact ⟨A.scene, A.msg, A.block, A.code, A.jumpdests, next, rfl⟩
            · simp only [zero, ite_false]
              exact jump_agrees L A target below
      | counter => trivial
      | move =>
        dsimp only
        rw [A.stack, Op.move_map]
        cases o.move af.stack with
        | none => exact rfl
        | some stack =>
          dsimp only [Option.map]
          rw [A.scene]
          exact advance_agrees A next _ stack
      | operation => exact operate_agrees A next
    | label l =>
      rw [Atom.decodesAs_label fits] at next ⊢
      exact operate_agrees A next
    | pushLabel l =>
      obtain ⟨n, v, r, op, located, rfl⟩ := Atom.decodesAs_pushLabel fits
      rw [op] at next ⊢
      dsimp only
      rw [show (Op.push n (BitVec.ofNat 256 r)).kind = .operation from rfl]
      dsimp only
      rw [Evm.Frame.operate_push, A.stack, A.scene]
      have := advance_agrees (limits := limits) A next af.toScene (.label l :: af.stack)
      simp only [List.map_cons, Val.embed, located] at this
      exact this
    | pushEnd extra =>
      obtain ⟨n, op⟩ := Atom.decodesAs_pushEnd fits
      rw [op] at next ⊢
      dsimp only
      rw [show (Op.push n (BitVec.ofNat 256 (bytes.size + extra))).kind = .operation from rfl]
      dsimp only
      rw [Evm.Frame.operate_push, A.stack, A.scene, ← L.codeEnd]
      exact advance_agrees A next af.toScene (.word _ :: af.stack)

/-- A run of assembly whose bytes decode back ends as the machine's run of
them, unless it is stuck. -/
theorem run_agrees (L : Laid bytes cert p) {fuel depth : Nat} {start : World} {af : Frame}
    {mf : Evm.Frame} {r : Result} (A : Agrees bytes rest cert af mf)
    (runs : run limits p fuel depth start af = some r) :
    Evm.Frame.run limits fuel depth start mf = r := by
  induction fuel generalizing depth start af mf with
  | zero => cases runs; rfl
  | succ n ih =>
    rw [run] at runs
    rw [Evm.Frame.run]
    have S := step_agrees (limits := limits) L A
    generalize step limits p af = sa at S runs
    generalize Evm.step mf limits = sm at S
    cases sa with
    | stuck => cases runs
    | next a =>
      cases sm with
      | next m => exact ih S runs
      | halt _ => cases S
      | call _ => cases S
    | halt o =>
      cases sm with
      | halt o' =>
        subst S
        have world : mf.world = af.world := congrArg Scene.world A.scene
        cases o' <;> (cases runs; first | rfl | exact congrArg _ world)
      | next _ => cases S
      | call _ => cases S
    | call budget msg world resume =>
      cases sm with
      | call sub =>
        obtain ⟨hb, hm, hw, R⟩ := S
        subst hb hm hw
        simp only at runs ⊢
        rw [A.block]
        generalize answer sub.budget depth sub.msg sub.world _ = e at runs ⊢
        cases e with
        | ok q => exact ih (R q.1 q.2) runs
        | error res => cases runs; rfl
      | next _ => cases S
      | halt _ => cases S

theorem execute_agrees {code : Array Instr} (L : Laid bytes cert (.ofCode code bytes.size))
    {fuel : Nat} {block : Block} {msg : Message} {world : World} {r : Result}
    (loaded : msg.code = bytes ++ rest)
    (runs : Asm.execute code bytes.size fuel block msg world limits = some r) :
    Evm.execute fuel block msg world limits = r := by
  unfold Asm.execute at runs
  unfold Evm.execute
  split
  · next empty => rw [ite_eq_left empty] at runs; cases runs; rfl
  · next full =>
    rw [ite_eq_right full] at runs
    exact run_agrees L (Agrees.start loaded) runs

end

/-- The positions `decodesBack` reads labels at. -/
def labelTable (code : Array Instr) (bytes : ByteArray) : Label → Option Nat :=
  ((labelPositions bytes (code.toList.flatMap Instr.atoms) 0 {})[·]?)

theorem laid_of_decodesBack {code : Array Instr} {bytes : ByteArray}
    (checked : decodesBack code bytes = true) :
    Laid bytes (labelTable code bytes) (.ofCode code bytes.size) := by
  simp only [decodesBack, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ⟨checked.2, checked.1, rfl⟩

end Asm

/-- Bytes that decode back to assembly run as it does, whenever its run is
defined: on every call of them, for every fuel and every limits, the machine
ends as the assembly does.  Labels on its stack are their positions
(`Asm.Agrees`, `Asm.run_agrees`). -/
theorem assemble_sound {code : Array Instr} {bytes rest : ByteArray}
    (checked : decodesBack code bytes = true) {fuel : Nat} {block : Block} {msg : Message}
    {world : World} {limits : Limits} {r : Result} (loaded : msg.code = bytes ++ rest)
    (runs : Asm.execute code bytes.size fuel block msg world limits = some r) :
    execute fuel block msg world limits = r :=
  Asm.execute_agrees (Asm.laid_of_decodesBack checked) loaded runs

/-- What `assembleChecked` returns is what `assemble` does, and decodes
back. -/
theorem assembleChecked_ok {code : Array Instr} {bytes : ByteArray}
    {permits : ByteArray → Nat → Bool} (ok : assembleChecked code permits = .ok bytes) :
    assemble code = .ok bytes ∧ decodesBack code bytes = true ∧
      ∀ i, Asm.walkFrom bytes 0 i < bytes.size → permits bytes (Asm.walkFrom bytes 0 i) := by
  unfold assembleChecked at ok
  cases h : assemble code with
  | error e => rw [h] at ok; cases ok
  | ok b =>
    rw [h] at ok
    simp only [bind, Except.bind] at ok
    split at ok
    · next back =>
      cases ok
      have good : decodesBack code bytes permits := by simpa using back
      simp only [decodesBack, Bool.and_eq_true] at good
      obtain ⟨decoded, sites⟩ := Asm.decodesFrom_permitted good.2
      exact ⟨rfl, by simp only [decodesBack, Bool.and_eq_true]; exact ⟨good.1, decoded⟩, sites⟩
    · cases ok

end Omegyu.Evm
