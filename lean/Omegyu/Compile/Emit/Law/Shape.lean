import Omegyu.Compile.Emit.Law.End

/-!
# Ends of a fixed shape

The checker matches some ends against a fixed pattern of atoms
(`terminal`).  `terminal_sound` runs the frame to the pattern; its atoms
then run as straight-line code, whatever the frame holds: the `Good` steps
below run one atom each, and the bytes `Panic(code)` leaves in memory are
`panicData` (`panic_bytes`).
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- Bytes read are the bytes up to a point and the bytes after it. -/
theorem read_add (M : Ir.Memory) (o n k : Nat) :
    M.read o (n + k) = M.read o n ++ M.read (o + n) k := by
  apply ByteArray.ext
  simp only [Ir.Memory.read, ByteArray.data_append]
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.size_ofFn] at h1
    by_cases hj : j < n
    · rw [Array.getElem_append_left (by simpa using hj)]
      simp
    · rw [Array.getElem_append_right (by simp; omega)]
      simp only [Array.getElem_ofFn, Array.size_ofFn]
      congr 1
      omega

/-- The bytes `Panic(code)` leaves at 28: the selector's four and the code. -/
theorem panic_bytes (V : Ir.Memory) (code : Nat) :
    ((V.write 0 (U256.toBytes 0x4e487b71)).write 32 (U256.toBytes (BitVec.ofNat 256 code))).read
      28 36 = Ir.panicData code := by
  have selector : (V.write 0 (U256.toBytes 0x4e487b71)).read 28 4 =
      ⟨#[0x4e, 0x48, 0x7b, 0x71]⟩ := by
    apply ByteArray.ext
    simp only [Ir.Memory.read, Ir.Memory.write, U256.size_toBytes, toBytes_data]
    apply Array.ext
    · simp
    · intro j h1 _
      simp only [Array.size_ofFn] at h1
      simp only [Array.getElem_ofFn]
      rcases j with _ | _ | _ | _ | j
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  have word := Ir.Memory.read_write_self (V.write 0 (U256.toBytes 0x4e487b71)) 32
    (U256.toBytes (BitVec.ofNat 256 code))
  rw [U256.size_toBytes] at word
  rw [show 36 = 4 + 32 from rfl, read_add,
    Ir.Memory.read_write_apart (offset := 28) (size := 4) (at' := 32) _ (.inl (by decide)),
    selector, show 28 + 4 = 32 from rfl, word]
  rfl

theorem size_padded (b : ByteArray) (s n : Nat) : (Ir.padded b s n).size = n := by
  unfold Ir.padded
  exact Array.size_ofFn

/-- The bytes of a buffer from its start, as many as it holds. -/
theorem padded_self (b : ByteArray) : Ir.padded b 0 b.size = b := by
  unfold Ir.padded
  apply ByteArray.ext
  apply Array.ext
  · exact Array.size_ofFn
  · intro j _ h2
    simp only [Array.getElem_ofFn, Nat.zero_add, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem h2]
    rfl

/-- An access from offset zero. -/
theorem range_zero (n : U256) : Memory.range 0 n = (0, n.toNat) := by
  unfold Memory.range
  split
  · rename_i zero
    subst zero
    rfl
  · rfl

theorem shaped_cons {p : Prog} {pc : Nat} {t : Atom → Bool} {ts : List (Atom → Bool)}
    (h : shaped p pc (t :: ts) = true) :
    (∃ a, p.atoms[pc]? = some a ∧ t a = true) ∧ shaped p (pc + 1) ts = true := by
  simp only [shaped, Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  cases get : p.atoms[pc]? with
  | none => rw [get] at h; cases h.1
  | some a => rw [get] at h; exact ⟨a, rfl, h.1⟩

theorem isPush_true {v : U256} {a : Atom} (h : isPush v a = true) :
    ∃ k, a = .op (.push k v) := by
  unfold isPush at h
  split at h
  · rename_i k w
    simp only [beq_iff_eq] at h
    exact ⟨k, by rw [h]⟩
  · cases h

theorem isOp_true {o : Op} {a : Atom} (h : isOp o a = true) : a = .op o := by
  unfold isOp at h
  split at h
  · simp only [beq_iff_eq] at h
    rw [h]
  · cases h

private theorem plan_returndatasize (msg : Message) (block : Block) (s : Scene) :
    Op.returndatasize.plan msg block s [] =
      .reach [] fun _ => .next [BitVec.ofNat 256 s.returndata.size] s := rfl

private theorem plan_returndatacopy (msg : Message) (block : Block) (s : Scene) (a b n : U256) :
    Op.returndatacopy.plan msg block s [a, b, n] =
      if b.toNat + n.toNat > s.returndata.size then .fault .returnDataBounds
      else
        .reach [Memory.range a n] fun _ =>
          .next []
            { s with
              memory := s.memory.write (Memory.range a n).1
                (ByteArray.slicePadded s.returndata b.toNat (Memory.range a n).2) } := rfl

private theorem plan_codecopy (msg : Message) (block : Block) (s : Scene) (a b n : U256) :
    Op.codecopy.plan msg block s [a, b, n] =
      .reach [Memory.range a n] fun _ =>
        .next []
          { s with
            memory := s.memory.write (Memory.range a n).1
              (ByteArray.slicePadded msg.code b.toNat (Memory.range a n).2) } := rfl

namespace Setting

/-- The atoms `terminal` runs: the frame reaches the pattern. -/
theorem terminal_sound {E : Setting} (ok : E.Ok) (pattern : List (Atom → Bool)) :
    ∀ (fuel : Nat) {S S' : Sym}, terminal E.prog pattern fuel S = .ok S' →
    ∀ {ν : Nat → U256} {back : Label} {hidden : Hidden} {f : Asm.Frame}
      {m : Ir.Machine} {vars : Ir.Vars}, E.Rel S ν back hidden f m vars →
    ∃ ν' f', E.Reaches f f' ∧ E.Rel S' ν' back hidden f' m vars ∧
      shaped E.prog S'.pc pattern = true
  | 0, S, S', h, _, _, _, _, _, _, _ => by simp [terminal] at h
  | fuel + 1, S, S', h, ν, back, hidden, f, m, vars, rel => by
    simp only [terminal] at h
    by_cases sh : shaped E.prog S.pc pattern = true
    · simp only [sh, ↓reduceIte] at h
      cases h
      exact ⟨ν, f, Reaches.refl _ _, rel, sh⟩
    · simp only [sh, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i l get
        have step := step_label (program_atom rel.pc get)
        have rel1 := rel.moved (f' := { f with pc := f.pc + 1 }) S.stack (S.pc + 1) rel.below
          rfl rfl rfl rfl rfl (by simp only [rel.pc]) rel.stack
        obtain ⟨ν2, f2, r2, rel2, sh2⟩ := terminal_sound ok pattern fuel h rel1
        exact ⟨ν2, f2, (Reaches.step step).trans r2, rel2, sh2⟩
      · split at h
        · rename_i S1 fol
          obtain ⟨f1, step, rel1, _, _, _⟩ := follow_sound ok fol rel
          obtain ⟨ν2, f2, r2, rel2, sh2⟩ := terminal_sound ok pattern fuel h rel1
          exact ⟨ν2, f2, (Reaches.step step).trans r2, rel2, sh2⟩
        · split at h
          · rename_i S1 int
            obtain ⟨ν1, f1, step, rel1, _, _, _⟩ := internal_sound ok int rel
            obtain ⟨ν2, f2, r2, rel2, sh2⟩ := terminal_sound ok pattern fuel h rel1
            exact ⟨ν2, f2, (Reaches.step step).trans r2, rel2, sh2⟩
          · cases h
          · cases h

theorem atom_of {E : Setting} {i : Nat} {a : Atom} (get : E.prog.atoms[i]? = some a) :
    E.program.atoms[i]? = some a :=
  (prog_atoms E i).symm.trans get

/-! ## Straight-line atoms

Each step runs one atom: a frame is good for an outcome when the frame after
the atom is, or, at an end, when `Ends` allows the end. -/

theorem Good.push {E : Setting} {f : Asm.Frame} {o : Ir.Outcome} {k : Fin 33} {v : U256}
    (atom : E.program.atoms[f.pc]? = some (.op (.push k v)))
    (next : E.Good { f with pc := f.pc + 1, stack := .word v :: f.stack } o) : E.Good f o :=
  Reaches.step (step_operate atom rfl (vs := []) (rest := f.stack)
    (by simp [operands?, Op.takes]) rfl (push_plan k v _ _ _)) o next

theorem Good.pushEnd {E : Setting} {f : Asm.Frame} {o : Ir.Outcome} {e : Nat}
    (atom : E.program.atoms[f.pc]? = some (.pushEnd e))
    (next : E.Good
      { f with pc := f.pc + 1, stack := .word (BitVec.ofNat 256 (E.codeEnd + e)) :: f.stack } o) :
    E.Good f o :=
  Reaches.step (by simp only [Asm.step, atom, advance_unbounded]; rfl) o next

theorem Good.mstore {E : Setting} {f : Asm.Frame} {o : Ir.Outcome} {a v : U256}
    {rest : List Asm.Val} (atom : E.program.atoms[f.pc]? = some (.op .mstore))
    (stack : f.stack = .word a :: .word v :: rest)
    (next : E.Good
      { f with
        toScene := { f.toScene with memory := f.memory.write a.toNat v.toBytes }
        pc := f.pc + 1, stack := rest } o) :
    E.Good f o := by
  have args : operands? Op.mstore.takes f.stack = some ([.word a, .word v], rest) := by
    rw [stack]; simp [operands?, Op.takes]
  exact Reaches.step (step_operate atom rfl args rfl (mstore_plan _ _ _ a v)) o next

theorem Good.returndatasize {E : Setting} {f : Asm.Frame} {o : Ir.Outcome}
    (atom : E.program.atoms[f.pc]? = some (.op .returndatasize))
    (next : E.Good
      { f with
        pc := f.pc + 1, stack := .word (BitVec.ofNat 256 f.returndata.size) :: f.stack } o) :
    E.Good f o :=
  Reaches.step (step_operate atom rfl (vs := []) (rest := f.stack)
    (by simp [operands?, Op.takes]) rfl (plan_returndatasize _ _ _)) o next

theorem Good.returndatacopy {E : Setting} {f : Asm.Frame} {o : Ir.Outcome} {a b n : U256}
    {rest : List Asm.Val} (atom : E.program.atoms[f.pc]? = some (.op .returndatacopy))
    (stack : f.stack = .word a :: .word b :: .word n :: rest)
    (fits : b.toNat + n.toNat ≤ f.returndata.size)
    (next : E.Good
      { f with
        toScene :=
          { f.toScene with
            memory := f.memory.write (Memory.range a n).1
              (ByteArray.slicePadded f.returndata b.toNat (Memory.range a n).2) }
        pc := f.pc + 1, stack := rest } o) :
    E.Good f o := by
  have args : operands? Op.returndatacopy.takes f.stack =
      some ([.word a, .word b, .word n], rest) := by
    rw [stack]; simp [operands?, Op.takes]
  have plan := plan_returndatacopy f.msg f.block f.toScene a b n
  have no : ¬(b.toNat + n.toNat > f.returndata.size) := Nat.not_lt.mpr fits
  simp only [no, ↓reduceIte] at plan
  exact Reaches.step (step_operate atom rfl args rfl plan) o next

theorem Good.codecopy {E : Setting} {f : Asm.Frame} {o : Ir.Outcome} {a b n : U256}
    {rest : List Asm.Val} (atom : E.program.atoms[f.pc]? = some (.op .codecopy))
    (stack : f.stack = .word a :: .word b :: .word n :: rest)
    (next : E.Good
      { f with
        toScene :=
          { f.toScene with
            memory := f.memory.write (Memory.range a n).1
              (ByteArray.slicePadded f.msg.code b.toNat (Memory.range a n).2) }
        pc := f.pc + 1, stack := rest } o) :
    E.Good f o := by
  have args : operands? Op.codecopy.takes f.stack = some ([.word a, .word b, .word n], rest) := by
    rw [stack]; simp [operands?, Op.takes]
  exact Reaches.step (step_operate atom rfl args rfl (plan_codecopy _ _ _ a b n)) o next

theorem Good.revert {E : Setting} {f : Asm.Frame} {o : Ir.Outcome} {a n : U256}
    {rest : List Asm.Val} (atom : E.program.atoms[f.pc]? = some (.op .revert))
    (stack : f.stack = .word a :: .word n :: rest)
    (ends : Ends E.msg.self E.msg.static E.start E.deployed o
      ⟨.reverted (f.memory.read (Memory.range a n).1 (Memory.range a n).2), E.start⟩) :
    E.Good f o := by
  have args : operands? Op.revert.takes f.stack = some ([.word a, .word n], rest) := by
    rw [stack]; simp [operands?, Op.takes]
  exact Good.halted (step_operate_halt atom rfl args rfl (revert_plan _ _ _ a n))
    (fun _ no => by cases no) ends

theorem Good.ret {E : Setting} {f : Asm.Frame} {o : Ir.Outcome} {a n : U256}
    {rest : List Asm.Val} (atom : E.program.atoms[f.pc]? = some (.op .return))
    (stack : f.stack = .word a :: .word n :: rest)
    (ends : Ends E.msg.self E.msg.static E.start E.deployed o
      ⟨.returned (f.memory.read (Memory.range a n).1 (Memory.range a n).2), f.world⟩) :
    E.Good f o := by
  have args : operands? Op.return.takes f.stack = some ([.word a, .word n], rest) := by
    rw [stack]; simp [operands?, Op.takes]
  exact Good.returned (step_operate_halt atom rfl args rfl (return_plan _ _ _ a n)) ends

end Setting

end Omegyu.Compile.Emit.Check
