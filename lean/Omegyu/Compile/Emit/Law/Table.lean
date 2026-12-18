import Omegyu.Compile.Emit.Table
import Omegyu.Ir.Semantics

/-!
# Laws of the checker's table

A table's nodes stand for words through a valuation `ν` of node numbers
(`Table.Models`): a literal is its word, the end of the code plus some
bytes is that sum, an operation is what the machine computes from its
arguments' words (`compute`), and an atom is any word.  Each operation of
the table keeps the words of the nodes it had and gives the node it
returns the word expected (`Table.Step`): `add` finds an equal node again,
`op` puts an operation in normal form, and both are sound for the machine's
words.  `truth` sees through `ISZERO`s (`truth_zero`).

Mutations of `Table.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `GT` becomes `LT` of the operands in their order | `op_step` |
| `SUB` is taken to commute | `compute_commutes` |
| `add` finds an equal node without checking it is one | `add_step` |
| `truth` looks through `NOT` as through `ISZERO` | `truth_zero` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- What the words of nodes depend on: the call, its block and where the
code ends. -/
structure Facts where
  msg : Message
  block : Block
  codeEnd : Nat

/-- The arguments of a node. -/
def Node.args : Node → List Nat
  | .op _ args => args
  | _ => []

/-- The word of a node other than an atom, from the words `ν` of the
others. -/
def Node.eval (F : Facts) (ν : Nat → U256) : Node → Option U256
  | .lit w => some w
  | .atom => none
  | .codeEnd e => some (BitVec.ofNat 256 (F.codeEnd + e))
  | .op o args => compute F.msg F.block o (args.map ν)

/-- `ν` gives each node of `t` but the atoms the word it computes. -/
def Table.Models (F : Facts) (t : Table) (ν : Nat → U256) : Prop :=
  ∀ (i : Nat) (n : Node), t.nodes[i]? = some n → n = .atom ∨ n.eval F ν = some (ν i)

/-- Each node's arguments are earlier nodes. -/
def Table.WF (t : Table) : Prop :=
  ∀ (i : Nat) (n : Node), t.nodes[i]? = some n → ∀ a ∈ n.args, a < i

/-- `ν'` agrees with `ν` below `n`. -/
def Agree (ν ν' : Nat → U256) (n : Nat) : Prop := ∀ i < n, ν' i = ν i

/-- A valuation with the word of node `j` set. -/
def upd (ν : Nat → U256) (j : Nat) (x : U256) : Nat → U256 := fun i => if i = j then x else ν i

/-- What an operation of the table gives: `t'` keeps the nodes of `t` and
their words, under `ν'`, which agrees with `ν` on them, and its node `i` has
the word `v`. -/
structure Table.Step (F : Facts) (t : Table) (ν : Nat → U256) (t' : Table) (i : Nat)
    (v : U256) (ν' : Nat → U256) : Prop where
  agree : Agree ν ν' t.size
  models : t'.Models F ν'
  wf : t'.WF
  grows : t.size ≤ t'.size
  lt : i < t'.size
  value : ν' i = v

/-- `t'` keeps the nodes of `t` and their words, under `ν'`, which agrees
with `ν` on them. -/
structure Table.Ext (F : Facts) (t : Table) (ν : Nat → U256) (t' : Table) (ν' : Nat → U256) :
    Prop where
  agree : Agree ν ν' t.size
  models : t'.Models F ν'
  wf : t'.WF
  grows : t.size ≤ t'.size

theorem Table.Step.ext {F : Facts} {t t' : Table} {ν ν' : Nat → U256} {i : Nat} {v : U256}
    (s : Table.Step F t ν t' i v ν') : Table.Ext F t ν t' ν' :=
  ⟨s.agree, s.models, s.wf, s.grows⟩

theorem Agree.refl (ν : Nat → U256) (n : Nat) : Agree ν ν n := fun _ _ => rfl

theorem Agree.trans {ν ν' ν'' : Nat → U256} {n n' : Nat} (a : Agree ν ν' n)
    (b : Agree ν' ν'' n') (le : n ≤ n') : Agree ν ν'' n :=
  fun i lt => (b i (by omega)).trans (a i lt)

theorem Agree.mono {ν ν' : Nat → U256} {n m : Nat} (a : Agree ν ν' n) (le : m ≤ n) :
    Agree ν ν' m :=
  fun i lt => a i (by omega)

theorem Agree.symm {ν ν' : Nat → U256} {n : Nat} (a : Agree ν ν' n) : Agree ν' ν n :=
  fun i lt => (a i lt).symm

theorem agree_upd (ν : Nat → U256) {j n : Nat} (x : U256) (le : n ≤ j) : Agree ν (upd ν j x) n :=
  fun i lt => by simp only [upd, show i ≠ j by omega, ↓reduceIte]

theorem upd_self (ν : Nat → U256) (j : Nat) (x : U256) : upd ν j x j = x := by simp [upd]

theorem Table.Ext.refl {F : Facts} {t : Table} {ν : Nat → U256} (models : t.Models F ν)
    (wf : t.WF) : Table.Ext F t ν t ν :=
  ⟨Agree.refl ν _, models, wf, Nat.le_refl _⟩

theorem Table.Ext.trans {F : Facts} {t t' t'' : Table} {ν ν' ν'' : Nat → U256}
    (a : Table.Ext F t ν t' ν') (b : Table.Ext F t' ν' t'' ν'') : Table.Ext F t ν t'' ν'' :=
  ⟨a.agree.trans b.agree a.grows, b.models, b.wf, Nat.le_trans a.grows b.grows⟩

/-- A node of `t` keeps its word in a table that extends it. -/
theorem Table.Ext.value {F : Facts} {t t' : Table} {ν ν' : Nat → U256} (e : Table.Ext F t ν t' ν')
    {i : Nat} (lt : i < t.size) : ν' i = ν i :=
  e.agree i lt

theorem Node.eval_congr {F : Facts} {ν ν' : Nat → U256} {n : Node}
    (same : ∀ a ∈ n.args, ν' a = ν a) : n.eval F ν' = n.eval F ν := by
  cases n with
  | op o args =>
    simp only [Node.args] at same
    simp only [Node.eval]
    rw [List.map_congr_left fun a mem => same a mem]
  | _ => rfl

theorem Table.Models.congr {F : Facts} {t : Table} {ν ν' : Nat → U256} (models : t.Models F ν)
    (wf : t.WF) (agree : Agree ν ν' t.size) : t.Models F ν' := by
  intro i n get
  have lt : i < t.size := (Array.getElem?_eq_some_iff.mp get).1
  rw [Node.eval_congr fun a mem => agree a (by have := wf i n get a mem; omega), agree i lt]
  exact models i n get

/-! ## Adding nodes -/

theorem Table.push_nodes (t : Table) (n : Node) : (t.push n).1.nodes = t.nodes.push n := rfl

theorem Table.push_index (t : Table) (n : Node) : (t.push n).2 = t.size := rfl

theorem Table.push_size (t : Table) (n : Node) : (t.push n).1.size = t.size + 1 := by
  simp [Table.size, Table.push_nodes]

theorem Table.push_step {F : Facts} {t : Table} {ν : Nat → U256} {n : Node} {v : U256}
    (models : t.Models F ν) (wf : t.WF) (args : ∀ a ∈ n.args, a < t.size)
    (eval : n = .atom ∨ n.eval F ν = some v) :
    Table.Step F t ν (t.push n).1 (t.push n).2 v (upd ν t.size v) where
  agree := agree_upd ν v (Nat.le_refl _)
  models := by
    intro i n' get
    rw [Table.push_nodes, Array.getElem?_push] at get
    by_cases same : i = t.nodes.size
    · simp only [same, ↓reduceIte, Option.some.injEq] at get
      subst get
      refine eval.imp id fun eval => ?_
      rw [Node.eval_congr fun a mem => agree_upd ν v (Nat.le_refl _) a (args a mem), eval,
        same]
      simp [upd, Table.size]
    · simp only [same, ↓reduceIte] at get
      exact Table.Models.congr models wf (agree_upd ν v (Nat.le_refl t.size)) i n' get
  wf := by
    intro i n' get a mem
    rw [Table.push_nodes, Array.getElem?_push] at get
    by_cases same : i = t.nodes.size
    · simp only [same, ↓reduceIte, Option.some.injEq] at get
      subst get
      have := args a mem
      simp only [Table.size] at this
      omega
    · simp only [same, ↓reduceIte] at get
      exact wf i n' get a mem
  grows := by rw [Table.push_size]; omega
  lt := by rw [Table.push_size, Table.push_index]; omega
  value := by rw [Table.push_index]; exact upd_self ν _ v

theorem Table.add_step {F : Facts} {t : Table} {ν : Nat → U256} {n : Node} {v : U256}
    (models : t.Models F ν) (wf : t.WF) (args : ∀ a ∈ n.args, a < t.size)
    (eval : n.eval F ν = some v) : ∃ ν', Table.Step F t ν (t.add n).1 (t.add n).2 v ν' := by
  have pushed := Table.push_step models wf args (.inr eval)
  unfold Table.add
  split
  · exact ⟨_, pushed⟩
  · split
    · rename_i i _
      split
      · rename_i found
        have get : t.nodes[i]? = some n := by simpa using found
        refine ⟨ν, Agree.refl ν _, models, wf, Nat.le_refl _,
          (Array.getElem?_eq_some_iff.mp get).1, ?_⟩
        rcases models i n get with atom | eval'
        · cases atom
          simp [Node.eval] at eval
        · rw [eval] at eval'
          exact (Option.some.inj eval').symm
      · exact ⟨_, pushed⟩
    · exact ⟨_, pushed⟩

theorem Table.atom_step {F : Facts} {t : Table} {ν : Nat → U256} (models : t.Models F ν)
    (wf : t.WF) (x : U256) : Table.Step F t ν t.atom.1 t.atom.2 x (upd ν t.size x) :=
  Table.push_step models wf (by simp [Node.args]) (.inl rfl)

theorem Table.atom_index (t : Table) : t.atom.2 = t.size := rfl

theorem Table.atom_size (t : Table) : t.atom.1.size = t.size + 1 := Table.push_size t _

theorem Table.lit_step {F : Facts} {t : Table} {ν : Nat → U256} (models : t.Models F ν)
    (wf : t.WF) (w : U256) : ∃ ν', Table.Step F t ν (t.lit w).1 (t.lit w).2 w ν' :=
  Table.add_step models wf (by simp [Node.args]) rfl

theorem Table.atoms_succ (t : Table) (k : Nat) :
    t.atoms (k + 1) = ((t.atom.1.atoms k).1, t.atom.2 :: (t.atom.1.atoms k).2) := rfl

/-- Words for new atoms: a valuation for `atoms` of `k` atoms. -/
theorem Table.atoms_step {F : Facts} {ν : Nat → U256} :
    ∀ (k : Nat) (t : Table) (xs : List U256), xs.length = k → t.Models F ν → t.WF →
      ∃ ν', Agree ν ν' t.size ∧ (t.atoms k).1.Models F ν' ∧ (t.atoms k).1.WF ∧
        (t.atoms k).1.size = t.size + k ∧ (t.atoms k).2.map ν' = xs ∧
        ∀ a ∈ (t.atoms k).2, t.size ≤ a ∧ a < t.size + k
  | 0, t, [], _, models, wf => ⟨ν, Agree.refl ν _, models, wf, rfl, rfl, by simp [Table.atoms]⟩
  | k + 1, t, x :: xs, len, models, wf => by
    have step := Table.atom_step models wf x
    obtain ⟨ν', agree, models', wf', size, values, indices⟩ :=
      Table.atoms_step (ν := upd ν t.size x) k t.atom.1 xs (by simpa using len) step.models
        step.wf
    rw [Table.atoms_succ]
    refine ⟨ν', step.agree.trans agree (by rw [Table.atom_size]; omega), models', wf', ?_, ?_,
      ?_⟩
    · rw [size, Table.atom_size]
      omega
    · simp only [List.map_cons, values]
      rw [agree _ (by rw [Table.atom_index, Table.atom_size]; omega), step.value]
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [Table.atom_index]; omega
      · have := indices a mem
        rw [Table.atom_size] at this
        omega

/-! ## Literals -/

theorem Table.literal_value {F : Facts} {t : Table} {ν : Nat → U256} {i : Nat} {w : U256}
    (models : t.Models F ν) (lit : t.literal? i = some w) : ν i = w := by
  unfold Table.literal? at lit
  split at lit
  · rename_i w' get
    cases lit
    rcases models i _ get with atom | eval
    · cases atom
    · exact (Option.some.inj eval).symm
  · cases lit

theorem Table.literals_values {F : Facts} {t : Table} {ν : Nat → U256} (models : t.Models F ν) :
    ∀ {is : List Nat} {ws : List U256}, t.literals? is = some ws → is.map ν = ws
  | [], ws, h => by simp [Table.literals?] at h; simp [h]
  | i :: is, ws, h => by
    simp only [Table.literals?, Option.bind_eq_bind] at h
    cases hi : t.literal? i with
    | none => simp [hi] at h
    | some w =>
      cases hs : t.literals? is with
      | none => simp [hi, hs] at h
      | some ws' =>
        simp [hi, hs] at h
        subst h
        simp [Table.literal_value models hi, Table.literals_values models hs]

/-! ## Normal forms -/

theorem compute_add (msg : Message) (block : Block) (x y : U256) :
    compute msg block .add [x, y] = some (x + y) := rfl

theorem compute_gt (msg : Message) (block : Block) (x y : U256) :
    compute msg block .gt [x, y] = compute msg block .lt [y, x] := rfl

theorem compute_sgt (msg : Message) (block : Block) (x y : U256) :
    compute msg block .sgt [x, y] = compute msg block .slt [y, x] := rfl

theorem compute_iszero (msg : Message) (block : Block) (x : U256) :
    compute msg block .iszero [x] = some (Ir.ofBool (x == 0)) := rfl

theorem compute_commutes {o : Op} (h : commutes o = true) (msg : Message) (block : Block)
    (x y : U256) : compute msg block o [x, y] = compute msg block o [y, x] := by
  cases o <;> simp [commutes] at h
  · exact congrArg some (BitVec.add_comm x y)
  · exact congrArg some (BitVec.mul_comm x y)
  · show some (Ir.ofBool (x == y)) = some (Ir.ofBool (y == x))
    rw [Bool.beq_comm]
  · exact congrArg some (BitVec.and_comm x y)
  · exact congrArg some (BitVec.or_comm x y)
  · exact congrArg some (BitVec.xor_comm x y)

/-- Arithmetic reads neither the call nor the block. -/
theorem compute_arithmetic {o : Op} (h : arithmetic o = true) (msg : Message) (block : Block)
    (ws : List U256) : compute nobody {} o ws = compute msg block o ws := by
  cases o <;> simp [arithmetic] at h <;> rfl

theorem Table.op_step {F : Facts} {t : Table} {ν : Nat → U256} {o : Op} {args : List Nat}
    {v : U256} (models : t.Models F ν) (wf : t.WF) (inside : ∀ a ∈ args, a < t.size)
    (computes : compute F.msg F.block o (args.map ν) = some v) :
    ∃ ν', Table.Step F t ν (t.op o args).1 (t.op o args).2 v ν' := by
  have plain : ∀ o' args', (∀ a ∈ args', a < t.size) →
      compute F.msg F.block o' (args'.map ν) = some v →
      ∃ ν', Table.Step F t ν (t.add (.op o' args')).1 (t.add (.op o' args')).2 v ν' :=
    fun _ args' inside' computes' => Table.add_step models wf inside' computes'
  have pairOf : ∀ a b, args = [a, b] → a < t.size ∧ b < t.size := by
    intro a b h
    subst h
    exact ⟨inside a (by simp), inside b (by simp)⟩
  unfold Table.op
  split
  · rename_i w folded
    simp only [Option.bind_eq_some_iff] at folded
    obtain ⟨ws, lits, fold⟩ := folded
    split at fold
    · rename_i arith
      rw [compute_arithmetic arith F.msg F.block, ← Table.literals_values models lits,
        computes] at fold
      cases fold
      exact Table.lit_step models wf v
    · cases fold
  · split
    · rename_i a b _
      obtain ⟨ha, hb⟩ := pairOf a b rfl
      exact plain .lt [b, a] (by simp [ha, hb])
        (by rw [List.map_cons, List.map_cons, List.map_nil, ← compute_gt]; exact computes)
    · rename_i a b _
      obtain ⟨ha, hb⟩ := pairOf a b rfl
      exact plain .slt [b, a] (by simp [ha, hb])
        (by rw [List.map_cons, List.map_cons, List.map_nil, ← compute_sgt]; exact computes)
    · rename_i a b _
      obtain ⟨ha, hb⟩ := pairOf a b rfl
      have sum : v = ν a + ν b := by
        rw [List.map_cons, List.map_cons, List.map_nil, compute_add] at computes
        exact (Option.some.inj computes).symm
      have sorted : ∃ ν', Table.Step F t ν (t.add (.op .add [min a b, max a b])).1
          (t.add (.op .add [min a b, max a b])).2 v ν' := by
        apply plain
        · intro x mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl <;> omega
        · rcases Nat.le_total a b with le | le
          · rw [Nat.min_eq_left le, Nat.max_eq_right le]; exact computes
          · rw [Nat.min_eq_right le, Nat.max_eq_left le, List.map_cons, List.map_cons,
              List.map_nil, compute_commutes rfl]
            exact computes
      split
      · rename_i zero
        have : ν a = 0 := Table.literal_value models (by simpa using zero)
        refine ⟨ν, Agree.refl ν _, models, wf, Nat.le_refl _, hb, ?_⟩
        simp [sum, this]
      · split
        · rename_i zero
          have : ν b = 0 := Table.literal_value models (by simpa using zero)
          refine ⟨ν, Agree.refl ν _, models, wf, Nat.le_refl _, ha, ?_⟩
          simp [sum, this]
        · split
          · rename_i e k ga gb
            have va : ν a = BitVec.ofNat 256 (F.codeEnd + e) := by
              rcases models a _ ga with h | h
              · cases h
              · exact (Option.some.inj h).symm
            have vb : ν b = k := by
              rcases models b _ gb with h | h
              · cases h
              · exact (Option.some.inj h).symm
            apply Table.add_step models wf (by simp [Node.args])
            simp only [Node.eval, sum, va, vb, Option.some.injEq]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_add_mod, Nat.add_assoc]
          · rename_i k e ga gb
            have va : ν a = k := by
              rcases models a _ ga with h | h
              · cases h
              · exact (Option.some.inj h).symm
            have vb : ν b = BitVec.ofNat 256 (F.codeEnd + e) := by
              rcases models b _ gb with h | h
              · cases h
              · exact (Option.some.inj h).symm
            apply Table.add_step models wf (by simp [Node.args])
            simp only [Node.eval, sum, va, vb, Option.some.injEq]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.add_mod_mod]
            congr 1
            omega
          · exact sorted
    · rename_i a b _ _ _ _
      obtain ⟨ha, hb⟩ := pairOf a b rfl
      split
      · rename_i comm
        apply plain
        · intro x mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl <;> omega
        · rcases Nat.le_total a b with le | le
          · rw [Nat.min_eq_left le, Nat.max_eq_right le]; exact computes
          · rw [Nat.min_eq_right le, Nat.max_eq_left le, List.map_cons, List.map_cons,
              List.map_nil, compute_commutes comm]
            exact computes
      · exact plain _ [a, b] (by simp [ha, hb]) computes
    · exact plain _ args inside computes

/-! ## Branches -/

/-- What `truth` finds: a node is zero exactly when its core is, or, when
negated, exactly when its core is not. -/
theorem Table.truth_zero {F : Facts} {t : Table} {ν : Nat → U256} (models : t.Models F ν) :
    ∀ (fuel n : Nat),
      (ν n = 0 ↔ if (t.truth fuel n).1 then ν (t.truth fuel n).2 ≠ 0
        else ν (t.truth fuel n).2 = 0)
  | 0, n => by simp [Table.truth]
  | fuel + 1, n => by
    unfold Table.truth
    split
    · rename_i a get
      have ih := Table.truth_zero models fuel a
      have value : ν n = Ir.ofBool (ν a == 0) := by
        rcases models n _ get with h | h
        · cases h
        · simp only [Node.eval, List.map_cons, List.map_nil, compute_iszero] at h
          exact (Option.some.inj h).symm
      cases neg : (t.truth fuel a).1 <;> simp only [neg] at ih <;>
        simp only [value, Ir.ofBool] <;>
        by_cases za : ν a = 0 <;> simp [za] at ih ⊢ <;> simp_all
    · simp

end Omegyu.Compile.Emit.Check
