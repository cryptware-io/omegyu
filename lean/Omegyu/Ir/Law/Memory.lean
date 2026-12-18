import Omegyu.Ir.Law.Memory.Bytes
import Omegyu.Ir.Law.Storage
import Omegyu.Logic.Bytes
import Omegyu.Ir.Law.Refines
import Omegyu.Ir.Pass.Memory

/-!
# Remembering memory and storage keeps what code does

Code with the reads, writes and hashes that the path makes redundant
removed ends every call as the code did, from every machine and in every
scope: `Code.run_remember`.

The pass is proved for what it knows at each point: facts that hold of the
variables and the machine there (`Remember.Known.Holds`).  Each step keeps
them true of the machine it leaves, and a step it removes or replaces does
what the step did when they hold.  Where cells are guarded, a removed
access may have touched them, and the code does what the code did up to
that (`Code.refines_remember`, `Remember.refines_walk`).

Mutations of `Pass/Memory.lean`, each made, seen to be rejected here and
undone on 2026-12-12, when the induction was that of `run_walk`:

| Mutation | Rejected at |
|---|---|
| a call keeps what is known of storage | `run_walk`, case `call` |
| a write to a slot keeps the facts of keys that are not the same expression | `Known.holds_store` |
| a hash is the earlier hash of a different word list | `Known.hashOf?_mem` |
| a join point's body starts with what is known of memory and storage | `run_walk`, case `join` |
| a copy does not forget the facts that read the variable it binds | `Known.holds_bind` |
| the code after an invocation keeps what is known of memory and storage | `run_walk`, case `invoke` |

And on 2026-12-13, a mutation that keeps what code does where no cell is
guarded:

| Mutation | Rejected at |
|---|---|
| a write of a word known becomes a copy of the word at 0 onto itself | `refines_walk` |

Loop mutation controls

| Change | Rejected at |
|---|---|
| Require unequal memory for an untouched area | `Frame.refl`, `Frame.trans` |
| Select memory facts using the persistent region | `Known.holds_invariant` |
| Preserve the region written by SSTORE or TSTORE | `refines_next` |
| Advance the heap before the zero-turn continuation | `turns_invariant` |

Keeping storage facts across creation broke the `create` case of
`refines_walk` in an isolated copy. The unchanged copy passed.
-/

namespace Omegyu.Ir.Remember

/-- The words a region of storage holds. -/
def stored (m : Machine) : Region → U256 → U256
  | .persistent => m.storage
  | .transient => m.transient

/-- What a fact says of the variables and the machine. -/
def Fact.Holds (c : Context) (ρ : Vars) (m : Machine) : Fact → Prop
  | .copy v e => ρ v = e.eval c ρ
  | .word o e => m.memory.read (o.eval c ρ).toNat 32 = (e.eval c ρ).toBytes
  | .slot r key e => stored m r (key.eval c ρ) = e.eval c ρ
  | .hash v es =>
    ∀ (M : Memory) (o : Nat), (∀ i e, es[i]? = some e → M.read (o + 32 * i) 32 = (e.eval c ρ).toBytes) →
      ρ v = U256.ofBytes (Keccak.hash (M.read o (32 * es.length)))

/-- What is known holds of the variables and the machine. -/
def Known.Holds (k : Known) (c : Context) (ρ : Vars) (m : Machine) : Prop :=
  ∀ f ∈ k.facts, f.Holds c ρ m

variable {c : Context} {ρ : Vars} {m : Machine}

private theorem not_mem_of_contains {vs : List Var} {v : Var} (h : vs.contains v = false) :
    v ∉ vs := by
  simpa using h

/-- An expression that does not read a variable has its value whatever the
variable holds. -/
private theorem eval_set {e : Expr} {v : Var} (w : U256) (unread : e.free.contains v = false) :
    e.eval c (ρ.set v w) = e.eval c ρ :=
  Expr.eval_congr c e fun u hu => by
    have other : u ≠ v := fun same => not_mem_of_contains unread (same ▸ hu)
    simp [Vars.set, other]

/-- With no intervening observation, dropping a store preserves the
outcome, including the full state passed to any continuation. -/
theorem run_overwritten (c : Context) (s : Scope) (m : Machine) (r : Region) (key : Expr)
    (value : U256) (rest : Code) (unused : overwritten r key rest = true) :
    rest.run c s (m.put r (key.eval c s.vars) value) = rest.run c s m := by
  induction rest generalizing s <;> simp only [overwritten, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at unused <;> try contradiction
  case sstore =>
    obtain ⟨rfl, rfl⟩ := unused
    simp only [Code.run, Machine.put_put]
  case let_ v e _ ih =>
    simp only [Code.run]
    have same := ih { s with vars := s.vars.set v (e.eval c s.vars) } unused.2
    simp only [eval_set _ unused.1] at same
    exact same
  case branch left right =>
    simp only [Code.run]
    split <;> first | exact left s unused.1 | exact right s unused.2
  all_goals cases r <;> rfl

theorem run_commit (c : Context) (s : Scope) (m : Machine) (r : Region) (k e : Expr)
    (rest : Code) :
    (commit r k e rest).run c s m = (Code.sstore r k e rest).run c s m := by
  unfold commit
  split
  · exact (run_overwritten c s m r k (e.eval c s.vars) rest (by assumption)).symm
  · rfl

/-- A forwarded write preserves the full machine and the continuation
scope, including the net changes replayed on a call. -/
theorem run_store (c : Context) (s : Scope) (m : Machine) (r : Region) (k e : Expr)
    (rest : Code) :
    (store r k e rest).run c s m = (Code.sstore r k e rest).run c s m := by
  unfold store
  split
  case h_2 => exact run_commit ..
  split <;> try rfl
  rename_i ok
  obtain ⟨rfl, rfl, fresh⟩ := ok
  cases r <;> simp only [Code.run, run_commit, Expr.eval, eval_set _ fresh, Machine.put] <;> simp [Vars.set]

private theorem frees_unread {es : List Expr} {v : Var} (unread : (frees es).contains v = false)
    {e : Expr} (he : e ∈ es) : e.free.contains v = false := by
  simp only [frees, List.contains_eq_any_beq, List.any_flatMap, List.any_eq_false] at unread
  simpa [List.contains_eq_any_beq] using unread e he

/-- A fact that does not read a variable holds whatever the variable holds. -/
theorem Fact.holds_set {f : Fact} {v : Var} (w : U256) (unread : f.reads v = false)
    (h : f.Holds c ρ m) : f.Holds c (ρ.set v w) m := by
  cases f with
  | copy u e =>
    simp only [Fact.reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at unread
    simp only [Fact.Holds] at h ⊢
    rw [eval_set w unread.2, ← h]
    simp [Vars.set, unread.1]
  | word key e | slot _ key e =>
    simp only [Fact.reads, Bool.or_eq_false_iff] at unread
    simp only [Fact.Holds] at h ⊢
    rw [eval_set w unread.1, eval_set w unread.2, h]
  | hash u es =>
    simp only [Fact.reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at unread
    simp only [Fact.Holds] at h ⊢
    intro M o words
    have : ρ.set v w u = ρ u := by simp [Vars.set, unread.1]
    rw [this]
    refine h M o fun i e he => ?_
    rw [words i e he, eval_set w (frees_unread unread.2 (List.mem_of_getElem? he))]

/-- A fact that does not read variables holds whatever they are bound to. -/
theorem Fact.holds_bind {f : Fact} (vs : List Var) (ws : List U256)
    (unread : ∀ v ∈ vs, f.reads v = false) (h : f.Holds c ρ m) : f.Holds c (ρ.bind vs ws) m := by
  induction vs generalizing ρ ws with
  | nil => exact h
  | cons v vs ih =>
    exact ih ws.tail (fun u hu => unread u (List.mem_cons_of_mem v hu))
      (Fact.holds_set _ (unread v List.mem_cons_self) h)

/-- A fact about variables holds whatever the machine. -/
theorem Fact.holds_pure {f : Fact} {m' : Machine} (pure : f.pure = true) (h : f.Holds c ρ m) :
    f.Holds c ρ m' := by
  cases f with
  | copy | hash => exact h
  | word | slot => cases pure

/-- A fact holds of a machine with the same memory and storage. -/
theorem Fact.holds_machine {f : Fact} {m' : Machine} (memory : m'.memory = m.memory)
    (storage : ∀ r, stored m' r = stored m r) (h : f.Holds c ρ m) : f.Holds c ρ m' := by
  cases f with
  | word o e => simp only [Fact.Holds, memory] at h ⊢; exact h
  | slot r key e => simp only [Fact.Holds, storage] at h ⊢; exact h
  | _ => exact h

/-- A fact not of storage holds of a machine with the same memory. -/
theorem Fact.holds_unstored {f : Fact} {m' : Machine} (unstored : f.unstored = true)
    (memory : m'.memory = m.memory) (h : f.Holds c ρ m) : f.Holds c ρ m' := by
  cases f with
  | slot => cases unstored
  | word o e => simp only [Fact.Holds, memory] at h ⊢; exact h
  | copy | hash => exact h

/-- A fact apart from a write holds after it. -/
theorem Fact.holds_write {f : Fact} {m' : Machine} {at' size : Nat} {data : ByteArray}
    (apart : f.apart at' size = true) (fits : data.size ≤ size)
    (memory : m'.memory = m.memory.write at' data) (storage : ∀ r, stored m' r = stored m r)
    (h : f.Holds c ρ m) : f.Holds c ρ m' := by
  cases f with
  | word o e =>
    cases o <;> simp only [Fact.apart, Bool.or_eq_true, decide_eq_true_eq] at apart <;>
      try contradiction
    simp only [Fact.Holds, Expr.eval, memory] at h ⊢
    rw [Memory.read_write_apart _ (by omega), h]
  | slot r key e => simp only [Fact.Holds, storage] at h ⊢; exact h
  | _ => exact h

namespace Known

/-- A fact that holds can be known. -/
theorem holds_learn {k : Known} {f : Fact} (hf : f.Holds c ρ m) (h : k.Holds c ρ m) :
    (k.learn f).Holds c ρ m := by
  intro g mem
  cases List.mem_cons.1 (List.mem_of_mem_take mem) with
  | inl same => exact same ▸ hf
  | inr other => exact h g other

/-- Whether the path wrote is no fact. -/
theorem holds_written {k : Known} {b : Bool} (h : k.Holds c ρ m) :
    ({ k with written := b } : Known).Holds c ρ m := h

/-- What does not read a variable holds whatever it is bound to. -/
theorem holds_forget {k : Known} {v : Var} (w : U256) (h : k.Holds c ρ m) :
    (k.forget v).Holds c (ρ.set v w) m := by
  intro f mem
  obtain ⟨mem, unread⟩ := List.mem_filter.1 mem
  exact Fact.holds_set w (by simpa using unread) (h f mem)

/-- What does not read variables holds whatever they are bound to. -/
theorem holds_forgetAll {k : Known} (vs : List Var) (ws : List U256) (h : k.Holds c ρ m) :
    (k.forgetAll vs).Holds c (ρ.bind vs ws) m := by
  intro f mem
  obtain ⟨mem, unread⟩ := List.mem_filter.1 mem
  simp only [Bool.not_eq_true', List.any_eq_false] at unread
  exact Fact.holds_bind vs ws (fun v hv => by simpa using unread v hv) (h f mem)

/-- What is known holds of a machine with the same memory and storage. -/
theorem holds_machine {k : Known} {m' : Machine} (memory : m'.memory = m.memory)
    (storage : ∀ r, stored m' r = stored m r) (h : k.Holds c ρ m) : k.Holds c ρ m' :=
  fun f mem => Fact.holds_machine memory storage (h f mem)

/-- What is known of variables holds whatever the machine. -/
theorem holds_pure {k : Known} {m' : Machine} (h : k.Holds c ρ m) :
    (k.keep (·.pure)).Holds c ρ m' := fun f mem =>
  Fact.holds_pure (List.mem_filter.1 mem).2 (h f (List.mem_filter.1 mem).1)

/-- A copy found is known. -/
theorem copied_mem {k : Known} {v : Var} {e : Expr} (found : k.copied v = some e) :
    .copy v e ∈ k.facts := by
  obtain ⟨f, mem, hf⟩ := List.exists_of_findSome?_eq_some found
  cases f <;> simp at hf
  obtain ⟨rfl, rfl⟩ := hf
  exact mem

/-- An expression with copies replaced has its value. -/
theorem canon_eval {k : Known} (h : k.Holds c ρ m) (e : Expr) :
    (k.canon e).eval c ρ = e.eval c ρ := by
  induction e with
  | lit | env => rfl
  | var v =>
    simp only [canon]
    cases found : k.copied v with
    | none => rfl
    | some e => exact (h _ (copied_mem found)).symm
  | input op x ih | un op x ih => simp only [canon, Expr.eval, ih]
  | bin op x y ihx ihy => simp only [canon, Expr.eval, ihx, ihy]
  | tern op x y z ihx ihy ihz => simp only [canon, Expr.eval, ihx, ihy, ihz]

/-- What is known after a binding holds of the variable bound to the
expression's value. -/
theorem holds_bind {k : Known} (h : k.Holds c ρ m) (v : Var) (e : Expr) :
    (k.bind v e).Holds c (ρ.set v (e.eval c ρ)) m := by
  dsimp only [bind]
  split
  next fresh =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at fresh
    refine holds_learn ?_ (holds_forget _ h)
    simp only [Fact.Holds, eval_set _ fresh.2, canon_eval h]
    simp [Vars.set]
  next => exact holds_forget _ h

/-- An offset known is the offset. -/
theorem at?_eval {k : Known} (h : k.Holds c ρ m) {e : Expr} {o : Nat} (found : k.at? e = some o) :
    (e.eval c ρ).toNat = o := by
  unfold at? at found
  split at found
  next w same =>
    cases found
    rw [← canon_eval h e, same]
    rfl
  next => cases found

/-- A word found is known. -/
theorem word?_eval {k : Known} {o : Nat} {e : Expr} (h : k.Holds c ρ m)
    (found : k.word? o = some e) : m.memory.read o 32 = (e.eval c ρ).toBytes := by
  obtain ⟨f, mem, hf⟩ := List.exists_of_findSome?_eq_some found
  cases f <;> try contradiction
  case word addr value =>
    cases addr <;> simp at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact h _ mem

/-- A slot found is known. -/
theorem slot?_mem {k : Known} {r : Region} {key e : Expr} (found : k.slot? r key = some e) :
    .slot r key e ∈ k.facts := by
  obtain ⟨f, mem, hf⟩ := List.exists_of_findSome?_eq_some found
  cases f <;> simp at hf
  obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := hf
  exact mem

/-- A hash found is known. -/
theorem hashOf?_mem {k : Known} {es : List Expr} {u : Var}
    (found : k.hashOf? es = some u) : .hash u es ∈ k.facts := by
  obtain ⟨f, mem, hf⟩ := List.exists_of_findSome?_eq_some found
  cases f <;> simp at hf
  obtain ⟨rfl, rfl⟩ := hf
  exact mem

/-- A word to load found is known at the offset of the load. -/
theorem loaded?_mem {k : Known} {offset e : Expr} (found : k.loaded? offset = some e) :
    .word (k.canon offset) e ∈ k.facts := by
  obtain ⟨f, mem, hf⟩ := List.exists_of_findSome?_eq_some found
  cases f <;> simp at hf
  obtain ⟨⟨rfl, -⟩, rfl⟩ := hf
  exact mem

/-- Reading a full word preserves all 32 bytes, including leading zeroes. -/
theorem load_bytes (M : Memory) (o : Nat) : (M.loadWord o).toBytes = M.read o 32 := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [U256.toList_toBytes, Memory.loadWord, U256.ofBytes_eq, Bytes.ofWord_ofNat_toNat]
  simp [Memory.read]

/-- Words found are as many as asked, each known at its offset. -/
theorem words?_eval {k : Known} {count : Nat} (h : k.Holds c ρ m) :
    ∀ {o : Nat} {es : List Expr}, k.words? o count = some es →
      es.length = count ∧ ∀ i e, es[i]? = some e → m.memory.read (o + 32 * i) 32 = (e.eval c ρ).toBytes := by
  induction count with
  | zero => intro o es found; cases found; exact ⟨rfl, fun _ _ h => by simp at h⟩
  | succ n ih =>
    intro o es found
    simp only [words?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨e, word, es', rest, same⟩ := found
    cases same
    obtain ⟨length, words⟩ := ih rest
    refine ⟨by simp [length], fun i e' he => ?_⟩
    cases i with
    | zero => cases he; simpa using word?_eval h word
    | succ i =>
      have := words i e' he
      rwa [Nat.mul_succ, Nat.add_comm (32 * i) 32, ← Nat.add_assoc]

/-- A recovered span covers exactly the bytes read. -/
theorem span?_eval {k : Known} {offset size : Expr} {o : Nat} {es : List Expr}
    (h : k.Holds c ρ m)
    (found : k.span? offset size = some (o, es)) :
    k.at? offset = some o ∧ k.at? size = some (32 * es.length) ∧
      ∀ i e, es[i]? = some e → m.memory.read (o + 32 * i) 32 = (e.eval c ρ).toBytes := by
  simp only [span?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨o', at', n, size', rest⟩ := found
  split at rest
  next whole =>
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at rest
    obtain ⟨es', words, rfl, rfl⟩ := rest
    obtain ⟨length, mem⟩ := words?_eval h words
    refine ⟨at', ?_, mem⟩
    rw [size', length, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)]
  next => cases rest

/-- Forgetting the words a write may change keeps what is known true. -/
theorem holds_wrote {k : Known} {m' : Machine} {target size : Expr} {data : ByteArray}
    (h : k.Holds c ρ m) (fits : data.size ≤ (size.eval c ρ).toNat)
    (memory : m'.memory = m.memory.write (target.eval c ρ).toNat data)
    (storage : ∀ r, stored m' r = stored m r) : (k.wrote target size).Holds c ρ m' := by
  unfold wrote
  split
  next o n at' size' =>
    rw [at?_eval h at'] at memory
    rw [at?_eval h size'] at fits
    exact fun f mem => Fact.holds_write (List.mem_filter.1 mem).2 fits memory storage
      (h f (List.mem_filter.1 mem).1)
  next =>
    intro f mem
    obtain ⟨mem, kept⟩ := List.mem_filter.1 mem
    cases f with
    | word => cases kept
    | slot r key e => have := h _ mem; simp only [Fact.Holds, storage] at this ⊢; exact this
    | _ => exact h _ mem

/-- Copies selected for deletion preserve every byte. -/
theorem sameBytes_eval {k : Known} {a b size : Expr} (h : k.Holds c ρ m)
    (same : k.sameBytes a b size = true) :
    m.memory.read (a.eval c ρ).toNat (size.eval c ρ).toNat =
      m.memory.read (b.eval c ρ).toNat (size.eval c ρ).toNat := by
  unfold sameBytes at same
  split at same
  next eq => rw [← canon_eval h a, eq, canon_eval h]
  next =>
    split at same
    next i xs j ys left right =>
      obtain rfl := of_decide_eq_true same
      obtain ⟨start, len, words⟩ := span?_eval h left
      obtain ⟨start', _, words'⟩ := span?_eval h right
      rw [at?_eval h start, at?_eval h start', at?_eval h len]
      exact Memory.read_words i j xs.length fun n hn => by
        rw [words n _ (List.getElem?_eq_getElem hn), words' n _ (List.getElem?_eq_getElem hn)]
    next => contradiction

/-- Different literals are different words. -/
theorem differ_eval {x y : Expr} (different : differ x y = true) : x.eval c ρ ≠ y.eval c ρ := by
  cases x <;> cases y <;> simp_all [differ, Expr.eval]

/-- What is known of variables and of memory the output of a call does not
overwrite holds after the call. -/
theorem holds_called {k : Known} {m' : Machine} (h : k.Holds c ρ m) {out outSize : Expr}
    {output : ByteArray}
    (memory : m'.memory = m.memory.write (out.eval c ρ).toNat
      (output.extract 0 (min (outSize.eval c ρ).toNat output.size))) :
    ((k.wrote out outSize).keep (·.unstored)).Holds c ρ m' := by
  have fits : (output.extract 0 (min (outSize.eval c ρ).toNat output.size)).size ≤
      (outSize.eval c ρ).toNat := by
    simp [ByteArray.size_extract]; omega
  have written := holds_wrote (m' := { m with memory := m'.memory }) h fits memory
    (fun r => by cases r <;> rfl)
  intro f mem
  obtain ⟨mem, unstored⟩ := List.mem_filter.1 mem
  refine Fact.holds_unstored unstored ?_ (written f mem)
  rfl

/-- A write to a slot keeps true what is known of slots that are not it,
and makes known what it holds. -/
theorem holds_store {k : Known} {m' : Machine} (h : k.Holds c ρ m) (r : Region)
    (key value : Expr) (memory : m'.memory = m.memory)
    (slot : stored m' r = fun i => if i = key.eval c ρ then value.eval c ρ else stored m r i)
    (others : ∀ r', r' ≠ r → stored m' r' = stored m r') :
    ((k.keep (·.elsewhere r (k.canon key))).learn (.slot r (k.canon key) (k.canon value))).Holds
      c ρ m' := by
  refine holds_learn ?_ ?_
  · simp [Fact.Holds, canon_eval h, slot]
  · intro f mem
    obtain ⟨mem, kept⟩ := List.mem_filter.1 mem
    have fact := h f mem
    cases f with
    | slot r' key' e =>
      simp only [Fact.Holds] at fact ⊢
      by_cases same : r' = r
      · subst same
        rw [slot, ← fact]
        simp only [Fact.elsewhere, bne_self_eq_false, Bool.false_or] at kept
        have apart : key'.eval c ρ ≠ key.eval c ρ := by
          rw [← canon_eval h key]
          exact differ_eval kept
        simp [apart]
      · rw [others r' same, fact]
    | word o e => simp only [Fact.Holds, memory] at fact ⊢; exact fact
    | _ => exact fact

end Known

/-- An iteration may change everything except the areas it spares. -/
structure Frame (body : Code) (start finish : Machine) : Prop where
  memory : spares none body → finish.memory = start.memory
  slots : ∀ r, spares (some r) body → stored finish r = stored start r

theorem Frame.refl (body : Code) (m : Machine) : Frame body m m :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Frame.trans {body : Code} {a b d : Machine} (ab : Frame body a b) (bd : Frame body b d) :
    Frame body a d :=
  ⟨fun h => (bd.memory h).trans (ab.memory h),
   fun r h => (bd.slots r h).trans (ab.slots r h)⟩

/-- A frame suffices to restore all facts selected at the loop header. -/
theorem Known.holds_invariant {k : Known} {body : Code} {m' : Machine}
    (h : k.Holds c ρ m) (frame : Frame body m m') : (k.invariant body).Holds c ρ m' := by
  intro f mem
  obtain ⟨mem, kept⟩ := List.mem_filter.1 mem
  have fact := h f mem
  cases f with
  | word =>
    simp only [Fact.Holds, frame.memory kept] at fact ⊢
    exact fact
  | slot r =>
    have safe : spares (some r) body = true := by cases r <;> exact kept
    simp only [Fact.Holds, frame.slots r safe] at fact ⊢
    exact fact
  | _ => exact fact

/-- Only machines reachable at a continuation need the induction
hypothesis. A call or unanalysed control transfer requires it everywhere. -/
theorem refines_next (c : Context) (body : Code) {s : Scope} (lawful : s.Lawful c.cells)
    (m : Machine) (a b : Target)
    (next : ∀ args m', Frame body m m' → Outcome.Refines c.cells (a args m') (b args m')) :
    Outcome.Refines c.cells (body.run c { s with next := a } m)
      (body.run c { s with next := b } m) := by
  induction body generalizing s m with
  | let_ _ _ _ ih | sload _ _ _ _ ih | returndatasize _ _ ih | balance _ _ _ ih
  | extcodesize _ _ _ ih | alloc _ _ _ ih =>
    simp only [Code.run]
    refine ih (s := { s with vars := _ }) (by exact lawful) _ ?_
    exact fun args m' h => next args m' ⟨h.memory, fun r => h.slots r⟩
  | mload _ _ _ ih | keccak _ _ _ _ ih | log _ _ _ _ ih =>
    simp only [Code.run]
    refine .ite (.refl _ _) (ih (s := { s with vars := _ }) (by exact lawful) _ ?_)
    exact fun args m' h => next args m' ⟨h.memory, fun r => h.slots r⟩
  | branch _ _ _ left right =>
    simp only [Code.run]
    exact .ite (left lawful m (fun args m' h => next args m'
      ⟨fun ok => h.memory (Bool.and_eq_true_iff.mp ok).1,
       fun r ok => h.slots r (Bool.and_eq_true_iff.mp ok).1⟩))
      (right lawful m (fun args m' h => next args m'
      ⟨fun ok => h.memory (Bool.and_eq_true_iff.mp ok).2,
       fun r ok => h.slots r (Bool.and_eq_true_iff.mp ok).2⟩))
  | sstore region key value rest ih =>
    simp only [Code.run]
    refine ih lawful _ fun args m' h => next args m' ⟨?_, ?_⟩
    · intro safe
      have mem := h.memory (Bool.and_eq_true_iff.mp safe).2
      cases region <;> exact mem
    · intro r safe
      obtain ⟨other, ok⟩ := Bool.and_eq_true_iff.mp safe
      rw [h.slots r ok]
      cases region <;> cases r <;> first | rfl | contradiction
  | mstore _ _ _ ih | mstore8 _ _ _ ih | mcopy _ _ _ _ ih | calldatacopy _ _ _ _ ih
  | codecopy _ _ _ _ ih | returndatacopy _ _ _ _ ih =>
    simp only [Code.run]
    try refine .ite (.refl _ _) ?_
    try refine .ite (.refl _ _) ?_
    exact ih lawful _ fun args m' h => next args m'
      ⟨by simp [spares], fun r ok => h.slots r (Bool.and_eq_true_iff.mp ok).2⟩
  | continue_ => exact next _ m (.refl _ _)
  | call | create | join | loop | proc | invoke =>
    apply Code.run_mono c _ (lawful.refines.loop s.vars _)
    exact fun args m' => next args m' ⟨by simp [spares], by simp [spares]⟩
  | _ => exact .refl _ _

/-- Carry a predicate through an arbitrary number of turns. -/
theorem turns_invariant {guard : Option Cells} (P : Machine → Prop)
    {turn' turn : U256 → List U256 → Target → Machine → Outcome} {after' after : Target}
    (step : ∀ i values next' next,
      (∀ vs m, P m → Outcome.Refines guard (next' vs m) (next vs m)) →
      ∀ m, P m → Outcome.Refines guard (turn' i values next' m) (turn i values next m))
    (finish : ∀ vs m, P m → Outcome.Refines guard (after' vs m) (after vs m)) :
    ∀ n i vs m, P m →
      Outcome.Refines guard (turns turn' after' n i vs m) (turns turn after n i vs m)
  | 0, _ => finish
  | n + 1, i => fun vs => step _ vs _ _ (turns_invariant P step finish n (i + 1))

private theorem size_padded (bytes : ByteArray) (offset size : Nat) :
    (padded bytes offset size).size = size :=
  Array.size_ofFn

/-- Storage with a slot set to the word it holds is the storage. -/
private theorem set_same {f : U256 → U256} {i w : U256} (holds : f i = w) :
    (fun j => if j = i then w else f j) = f :=
  funext fun j => by
    split
    · subst_vars; rfl
    · rfl

/-- Code with what is known at its start used does what the code did, from
every machine where what is known holds, or the code touched guarded cells
where a removed access would have. -/
theorem refines_walk (c : Context) (code : Code) (k : Known) {s : Scope}
    (lawful : s.Lawful c.cells) (m : Machine) (h : k.Holds c s.vars m) :
    Outcome.Refines c.cells ((walk k code).run c s m) (code.run c s m) := by
  induction code generalizing k s m with
  | let_ v e rest ih =>
    simp only [walk, Code.run]
    exact ih _ (by exact lawful) _ (Known.holds_bind h v e)
  | sload v region key rest ih =>
    simp only [walk]
    split
    next e found =>
      -- The slot holds the word known.
      have fact := h _ (Known.slot?_mem found)
      simp only [Fact.Holds, Known.canon_eval h] at fact
      simp only [Code.run]
      refine (ih _ (by exact lawful) m (Known.holds_bind h v e)).trans ?_
      rw [← fact]
      cases region <;> exact .refl _ _
    next =>
      simp only [Code.run]
      refine ih _ (by exact lawful) _ ?_
      split
      next => exact Known.holds_forget _ h
      next fresh =>
        refine Known.holds_learn ?_ (Known.holds_forget _ h)
        simp only [Bool.not_eq_true] at fresh
        simp only [Fact.Holds, eval_set _ fresh, Known.canon_eval h]
        cases region <;> simp [Vars.set, stored, Expr.eval]
  | sstore region key value rest ih =>
    simp only [walk]
    split
    next silent =>
      -- The slot holds the word written already.
      simp only [Bool.and_eq_true, List.contains_iff_mem] at silent
      have fact := h _ silent.2
      simp only [Fact.Holds, Known.canon_eval h] at fact
      refine (ih k (by exact lawful) m h).trans ?_
      cases region <;> simp only [stored] at fact <;>
        simp only [Code.run, Machine.put, set_same fact, Changes.unchanged, fact] <;>
        exact .refl _ _
    next =>
      rw [run_store]
      simp only [Code.run]
      refine ih _ (by exact lawful) _ ?_
      apply Known.holds_written
      cases region
      · exact Known.holds_store h _ key value rfl rfl fun r' other => by
          cases r' <;> first | rfl | exact absurd rfl other
      · exact Known.holds_store h _ key value rfl rfl fun r' other => by
          cases r' <;> first | rfl | exact absurd rfl other
  | mload v offset rest ih =>
    simp only [walk]
    split
    next e found =>
      -- The word loaded is the word known.
      have fact := h _ (Known.loaded?_mem found)
      simp only [Fact.Holds, Known.canon_eval h] at fact
      have loaded : e.eval c s.vars = m.memory.loadWord (offset.eval c s.vars).toNat := by
        rw [Memory.loadWord, fact, U256.ofBytes_toBytes]
      simp only [Code.run]
      refine .access Cells.isSome_of_hit fun _ => ?_
      rw [← loaded]
      exact ih _ (by exact lawful) m (Known.holds_bind h v e)
    next =>
      simp only [Code.run]
      refine .guarded id Cells.isSome_of_hit fun _ => ih _ (by exact lawful) _ ?_
      split
      next => exact Known.holds_forget _ h
      next fresh =>
        refine Known.holds_learn ?_ (Known.holds_forget _ h)
        simp only [Bool.not_eq_true] at fresh
        simp only [Fact.Holds, eval_set _ fresh, Known.canon_eval h, Expr.eval]
        simp [Vars.set, Known.load_bytes]
  | mstore offset value rest ih =>
    simp only [walk]
    split
    next silent =>
      have fact := h _ (List.contains_iff_mem.1 silent)
      simp only [Fact.Holds, Known.canon_eval h] at fact
      have same : m.memory.storeWord (offset.eval c s.vars).toNat (value.eval c s.vars) =
          m.memory := by
        rw [Memory.storeWord, ← fact, Memory.write_read]
      simp only [Code.run, same]
      exact .access Cells.isSome_of_hit fun _ => ih k (by exact lawful) m h
    next =>
      simp only [Code.run]
      refine .guarded id Cells.isSome_of_hit fun _ => ih _ (by exact lawful) _ ?_
      refine Known.holds_learn ?_ (Known.holds_wrote h (size := .lit 32)
        (Nat.le_of_eq (U256.size_toBytes _)) rfl (fun r => by cases r <;> rfl))
      simp only [Fact.Holds, Known.canon_eval h, Memory.storeWord]
      have written := Memory.read_write_self m.memory (offset.eval c s.vars).toNat
        (value.eval c s.vars).toBytes
      rwa [U256.size_toBytes] at written
  | mstore8 offset value rest ih =>
    simp only [walk, Code.run]
    exact .guarded id Cells.isSome_of_hit fun _ => ih _ (by exact lawful) _
      (Known.holds_wrote h (size := .lit 1)
        (data := ⟨#[UInt8.ofNat (value.eval c s.vars).toNat]⟩) (Nat.le_refl 1) rfl
        (fun r => by cases r <;> rfl))
  | mcopy target source size rest ih =>
    simp only [walk]
    split
    next same =>
      simp only [Code.run, ← Known.sameBytes_eval h same, Memory.write_read]
      exact .access Cells.isSome_of_hits fun _ => ih k (by exact lawful) m h
    next =>
      simp only [Code.run]
      exact .guarded id Cells.isSome_of_hits fun _ => ih _ (by exact lawful) _
        (Known.holds_wrote h (Nat.le_of_eq (Memory.size_read _ _ _)) rfl
          (fun r => by cases r <;> rfl))
  | calldatacopy target source size rest ih | codecopy target source size rest ih =>
    simp only [walk, Code.run]
    exact .guarded id Cells.isSome_of_hit fun _ => ih _ (by exact lawful) _
      (Known.holds_wrote h (Nat.le_of_eq (size_padded _ _ _)) rfl
        (fun r => by cases r <;> rfl))
  | returndatacopy target source size rest ih =>
    simp only [walk, Code.run]
    exact .ite (.refl _ _) (.guarded id Cells.isSome_of_hit fun _ => ih _ (by exact lawful) _
      (Known.holds_wrote h (Nat.le_of_eq (size_padded _ _ _)) rfl
        (fun r => by cases r <;> rfl)))
  | returndatasize v rest ih | extcodesize v _ rest ih | balance v _ rest ih =>
    simp only [walk, Code.run]
    exact ih _ (by exact lawful) _ (Known.holds_forget _ h)
  | alloc v size rest ih =>
    simp only [walk, Code.run]
    exact ih _ (by exact lawful) _ (Known.holds_machine rfl (fun r => by cases r <;> rfl)
      (Known.holds_forget _ h))
  | keccak v offset size rest ih =>
    simp only [walk]
    split
    next o es found =>
      obtain ⟨at', size', holds⟩ := Known.span?_eval h found
      split
      next u earlier =>
        -- The earlier hash is of the same bytes.
        have hash := h _ (Known.hashOf?_mem earlier) m.memory o holds
        simp only [Code.run]
        refine .access Cells.isSome_of_hit fun _ =>
          (ih _ (by exact lawful) m (Known.holds_bind h v (.var u))).trans ?_
        rw [Known.at?_eval h at', Known.at?_eval h size']
        simp only [Expr.eval, hash]
        exact .refl _ _
      next =>
        simp only [Code.run]
        refine .guarded id Cells.isSome_of_hit fun _ => ih _ (by exact lawful) _ ?_
        split
        next => exact Known.holds_forget _ h
        next fresh =>
          refine Known.holds_learn ?_ (Known.holds_forget _ h)
          simp only [Bool.not_eq_true] at fresh
          intro M a agree
          -- Memory then held the words that any memory agreeing on them holds.
          have same : M.read a (32 * es.length) = m.memory.read o (32 * es.length) :=
            Memory.read_words a o es.length fun i hi => by
              obtain ⟨e, he⟩ : ∃ e, es[i]? = some e := ⟨es[i], List.getElem?_eq_getElem hi⟩
              rw [holds i e he, agree i e he,
                eval_set _ (frees_unread fresh (List.mem_of_getElem? he))]
          rw [same, ← Known.at?_eval h at', ← Known.at?_eval h size']
          simp [Vars.set]
    next =>
      simp only [Code.run]
      exact .guarded id Cells.isSome_of_hit fun _ =>
        ih _ (by exact lawful) _ (Known.holds_forget _ h)
  | log topics offset size rest ih =>
    simp only [walk, Code.run]
    exact .guarded id Cells.isSome_of_hit fun _ => ih _ (by exact lawful) _
      (Known.holds_written (Known.holds_machine rfl (fun r => by cases r <;> rfl) h))
  | create v value offset size salt rest ih =>
    simp only [walk, Code.run]
    refine .ite (.refl _ _) (.guarded id Cells.isSome_of_hit fun _ =>
      ih _ (by exact lawful) _ (Known.holds_forget _ ?_))
    intro f mem
    obtain ⟨mem, unstored⟩ := List.mem_filter.1 mem
    exact Fact.holds_unstored (m := m) unstored rfl (h f mem)
  | call ok kind target value offset size out outSize rest ih =>
    simp only [walk, Code.run]
    exact .guarded id Cells.isSome_of_hit fun _ => .guarded id Cells.isSome_of_hit fun _ =>
      ih _ (by exact lawful) _ (Known.holds_forget _ (Known.holds_called h rfl))
  | branch condition nonzero zero ihn ihz =>
    simp only [walk, Code.run]
    exact .ite (ihn k lawful m h) (ihz k lawful m h)
  | join j params body scope ihb ihs =>
    simp only [walk, Code.run]
    -- The body runs where only what is known of variables holds.
    exact (ihs k (by exact lawful) m (by exact h)).trans
      (Code.run_mono c _ (lawful.refines.join j fun args m' =>
      ihb _ (by exact lawful) m' (Known.holds_forgetAll params args (Known.holds_pure h))) m)
  | loop count index state init body after ihb iha =>
    simp only [walk, Code.run]
    refine turns_invariant (Frame body m) ?_ ?_ _ _ _ m (.refl _ _)
    · intro i values n' n next m' frame
      let vars := (s.vars.set index i).bind state values
      refine (ihb _ (s := { s with vars, next := n' }) (by exact lawful) m'
        (Known.holds_forgetAll (index :: state) (i :: values)
          (Known.holds_invariant h frame))).trans ?_
      exact refines_next c body (s := { s with vars }) (by exact lawful) m' n' n
        (fun args m'' step => next args m'' (frame.trans step))
    · intro values m' frame
      exact iha _ (s := { s with vars := s.vars.bind state values }) (by exact lawful)
        m' (Known.holds_forgetAll state values (Known.holds_invariant h frame))
  | proc p params body scope ihb ihs =>
    simp only [walk, Code.run]
    -- The body starts knowing nothing, which holds of any machine.
    refine (ihs k (s := { s with procs := _ }) ?_ m (by exact h)).trans
      (Code.run_mono c _ (lawful.refines.proc p ?_) m)
    · intro q
      by_cases same : q = p
      · simp only [same, ite_true]
        exact fun _ _ _ back m => Code.run_routine c _ lawful _ back m
      · simp only [same, ite_false]; exact lawful q
    · exact fun _ _ _ back m => (Code.run_routine c _ lawful _ back m).trans
        (ihb {} (by exact lawful) m fun _ mem => nomatch mem)
  | invoke p args results rest ih =>
    simp only [walk, Code.run]
    -- The procedure may change the machine: what is known of variables holds after it.
    exact lawful p _ _ _ (fun values m' =>
      ih _ (s := { s with vars := s.vars.bind results values }) (by exact lawful) m'
        (Known.holds_forgetAll results values (Known.holds_pure h))) m
  | jump | continue_ | yield | stop | ret | revert | limit | panic | bubble | deploy => exact .refl _ _

/-- Code with what is known at its start used does what the code did, from
every machine where what is known holds. -/
theorem run_walk (c : Context) (code : Code) (k : Known) (s : Scope) (m : Machine)
    (h : k.Holds c s.vars m) (unguarded : c.cells = none) :
    (walk k code).run c s m = code.run c s m :=
  (refines_walk c code k (Scope.lawful_unguarded unguarded s) m h).eq_of_unguarded unguarded

end Omegyu.Ir.Remember

namespace Omegyu.Ir.Code

/-- Code with the reads, writes and hashes the path makes redundant
removed does what the code did, or the code touched guarded cells where a
removed access would have. -/
theorem refines_remember (c : Context) (code : Code) {s : Scope} (lawful : s.Lawful c.cells)
    (m : Machine) : Outcome.Refines c.cells (code.remember.run c s m) (code.run c s m) :=
  Remember.refines_walk c code {} lawful m fun _ mem => nomatch mem

/-- Code with the reads, writes and hashes the path makes redundant
removed does what the code did. -/
theorem run_remember (c : Context) (code : Code) (s : Scope) (m : Machine)
    (unguarded : c.cells = none) : code.remember.run c s m = code.run c s m :=
  Remember.run_walk c code {} s m (fun _ mem => nomatch mem) unguarded

end Omegyu.Ir.Code
