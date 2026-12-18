import Omegyu.Compile.Law.Codec.Load

/-!
# Reading dynamic values

The first word of a byte string or array is its length. Array elements
begin one word later, with a stride equal to the size of their leaves.
The count is exact even for empty tuples, whose stride is zero.

Isolated mutations rejected with the original proofs. Reading the
second word breaks `length_sat`. Loading an extra word breaks
`loaded_sat`. Accepting the index equal to the count, adding a word
to the stride or panicking with 0x11 breaks `item_sat`. The unchanged
copy checks.

Hashing from the header, rounding the hash length up to a full word
or hashing zero bytes breaks `hashText_sat`. Skipping the first element,
testing less-than instead of equality or changing the panic to 0x11
breaks `ofArray_sat`. All six changes were checked in isolation.
-/

namespace Omegyu.Compile.Sim

/-- Reading exactly the byte count in the header leaves out the padding. -/
theorem Text.read {M : Ir.Memory} {lo heap p : Nat} {v : List UInt8}
    (h : Text M lo heap p v) :
    M.read (p + 32) (M.loadWord p).toNat = ⟨v.toArray⟩ := by
  obtain ⟨_, ends, small, len, words⟩ := h
  have ok : Codec.TextOk M p heap v := by
    refine ⟨?_, ends⟩
    rw [Codec.wordsFrom_succ, ← show M.loadWord = Codec.wordOf M from
      funext (Codec.loadWord_wordOf M), len]
    exact congrArg (_ :: ·) words
  have bytes := Codec.text_unique small ok
  rw [← Codec.loadWord_wordOf] at bytes
  apply ByteArray.ext_toList
  rw [Ir.Memory.toList_read, List.toList_toArray]
  exact Eq.trans (by apply List.ext_getElem <;> simp [Codec.bytesOf]) bytes.symm

namespace Setting


open LowerM

variable {S : Setting} {Γ : Pairs Ty.denote Words} {g : Lowering} {use : Use}

/-- Both length operations read the first word at the pointer. -/
theorem length_sat {a : Ty} {x : a.denote} {ws : List Ir.Expr} (n : Nat)
    (header : ∀ {M lo heap p}, Leaves M lo heap a x [p] →
      lo ≤ p.toNat ∧ M.loadWord p.toNat = BitVec.ofNat 256 n)
    (mem : ⟨a, x, ws⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {P : Ty.u256.denote → State → Prop}
    {K : Ty.u256.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (do
      let p ← oneWord "a byte string" ws
      let v ← freshVar
      return Ir.Code.mload v p (← use [.var v])) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (Except.ok (ε := Failure) (BitVec.ofNat 256 n)) = .ok v → P v st)
        fun st => K (BitVec.ofNat 256 n) st := by
  refine Sat.bind (oneWord_sat fun p eq => ?_)
  subst ws
  refine Sat.bind (Sat.freshVar_le fun g₁ le next =>
    Sat.bind ((ok _ g₁ le (Reads.var (by rw [next]; exact Nat.lt_succ_self _))).mono
      fun code _ runs => Sat.pure' ?_))
  intro bound s st m env heap world hold scope
  obtain ⟨low, word⟩ := header (p := p.eval S.c s.vars) (env _ mem)
  have clear := fun cl found => Nat.le_trans (S.cells_le_floor cl found) low
  simp only [Ir.Code.run, hit_above clear, Bool.false_eq_true, ↓reduceIte, word]
  refine runs _ bound _ st m ((env.set below (Nat.le_refl _) _).known rfl ?_)
    heap world (hold _ rfl) scope
  simp [Ir.Expr.eval, Ir.Vars.set, wordOf_u256]

/-- The hash covers the payload alone, even when the last word is partial. -/
theorem hashText_sat {x : List UInt8} {ws : List Ir.Expr} (mem : ⟨.bytes, x, ws⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {P : State → Prop} {what : String}
    {R : State → Except Failure (S.β × State)} {k : Ir.Expr → LowerM Ir.Code}
    (cont : ∀ e g₁, g.Le g₁ → Reads g₁.nextVar [e] →
      Sat (k e) g₁ fun code g₂ =>
        S.Runs (⟨.bytes32, U256.ofBytes (Keccak.hash ⟨x.toArray⟩), [e]⟩ :: Γ) g₂.scratch code P R) :
    Sat (hashText what ws k) g fun code g' => S.Runs Γ g'.scratch code P R := by
  unfold hashText
  refine Sat.bind (oneWord_sat fun p eq => ?_)
  subst ws
  refine named_sat (pre := []) (post := []) mem below fun e g₁ le₁ below₁ => ?_
  refine Sat.bind (Sat.freshVar_le fun g₂ le₂ _ =>
    Sat.bind (Sat.freshVar_le fun g₃ le₃ next₃ =>
      Sat.bind ((cont _ g₃ ((le₁.trans le₂).trans le₃)
        (Reads.var (by rw [next₃]; exact Nat.lt_succ_self _))).mono
          fun code _ runs => Sat.pure' ?_)))
  intro bound s st m env heap world hold active
  have ptr : Rep S.c s.vars m S.floor .bytes x [e] := env _ List.mem_cons_self
  obtain ⟨p, eq, text⟩ := ptr
  have atP : e.eval S.c s.vars = p := (List.cons.inj eq).1
  have low := text.1
  have clear := fun cl h => Nat.le_trans (S.cells_le_floor cl h) low
  have clear' := fun cl h => Nat.le_trans (clear cl h) (Nat.le_add_right _ 32)
  let w := m.memory.loadWord p.toNat
  have reads : Reads g₁.nextVar [e] := below₁ _ List.mem_cons_self
  have atP' := Codec.Stable.eval (c := S.c) reads p s m g₁.nextVar w (Nat.le_refl _) atP
  have addr : ((plus e 32).eval S.c (s.vars.set g₁.nextVar w)).toNat = p.toNat + 32 := by
    rw [Codec.eval_plus, atP', BitVec.toNat_add, Codec.toNat_lit (by decide)]
    have top := text.2.1
    exact Nat.mod_eq_of_lt (by have := heap.high; omega)
  have size : (Ir.Expr.var g₁.nextVar).eval S.c (s.vars.set g₁.nextVar w) = w := by
    simp [Ir.Expr.eval, Ir.Vars.set]
  simp only [Ir.Code.run, atP, hit_above clear, addr, size, hit_above clear',
    Bool.false_eq_true, ↓reduceIte, w]
  rw [Text.read text]
  have env' := (env.set below₁ (Nat.le_refl _) w).set (below₁.mono le₂.vars)
    (Nat.le_refl _) (U256.ofBytes (Keccak.hash ⟨x.toArray⟩))
  refine runs bound _ st m (env'.tail.cons ?_) heap world hold active
  change [_] = [_]
  simp [Ir.Expr.eval, Ir.Vars.set]
  exact (BitVec.setWidth_eq _).symm

theorem keccak_sat {x : List UInt8} {ws : List Ir.Expr} (mem : ⟨.bytes, x, ws⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {P : Ty.bytes32.denote → State → Prop}
    {K : Ty.bytes32.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (unOp .keccak ws use) g fun code g' => S.Runs Γ g'.scratch code
      (fun st => ∀ v, UnOp.keccak.eval x = .ok v → P v st)
      fun st => (UnOp.keccak.eval x).bind (K · st) := by
  simp only [unOp]
  exact hashText_sat mem below fun e g₁ le reads => (ok [e] g₁ le reads).mono
    fun _ _ runs => (runs _).conv (fun _ hold => hold _ rfl) (fun _ _ => rfl)

/-- A value available at an address computed at run time. -/
def Available (S : Setting) (m : Ir.Machine) (base : Nat) (a : Ty) (x : a.denote) : Prop :=
  S.floor ≤ base ∧ base + 32 * a.size ≤ m.heap ∧
    Leaves m.memory S.floor m.heap a x (wordsAt m.memory base a.size)

/-- Optionally naming the address and loading the leaves preserves existing
variables and gives the continuation the represented value. -/
theorem loaded_sat (name : Bool) {a : Ty} {addr : Ir.Expr} (reads : Reads g.nextVar [addr])
    (below : Below Γ g.nextVar) {P : a.denote → State → Prop}
    {K : a.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (if name then named addr fun p => loadAt p a.size use else loadAt addr a.size use) g
      fun code g' =>
      ∀ (v : a.denote) (st : State), g'.scratch ≤ S.lo → ∀ s m,
        Env S.c Γ s.vars m S.floor → Heap S.c S.lo m → World S.l S.used S.models st m →
        P v st → S.Active s.joins s.next m → S.Available m (addr.eval S.c s.vars).toNat a v →
        Final S.ok (code.run S.c s m) (K v st) := by
  refine Sat.forall a.zero fun v => Sat.forall (default : State) fun st => ?_
  let pre (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
    P v st ∧ S.Active s.joins s.next m ∧ S.Available m (addr.eval S.c s.vars).toNat a v
  let post (g' : Lowering) (o : Ir.Outcome) := g'.scratch ≤ S.lo → Final S.ok o (K v st)
  have stable : Codec.Stable g.nextVar pre := by
    rintro s m u w le ⟨env, heap, world, hold, active, avail⟩
    refine ⟨env.set below le w, heap, world, hold, active, ?_⟩
    have eq := Codec.Stable.eval (c := S.c) reads _ s m u w le rfl
    rw [eq]
    exact avail
  have cont : ∀ p g₁, g.Le g₁ → Reads g₁.nextVar [p] →
      Sat (loadAt p a.size use) g₁ fun code g' => Codec.Does S.c code
        (fun s m => pre s m ∧ p.eval S.c s.vars = addr.eval S.c s.vars) (post g') := by
    intro p g₁ le rp
    let namedPre (s : Ir.Scope) (m : Ir.Machine) :=
      pre s m ∧ p.eval S.c s.vars = addr.eval S.c s.vars
    have stable₁ : Codec.Stable g₁.nextVar namedPre := by
      rintro s m u w fresh ⟨hp, eq⟩
      refine ⟨stable.mono le.vars s m u w fresh hp, ?_⟩
      exact (Codec.Stable.eval rp _ s m u w fresh eq).trans
        (Codec.Stable.eval (reads.mono le.vars) _ s m u w fresh rfl).symm
    refine Codec.loadAt_does p a.size use g₁ namedPre stable₁ rp ?_ fun ws g₂ le₂ rw' =>
      (ok ws g₂ (le.trans le₂) rw').mono fun code g₃ runs => ?_
    · rintro s m ⟨⟨_, heap, _, _, _, low, top, _⟩, eq⟩
      rw [eq]
      exact ⟨by have := heap.high; omega, fun cl found => Nat.le_trans (S.cells_le_floor cl found) low⟩
    · rintro s m ⟨⟨⟨env, heap, world, hold, active, _, _, held⟩, eq⟩, words⟩ bound
      refine runs v bound s st m (env.cons ?_) heap world hold active
      unfold Rep
      rwa [words, eq]
  split
  · exact (Codec.named_does (c := S.c) (post := post) stable reads
      (use := fun p => loadAt p a.size use) cont).mono
      fun _ _ does bound s m env heap world hold active avail =>
        does s m ⟨env, heap, world, hold, active, avail⟩ bound
  · exact (cont addr g (.refl _) reads).mono
      fun _ _ does bound s m env heap world hold active avail =>
        does s m ⟨⟨env, heap, world, hold, active, avail⟩, rfl⟩ bound

/-- A fixed-size view of the payload cuts out each element's leaves. -/
theorem wordsAt_part {M : Ir.Memory} {p n start k : Nat} (bound : start + k ≤ n) :
    ((wordsAt M p n).drop start).take k = wordsAt M (p + 32 * start) k := by
  apply List.ext_getElem
  · simp [wordsAt]; omega
  · intro i h h'
    simp only [wordsAt, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_range, Nat.mul_add, Nat.add_assoc]

/-- Converting an array into a vector checks the count before loading any
elements. The generated count check also handles zero-word elements. -/
theorem ofArray_sat {a : Ty} {n : Nat} {pos : 0 < n} {xs : List a.denote} {ws : List Ir.Expr}
    (mem : ⟨.array a, xs, ws⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {P : (Ty.vector a n pos).denote → State → Prop}
    {K : (Ty.vector a n pos).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.ofArray (a := a) (p := pos)) ws use) g fun code g' => S.Runs Γ g'.scratch code
      (fun st => ∀ v, (UnOp.ofArray (a := a) (p := pos)).eval xs = .ok v → P v st)
      fun st => ((UnOp.ofArray (a := a) (p := pos)).eval xs).bind (K · st) := by
  simp only [unOp]
  refine Sat.counted' fun small => Sat.bind (oneWord_sat fun p eq => ?_)
  subst ws
  refine named_sat (pre := []) (post := []) mem below fun e g₁ le₁ below₁ => ?_
  refine Sat.bind (Sat.freshVar_le fun g₂ le₂ _ => Sat.bind ?_)
  have reads : Reads g₁.nextVar [e] := below₁ _ List.mem_cons_self
  have le := le₁.trans le₂
  refine (loaded_sat (name := false) ((Codec.Reads.plus reads 32).mono le₂.vars)
    (below.mono le.vars) (ok.mono le)).mono fun _ _ runs => Sat.pure' ?_
  intro bound s st m env heap world hold active
  have ptr : Rep S.c s.vars m S.floor (.array a) xs [e] := env _ List.mem_cons_self
  obtain ⟨q, eq, low, top, high, count, each⟩ := ptr
  have atP : e.eval S.c s.vars = q := (List.cons.inj eq).1
  have clear := fun cl h => Nat.le_trans (S.cells_le_floor cl h) low
  let w := m.memory.loadWord q.toNat
  let s' := {s with vars := s.vars.set g₁.nextVar w}
  have test : (Ir.Expr.bin .eq (.var g₁.nextVar) (lit n)).eval S.c s'.vars ≠ 0 ↔
      xs.length = n := by
    have value : s'.vars g₁.nextVar = w := by simp [s', Ir.Vars.set]
    simp only [Ir.Expr.eval, lit, value, Ir.Op2.eval, ofBool_ne_zero, beq_iff_eq]
    rw [← BitVec.toNat_inj, Codec.toNat_lit small]
    rw [show w.toNat = xs.length from count]
  simp only [Ir.Code.run, atP, hit_above clear, Bool.false_eq_true, ↓reduceIte]
  by_cases h : xs.length = n
  · rw [ite_eq_left (test.mpr h)]
    simp only [UnOp.eval, dite_eq_left h]
    refine runs ⟨xs, h⟩ st bound s' m (env.tail.set (below.mono le₁.vars)
      (Nat.le_refl _) w) heap world (hold _ ?_) active ?_
    · simp only [UnOp.eval, dite_eq_left h]; rfl
    have atP' : e.eval S.c s'.vars = q :=
      Codec.Stable.eval (c := S.c) reads q s m g₁.nextVar w (Nat.le_refl _) atP
    have addr : ((plus e 32).eval S.c s'.vars).toNat = q.toNat + 32 := by
      rw [Codec.eval_plus, atP', BitVec.toNat_add, Codec.toNat_lit (by decide)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [addr, Available, Ty.size]
    rw [h, Nat.mul_assoc, Nat.mul_comm a.size n] at top
    refine ⟨by omega, top, by simp [wordsAt], ?_⟩
    intro i lt
    have step := Nat.mul_le_mul_right a.size (show i + 1 ≤ n by rw [← h]; exact lt)
    rw [Nat.succ_mul] at step
    rw [wordsAt_part step, Nat.mul_comm i a.size, ← Nat.mul_assoc]
    exact each i lt
  · rw [ite_eq_right (mt test.mp h)]
    simp only [UnOp.eval, dite_eq_right h]
    exact final_panic _ _

/-- An array read returns the selected value, or panics with 0x32
when the index is at or above the stored count. -/
theorem item_sat {a : Ty} {xs : List a.denote} {j : U256} {p i : Ir.Expr}
    (mp : ⟨.array a, xs, [p]⟩ ∈ Γ) (mi : ⟨.u256, j, [i]⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {P : a.denote → State → Prop} {K : a.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (item a.size p i use) g fun code g' => S.Runs Γ g'.scratch code
      (fun st => ∀ v, (BinOp.item (a := a)).eval xs j = .ok v → P v st)
      fun st => ((BinOp.item (a := a)).eval xs j).bind (K · st) := by
  unfold item
  refine named_sat (pre := []) (post := []) mp below fun p' g₁ le₁ below₁ => ?_
  refine named_sat (pre := []) (post := []) (List.mem_cons_of_mem _ mi) below₁
    fun i' g₂ le₂ below₂ => ?_
  refine Sat.bind (Sat.freshVar_le fun g₃ le₃ _ => Sat.bind ?_)
  have rp : Reads g₂.nextVar [p'] := below₂ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ri : Reads g₂.nextVar [i'] := below₂ _ List.mem_cons_self
  have addr := (Codec.Reads.itemAt rp ri a.size).mono le₃.vars
  refine (loaded_sat (name := true) addr (below.mono ((le₁.trans le₂).trans le₃).vars)
    (ok.mono ((le₁.trans le₂).trans le₃))).mono fun found g₄ runs => Sat.pure' ?_
  intro bound s st m env heap world hold active
  have ptr : Rep S.c s.vars m S.floor (.array a) xs [p'] :=
    env _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨q, eq, low, top, high, count, each⟩ := ptr
  have atP : p'.eval S.c s.vars = q := (List.cons.inj eq).1
  have clear := fun cl h => Nat.le_trans (S.cells_le_floor cl h) low
  let w := m.memory.loadWord q.toNat
  have index : i'.eval S.c s.vars = j := (env.word rfl List.mem_cons_self).trans (wordOf_u256 j)
  have atI := Codec.Stable.eval (c := S.c) ri j s m g₂.nextVar w (Nat.le_refl _) index
  have atP' := Codec.Stable.eval (c := S.c) rp q s m g₂.nextVar w (Nat.le_refl _) atP
  let s' := {s with vars := s.vars.set g₂.nextVar w}
  change i'.eval S.c s'.vars = j at atI
  change p'.eval S.c s'.vars = q at atP'
  have test : (Ir.Expr.bin .lt i' (.var g₂.nextVar)).eval S.c s'.vars =
      Ir.ofBool (decide (j.toNat < xs.length)) := by
    have value : s'.vars g₂.nextVar = w := by simp [s', Ir.Vars.set]
    simp only [Ir.Expr.eval, atI, value, Ir.Op2.eval, BitVec.lt_def, w, count]
  simp only [Ir.Code.run, atP, hit_above clear, Bool.false_eq_true, ↓reduceIte]
  change Final _ (if (Ir.Expr.bin .lt i' (.var g₂.nextVar)).eval S.c s'.vars ≠ 0 then
      found.run S.c s' m else .reverted (Ir.panicData 0x32)) _
  rw [test]
  by_cases lt : j.toNat < xs.length
  · simp only [lt, decide_true, BinOp.eval, List.getElem?_eq_getElem lt]
    rw [ite_eq_left (by decide)]
    have endPos := Nat.mul_le_mul_left (32 * a.size) lt
    rw [Nat.mul_succ] at endPos
    have fits : q.toNat + 32 + 32 * a.size * j.toNat < 2 ^ 256 := by omega
    have pos := Codec.itemAt_eval S.c s'.vars p' i' a.size q.toNat j.toNat
      (by simpa using atP') (by simpa using atI) (by omega) j.isLt fits
    refine runs xs[j.toNat] st bound s' m (env.tail.tail.set (below.mono (le₁.trans le₂).vars)
      (Nat.le_refl _) w) heap world (hold _ ?_) active ?_
    · simp only [BinOp.eval, List.getElem?_eq_getElem lt]; rfl
    · rw [pos, Codec.toNat_lit fits]
      exact ⟨by omega, by omega, each _ lt⟩
  · simp only [lt, decide_false, BinOp.eval, List.getElem?_eq_none (Nat.le_of_not_lt lt)]
    rw [ite_eq_right (by decide)]
    exact final_panic _ _

end Setting
end Omegyu.Compile.Sim
