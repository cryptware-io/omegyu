import Omegyu.Compile.Law.Lower.StoreElements

/-!
# Writing arrays of arbitrary elements

The writer takes the count from memory, installs it in the header slot
and copies the elements. A shorter replacement leaves the old suffix
outside the live image.
-/

namespace Omegyu.Compile.Sim.StorageArray

open LowerM
open Codec (Stable Does ArrayAt)
open StorageHeader (Saved)

variable {S : Setting} {base : U256} {slot p : Ir.Expr} {g : Lowering}
  {pre : Ir.Scope → Ir.Machine → Prop} {post : Lowering → Ir.Outcome → Prop}
  {r : Region} {P : Nat} {a : Ty} {xs : List a.denote}

/-- Both payload loops install precisely the live words behind the
header. The static loop uses a word count, the recursive loop an element count. -/
theorem write_payload {n : Ir.Expr} (law : Saves a) (rp : Reads g.nextVar [p])
    (stable : Stable g.nextVar pre)
    (input : ∀ s m, pre s m → slot.eval S.c s.vars = base ∧ Heap S.c S.lo m ∧ 32 ≤ S.lo ∧
      n.eval S.c s.vars = BitVec.ofNat 256 xs.length ∧ p.eval S.c s.vars = BitVec.ofNat 256 P ∧
      ArrayAt a xs m.memory S.floor m.heap P ∧
      (Image.many a.size a.image xs).Separated (keccakWords [base]))
    {rest : LowerM Ir.Code}
    (cont : ∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ =>
      Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧
        Saved S r (keccakWords [base]) (Image.many a.size a.image xs) m₀ m) (post g₂)) :
    Sat (if a.size = 0 then rest else elements slot fun first => named first fun start =>
      if a.dynamic then repeated n [] (writeOne r a start p) (fun _ => rest)
      else repeated (times n a.size) [] (StorageCopy.turn false r start p) (fun _ => rest)) g
        fun code g' => Does S.c code pre (post g') := by
  cases dyn : a.dynamic with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine copy (S := S) (base := base) (P := P) (xs := xs) dyn rp stable ?_ ?_
    · intro s m hp
      obtain ⟨key, heap, room, count, ptr, held, _⟩ := input s m hp
      exact ⟨key, heap, room, count, ptr, held.1, held.2.1, held.static dyn⟩
    · intro g₁ le
      refine (cont g₁ le).mono fun _ _ run => run.weaken ?_
      rintro s _ ⟨m, M, hp, agree, rfl⟩
      have sep := (input _ _ hp).2.2.2.2.2.2
      rw [Image.many_static dyn] at sep ⊢
      have keeps := putAll_keeps r (keccakWords [base]) {m with memory := M} 0 (xs.flatMap a.encode)
      refine ⟨m, hp, ?_, keeps.2.1, ?_⟩
      · have w := writes_row (r := r) sep {m with memory := M}
        exact ⟨w.installed, fun r' k h => by cases r' <;> exact w.outside _ k h,
          w.balance, w.others, w.logs⟩
      · simp only [StorageCopy.moved, Bool.false_eq_true, ↓reduceIte, keeps.1]
        exact agree
  | true =>
    simp only [Nat.ne_of_gt (Codec.Ty.size_pos a dyn), ↓reduceIte]
    refine first_slot (base := base) stable (fun s m hp => ?_) fun first g₁ le₁ rf => ?_
    · obtain ⟨key, heap, room, _⟩ := input s m hp
      exact ⟨key, heap, room⟩
    refine write_loop (base := keccakWords [base]) (xs := xs) (P := P)
      law rf (rp.mono le₁.vars) ?_ ?_
    · rintro s _ ⟨m, M, hp, key, agree, rfl⟩
      obtain ⟨_, heap, room, count, ptr, held, sep⟩ := input s m hp
      refine ⟨key, ptr, count, heap.machine rfl, room, ?_, sep⟩
      refine ⟨held.1, held.2.1, held.2.2.1, ?_, ?_⟩
      · simpa only [← Ir.Memory.loadWord_congr agree held.1] using held.2.2.2.1
      · intro i hi
        have low := held.1
        change Leaves M S.floor m.heap _ _ (wordsAt M _ _)
        rw [← wordsAt_congr agree (by omega)]
        exact Leaves.congr agree _ _ _ (held.2.2.2.2 i hi)
    · intro g₂ le₂
      refine (cont g₂ (le₁.trans le₂)).mono fun _ _ run => run.weaken ?_
      rintro s _ ⟨_, ⟨m, M, hp, _, agree, rfl⟩, done⟩
      have w := done.written
      exact ⟨m, hp, ⟨w.installed, fun r' k h => by cases r' <;> exact w.outside _ k h,
        w.balance, w.others, w.logs⟩, done.top, fun i hi => (agree i hi).trans (done.same i hi)⟩

theorem write (law : Saves a) (rs : Reads g.nextVar [slot])
    (rp : Reads g.nextVar [p]) (stable : Stable g.nextVar pre)
    (input : ∀ s m, pre s m → slot.eval S.c s.vars = base ∧ Heap S.c S.lo m ∧ 32 ≤ S.lo ∧
      p.eval S.c s.vars = BitVec.ofNat 256 P ∧ ArrayAt a xs m.memory S.floor m.heap P ∧
      ((Ty.array a).image xs).Separated base)
    {rest : LowerM Ir.Code}
    (cont : ∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ =>
      Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧
        Saved S r base ((Ty.array a).image xs) m₀ m) (post g₂)) :
    Sat (do
      let count ← freshVar
      let n := Ir.Expr.var count
      let written ←
        (if a.size = 0 then rest else elements slot fun first => named first fun start =>
          if a.dynamic then repeated n [] (writeOne r a start p) (fun _ => rest)
          else repeated (times n a.size) [] (StorageCopy.turn false r start p) (fun _ => rest))
      return .mload count p (.sstore r slot n written)) g
      fun code g' => Does S.c code pre (post g') := by
  let n := Ir.Expr.var g.nextVar
  let h := BitVec.ofNat 256 xs.length
  let ready (s : Ir.Scope) (m' : Ir.Machine) :=
    ∃ m, pre s m ∧ n.eval S.c s.vars = h ∧ m' = m.put r base h
  refine Sat.bind (Sim.Sat.freshVar_le fun g₁ le₁ fresh => ?_)
  have rn : Reads g₁.nextVar [n] := Reads.var (by rw [fresh]; exact Nat.lt_succ_self _)
  have stays : Stable g₁.nextVar ready := by
    rintro s _ v w le ⟨m, hp, count, rfl⟩
    exact ⟨m, stable.mono le₁.vars s m _ _ le hp, Stable.eval rn _ s m _ _ le count, rfl⟩
  refine Sat.bind ((write_payload (S := S) (base := base) (P := P) (xs := xs) (post := post)
    law (rp.mono le₁.vars) stays ?_ ?_).mono fun code _ run => Sat.pure' ?_)
  · rintro s _ ⟨m, hp, count, rfl⟩
    obtain ⟨key, heap, room, ptr, held, sep⟩ := input _ _ hp
    rw [Ty.image] at sep
    refine ⟨key, heap.put _ _ _, room, count, ptr, ?_, sep.body⟩
    cases r <;> exact held
  · intro g₂ le₂
    refine (cont _ (le₁.trans le₂)).mono fun _ _ run => run.weaken ?_
    rintro s _ ⟨_, ⟨m, hp, _, rfl⟩, done⟩
    have sep := (input _ _ hp).2.2.2.2.2
    rw [Ty.image] at sep ⊢
    refine ⟨m, hp, Image.Writes.header sep (M := (m.put r base h).memory) done.written,
      done.top.trans ?_, ?_⟩
    · cases r <;> rfl
    · cases r <;> exact done.same
  · intro s m hp
    obtain ⟨key, heap, _, ptr, held, _⟩ := input _ _ hp
    have low := held.1
    have top := held.2.1
    have high := heap.high
    have clear : ∀ cl, S.c.cells = some cl → cl.hi ≤ P :=
      fun cl eq => Nat.le_trans (S.cells_le_floor cl eq) low
    rw [Ir.Code.run, ptr, Codec.toNat_lit (by omega), hit_above clear, held.header]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have key' := Stable.eval rs _ s m g.nextVar h (Nat.le_refl _) key
    rw [run_sstore]
    change slot.eval S.c (s.vars.set g.nextVar (BitVec.ofNat 256 xs.length)) = base at key'
    simp only [key', Ir.Expr.eval, Ir.Vars.set, ↓reduceIte]
    exact run _ _ ⟨m, stable _ _ _ _ (Nat.le_refl _) hp,
      by simp [n, h, Ir.Expr.eval, Ir.Vars.set], rfl⟩

theorem save (law : Saves a) : Saves (.array a) := by
  intro S r base xs slot i ws rest g pre post rs read stable input cont
  rw [storeValue]
  simp only [bind_branches]
  refine Sat.bind (oneWord_sat fun w eq => ?_)
  subst ws
  refine Codec.named_does stable (rs.slotAt i) fun here g₁ le₁ rh => ?_
  let namedPre (s : Ir.Scope) (m : Ir.Machine) := pre s m ∧ here.eval S.c s.vars = base
  have stays : Stable g₁.nextVar namedPre := (stable.mono le₁.vars).and (Stable.eval rh _)
  refine (Codec.named_does (c := S.c) (post := post) stays (read.mono le₁.vars)
    ?_).mono fun _ _ run => run.weaken ?_
  · intro p g₂ le₂ rp
    let pinned (P : Nat) (s : Ir.Scope) (m : Ir.Machine) :=
      namedPre s m ∧ p.eval S.c s.vars = BitVec.ofNat 256 P ∧ (w.eval S.c s.vars).toNat = P
    have fixedPtr (P : Nat) : Stable g₂.nextVar (pinned P) := by
      rintro s m v z le ⟨hp, a, b⟩
      have same : w.eval S.c (s.vars.set v z) = w.eval S.c s.vars :=
        Stable.eval read _ s m v z (Nat.le_trans (le₁.trans le₂).vars le) rfl
      exact ⟨stays.mono le₂.vars _ _ _ _ le hp, Stable.eval rp _ s m v z le a,
        (congrArg BitVec.toNat same).trans b⟩
    refine (Sim.Sat.forall 0 fun P =>
      write (S := S) (r := r) (base := base) (xs := xs) (P := P)
        (post := post) (rest := rest) law (rh.mono le₂.vars) rp (fixedPtr P) ?_ ?_).mono
      fun _ _ each => ?_
    · rintro s m ⟨⟨hp, key⟩, ptr, at_⟩
      obtain ⟨_, heap, room, rep, sep⟩ := input _ _ hp
      obtain ⟨q, same, held⟩ := rep
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
      rw [← same, at_] at held
      exact ⟨key, heap, room, ptr, held, sep⟩
    · intro g₃ le₃
      refine (cont _ (le₁.trans (le₂.trans le₃))).mono fun _ g₄ run => (run g₄ (.refl _)).weaken ?_
      rintro s m ⟨m₀, ⟨⟨hp, _⟩, _⟩, saved⟩
      exact ⟨m₀, hp, saved⟩
    · rintro s m ⟨hp, eq⟩
      exact each (w.eval S.c s.vars).toNat s m ⟨hp, by simp [eq], rfl⟩
  · rintro s m ⟨hp, eq⟩
    exact ⟨hp, eq.trans ((eval_slotAt _ _ _ _).trans (input s m hp).1)⟩

end Omegyu.Compile.Sim.StorageArray
