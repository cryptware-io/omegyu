import Omegyu.Compile.Law.Wide.Loop

/-!
# A turn of division a bit at a time

`turn` moves the remainder so far and the dividend's limbs left by a bit,
the top bit of the limbs entering the remainder, and takes the divisor from
the remainder where it reaches it, the quotient's bit entering at the
bottom. `turn_continues` gives what the next state's two halves make, for
a remainder below the divisor and below half the width, so that moved up
it still fits.
-/

namespace Omegyu.Compile.Wide.Long

open Omegyu.Compile.Wide

/-- Words moved up a bit, the top bit of `fill` entering at the bottom. -/
def movedV (ws : List U256) (fill : U256) : List U256 :=
  (ws.zip (ws.drop 1 ++ [fill])).map fun p : U256 × U256 =>
    (p.1 <<< (1 : Nat)) ||| (p.2 >>> (255 : Nat))

theorem movedV_cons (w : U256) (rest : List U256) (f : U256) :
    movedV (w :: rest) f = ((w <<< 1) ||| ((rest.headD f) >>> 255)) :: movedV rest f := by
  cases rest <;> rfl

theorem length_movedV (ws : List U256) (f : U256) : (movedV ws f).length = ws.length := by
  simp [movedV, List.length_zip]
  omega

theorem moved_eval (c : Ir.Context) (ρ : Ir.Vars) (ws : List Ir.Expr) (fill : Ir.Expr) :
    (moved ws fill).map (·.eval c ρ) = movedV (ws.map (·.eval c ρ)) (fill.eval c ρ) := by
  unfold moved movedV
  rw [List.map_map, ← List.map_drop, show [fill.eval c ρ] = [fill].map (·.eval c ρ) from rfl,
    ← List.map_append, List.zip_map, List.map_map]
  apply List.map_congr_left
  intro p _
  obtain ⟨w, b⟩ := p
  simp [Ir.Expr.eval, Ir.Op2.eval, lit]

/-- A word moved up a bit with a bit below: twice its value modulo the
word, plus the bit. -/
theorem moved_word (w b : U256) :
    ((w <<< 1) ||| (b >>> 255)).toNat = 2 * w.toNat % 2 ^ 256 + b.toNat / 2 ^ 255 := by
  have hb : b.toNat / 2 ^ 255 < 2 ^ 1 := by
    have := b.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    omega
  have hw : 2 * w.toNat % 2 ^ 256 = 2 ^ 1 * (w.toNat % 2 ^ 255) := by
    rw [show 2 ^ 256 = 2 * 2 ^ 255 by rfl, Nat.mul_mod_mul_left]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm (w.toNat), Nat.pow_one, hw,
    Nat.two_pow_add_eq_or_of_lt hb]

/-- Words moved up a bit make twice their number plus the bit entering, the
top bit leaving above them. -/
theorem value_movedV (f : U256) : (ws : List U256) →
    value (movedV ws f) + 2 ^ (256 * ws.length) * ((ws.headD f).toNat / 2 ^ 255) =
      2 * value ws + f.toNat / 2 ^ 255
  | [] => by simp [movedV, value]
  | w :: rest => by
    have ih := value_movedV f rest
    rw [movedV_cons, value, value, length_movedV, moved_word, List.length_cons,
      pow_succ_width, List.headD_cons]
    have split : 2 * w.toNat % 2 ^ 256 + 2 ^ 256 * (w.toNat / 2 ^ 255) = 2 * w.toNat := by
      have := Nat.mod_add_div (2 * w.toNat) (2 ^ 256)
      rw [show 2 ^ 256 = 2 * 2 ^ 255 by rfl, Nat.mul_div_mul_left _ _ (by decide)] at this
      rw [show 2 ^ 256 = 2 * 2 ^ 255 by rfl]
      exact this
    have scaled := congrArg (2 ^ (256 * rest.length) * ·) split
    simp only [Nat.mul_add] at scaled
    rw [Nat.mul_left_comm (2 ^ (256 * rest.length)) (2 ^ 256)] at scaled
    rw [Nat.add_mul, Nat.mul_comm (2 ^ (256 * rest.length)) (2 ^ 256), Nat.mul_assoc]
    have e1 : (rest.headD f).toNat / 2 ^ 255 * 2 ^ (256 * rest.length) =
        2 ^ (256 * rest.length) * ((rest.headD f).toNat / 2 ^ 255) := Nat.mul_comm _ _
    have e2 : 2 ^ (256 * rest.length) * (2 * w.toNat) =
        2 * (w.toNat * 2 ^ (256 * rest.length)) := by
      rw [Nat.mul_comm, Nat.mul_assoc]
    have e3 : 2 * w.toNat % 2 ^ 256 * 2 ^ (256 * rest.length) =
        2 ^ (256 * rest.length) * (2 * w.toNat % 2 ^ 256) := Nat.mul_comm _ _
    omega

theorem value_movedV_mod (f : U256) (ws : List U256) :
    value (movedV ws f) = (2 * value ws + f.toNat / 2 ^ 255) % 2 ^ (256 * ws.length) := by
  have h := value_movedV f ws
  have lt := value_lt (movedV ws f)
  rw [length_movedV] at lt
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

/-- The top bit of limbs is that of the top limb. -/
theorem top_bit : (ws : List U256) → ws ≠ [] →
    value ws / 2 ^ (256 * ws.length - 1) = (ws.headD 0).toNat / 2 ^ 255
  | w :: rest, _ => by
    have lt := value_lt rest
    rw [value, List.length_cons, List.headD_cons,
      show 256 * (rest.length + 1) - 1 = 256 * rest.length + 255 by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt lt, Nat.zero_add]

/-- Limbs with a zero bottom bit, that bit set: one more. -/
theorem value_bump (ws : List U256) (ne : ws ≠ []) (even : value ws % 2 = 0) :
    value (ws.dropLast ++ [ws.getLastD 0 ||| 1]) = value ws + 1 := by
  have split := List.dropLast_concat_getLast ne
  have hl : ws.getLastD 0 = ws.getLast ne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]
    rfl
  rw [hl]
  conv => rhs; rw [← split]
  rw [value_append, value_append]
  simp only [List.length_singleton, value, List.length_nil, Nat.mul_zero, Nat.pow_zero,
    Nat.mul_one, Nat.add_zero]
  have ev : (ws.getLast ne).toNat % 2 = 0 := by
    rw [← split, value_append] at even
    simp only [List.length_singleton, value, List.length_nil, Nat.mul_zero, Nat.pow_zero,
      Nat.mul_one, Nat.add_zero] at even
    rw [show 2 ^ (256 * 1) = 2 * 2 ^ 255 by rfl, ← Nat.mul_assoc, Nat.mul_comm _ 2,
      Nat.mul_assoc, Nat.mul_add_mod] at even
    exact even
  have : ((ws.getLast ne) ||| 1).toNat = (ws.getLast ne).toNat + 1 := by
    rw [BitVec.toNat_or]
    have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide)
      ((ws.getLast ne).toNat / 2)
    rw [Nat.pow_one] at this
    rw [show (1 : U256).toNat = 1 from rfl]
    calc (ws.getLast ne).toNat ||| 1 = 2 * ((ws.getLast ne).toNat / 2) ||| 1 := by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ev)]
      _ = 2 * ((ws.getLast ne).toNat / 2) + 1 := this.symm
      _ = (ws.getLast ne).toNat + 1 := by omega
  rw [this, Nat.add_assoc]

/-! ## Meanings of the turn's parts -/

theorem MeansAll.base {c : Ir.Context} {ρ : Ir.Vars} {g : Lowering} {es : List Ir.Expr}
    (reads : ∀ e ∈ es, Reads g.nextVar e) : MeansAll c ρ #[] g es (es.map (·.eval c ρ)) :=
  ⟨reads, rfl⟩

theorem MeansAll.headD {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}
    {es : List Ir.Expr} {ws : List U256} (h : MeansAll c ρ bs g es ws) :
    Means c ρ bs g (es.headD (lit 0)) (ws.headD 0) := by
  cases es with
  | nil =>
    cases h.length.symm.trans rfl |> List.eq_nil_of_length_eq_zero
    exact Means.lit 0
  | cons e es =>
    cases ws with
    | nil => cases h.length
    | cons w ws => exact (MeansAll.cons.1 h).1

theorem MeansAll.getLastD {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering} :
    {es : List Ir.Expr} → {ws : List U256} → {d : Ir.Expr} → {dw : U256} →
    MeansAll c ρ bs g es ws → Means c ρ bs g d dw → Means c ρ bs g (es.getLastD d) (ws.getLastD dw)
  | [], ws, _, _, h, hd => by
    cases h.length.symm.trans rfl |> List.eq_nil_of_length_eq_zero
    exact hd
  | _ :: _, [], _, _, h, _ => by cases h.length
  | e :: es, w :: ws, _, _, h, _ => by
    rw [List.getLastD_cons, List.getLastD_cons]
    exact MeansAll.getLastD (MeansAll.cons.1 h).2 (MeansAll.cons.1 h).1

theorem MeansAll.dropLast {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}
    {es : List Ir.Expr} {ws : List U256} (h : MeansAll c ρ bs g es ws) :
    MeansAll c ρ bs g es.dropLast ws.dropLast :=
  ⟨fun e he => h.1 e (List.dropLast_subset _ he), by rw [← h.2, List.map_dropLast]⟩

theorem MeansAll.after_base {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}
    {es : List Ir.Expr} {ws : List U256} (h : MeansAll c ρ bs g es ws) :
    MeansAll c (after c ρ bs) #[] g es ws := h

theorem moved_means {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}
    {ws : List Ir.Expr} {fill : Ir.Expr} {wv : List U256} {f : U256}
    (hw : MeansAll c ρ bs g ws wv) (hf : Means c ρ bs g fill f) :
    MeansAll c ρ bs g (moved ws fill) (movedV wv f) := by
  refine ⟨?_, by rw [moved_eval, hw.2, hf.2]⟩
  intro e he
  unfold moved at he
  obtain ⟨⟨w, b⟩, hp, rfl⟩ := List.mem_map.1 he
  have hwb := List.of_mem_zip hp
  have rw' := hw.1 w hwb.1
  have rb : Reads g.nextVar b := by
    rcases List.mem_append.1 hwb.2 with hb | hb
    · exact hw.1 b (List.mem_of_mem_drop hb)
    · rw [List.mem_singleton.1 hb]
      exact hf.1
  exact Reads.bin.2 ⟨Reads.bin.2 ⟨Reads.lit _ _, rw'⟩, Reads.bin.2 ⟨Reads.lit _ _, rb⟩⟩

/-- Code after bindings continues as what follows them, run with them made. -/
theorem Continues.lets {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g₁ g' : Lowering} {bs : Bindings} {k : Ir.Code} {c : Ir.Context} {s : Ir.Scope}
    {m : Ir.Machine} {P : List U256 → Prop} (grew : Grew #[] g bs g₁)
    (h : Continues use leaves g₁ g' k c { s with vars := after c s.vars bs } m P) :
    Continues use leaves g g' (bs.foldr (fun (v, e) rest => .let_ v e rest) k) c s m P := by
  obtain ⟨a, g₂, k', g₃, ρ, grows₂, built, grows₃, reads, agree, holds, runs⟩ := h
  refine ⟨a, g₂, k', g₃, ρ, grew.grows.trans grows₂, built, grows₃, reads, ?_, holds,
    (run_lets c bs k s m).trans runs⟩
  intro v hv
  exact (agree v (Nat.lt_of_lt_of_le hv grew.1)).trans ((grew.after c s.vars v hv).trans rfl)

/-- Code that continues to a use of leaves continues to the leaves. -/
theorem Continues.via {α : Type} {rest : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {use : Use} {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope}
    {m : Ir.Machine} {P : List U256 → Prop} (same : ∀ a, rest a = use (leaves a))
    (h : Continues rest leaves g g' code c s m P) : Continues use id g g' code c s m P := by
  obtain ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩ := h
  exact ⟨leaves a, g₁, k, g₂, ρ, grows₁, by rw [← same]; exact built, grows₂, reads, agree,
    holds, runs⟩

/-! ## The arithmetic of a turn -/

theorem div_mod_one {N Y : Nat} (lo : Y ≤ N) (hi : N < 2 * Y) : N / Y = 1 ∧ N % Y = N - Y := by
  have hq : N / Y = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  refine ⟨hq, ?_⟩
  have := Nat.mod_add_div N Y
  rw [hq, Nat.mul_one] at this
  omega

theorem div_mod_zero {N Y : Nat} (hi : N < Y) : N / Y = 0 ∧ N % Y = N :=
  ⟨Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi⟩

/-- A turn that takes the divisor: the remainder that the subtraction modulo
the width leaves, and a quotient bit of one. -/
theorem taken_step {R Y W b rem bo : Nat} (hR : R < Y) (hY : Y < W) (hb : b ≤ 1)
    (taken : W ≤ 2 * R + b ∨ Y ≤ (2 * R + b) % W)
    (hrem : rem + Y = (2 * R + b) % W + W * bo) (hbo : bo ≤ 1) (hlt : rem < W) :
    rem = (2 * R + b) % Y ∧ (2 * R + b) / Y = 1 := by
  have big : Y ≤ 2 * R + b := by
    rcases taken with t | t
    · omega
    · exact Nat.le_trans t (Nat.mod_le _ _)
  obtain ⟨hq, hm⟩ := div_mod_one big (by omega)
  refine ⟨?_, hq⟩
  rw [hm]
  rcases Nat.lt_or_ge (2 * R + b) W with small | large
  · rw [(div_mod_zero small).2] at hrem
    have : bo = 0 := by
      rcases Nat.lt_or_ge bo 1 with h0 | h1
      · omega
      · have : W * bo ≥ W := Nat.le_mul_of_pos_right W h1
        omega
    subst this
    omega
  · rw [(div_mod_one large (by omega)).2] at hrem
    have : bo = 1 := by
      rcases Nat.lt_or_ge bo 1 with h0 | h1
      · have : bo = 0 := by omega
        subst this
        omega
      · omega
    subst this
    omega

/-- A turn that keeps the remainder: twice it plus the bit, and a quotient
bit of zero. -/
theorem kept_step {R Y W b : Nat} (small : 2 * R + b < W) (lt : (2 * R + b) % W < Y) :
    (2 * R + b) % W = (2 * R + b) % Y ∧ (2 * R + b) / Y = 0 := by
  rw [(div_mod_zero small).2] at lt ⊢
  exact ⟨(div_mod_zero lt).2.symm, (div_mod_zero lt).1⟩

/-! ## The turn -/

/-- A turn on limbs `R` and `Z`, each `n` limbs: the next state has `2 * n`
limbs, and when `R` is below the divisor `Y` and below half the width, its
first `n` make the remainder of twice `R` plus the top bit of `Z`, and the
others twice `Z` modulo the width plus the quotient bit. -/
theorem turn_continues {ys rs zs : List Ir.Expr} {g g' : Lowering} {code : Ir.Code} {n : Nat}
    (h : (turn ys rs zs fun next => pure (.continue_ next)).run g = .ok (code, g'))
    (rys : ∀ e ∈ ys, Reads g.nextVar e) (rrs : ∀ e ∈ rs, Reads g.nextVar e)
    (rzs : ∀ e ∈ zs, Reads g.nextVar e) (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (ly : ys.length = n) (lr : rs.length = n) (lz : zs.length = n) (pos : 0 < n)
    {R Z Y : Nat} (hR : value (rs.map (·.eval c s.vars)) = R)
    (hZ : value (zs.map (·.eval c s.vars)) = Z) (hY : value (ys.map (·.eval c s.vars)) = Y) :
    Continues (fun next => pure (.continue_ next)) id g g' code c s m fun ws =>
      ws.length = 2 * n ∧ (R < Y → R < 2 ^ (256 * n - 1) →
        value (ws.take n) = (2 * R + Z / 2 ^ (256 * n - 1)) % Y ∧
        value (ws.drop n) = 2 * Z % 2 ^ (256 * n) + (2 * R + Z / 2 ^ (256 * n - 1)) / Y) := by
  unfold turn at h
  dsimp only at h
  unfold Build.code at h
  obtain ⟨⟨a, bs⟩, g₁, hm, h⟩ := bind_ok h
  obtain ⟨k, g₂, hk, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  obtain ⟨rN, bs₁, g₃, h1, hm⟩ := Ran.bind hm
  obtain ⟨zN, bs₂, g₄, h2, hm⟩ := Ran.bind hm
  obtain ⟨r'N, bs₃, g₅, h3, hm⟩ := Ran.bind hm
  obtain ⟨z'N, bs₄, g₆, h4, hm⟩ := Ran.bind hm
  obtain ⟨taken, bs₅, g₇, h5, hm⟩ := Ran.bind hm
  obtain ⟨ha, rfl, rfl⟩ := Ran.pure hm
  subst ha
  dsimp only at hk
  -- The values the turn starts from.
  have nz : 0 < 256 * n := by omega
  have W2 : 2 ^ (256 * n) = 2 * 2 ^ (256 * n - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have mr := MeansAll.base (c := c) (ρ := s.vars) rrs
  have mz := MeansAll.base (c := c) (ρ := s.vars) rzs
  have my := MeansAll.base (c := c) (ρ := s.vars) rys
  have lrv : (rs.map (·.eval c s.vars)).length = n := by rw [List.length_map, lr]
  have lzv : (zs.map (·.eval c s.vars)).length = n := by rw [List.length_map, lz]
  have lyv : (ys.map (·.eval c s.vars)).length = n := by rw [List.length_map, ly]
  generalize rs.map (·.eval c s.vars) = rv at mr lrv hR
  generalize zs.map (·.eval c s.vars) = zv at mz lzv hZ
  generalize ys.map (·.eval c s.vars) = yv at my lyv hY
  have nezv : zv ≠ [] := List.ne_nil_of_length_pos (by omega)
  -- The shifted words.
  obtain ⟨grew1, mrN⟩ := mapM_name_means rs h1 mr
  obtain ⟨grew2, mzN⟩ := mapM_name_means zs h2 (mz.grow grew1)
  obtain ⟨grew3, mr'N⟩ := mapM_name_means (moved rN (zN.headD (lit 0))) h3
    (moved_means (mrN.grow grew2) (MeansAll.headD mzN))
  obtain ⟨grew4, mz'N⟩ := mapM_name_means (moved zN (lit 0)) h4
    (moved_means ((mzN.grow grew3)) (Means.lit 0))
  have my4 := (((my.grow grew1).grow grew2).grow grew3).grow grew4
  have mr'4 := mr'N.grow grew4
  have lr' : r'N.length = ys.length := by
    rw [mr'N.length, length_movedV, lrv, ly]
  have mless : Means c s.vars bs₄ g₆ (less r'N ys)
      (Ir.ofBool (decide (value (movedV rv (zv.headD 0)) < Y))) :=
    ⟨less_reads r'N ys mr'4.1 my4.1, by rw [less_eval c _ r'N ys lr', mr'4.2, my4.2, hY]⟩
  obtain ⟨grew5, mtaken⟩ := name_means h5 (Means.un (op := .iszero) mless)
  have grew : Grew #[] g bs g₁ :=
    (((grew1.trans grew2).trans grew3).trans grew4).trans grew5
  -- The arithmetic.
  have hb : (zv.headD 0).toNat / 2 ^ 255 = Z / 2 ^ (256 * n - 1) := by
    rw [← top_bit _ nezv, lzv, hZ]
  have hR' : value (movedV rv (zv.headD 0)) =
      (2 * R + Z / 2 ^ (256 * n - 1)) % 2 ^ (256 * n) := by
    rw [value_movedV_mod, hR, lrv, hb]
  have hZ' : value (movedV zv (BitVec.ofNat 256 0)) = 2 * Z % 2 ^ (256 * n) := by
    rw [value_movedV_mod, hZ, lzv]
    rfl
  have hYW : Y < 2 ^ (256 * n) := by
    have := value_lt yv
    rw [lyv, hY] at this
    exact this
  have hZW : Z < 2 * 2 ^ (256 * n - 1) := by
    have := value_lt zv
    rw [lzv, hZ, W2] at this
    exact this
  have hb1 : Z / 2 ^ (256 * n - 1) ≤ 1 := by
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (256 * n - 1))).2 hZW
    omega
  -- The code: bindings, then a branch on `taken`.
  obtain ⟨sub, g₈, hsub, h⟩ := bind_ok hk
  obtain ⟨kept, g₉, hkept, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok hkept
  obtain ⟨rfl, rfl⟩ := pure_ok h
  obtain ⟨⟨⟨rem, bo⟩, bs₆⟩, g₁₀, hd, h⟩ := bind_ok hsub
  obtain ⟨k₆, g₁₁, hc, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok hc
  obtain ⟨rfl, rfl⟩ := pure_ok h
  have mr'g := (mr'N.grow grew4).grow grew5
  have mz'g := mz'N.grow grew5
  have myg := my4.grow grew5
  obtain ⟨grewD, rw, bw, mrem, mbo, bo1, lrem, sum⟩ := difference_means _ _ _ hd
    (MeansAll.after_base (MeansAll.reverse mr'g)) (MeansAll.after_base (MeansAll.reverse myg))
    (Means.lit 0) (by decide) (by rw [List.length_reverse, List.length_reverse, lr'])
  have lr'v : r'N.reverse.length = n := by rw [List.length_reverse, lr', ly]
  rw [lr'v, low_reverse, low_reverse, hR', hY, show (0#256).toNat = 0 from rfl,
    Nat.add_zero] at sum
  have lrw : rw.length = n := lrem.trans lr'v
  have remLt : low rw < 2 ^ (256 * n) := lrw ▸ low_lt rw
  have lz'v : (movedV zv 0#256).length = n := by rw [length_movedV, lzv]
  have takenIff : Ir.Op1.iszero.eval
      (Ir.ofBool (decide (value (movedV rv (zv.headD 0)) < Y))) = 0 ↔
      (2 * R + Z / 2 ^ (256 * n - 1)) % 2 ^ (256 * n) < Y := by
    rw [iszero_ofBool, ofBool_eq_zero, hR']
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]
  generalize Z / 2 ^ (256 * n - 1) = b at hb1 takenIff sum hR' ⊢
  -- Below half the width, the remainder moved up stays below the width.
  have fits : R < 2 ^ (256 * n - 1) → 2 * R + b < 2 ^ (256 * n) := by
    intro bound
    rw [W2]
    omega
  refine Continues.lets grew (Continues.branch (Grows.refl _) grewD.grows (Grows.refl _) ?_ ?_)
  · -- Taken: the subtracted remainder, and a quotient bit of one.
    intro nz
    rw [mtaken.2] at nz
    have taken : 2 ^ (256 * n) ≤ 2 * R + b ∨ Y ≤ (2 * R + b) % 2 ^ (256 * n) :=
      Or.inr (Nat.le_of_not_lt fun lt => nz (takenIff.2 lt))
    have mz'D := (MeansAll.after_base mz'g).grow grewD
    have last : Means c (after c s.vars bs) bs₆ g'
        (.bin .or (z'N.getLastD (lit 0)) (lit 1)) ((movedV zv 0#256).getLastD 0 ||| 1) :=
      Means.bin (MeansAll.getLastD mz'D (Means.lit 0)) (Means.lit 1)
    have ml := MeansAll.append (MeansAll.append (MeansAll.reverse mrem) (MeansAll.dropLast mz'D))
      (MeansAll.cons.2 ⟨last, MeansAll.nil _ _ _ _⟩)
    refine Continues.lets grewD (Continues.here rfl ml.1 ?_)
    dsimp only [id]
    rw [ml.2, List.append_assoc]
    have ne : movedV zv 0#256 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have even : value (movedV zv 0#256) % 2 = 0 := by
      rw [hZ', W2, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 _)]
      exact Nat.mul_mod_right 2 Z
    refine ⟨?_, fun lt _ => ?_⟩
    · simp only [List.length_append, List.length_reverse, List.length_dropLast,
        List.length_singleton, lrw, lz'v]
      omega
    obtain ⟨hrem, hq⟩ := taken_step lt hYW hb1 taken sum bo1 remLt
    constructor
    · rw [List.take_left' (by rw [List.length_reverse, lrw]), value_reverse, hrem]
    · rw [List.drop_left' (by rw [List.length_reverse, lrw]), value_bump _ ne even, hZ', hq]
  · -- Kept: twice the remainder plus the bit, and a quotient bit of zero.
    intro z
    rw [mtaken.2] at z
    have kept := takenIff.1 z
    have ml := MeansAll.append mr'g mz'g
    refine Continues.here rfl (fun e he => (ml.1 e he).mono grewD.1) ?_
    dsimp only [id]
    rw [ml.2]
    have lr'v' : (movedV rv (zv.headD 0)).length = n := by rw [length_movedV, lrv]
    refine ⟨?_, fun _ bound => ?_⟩
    · rw [List.length_append, lr'v', lz'v]
      omega
    obtain ⟨hrem, hq⟩ := kept_step (fits bound) kept
    exact ⟨by rw [List.take_left' lr'v', hR', hrem],
      by rw [List.drop_left' lr'v', hZ', hq, Nat.add_zero]⟩

end Omegyu.Compile.Wide.Long
