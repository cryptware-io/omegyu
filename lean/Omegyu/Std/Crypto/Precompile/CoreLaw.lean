import Omegyu.Std.Crypto.Precompile.Core
import Omegyu.Logic.Simp
import Omegyu.Logic.BigEndian

/-!
# Native call results

The oracle specifies the native computation. These laws relate each
operation to that oracle at its designated address with its specified
wire input. The source state is preserved.

Isolated mutations checked with passing controls

* Substituting empty input failed `fetch_ok` and `fetch_failed`. Inverting
  the success bit or naming the wrong failed target broke `fetch_failed`.
* Inverting the size check broke `exactBytes_ok`. Omitting it broke
  `wrong_size`. Reading word one broke `readWord_ok`.
* Redirecting SHA-256, identity or RIPEMD-160 broke its success law.
  Returning zero or removing the high-bit check failed `read160_ok`.
  The latter also broke `read160_reject`.
* Swapping base and exponent or imposing a 1024-byte local cap broke
  `modExp_ok`. Discarding native failure data broke `modExp_failed`.
* Flipping recovery parity broke `ecRecover_ok`. Accepting zero or
  changing the empty-response error broke `ecRecover_reject`.
* Swapping x and y or interpreting zero as true failed `p256Verify_ok`.
  Accepting a full zero word broke `p256Verify_reject`.
-/

namespace Omegyu.Std.Precompile

open Internal

def failed (a : Address) (reason : Bytes) : Failure :=
  .error Error.PrecompileFailed.decl (Values.encode [.address, .bytes] (a, reason, ()))

def malformedAt (a : Address) : Failure :=
  .error Error.MalformedResponse.decl [a.toWord]

variable {ι : Operand} {c : Context} {st : State} {payload : Expr Ty.denote .bytes}
  {input out : Bytes}

theorem fetch_failed {terms : Nat} {t : Target} {ρ : Ty} (k : Expr Ty.denote .bytes → Stmt Ty.denote ι ρ)
    (arg : payload.eval c = .ok input)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address input st = (false, out)) :
    (fetch t payload terms ρ k).run c st = .error (failed t.address out) := by
  simp [fetch, evm_simp, arg, reply, Values.get]
  rfl

theorem fetch_ok {terms : Nat} {t : Target} {ρ : Ty} (k : Expr Ty.denote .bytes → Stmt Ty.denote ι ρ)
    (arg : payload.eval c = .ok input)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address input st = (true, out)) :
    ∃ data, data.eval c = .ok out ∧ (fetch t payload terms ρ k).run c st = (k data).run c st := by
  refine ⟨.get (.there .here) (.var (τ := .tuple [.bool, .bytes]) (true, out, ())), rfl, ?_⟩
  simp [fetch, evm_simp, arg, reply, Values.get]

theorem exactBytes_ok {terms : Nat} {t : Target} {ρ : Ty} (k : Expr Ty.denote .bytes → Stmt Ty.denote ι ρ)
    {size : Expr Ty.denote .u256} (arg : payload.eval c = .ok input)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address input st = (true, out))
    (len : size.eval c = .ok (BitVec.ofNat 256 out.length)) :
    ∃ data, data.eval c = .ok out ∧ (exactBytes t payload size terms ρ k).run c st = (k data).run c st := by
  unfold exactBytes
  rw [Code.bind_apply]
  obtain ⟨data, value, eq⟩ := fetch_ok (terms := terms) _ arg reply (ρ := ρ)
  exact ⟨data, value, by rw [eq]; simp [evm_simp, Expr.length, value, len]⟩

theorem wrong_size {terms : Nat} {t : Target} {ρ : Ty} (k : Expr Ty.denote .bytes → Stmt Ty.denote ι ρ)
    {size : Expr Ty.denote .u256} {n : U256} (arg : payload.eval c = .ok input)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address input st = (true, out))
    (len : size.eval c = .ok n) (bad : BitVec.ofNat 256 out.length ≠ n) :
    (exactBytes t payload size terms ρ k).run c st = .error (malformedAt t.address) := by
  simp [exactBytes, fetch, malformed, evm_simp, Expr.length, Values.get, arg, reply, len, bad]
  rfl

theorem readWord_ok {terms : Nat} {t : Target} {ρ : Ty} (k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ)
    {w : U256} (arg : payload.eval c = .ok input)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address input st = (true, Bytes.ofWord w)) :
    (readWord t payload terms ρ k).run c st = (k (.var w)).run c st := by
  simp [readWord, exactBytes, fetch, evm_simp, Expr.length, Expr.chunk, Values.get, arg, reply,
    Bytes.pack_ofWord, show (Bytes.ofWord w).length = 32 by simp [Bytes.ofWord], Ty.u256]
  exact fun h => absurd rfl h

theorem sha256_ok {digest : U256} (arg : payload.eval c = .ok input)
    (reply : c.oracle.staticCall c.toEnv 2 input st = (true, Bytes.ofWord digest)) :
    (sha256 (ι := ι) payload).toStmt.run c st = .ok (digest, st) := by
  unfold sha256 Code.toStmt
  rw [Code.bind_apply, readWord_ok (t := .sha256) (terms := 1) _ arg reply]
  rfl

theorem identity_ok (arg : payload.eval c = .ok input)
    (reply : c.oracle.staticCall c.toEnv 4 input st = (true, input)) :
    (identity (ι := ι) payload).toStmt.run c st = .ok (input, st) := by
  obtain ⟨data, value, eq⟩ := exactBytes_ok (t := .identity) (terms := 1) (size := payload.length)
    Stmt.ret arg reply (by simp [Expr.length, evm_simp, arg])
  exact eq.trans (by simp [evm_simp, value])

theorem read160_ok {t : Target} {ρ : Ty} (k : Expr Ty.denote .u160 → Stmt Ty.denote ι ρ)
    {word : Expr Ty.denote .u256} {v : BitVec 160} (arg : word.eval c = .ok (v.setWidth 256)) :
    (read160 t word ρ k).run c st = (k (.var v)).run c st := by
  simp [read160, evm_simp, arg]
  rw [ite_eq_left (by
    rw [BitVec.lt_def, BitVec.toNat_setWidth_of_le (by decide)]
    exact v.isLt)]
  have fit : (v.setWidth 256).setWidth 160 = v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth_of_le (by decide), Nat.mod_eq_of_lt v.isLt]
  change (k (.var ((v.setWidth 256).setWidth 160))).run c st = _
  rw [fit]

theorem ripemd160_ok {digest : BitVec 160} (arg : payload.eval c = .ok input)
    (reply : c.oracle.staticCall c.toEnv 3 input st =
      (true, Bytes.ofWord (digest.setWidth 256))) :
    (ripemd160 (ι := ι) payload).toStmt.run c st = .ok (digest, st) := by
  unfold ripemd160 Code.toStmt
  rw [Code.bind_apply, readWord_ok (t := .ripemd160) (terms := 1) _ arg reply,
    read160_ok _ (v := digest) rfl]
  rfl

theorem read160_reject {t : Target} {ρ : Ty} (k : Expr Ty.denote .u160 → Stmt Ty.denote ι ρ)
    {word : Expr Ty.denote .u256} {w : U256} (arg : word.eval c = .ok w)
    (dirty : 2 ^ 160 ≤ w.toNat) :
    (read160 t word ρ k).run c st = .error (malformedAt t.address) := by
  simp [read160, evm_simp, arg, malformed]
  rw [ite_eq_right (by rw [BitVec.lt_def]; exact Nat.not_lt.mpr dirty)]
  rfl

theorem modExp_ok (b e m : Bytes)
    (reply : c.oracle.staticCall c.toEnv 5
      (Bytes.unpack [BitVec.ofNat 256 b.length, BitVec.ofNat 256 e.length,
        BitVec.ofNat 256 m.length] ++ b ++ e ++ m) st = (true, out))
    (size : out.length = m.length) :
    (modExp (ι := ι) (.var b) (.var e) (.var m)).toStmt.run c st = .ok (out, st) := by
  simp [Bytes.unpack] at reply
  simp [modExp, exactBytes, fetch, grant, evm_simp, Expr.length, Expr.packBE, Values.get, size,
    Target.address, reply]

theorem modExp_failed (b e m : Bytes)
    (reply : c.oracle.staticCall c.toEnv 5
      (Bytes.unpack [BitVec.ofNat 256 b.length, BitVec.ofNat 256 e.length,
        BitVec.ofNat 256 m.length] ++ b ++ e ++ m) st = (false, out)) :
    (modExp (ι := ι) (.var b) (.var e) (.var m)).toStmt.run c st = .error (failed 5 out) := by
  simp [Bytes.unpack] at reply
  simp [modExp, exactBytes, fetch, grant, evm_simp, Expr.length, Expr.packBE, Values.get,
    Target.address, reply]
  rfl

private theorem width256 : (256 : Fin 257).val = 256 := rfl

theorem ecRecover_ok (digest r s : U256) (odd : Bool) {who : Address} (nz : who ≠ 0)
    (reply : c.oracle.staticCall c.toEnv 1
      (Bytes.unpack [digest, if odd then 28 else 27, r, s]) st =
        (true, Bytes.ofWord who.toWord)) :
    (ecRecover (ι := ι) (.var digest) (.var odd) (.var r) (.var s)).toStmt.run c st =
      .ok (who, st) := by
  have size : (Bytes.ofWord who.toWord).length = 32 := by simp [Bytes.ofWord]
  cases odd <;> simp [Bytes.unpack] at reply <;>
    simp [ecRecover, fetch, grant, evm_simp, Expr.length, Values.get, Expr.asWord, Expr.packBE,
      Expr.chunk, Target.address, width256, reply, size]
  all_goals
    rw [read160_ok _ (v := who) (by simp [evm_simp, Values.get, Bytes.pack_ofWord]; rfl)]
    simp [evm_simp, show who ≠ BitVec.ofNat ((160 : Fin 257).val) 0 from nz]

theorem p256Verify_ok (digest r s x y : U256) (valid : Bool)
    (reply : c.oracle.staticCall c.toEnv 256 (Bytes.unpack [digest, r, s, x, y]) st =
      (true, if valid then Bytes.ofWord 1 else [])) :
    (p256Verify (ι := ι) (.var digest) (.var r) (.var s) (.var x) (.var y)).toStmt.run c st =
      .ok (valid, st) := by
  cases valid <;>
    simp [Bytes.unpack] at reply <;>
    simp [p256Verify, fetch, grant, evm_simp, Expr.length, Values.get, Expr.asWord, Expr.packBE,
      Expr.chunk, Target.address, width256, reply, Bytes.pack_ofWord,
      show ∀ w, (Bytes.ofWord w).length = 32 by simp [Bytes.ofWord]]

theorem ecRecover_reject (digest r s : U256) (odd : Bool)
    (reply : c.oracle.staticCall c.toEnv 1
      (Bytes.unpack [digest, if odd then 28 else 27, r, s]) st = (true, out))
    (bad : out = [] ∨ out = Bytes.ofWord 0) :
    (ecRecover (ι := ι) (.var digest) (.var odd) (.var r) (.var s)).toStmt.run c st =
      .error (.error Error.InvalidSignature.decl []) := by
  rcases bad with rfl | rfl <;> cases odd <;> simp [Bytes.unpack] at reply <;>
    simp [ecRecover, fetch, grant, evm_simp, Expr.length, Values.get, Expr.asWord, Expr.packBE,
      Expr.chunk, Target.address, width256, reply,
      show ∀ w, (Bytes.ofWord w).length = 32 by simp [Bytes.ofWord]]
  all_goals
    rw [read160_ok _ (v := 0) (by simp [evm_simp, Values.get, Bytes.pack_ofWord])]
    rfl

theorem p256Verify_reject (digest r s x y w : U256) (bad : w ≠ 1)
    (reply : c.oracle.staticCall c.toEnv 256 (Bytes.unpack [digest, r, s, x, y]) st =
      (true, Bytes.ofWord w)) :
    (p256Verify (ι := ι) (.var digest) (.var r) (.var s) (.var x) (.var y)).toStmt.run c st =
      .error (malformedAt 256) := by
  simp [Bytes.unpack] at reply
  simp [p256Verify, fetch, grant, malformed, evm_simp, Expr.length, Values.get, Expr.asWord, Expr.packBE,
    Expr.chunk, Target.address, width256, reply, Bytes.pack_ofWord, show w ≠ 1#256 from bad,
    show ∀ v, (Bytes.ofWord v).length = 32 by simp [Bytes.ofWord]]
  rfl

end Omegyu.Std.Precompile
