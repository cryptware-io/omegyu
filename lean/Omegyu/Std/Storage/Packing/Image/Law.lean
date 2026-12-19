import Omegyu.Std.Storage.Packing.Image
import Omegyu.Logic.Simp

/-!
# From a logical value to a complete storage image

The proof covers any format including nested products, unions and custom
layouts. Lengths stored in a word have the usual representability premise
of the storage semantics. The logical value need not have the same ABI
shape as its storage image.
-/

namespace Omegyu.Std.Packing.Format

variable {ι : Operand} {τ ρ : Ty} (f : Format τ) {x : τ.denote} {c : Context} {s : State}
  {e : Expr Ty.denote τ}

theorem storage_size : f.storage.size = slots (f.stop 0) + f.side.size :=
  f.image.size.trans (congrArg (· + f.side.size) f.block.size)

theorem decode_encode (fits : f.Fits x) : f.decode (f.encode x) = x := by
  unfold decode encode
  rw [f.image.first, f.image.second]
  refine Eq.trans ?_ (f.read_put 0 x fits (fun _ => 0))
  apply f.congr
  intro i _ hi
  unfold bit
  rw [f.block.prefix_eq _ _ (by unfold slots; omega)]

theorem build_eval (fits : f.Fits x) (value : e.eval c = .ok x) :
    (f.build e).eval c = .ok (f.encode x) :=
  f.image.make_eval (f.block.intro_eval (f.replace_eval fits value (fun _ => rfl) 0))
    (f.keep_eval fits value)

theorem unpack_eval {v : f.storage.denote} {a : Expr Ty.denote f.storage}
    (value : a.eval c = .ok v) : (f.unpack a).eval c = .ok (f.decode v) :=
  f.extract_eval (f.image.right_eval value) (f.block.project_eval (f.image.left_eval value)) 0

theorem unpack_encode (fits : f.Fits x) :
    (f.unpack (.var (f.encode x))).eval c = .ok x := by
  rw [f.unpack_eval (v := f.encode x) rfl, f.decode_encode fits]

theorem pack_run (fits : f.Fits x) (value : e.eval c = .ok x)
    (k : Expr Ty.denote f.storage → Stmt Ty.denote ι ρ) :
    (f.pack e ρ k).run c s = (k (.var (f.encode x))).run c s := by
  have encoded := f.build_eval (c := c) (e := .var x) fits rfl
  simp only [pack, evm_simp, value]
  cases f.check with
  | all => simp only [evm_simp, encoded]
  | test test correct =>
    obtain ⟨b, ok, iff⟩ := correct (c := c) (x := x) (e := .var x) rfl
    rw [iff.mpr fits] at ok
    simp only [evm_simp, ok, encoded, ↓reduceIte]

theorem pack_refused (invalid : ¬f.Fits x) (value : e.eval c = .ok x)
    (k : Expr Ty.denote f.storage → Stmt Ty.denote ι ρ) :
    (f.pack e ρ k).run c s = .error (.panic 0x11) := by
  simp only [pack, evm_simp, value]
  cases f.check with
  | all total => exact False.elim (invalid (total x))
  | test test correct =>
    obtain ⟨b, ok, iff⟩ := correct (c := c) (x := x) (e := .var x) rfl
    rw [Bool.eq_false_iff.mpr (mt iff.mp invalid)] at ok
    simp only [evm_simp, ok, Bool.false_eq_true, ↓reduceIte]

/-- A round trip at an arbitrary storage reference. In particular the
reference may be a mapping value or a list item in either region. -/
theorem store_load {r : Ref Ty.denote (.value f.storage)}
    {loc : Place (.value f.storage)} (place : r.eval c = .ok loc)
    (value : e.eval c = .ok x) (fits : f.Fits x) (size : f.storage.Fits (f.encode x))
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    ((do r.set (← f.pack e); val (f.unpack (← r.load))) ρ k).run c s =
      (k (.var x)).run c (s.set loc (f.encode x)) := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
  rw [Code.bind_apply, f.pack_run fits value]
  simp only [evm_simp, resolved, State.read_write_same _ _ _ _ _ _ size, f.unpack_encode fits]

end Omegyu.Std.Packing.Format
