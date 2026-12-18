import Omegyu.Compile.Law.Lower.Scratch
import Omegyu.Compile.Law.Lower.Stmt

/-!
# The slot of a place

The code of a storage read or write computes the keys on the way to its
place (`keys`), then the slot from the root's (`slotOf`): a key's words
hashed with the slot so far, as Solidity hashes a mapping's key, and the
second member of a product some slots on.  `Slot.reach` is the slot a
trace leads to from any start; `StoredKeys.lean` and `StoredPlace.lean`
prove what the code of the keys and of the slot computes.
-/

namespace Omegyu

namespace Slot

/-- The slot a trace leads to from a slot: through its hops, then the
offset after the last. -/
def reach (hash : List U256 → U256) (start : U256) (t : Trace) : U256 :=
  chain hash start t.1.reverse + BitVec.ofNat 256 t.2

theorem of_eq_reach (hash : List U256 → U256) (base : Nat) (t : Trace) :
    Slot.of hash base t = reach hash (BitVec.ofNat 256 base) t := rfl

theorem chain_append (hash : List U256 → U256) (base : U256) :
    (rs rs' : List Hop) → chain hash base (rs ++ rs') = chain hash (chain hash base rs') rs
  | [], _ => rfl
  | h :: rs, rs' => by simp only [List.cons_append, chain, chain_append hash base rs rs']

theorem reach_nil (hash : List U256 → U256) (start : U256) :
    reach hash start ([], 0) = start := by
  simp [reach, chain]

/-- A first hop of a key: the trace from the hash of its words and the
start. -/
theorem reach_hop (hash : List U256 → U256) (start : U256) (ws : List U256) (t : Trace) :
    reach hash start (⟨ws, 0⟩ :: t.1, t.2) = reach hash (hash (ws ++ [start])) t := by
  simp [reach, List.reverse_cons, chain_append, chain]

theorem reach_shift (hash : List U256 → U256) (start : U256) (n : Nat) :
    (t : Trace) → reach hash start (shift n t) = reach hash (start + BitVec.ofNat 256 n) t
  | ([], f) => by simp [reach, shift, chain, BitVec.ofNat_add, BitVec.add_assoc]
  | (h :: hs, f) => by
    simp [reach, shift, chain_append, chain, BitVec.ofNat_add, BitVec.add_assoc]

/-- A trace appended to a route starts at the slot the route reaches. -/
theorem reach_extend (hash : List U256 → U256) (start : U256) (t u : Trace) :
    reach hash start (extend t u) = reach hash (reach hash start t) u := by
  unfold extend
  simp only [reach, List.reverse_append, chain_append]
  exact reach_shift hash _ t.2 u

end Slot

theorem Shape.trace_nil (o : Nat) : (σ : Shape) → σ.trace [] o = ([], o)
  | .value τ => Ty.trace_nil o τ
  | .gap _ | .map .. | .prod .. | .list _ | .sum _ => rfl

namespace Compile

/-- The code of the steps of a way and then of more is the code of the
first, then of the others. -/
theorem keys_append : (xs ys : List (Toward (Expr Words))) → (use : List (Toward Words) →
    LowerM Ir.Code) → keys (xs ++ ys) use = keys xs fun ks => keys ys fun ks' => use (ks ++ ks')
  | [], ys, use => by simp only [List.nil_append, keys]
  | .key κ k :: xs, ys, use => by
    simp only [List.cons_append, keys, keys_append xs ys]
  | .skip n :: xs, ys, use => by
    simp only [List.cons_append, keys, keys_append xs ys]
  | .item i span :: xs, ys, use => by
    simp only [List.cons_append, keys, keys_append xs ys]

theorem eval_plus (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) (n : Nat) :
    (plus e n).eval c ρ = e.eval c ρ + BitVec.ofNat 256 n := by
  unfold plus
  split
  · next zero => subst zero; simp
  · split <;> simp [Ir.Expr.eval, Ir.Op2.eval, lit, BitVec.add_assoc]

namespace Sim

theorem Reads.plus {n : Nat} {e : Ir.Expr} (reads : Reads n [e]) (k : Nat) :
    Reads n [Compile.plus e k] := by
  intro w mem v free
  simp only [List.mem_singleton] at mem
  subst mem
  refine reads e List.mem_cons_self v ?_
  unfold Compile.plus at free
  split at free
  · exact free
  · split at free <;> simp_all [Ir.Expr.free, Compile.lit]

theorem wordOf_u256 (x : U256) : wordOf .u256 x = x := BitVec.setWidth_eq x

theorem Ty.dynamic_of_word {τ : Ty} (word : τ.word = true) : τ.dynamic = false := by
  rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> rfl

end Sim
end Compile
end Omegyu
