import Omegyu.Compile.Law.Codec.Small
import Omegyu.Compile.Law.Lower.Static
import Omegyu.Logic.Cases

/-!
# The leaves of compound values

The leaves of a tuple member and a fixed array element are where
`memberLeaves` and `index` take them. The leaves that `replaceMember`
and `update` put together represent the value the source builds.

Mutation, on a scratch copy of the lowering: `memberLeaves` taking the
leaves after the first member's (`(ws.drop τ.size).take τ.size`) is
rejected by `leavesAll_get`; the unmutated copy checks.
-/

namespace Omegyu.Compile.Sim

/-! ### Members of tuples -/

theorem mem_memberLeaves {τs : List Ty} {τ : Ty} (m : Member τs τ) {ws : List Ir.Expr}
    {e : Ir.Expr} (mem : e ∈ memberLeaves m ws) : e ∈ ws := by
  induction m generalizing ws with
  | here => exact List.mem_of_mem_take mem
  | there _ ih => exact List.mem_of_mem_drop (ih mem)

theorem mem_replaceMember {τs : List Ty} {τ : Ty} (m : Member τs τ) {ws xs : List Ir.Expr}
    {e : Ir.Expr} (mem : e ∈ replaceMember m ws xs) : e ∈ ws ∨ e ∈ xs := by
  induction m generalizing ws with
  | here =>
    rcases List.mem_append.mp mem with inX | inW
    · exact .inr inX
    · exact .inl (List.mem_of_mem_drop inW)
  | there _ ih =>
    rcases List.mem_append.mp mem with inW | rest
    · exact .inl (List.mem_of_mem_take inW)
    · rcases ih rest with inW | inX
      · exact .inl (List.mem_of_mem_drop inW)
      · exact .inr inX

/-- The leaves of a member of a tuple are where `memberLeaves` takes them. -/
theorem leavesAll_get {M : Ir.Memory} {lo heap : Nat} {f : Ir.Expr → U256} :
    {τs : List Ty} → {τ : Ty} → (m : Member τs τ) → (vs : Values τs) → (ws : List Ir.Expr) →
      LeavesAll M lo heap τs vs (ws.map f) →
        Leaves M lo heap τ (Values.get m vs) ((memberLeaves m ws).map f)
  | _ :: _, _, .here, (_, _), ws, leaves => by
    simp only [memberLeaves, Values.get, List.map_take]
    exact leaves.1
  | _ :: _, _, .there m, (_, xs), ws, leaves => by
    simp only [memberLeaves, Values.get]
    exact leavesAll_get m xs _ (by rw [List.map_drop]; exact leaves.2)

/-- The leaves `replaceMember` puts together are those of the tuple with a
member replaced. -/
theorem leavesAll_set {M : Ir.Memory} {lo heap : Nat} {f : Ir.Expr → U256} :
    {τs : List Ty} → {τ : Ty} → (m : Member τs τ) →
      (vs : Values τs) → (v : τ.denote) → (ws xs : List Ir.Expr) →
      LeavesAll M lo heap τs vs (ws.map f) → Leaves M lo heap τ v (xs.map f) →
        LeavesAll M lo heap τs (Values.set m vs v) ((replaceMember m ws xs).map f)
  | τ :: _, _, .here, (_, _), v, ws, xs, leaves, value => by
    have length := Leaves.length τ v _ value
    simp only [replaceMember, Values.set, List.map_append]
    refine ⟨?_, ?_⟩
    · rw [List.take_left' length]
      exact value
    · rw [List.drop_left' length, List.map_drop]
      exact leaves.2
  | σ :: _, _, .there m, (_, xs'), v, ws, xs, leaves, value => by
    have length := Leaves.length σ _ _ leaves.1
    simp only [replaceMember, Values.set, List.map_append]
    have fits : ((ws.take σ.size).map f).length = σ.size := by rw [List.map_take]; exact length
    refine ⟨?_, ?_⟩
    · rw [List.take_left' fits, List.map_take]
      exact leaves.1
    · rw [List.drop_left' fits]
      exact leavesAll_set m xs' v _ xs (by rw [List.map_drop]; exact leaves.2) value

/-- The leaves of a tuple of a first member and others. -/
theorem leaves_cons {M : Ir.Memory} {lo heap : Nat} {f : Ir.Expr → U256} {a : Ty}
    {as : List Ty} {ns : List String}
    {u : a.denote} {w : Values as}
    {xs ys : List Ir.Expr} (first : Leaves M lo heap a u (xs.map f))
    (rest : Leaves M lo heap (.tuple as) w (ys.map f)) :
    Leaves M lo heap (.tuple (a :: as) ns) (u, w) ((xs ++ ys).map f) := by
  have length := Leaves.length a u _ first
  show Leaves M lo heap a u _ ∧ LeavesAll M lo heap as w _
  rw [List.map_append, List.take_left' length, List.drop_left' length]
  exact ⟨first, rest⟩

/-! ### Fixed arrays -/

/-- The leaves of a tuple of `n` values of one type are those of a fixed
array of them. -/
theorem leavesAll_replicate {M : Ir.Memory} {lo heap : Nat} {a : Ty} :
    (n : Nat) → (xs : Values (List.replicate n a)) → (ws : List U256) →
      LeavesAll M lo heap (List.replicate n a) xs ws →
        ws.length = n * a.size ∧ ∀ i (lt : i < (Values.ofReplicate n xs).length),
          Leaves M lo heap a (Values.ofReplicate n xs)[i] ((ws.drop (i * a.size)).take a.size)
  | 0, (), ws, leaves => by
    have same : ws = [] := leaves
    subst same
    exact ⟨by simp, fun i lt => by simp [Values.ofReplicate] at lt⟩
  | n + 1, (x, xs), ws, leaves => by
    obtain ⟨first, rest⟩ := leaves
    have length := Leaves.length a x _ first
    obtain ⟨restLength, each⟩ := leavesAll_replicate n xs _ rest
    simp only [List.length_take] at length
    simp only [List.length_drop] at restLength
    refine ⟨by rw [Nat.succ_mul]; omega, fun i lt => ?_⟩
    cases i with
    | zero => simpa [Values.ofReplicate] using first
    | succ i =>
      have := each i (by simpa [Values.ofReplicate] using lt)
      simp only [Values.ofReplicate, List.getElem_cons_succ]
      have shift : a.size + i * a.size = (i + 1) * a.size := by rw [Nat.succ_mul, Nat.add_comm]
      rw [List.drop_drop, shift] at this
      exact this

/-- The leaves of the value of a fixed array at an index. -/
theorem leaves_index {M : Ir.Memory} {lo heap : Nat} {f : Ir.Expr → U256} {a : Ty} {n : Nat}
    {pos : 0 < n} {vs : (Ty.vector a n pos).denote} {ws : List Ir.Expr}
    (leaves : Leaves M lo heap (.vector a n pos) vs (ws.map f)) {k : Nat} (lt : k < n) :
    Leaves M lo heap a (vs.1[k]'(by rw [vs.2]; exact lt))
      (((ws.drop (k * a.size)).take a.size).map f) := by
  rw [List.map_take, List.map_drop]
  exact leaves.2 k (by rw [vs.2]; exact lt)

/-- A chunk of words with the chunk at `k` replaced. -/
theorem chunk_replaced {β : Type} {s n k : Nat} {W X : List β} (length : W.length = n * s)
    (width : X.length = s) (lt : k < n) (i : Nat) :
    ((W.take (k * s) ++ X ++ W.drop ((k + 1) * s)).drop (i * s)).take s =
      if i = k then X else (W.drop (i * s)).take s := by
  have kn : (k + 1) * s ≤ n * s := Nat.mul_le_mul_right s lt
  have ks : (k + 1) * s = k * s + s := Nat.succ_mul k s
  have lenA : (W.take (k * s)).length = k * s := by
    rw [List.length_take]; omega
  rcases Nat.lt_trichotomy i k with less | rfl | more
  · have is : (i + 1) * s ≤ k * s := Nat.mul_le_mul_right s less
    have is' : (i + 1) * s = i * s + s := Nat.succ_mul i s
    rw [ite_eq_right (Nat.ne_of_lt less), List.append_assoc,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length
        (by rw [List.length_drop]; omega), List.drop_take, List.take_take]
    congr 1
    omega
  · rw [ite_eq_left rfl, List.append_assoc,
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (Nat.le_of_eq lenA),
      List.nil_append, List.take_left' width]
  · have ik : (k + 1) * s ≤ i * s := Nat.mul_le_mul_right s more
    have lenAX : (W.take (k * s) ++ X).length = (k + 1) * s := by
      rw [List.length_append, lenA, width, ks]
    rw [ite_eq_right (Nat.ne_of_gt more), List.drop_append,
      List.drop_of_length_le (by omega), List.nil_append, lenAX, List.drop_drop]
    congr 2
    omega

/-- The leaves `update` puts together for an index known now are those of
the fixed array with the value at the index replaced. -/
theorem leaves_update {M : Ir.Memory} {lo heap : Nat} {f : Ir.Expr → U256} {a : Ty} {n : Nat}
    {pos : 0 < n}
    {vs : (Ty.vector a n pos).denote} {v : a.denote}
    {ws xs : List Ir.Expr} (leaves : Leaves M lo heap (.vector a n pos) vs (ws.map f))
    (value : Leaves M lo heap a v (xs.map f)) {k : Nat} (lt : k < n) :
    Leaves M lo heap (.vector a n pos) ⟨vs.1.set k v, by simp [vs.2]⟩
      ((ws.take (k * a.size) ++ xs ++ ws.drop ((k + 1) * a.size)).map f) := by
  obtain ⟨length, each⟩ := leaves
  have width := Leaves.length a v _ value
  have kn : (k + 1) * a.size ≤ n * a.size := Nat.mul_le_mul_right _ lt
  have ks : (k + 1) * a.size = k * a.size + a.size := Nat.succ_mul k a.size
  simp only [List.map_append, List.map_take, List.map_drop]
  refine ⟨?_, fun i li => ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop, width, length]
    omega
  · rw [chunk_replaced length width lt i, List.getElem_set]
    by_cases same : i = k
    · subst same
      simp only [ite_true]
      exact value
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
      exact each i (by simpa using li)

end Omegyu.Compile.Sim
