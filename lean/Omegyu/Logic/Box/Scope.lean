import Omegyu.Logic.Box.Children

/-!
# Sort safety of a recursive arena

Constructor ownership is tested on the original sum. A checked reference
can only name an earlier node of the requested sort. This also applies to
each position of an interval, regardless of which children the caller uses.
-/

namespace Omegyu.Box

variable {ι : Operand} {c : Context} {st : State} {ρ τ : Ty}

namespace Owners

variable {all ts : List Ty} {ns : List String} {l : String}

private theorem compare_eval {x : Expr Ty.denote (.sum all ns l)} {v : Choice all}
    (input : x.eval c = .ok v) (o : Owners ts) (target start : Nat)
    (place : ∀ {t}, Member ts t → Member all t)
    (offset : ∀ {t} (m : Member ts t), (place m).index = start + m.index) :
    (compareFrom x target o place).eval c =
      .ok (decide (start ≤ Choice.index all v ∧
        o.lookup (Choice.index all v - start) = some target)) := by
  induction o generalizing start with
  | nil => simp [compareFrom, evm_simp, lookup]
  | cons i rest ih =>
    have head := offset .here
    simp only [Member.index, Nat.add_zero] at head
    have tail := ih (start + 1) (fun m => place (.there m)) (by
      intro t m
      rw [offset, Member.index]
      omega)
    simp only [compareFrom, beq_iff_eq]
    by_cases eq : Choice.index all v = start
    · by_cases same : i = target <;>
        simp [same, evm_simp, input, head, tail, eq, lookup, Nat.not_succ_le_self]
    by_cases lt : Choice.index all v < start
    · by_cases same : i = target <;>
        simp [same, evm_simp, input, head, tail, eq,
          show ¬start ≤ Choice.index all v by omega, show ¬start + 1 ≤ Choice.index all v by omega]
    have rem : Choice.index all v - start = Choice.index all v - (start + 1) + 1 := by omega
    by_cases same : i = target <;>
      simp [same, evm_simp, input, head, tail, eq, rem, lookup,
        show start ≤ Choice.index all v by omega, show start + 1 ≤ Choice.index all v by omega]

theorem accepts_eval {x : Expr Ty.denote (.sum ts ns l)} {v : Choice ts}
    (input : x.eval c = .ok v) (o : Owners ts) (target : Nat) :
    (o.accepts target x).eval c = .ok (decide (o.lookup (Choice.index ts v) = some target)) := by
  simpa [accepts] using compare_eval input o target 0 (fun m => m) (by simp)

/-- Every emitted label passes exactly the sort test belonging to
its host constructor, independently of the placement of its children. -/
theorem certified_eval {X : Type} (o : Owners ts) (kind : X → Nat) (label : X → Nat → Choice ts)
    (owns : ∀ x base, o.ownerOf (label x base) = some (kind x))
    (x : X) (base target : Nat) (ctx : Context) :
    ∃ test, o.certified (ns := ns) (l := l) (V := Ty.denote) kind label owns = some test ∧
      (test target (.var (label x base))).eval ctx = .ok (decide (kind x = target)) := by
  refine ⟨o.accepts, rfl, ?_⟩
  rw [accepts_eval (v := label x base) rfl]
  rw [show o.lookup (Choice.index ts (label x base)) = some (kind x) from owns x base]
  simp only [Option.some.injEq]

end Owners

namespace Scope

variable {X : Type} {limit lo hi j : U256} {b index : Expr Ty.denote .u256}
    {check : Nat → Expr Ty.denote .u256 → Code Ty.denote ι Unit} {target : Nat}
    {get : Expr Ty.denote .u256 → Code Ty.denote ι X}

/-- Neither the sort test nor the consumer can observe a future child. -/
theorem edge_run (parent : b.eval c = .ok limit) (idx : index.eval c = .ok j)
    (k : Unit → Stmt Ty.denote ι ρ) :
    (edge ⟨b, some check⟩ target index ρ k).run c st =
      if j < limit then (check target index ρ k).run c st else .error (.panic invalidTag) := by
  simp only [edge, evm_simp, parent, idx, decide_eq_true_eq]

open Classical in
private theorem visit {stop : Nat} {ok : Nat → Prop} [DecidablePred ok]
    {f : Nat → Unit × State → Except Failure (Unit × State)}
    (step : ∀ i, i < stop → f i ((), st) =
      if ok i then .ok ((), st) else .error (.panic invalidTag))
    (n i : Nat) (h : i + n = stop) :
    iterate f n i ((), st) =
      if ∀ j, i ≤ j → j < stop → ok j then .ok ((), st) else .error (.panic invalidTag) := by
  induction n generalizing i with
  | zero => rw [iterate, ite_eq_left (by intro j a b; omega), Except.pure_eq]
  | succ n ih =>
    rw [iterate, step _ (by omega)]
    by_cases good : ok i
    · rw [ite_eq_left good, Except.ok_bind, ih _ (by omega)]
      have iff : (∀ j, i + 1 ≤ j → j < stop → ok j) ↔ (∀ j, i ≤ j → j < stop → ok j) := by
        constructor
        · intro next j a b
          by_cases eq : i = j
          · exact eq ▸ good
          · exact next j (by omega) b
        · exact fun prev j a b => prev j (by omega) b
      simp only [iff]
    · rw [ite_eq_right good, ite_eq_right (fun all => good (all i (Nat.le_refl _) (by omega)))]
      rfl

open Classical in
/-- Even an ignored interval fails if any one target has the wrong sort. -/
theorem group_run {span : Expr Ty.denote Span}
    (parent : b.eval c = .ok limit) (edges : span.eval c = .ok (lo, hi, ()))
    (valid : Nat → Prop) [DecidablePred valid]
    (step : lo ≤ hi → hi ≤ limit → ∀ i, i < hi.toNat - lo.toNat →
      (check target (.bin .add (.var lo) (.var (BitVec.ofNat 256 i))) .unit
        (fun _ => .ret (.const ()))).run c st =
        if valid (lo.toNat + i) then .ok ((), st) else .error (.panic invalidTag))
    (k : Children Ty.denote ι X → Stmt Ty.denote ι ρ) :
    (group ⟨b, some check⟩ target span get ρ k).run c st =
      if lo ≤ hi ∧ hi ≤ limit ∧ (∀ i, i < hi.toNat - lo.toNat → valid (lo.toNat + i))
      then (k (Children.block lo hi get)).run c st else .error (.panic invalidTag) := by
  classical
  simp only [group, Code.bind_apply]
  rw [Children.checked_run parent edges]
  split
  · next h =>
    simp only [h.1, h.2, true_and, Children.block, forRange, Expression.exact, Code.stmt, Stmt.run,
      Code.pure_apply, Expr.eval, Except.pure_eq, Except.ok_bind, BitVec.toNat_sub_of_le h.1]
    erw [visit (ok := fun i => valid (lo.toNat + i)) (step h.1 h.2) _ 0 (by omega)]
    simp only [Nat.zero_le, forall_const]
    split <;> rfl
  · next h =>
    rw [ite_eq_right (fun p => h ⟨p.1, p.2.1⟩)]

end Scope

namespace Source

variable {s : Source Ty.denote ι τ} {test : Nat → Expr Ty.denote τ → Expr Ty.denote .bool}
  {target : Nat} {limit i : Expr Ty.denote .u256} {v : τ.denote} {expected : Bool}

/-- The classifier sees exactly the node read at the child index. -/
theorem sort_run {n j : U256} (parent : limit.eval c = .ok n)
    (idx : i.eval c = .ok j) (k : Unit → Stmt Ty.denote ι ρ)
    (read : ∀ next : Expr Ty.denote τ → Stmt Ty.denote ι ρ,
      (s.read i ρ next).run c st = (next (.var v)).run c st)
    (accepts : (test target (.var v)).eval c = .ok expected) :
    ((s.scope (some test) limit).edge target i ρ k).run c st =
      if j < n ∧ expected then (k ()).run c st else .error (.panic invalidTag) := by
  simp only [scope, Option.map_some]
  rw [Scope.edge_run parent idx]
  simp only [Code.bind_apply]
  rw [read]
  simp only [evm_simp, accepts]
  by_cases h : j < n <;> simp only [h, true_and, false_and, ite_true, ite_false]

end Source

end Omegyu.Box
