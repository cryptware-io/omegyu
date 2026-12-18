import Omegyu.Std.Finance.AMM.CoreLaw

/-! # The two installed swap directions -/

namespace Omegyu.Std.AMM

open Settlement

def trade (d : Side) (c : Context) (s : State) (input minimum deadline depth amount : U256) : Result U256 :=
  match d with
  | .x => (contract.handler IPool.swapXForY.sig).run input minimum deadline (toVal (⟨depth, amount⟩ : Certificate)) c s
  | .y => (contract.handler IPool.swapYForX.sig).run input minimum deadline (toVal (⟨depth, amount⟩ : Certificate)) c s

/-- Both cases include fees in the actual post-trade reserves. -/
def Preserved (p : Curve) (d : Side) (s post : State) : Prop :=
  if p.amplification = 0 then
    (reserve s d).toNat * (reserve s d.other).toNat ≤
      (reserve post d).toNat * (reserve post d.other).toNat
  else
    Stable.Preserved (p.amplification.toNat * 4)
      ((reserve s d).toNat * (p.scale d).toNat)
      ((reserve s d.other).toNat * (p.scale d.other).toNat)
      ((reserve post d).toNat * (p.scale d).toNat)
      ((reserve post d.other).toNat * (p.scale d.other).toNat)

private theorem keeps_curve {p : Curve} {d : Side} {s post : State} {input depth amount out : U256}
    (priced : Priced p d input (reserve s d) (reserve s d.other) depth amount out)
    (pos : 0 < reserve s d) (paid : 0 < out)
    (added : (reserve post d).toNat = (reserve s d).toNat + input.toNat)
    (removed : (reserve post d.other).toNat + out.toNat = (reserve s d.other).toNat) :
    Preserved p d s post ∧ 0 < reserve post d.other := by
  have sub : (reserve post d.other).toNat = (reserve s d.other).toNat - out.toNat := by omega
  unfold Priced at priced
  unfold Preserved
  split <;> rename_i h
  · rw [ite_eq_left h] at priced
    have product := invariant priced.2.2
    rw [← added, ← sub] at product
    have live := Nat.lt_of_lt_of_le (Nat.mul_pos (BitVec.lt_def.mp pos)
      (Nat.lt_of_lt_of_le (BitVec.lt_def.mp paid) (show out.toNat ≤ (reserve s d.other).toNat
        by omega))) product
    refine ⟨product, BitVec.lt_def.mpr ?_⟩
    by_cases empty : (reserve post d.other).toNat = 0
    · simp [empty] at live
    · exact Nat.pos_of_ne_zero empty
  · rw [ite_eq_right h] at priced
    have remains := priced.2.remains
    rw [added, sub]
    exact ⟨priced.2.preserves_depth, BitVec.lt_def.mpr (by rw [sub]; exact Nat.sub_pos_of_lt remains)⟩

structure Traded (book : Ledger) (d : Side) (c : Context) (s post : State)
    (input minimum deadline depth amount out : U256) : Prop where
  timely : c.timestamp ≤ deadline
  liquid : 0 < reserve s d
  priced : Priced (pair c).curve d input (reserve s d) (reserve s d.other) depth amount out
  positive : 0 < out
  limit : minimum ≤ out
  bounded : Fits (pair c).curve d (reserve post d)
  added : (reserve post d).toNat = (reserve s d).toNat + input.toNat
  removed : (reserve post d.other).toNat + out.toNat = (reserve s d.other).toNat
  curve : Preserved (pair c).curve d s post
  remains : 0 < reserve post d.other
  total : supply post = supply s
  holders : ∀ who, held post who = held s who
  paid : Balances book c s post [⟨.caller, asset c d, c.self, input⟩,
    ⟨.contract, asset c d.other, c.caller, out⟩]
  logged : post.logs.head? = some ⟨Event.Swap.decl, (c.caller, asset c d, input, out, ())⟩
  released : post.get Lock.default.place = false

theorem traded {book : Ledger} (d : Side) (c : Context) (s post : State)
    (input minimum deadline depth amount out : U256) (trust : Trusted book c)
    (ok : trade d c s input minimum deadline depth amount = .ok (out, post)) :
    Traded book d c s post input minimum deadline depth amount out := by
  have original : ((IPool.swapXForY.sig.implement (swap d)).around Lock.all).call
      (input, minimum, deadline, (depth, amount, ()), ()) c s = .ok (out, post) := by cases d <;> exact ok
  obtain ⟨_, released, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IPool.swapXForY.sig.implement (swap d)) (by change Mutability.nonpayable ≠ .view; decide)
      (args := (input, minimum, deadline, (depth, amount, ()), ())) (value := out) original
  clear original
  have ran := Method.call_ok ran
  simp only [swap, Deadline.before, collect, evm_simp] at ran
  simp at ran
  obtain ⟨time, liquid, _, ⟨fits, rfl⟩, check⟩ := ran
  obtain ⟨capOK, rest⟩ := size_ok check
  obtain ⟨q, priced, rest⟩ := quote_ok trust.valid rest
  simp only [evm_simp] at rest
  simp at rest
  obtain ⟨positive, bound, _, ⟨enough, rfl⟩, paid⟩ := rest
  erw [pay_ok] at paid
  simp only [asset_eval, evm_simp] at paid
  simp at paid
  obtain ⟨heldIn, ack, sent⟩ := paid
  erw [pay_ok] at sent
  simp only [asset_eval, evm_simp] at sent
  simp at sent
  obtain ⟨after, receipt, rfl, rfl⟩ := sent
  obtain ⟨same, _, _, _, money⟩ :=
    exchange ack receipt (trust.tokens d) (trust.tokens d.other) (trust.separate d)
  have read (i : Side) :
      (s.write Lock.default.region Lock.default.name [] Ty.bool true).read i.reserve.region
        i.reserve.name [] Ty.u256 = reserve s i := by cases i <;> rfl
  simp only [read] at liquid priced fits enough same capOK
  let final := (after.log ⟨Event.Swap.decl, (c.caller, asset c d, input, q, ())⟩).set
    Lock.default.place false
  have keep := unchanged (post := final) same
  have added : (reserve final d).toNat = (reserve s d).toNat + input.toNat := by
    rw [keep.reserves]
    cases d <;> simp [reserve, Side.other, Side.reserve, evm_simp, BitVec.toNat_add]
    all_goals exact fits
  have removed : (reserve final d.other).toNat + q.toNat = (reserve s d.other).toNat := by
    rw [keep.reserves]
    have sub (a b : U256) (enough : b.toNat ≤ a.toNat) :
        (a - b).toNat + b.toNat = a.toNat := by bv_omega
    have word := sub (reserve s d.other) q enough
    cases d <;> simp [reserve, Side.other, Side.reserve, evm_simp] <;> exact word
  obtain ⟨curve, remains⟩ := keeps_curve priced liquid positive added removed
  refine ⟨time, liquid, priced, positive, bound, ?_, added, removed, curve, remains, ?_, ?_,
    money.frame (by cases d <;> rfl) rfl, rfl, released⟩
  · have limit : reserve final d = reserve s d + input := by
      apply BitVec.eq_of_toNat_eq
      rw [added, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
    change Fits _ _ (reserve final d)
    rw [limit]
    exact capOK
  · rw [keep.total]
    cases d <;> simp [supply, ERC20.supply, tokenAt, Side.other, Side.reserve, evm_simp]
  · intro who
    rw [keep.balances]
    cases d <;> simp [held, ERC20.balance, ERC20.balancesAt, tokenAt, Side.other, Side.reserve, evm_simp]

theorem Traded.backed {book d c s post input minimum deadline depth amount out}
    (trade : Traded book d c s post input minimum deadline depth amount out) (trust : Trusted book c)
    (before : Backed book c s) : Backed book c post := by
  have incoming := trade.paid (asset c d) c.self
  have outgoing := trade.paid (asset c d.other) c.self
  simp [Payment.debit, Payment.credit, Payment.sender, trust.separate d,
    (trust.separate d).symm, trust.outside.symm] at incoming outgoing
  intro side
  have either : side = d ∨ side = d.other := by cases side <;> cases d <;> simp [Side.other]
  rcases either with rfl | rfl
  · rw [trade.added, incoming]
    exact Nat.add_le_add_right (before _) _
  · have prior := before d.other
    have spent := trade.removed
    omega

end Omegyu.Std.AMM
