import Omegyu.Evm.Law.Machine

/-!
# What a callee can distinguish

The interpreter reads accounts by key. It cannot inspect map layout or old
logs. A live account can have empty code. EXTCODEHASH sees its code hash. A dead account reads as zero
regardless of the presence of an empty entry in the map.

Mutations checked and undone:

| Mutation | Rejected at |
|---|---|
| Replace the log history with the last event on LOG | `plan_like` for LOG |
| Set the newborn nonce from the log count | `Like.newborn` |
| Set the nonce from the log count during installation | `Like.installCode` |
| Refuse creation when the history contains logs | `Like.beginCreation` |
| Add fuel to the call depth | `settled_mono` |
| Discard a reply above a fixed step count | `Effect.reply_mono` |
| Erase revert bytes or return the initial world | `create_reply` |
| Ignore the salt in one representation | `create_reply_like` |
-/

namespace Omegyu.Evm

/-- What code can observe of two worlds is the same. -/
structure World.Same (w₁ w₂ : World) : Prop where
  present : ∀ a, w₁.accounts.contains a = w₂.accounts.contains a
  nonce : ∀ a, (w₁.account a).nonce = (w₂.account a).nonce
  code : ∀ a, (w₁.account a).code = (w₂.account a).code
  balance : ∀ a, (w₁.account a).balance = (w₂.account a).balance
  storage : ∀ a key, w₁.sload a key = w₂.sload a key
  transient : ∀ a key, w₁.tload a key = w₂.tload a key

theorem World.Same.refl (w : World) : World.Same w w :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem World.account_insert (w : World) (a b : Address) (acct : Account) :
    ({ w with accounts := w.accounts.insert a acct } : World).account b =
      if a = b then acct else w.account b := by
  simp only [World.account, Std.TreeMap.getD_insert, Std.LawfulEqCmp.compare_eq_iff_eq]

theorem World.contains_insert (w : World) (a b : Address) (acct : Account) :
    ({ w with accounts := w.accounts.insert a acct } : World).accounts.contains b =
      (a == b || w.accounts.contains b) := by
  rw [Std.TreeMap.contains_insert, Bool.eq_iff_iff]
  simp

/-- An account written the same in two worlds that look the same. -/
theorem World.Same.insert {w₁ w₂ : World} (h : World.Same w₁ w₂) (a : Address)
    {acct₁ acct₂ : Account} (nonce : acct₁.nonce = acct₂.nonce)
    (code : acct₁.code = acct₂.code)
    (balance : acct₁.balance = acct₂.balance)
    (storage : ∀ k, acct₁.storage.getD k 0 = acct₂.storage.getD k 0) :
    World.Same { w₁ with accounts := w₁.accounts.insert a acct₁ }
      { w₂ with accounts := w₂.accounts.insert a acct₂ } where
  present b := by rw [World.contains_insert, World.contains_insert, h.present]
  nonce b := by
    rw [World.account_insert, World.account_insert]
    split
    · exact nonce
    · exact h.nonce b
  code b := by
    rw [World.account_insert, World.account_insert]
    split
    · exact code
    · exact h.code b
  balance b := by
    rw [World.account_insert, World.account_insert]
    split
    · exact balance
    · exact h.balance b
  storage b k := by
    unfold World.sload
    rw [World.account_insert, World.account_insert]
    split
    · exact storage k
    · exact h.storage b k
  transient := h.transient

theorem World.Same.sstore {w₁ w₂ : World} (h : World.Same w₁ w₂) (a : Address) (k v : U256) :
    World.Same (w₁.sstore a k v) (w₂.sstore a k v) := by
  unfold World.sstore
  refine h.insert a (h.nonce a) (h.code a) (h.balance a) fun k' => ?_
  simp only [Std.TreeMap.getD_insert]
  split
  · rfl
  · exact h.storage a k'

theorem World.Same.tstore {w₁ w₂ : World} (h : World.Same w₁ w₂) (a : Address) (k v : U256) :
    World.Same (w₁.tstore a k v) (w₂.tstore a k v) where
  present := h.present
  nonce := h.nonce
  code := h.code
  balance := h.balance
  storage := h.storage
  transient b k' := by
    simp only [World.tstore, World.tload, Std.TreeMap.getD_insert]
    split
    · rfl
    · exact h.transient b k'

theorem World.Same.credit {w₁ w₂ : World} (h : World.Same w₁ w₂) (a : Address) (v : U256) :
    World.Same (w₁.credit a v) (w₂.credit a v) := by
  unfold World.credit
  exact h.insert a (h.nonce a) (h.code a) (by simp only [h.balance a]) (h.storage a)

/-- The runs agree on observations and append the same events to possibly
different histories. Accounts present at entry remain present. -/
structure World.Like (base : World) (history : Array Log) (w₁ w₂ : World) : Prop where
  same : World.Same w₁ w₂
  logs : ∃ L, w₁.logs = base.logs ++ L ∧ w₂.logs = history ++ L
  grows : ∀ a, base.accounts.contains a = true → w₁.accounts.contains a = true

variable {base : World} {history : Array Log} {w₁ w₂ : World}

theorem World.Same.like (h : World.Same w₁ w₂) : World.Like w₁ w₂.logs w₁ w₂ :=
  ⟨h, ⟨#[], by simp, by simp⟩, fun _ => id⟩

namespace World.Like

theorem sstore (h : Like base history w₁ w₂) (a : Address) (k v : U256) :
    Like base history (w₁.sstore a k v) (w₂.sstore a k v) :=
  ⟨h.same.sstore a k v, h.logs, fun b hb => by
    simp [World.sstore, h.grows b hb]⟩

theorem tstore (h : Like base history w₁ w₂) (a : Address) (k v : U256) :
    Like base history (w₁.tstore a k v) (w₂.tstore a k v) :=
  ⟨h.same.tstore a k v, h.logs, h.grows⟩

theorem push (h : Like base history w₁ w₂) (log : Log) :
    Like base history { w₁ with logs := w₁.logs.push log }
      { w₂ with logs := w₂.logs.push log } := by
  obtain ⟨same, ⟨L, e₁, e₂⟩, grows⟩ := h
  exact ⟨⟨same.present, same.nonce, same.code, same.balance, same.storage, same.transient⟩,
    ⟨L.push log, by simp [e₁], by simp [e₂]⟩, grows⟩

theorem transfer (h : Like base history w₁ w₂) (s r : Address) (v : U256) :
    Option.Rel (Like base history) (w₁.transfer s r v) (w₂.transfer s r v) := by
  simp only [World.transfer, h.same.balance s]
  split
  · exact .none
  · have debited : Same
        { w₁ with accounts := w₁.accounts.insert s { w₁.account s with
            balance := (w₂.account s).balance - v } }
        { w₂ with accounts := w₂.accounts.insert s { w₂.account s with
            balance := (w₂.account s).balance - v } } :=
      h.same.insert s (h.same.nonce s) (h.same.code s) rfl (h.same.storage s)
    exact .some ⟨debited.credit r v, h.logs, fun a ha => by
      simp [h.grows a ha]⟩

theorem insert (h : Like base history w₁ w₂) (a : Address) {x y : Account}
    (nonce : x.nonce = y.nonce) (code : x.code = y.code) (balance : x.balance = y.balance)
    (storage : ∀ k, x.storage.getD k 0 = y.storage.getD k 0) :
    Like base history { w₁ with accounts := w₁.accounts.insert a x }
      { w₂ with accounts := w₂.accounts.insert a y } :=
  ⟨h.same.insert a nonce code balance storage, h.logs, fun b hb => by
    simp [h.grows b hb]⟩

theorem installCode (h : Like base history w₁ w₂) (a : Address) (code : ByteArray) :
    Like base history (w₁.installCode a code) (w₂.installCode a code) :=
  h.insert a (h.same.nonce a) rfl (h.same.balance a) (h.same.storage a)

theorem newborn (h : Like base history w₁ w₂) (a : Address) :
    Like base history (w₁.newborn a) (w₂.newborn a) :=
  h.insert a rfl rfl (h.same.balance a) (fun _ => rfl)

end World.Like

inductive Creation.Start.Like (b : World) (p : Array Log) :
    Creation.Start → Creation.Start → Prop where
  | refused {x y} (rollback : World.Like b p x y) : Like b p (.refused x) (.refused y)
  | enter {x y u v} (rollback : World.Like b p x y) (initial : World.Like b p u v) :
      Like b p (.enter x u) (.enter y v)

theorem World.Like.beginCreation (h : Like base history w₁ w₂) (a t : Address) (v : U256) :
    Creation.Start.Like base history (w₁.beginCreation a t v) (w₂.beginCreation a t v) := by
  by_cases full : (w₁.account a).nonce = -1
  · have other := (h.same.nonce a).symm.trans full
    simp only [World.beginCreation, full, other, ↓reduceDIte]
    exact .refused h
  have other : (w₂.account a).nonce ≠ -1 := by rwa [← h.same.nonce]
  have reserved : World.Like base history (w₁.bump a full) (w₂.bump a other) :=
    h.insert a (congrArg (· + 1) (h.same.nonce a)) (h.same.code a)
      (h.same.balance a) (h.same.storage a)
  have sent := reserved.transfer a t v
  simp only [World.beginCreation, dite_eq_right full, dite_eq_right other]
  generalize World.transfer (w₁.bump _ _) _ _ _ = u,
    World.transfer (w₂.bump _ _) _ _ _ = z at sent ⊢
  cases sent with
  | none => exact .refused h
  | some paid =>
    simp only [h.same.nonce t, h.same.code t]
    split
    · exact .refused reserved
    · exact .enter reserved (paid.newborn t)

private inductive Resumes (b : World) (p : Array Log) : U256 × Scene → U256 × Scene → Prop where
  | mk (word mem data) {u v} (like : World.Like b p u v) :
      Resumes b p (word, ⟨mem, data, u⟩) (word, ⟨mem, data, v⟩)

private inductive Effects (b : World) (p : Array Log) : Effect → Effect → Prop where
  | halt (o) : Effects b p (.halt o) (.halt o)
  | next (xs mem data) {u v} (like : World.Like b p u v) :
      Effects b p (.next xs ⟨mem, data, u⟩) (.next xs ⟨mem, data, v⟩)
  | invoke (msg) {u v r t} (like : World.Like b p u v)
      (resume : ∀ o x y, World.Like b p x y → Resumes b p (r o x) (t o y)) :
      Effects b p (.invoke msg u r) (.invoke msg v t)

private theorem Effects.call (msg : Message) (mem : Memory) (data : ByteArray) (off len : Nat)
    {u v x y} (sent : World.Like base history u v) (like : World.Like base history x y) :
    Effects base history (.call msg u ⟨mem, data, x⟩ off len)
      (.call msg v ⟨mem, data, y⟩ off len) := by
  refine .invoke _ sent fun o _ _ after => ?_
  cases o
  · exact .mk _ _ _ after
  · exact .mk _ _ _ like
  · exact .mk _ _ _ like

private theorem Effects.create (msg : Message) (mem : Memory) (data : ByteArray)
    (value : U256) (init : ByteArray) (salt : Option U256) (h : World.Like base history w₁ w₂) :
    Effects base history (.create msg ⟨mem, data, w₁⟩ value init salt)
      (.create msg ⟨mem, data, w₂⟩ value init salt) := by
  simp only [Effect.create, h.same.nonce]
  generalize Creation.address _ _ _ _ = target
  have start := h.beginCreation msg.self target value
  generalize w₁.beginCreation _ _ _ = u, w₂.beginCreation _ _ _ = v at start ⊢
  cases start with
  | refused rollback =>
    refine .invoke _ h fun o _ _ _ => ?_
    cases o with
    | failed fault => cases fault <;> first | exact .mk _ _ _ h | exact .mk _ _ _ rollback
    | _ => exact .mk _ _ _ rollback
  | enter rollback initial =>
    refine .invoke _ initial fun o _ _ after => ?_
    cases o with
    | returned code =>
      simp only [Scene.afterCreate]
      split
      · exact .mk _ _ _ rollback
      · exact .mk _ _ _ (after.installCode _ _)
    | reverted => exact .mk _ _ _ rollback
    | failed fault => cases fault <;> first | exact .mk _ _ _ h | exact .mk _ _ _ rollback

private theorem perform_like {ranges : List (Nat × Nat)} {e f : Unit → Effect}
    {limits : Limits} (same : Effects base history (e ()) (f ())) :
    Effects base history (limits.perform (.reach ranges e)) (limits.perform (.reach ranges f)) := by
  simp only [Limits.perform]
  split
  · exact same
  · exact .halt _

set_option maxHeartbeats 3000000 in
private theorem plan_like (op : Op) (msg : Message) (block : Block) (s : Scene)
    (args : List U256) (limits : Limits) (h : World.Like base history s.world w₂) :
    Effects base history (limits.perform (op.plan msg block s args))
      (limits.perform (op.plan msg block { s with world := w₂ } args)) := by
  cases op <;> dsimp only [Op.plan]
  all_goals
    try split
  all_goals
    first
    | apply perform_like
    | exact .halt _
    | split <;> first
      | apply perform_like
      | exact .halt _
      | split <;> first | apply perform_like | exact .halt _
  all_goals
    try simp only [Account.dead, h.same.nonce, h.same.balance, h.same.code, h.same.storage, h.same.transient,
      World.executable_congr h.same.code]
  all_goals
    first
    | exact .halt _
    | exact .next _ _ _ h
    | exact .next _ _ _ (h.sstore _ _ _)
    | exact .next _ _ _ (h.tstore _ _ _)
    | exact .next _ _ _ (h.push _)
    | exact .call _ _ _ _ _ h h
    | exact Effects.create _ _ _ _ _ _ h
    | split <;> first | exact .next _ _ _ h | exact .call _ _ _ _ _ h h
    | skip
  -- CALL either fails to transfer in both runs or starts related frames.
  all_goals
    rename_i _ _ to value _ _ _ _ _
    have sent := h.transfer msg.self (Address.ofWord to) value
    generalize s.world.transfer _ _ _ = u, w₂.transfer _ _ _ = v at sent ⊢
    cases sent with
    | none => exact .next _ _ _ h
    | some sent => exact .call _ _ _ _ _ sent h

private inductive Frames (b : World) (p : Array Log) : Frame → Frame → Prop where
  | mk (mem data msg block dest pc stack) {u v} (like : World.Like b p u v) :
      Frames b p ⟨⟨mem, data, u⟩, msg, block, dest, pc, stack⟩
        ⟨⟨mem, data, v⟩, msg, block, dest, pc, stack⟩

private inductive Steps (b : World) (p : Array Log) : Step → Step → Prop where
  | halt (o) : Steps b p (.halt o) (.halt o)
  | next {f g} (same : Frames b p f g) : Steps b p (.next f) (.next g)
  | call (budget) (msg) {u v r t} (like : World.Like b p u v)
      (resume : ∀ o x y, World.Like b p x y → Frames b p (r o x) (t o y)) :
      Steps b p (.call ⟨budget, msg, u, r⟩) (.call ⟨budget, msg, v, t⟩)

private theorem operate_like (f : Frame) (op : Op) (limits : Limits)
    (h : World.Like base history f.world w₂) :
    Steps base history (f.operate limits op) (Frame.operate limits { f with world := w₂ } op) := by
  simp only [Frame.operate]
  split
  · exact .halt _
  · rename_i args rest _
    have effect := plan_like op f.msg f.block f.toScene args limits h
    generalize limits.perform (op.plan _ _ f.toScene _) = e,
      limits.perform (op.plan _ _ { f.toScene with world := w₂ } _) = e' at effect ⊢
    cases effect with
    | halt => exact .halt _
    | next _ _ _ like =>
      simp only [Frame.advance]
      split
      · exact .halt _
      · exact .next (.mk _ _ _ _ _ _ _ like)
    | @invoke _ _ _ r t sent resume =>
      refine .call _ _ sent fun o x y after => ?_
      have resumed := resume o x y after
      generalize r o x = u, t o y = v at resumed ⊢
      cases resumed with
      | mk _ _ _ like => exact .mk _ _ _ _ _ _ _ like

private theorem step_like (f : Frame) (limits : Limits) (h : World.Like base history f.world w₂) :
    Steps base history (step f limits) (step { f with world := w₂ } limits) := by
  simp only [step, Frame.advance]
  split <;> repeat' first
    | exact .halt _
    | exact .next (.mk _ _ _ _ _ _ _ h)
    | exact operate_like f _ limits h
    | split


private def Results (b : World) (p : Array Log) (r t : Result) : Prop :=
  r.outcome = t.outcome ∧ World.Like b p r.world t.world

private inductive Answers (b : World) (p : Array Log) :
    Except Result (Outcome × World) → Except Result (Outcome × World) → Prop where
  | ok (o) {u v} (like : World.Like b p u v) : Answers b p (.ok (o, u)) (.ok (o, v))
  | error {r t} (eq : r.outcome = t.outcome) : Answers b p (.error r) (.error t)

private theorem settle_like (budget : Option Nat) (depth : Nat) (msg : Message) (h : World.Like base history w₁ w₂)
    {run₁ run₂ : Unit → Result} (same : Results base history (run₁ ()) (run₂ ())) :
    Answers base history (answer budget depth msg w₁ run₁) (answer budget depth msg w₂ run₂) := by
  simp only [answer, Result.settle, same.1]
  split
  · exact .ok _ h
  split
  · exact .ok _ h
  split
  · exact .error same.1
  · exact .ok _ same.2

private theorem run_like {limits : Limits} {fuel depth : Nat} {s t : World} {f g : Frame}
    (start : World.Like base history s t) (same : Frames base history f g) :
    Results base history (Frame.run limits fuel depth s f) (Frame.run limits fuel depth t g) := by
  induction fuel generalizing depth s t f g with
  | zero => exact ⟨rfl, start⟩
  | succ fuel ih =>
    cases same with
    | @mk mem data msg block dest pc stack u v like =>
      let f : Frame := ⟨⟨mem, data, u⟩, msg, block, dest, pc, stack⟩
      have steps := step_like f limits (w₂ := v) like
      rw [Frame.run, Frame.run]
      generalize step f limits = e, step { f with world := v } limits = e' at steps ⊢
      cases steps with
      | next frames => exact ih start frames
      | halt o =>
        cases o
        · exact ⟨rfl, like⟩
        · exact ⟨rfl, start⟩
        · exact ⟨rfl, start⟩
      | @call budget callee x y r₁ r₂ sent resume =>
        simp only
        let run (w : World) (_ : Unit) :=
          Frame.run limits fuel (depth + 1) w (.enter block callee w)
        have calls : Answers base history (answer budget depth callee x (run x))
            (answer budget depth callee y (run y)) :=
          settle_like budget depth callee sent (ih sent (.mk _ _ _ _ _ _ _ sent))
        generalize answer budget depth callee x (run x) = a,
          answer budget depth callee y (run y) = a' at calls ⊢
        cases calls with
        | ok o after => exact ih start (resume o _ _ after)
        | error eq => exact ⟨eq, start⟩

/-- A callee cannot distinguish representations of the same accounts or
read the log history. Even a callback appends the same events in both runs. -/
theorem answer_like {budget : Option Nat} {limits : Limits} {fuel depth : Nat} {block : Block} {msg : Message}
    {o₁ o₂ : Outcome} {a₁ a₂ : World} (same : World.Same w₁ w₂)
    (first : answer budget depth msg w₁
      (fun _ => Frame.run limits fuel (depth + 1) w₁ (.enter block msg w₁)) = .ok (o₁, a₁))
    (second : answer budget depth msg w₂
      (fun _ => Frame.run limits fuel (depth + 1) w₂ (.enter block msg w₂)) = .ok (o₂, a₂)) :
    o₁ = o₂ ∧ World.Like w₁ w₂.logs a₁ a₂ := by
  have calls := settle_like budget depth msg same.like
    (run₁ := fun _ => Frame.run limits fuel (depth + 1) w₁ (.enter block msg w₁))
    (run₂ := fun _ => Frame.run limits fuel (depth + 1) w₂ (.enter block msg w₂))
    (run_like same.like (.mk _ _ _ _ _ _ _ same.like))
  rw [first, second] at calls
  cases calls with
  | ok _ like => exact ⟨rfl, like⟩

/-- The outcome and world delivered to the parent when a child frame ends.
The proof of monotonicity below also covers empty code and depth refusal. -/
def settled (budget : Option Nat) (block : Block) (callee : Message) (depth fuel : Nat) (w : World) :=
  answer budget depth callee w fun _ =>
    Frame.run .unbounded fuel (depth + 1) w (.enter block callee w)

theorem settled_mono {budget : Option Nat} {w : World} {block : Block} {callee : Message} {depth fuel fuel' : Nat}
    {r : Outcome × World} (more : fuel ≤ fuel')
    (h : settled budget block callee depth fuel w = .ok r) :
    settled budget block callee depth fuel' w = .ok r := by
  unfold settled answer at *
  split
  · split at h <;> first | assumption | contradiction
  · rename_i shallow
    simp only [shallow, ↓reduceIte] at h
    split
    · split at h <;> first | assumption | contradiction
    · rename_i code
      simp only [code, ↓reduceIte] at h
      rw [Frame.run_mono more]
      · exact h
      · intro exhausted
        simp [Result.settle, exhausted, Outcome.exhausted, Fault.exhausts] at h

/-- The word, return buffer and world visible to a parent when its
invocation resumes. A non-invocation or an exhausted child has no reply. -/
def Effect.reply (block : Block) (depth fuel : Nat) : Effect → Option (U256 × ByteArray × World)
  | .invoke msg w resume => do
    let (o, after) ← (settled none block msg depth fuel w).toOption
    let (word, scene) := resume o after
    return (word, scene.returndata, scene.world)
  | _ => none

theorem Effect.reply_mono {block : Block} {depth fuel more : Nat} {e : Effect} {r}
    (le : fuel ≤ more) (ok : e.reply block depth fuel = some r) :
    e.reply block depth more = some r := by
  cases e with
  | next | halt => cases ok
  | invoke msg w resume =>
    cases h : settled none block msg depth fuel w with
    | error => simp only [reply, h] at ok; cases ok
    | ok pair =>
      simp only [reply, h, settled_mono le h] at ok ⊢
      exact ok

/-- Constructors see the bytes passed to them. Their continuation
preserves the parent's memory and is independent of its old reply buffer. -/
theorem create_reply {parent msg : Message} {s : Scene} {value : U256} {init : ByteArray}
    {salt : Option U256} {w : World} {resume : Outcome → World → U256 × Scene}
    {block : Block} {depth fuel : Nat} {o : Outcome} {after : World}
    (effect : Effect.create parent s value init salt = .invoke msg w resume)
    (ended : settled none block msg depth fuel w = .ok (o, after)) :
    (resume o after).2.memory = s.memory ∧
      (Effect.create parent { world := s.world } value init salt).reply block depth fuel =
        some ((resume o after).1, (resume o after).2.returndata, (resume o after).2.world) := by
  simp only [Effect.create] at effect ⊢
  generalize Creation.address _ _ _ _ = target at effect ⊢
  generalize s.world.beginCreation _ _ _ = start at effect ⊢
  cases start <;> cases effect <;>
    simp only [Effect.reply, ended, Except.toOption, bind, Option.bind, pure] <;>
    cases o with
    | failed fault => cases fault <;> exact ⟨rfl, rfl⟩
    | returned code =>
      simp only [Scene.afterCreate]
      first | exact ⟨trivial, trivial⟩ | split <;> exact ⟨rfl, rfl⟩
    | reverted => exact ⟨rfl, rfl⟩

/-- CREATE and CREATE2 determine the same address or failure word,
revert data and account changes across representations. This includes
the nonce reservation retained on a constructor revert or collision. -/
theorem create_reply_like {block : Block} {parent : Message} {depth fuel : Nat}
    {value : U256} {init : ByteArray} {salt : Option U256}
    {x y : U256} {d e : ByteArray} {u v : World} (same : World.Same w₁ w₂)
    (left : (Effect.create parent { world := w₁ } value init salt).reply block depth fuel =
      some (x, d, u))
    (right : (Effect.create parent { world := w₂ } value init salt).reply block depth fuel =
      some (y, e, v)) :
    x = y ∧ d = e ∧ World.Like w₁ w₂.logs u v := by
  have effects := Effects.create parent {} .empty value init salt same.like
  generalize Effect.create parent { world := w₁ } value init salt = a at left effects
  generalize Effect.create parent { world := w₂ } value init salt = b at right effects
  cases effects with
  | halt | next => cases left
  | @invoke msg p q r t initial resume =>
    have replies := settle_like none depth msg initial
      (run₁ := fun _ => Frame.run .unbounded fuel (depth + 1) p (.enter block msg p))
      (run₂ := fun _ => Frame.run .unbounded fuel (depth + 1) q (.enter block msg q))
      (run_like initial (.mk _ _ _ _ _ _ _ initial))
    change Answers _ _ (settled none block msg depth fuel p) (settled none block msg depth fuel q) at replies
    simp only [Effect.reply] at left right
    generalize settled none block msg depth fuel p = first at left replies
    generalize settled none block msg depth fuel q = second at right replies
    cases replies with
    | error => cases left
    | @ok o s z like =>
      change some ((r o s).1, (r o s).2.returndata, (r o s).2.world) = _ at left
      change some ((t o z).1, (t o z).2.returndata, (t o z).2.world) = _ at right
      have resumes := resume o _ _ like
      generalize r o s = one at left resumes
      generalize t o z = two at right resumes
      cases resumes
      cases left
      cases right
      exact ⟨rfl, rfl, by assumption⟩

end Omegyu.Evm
