import Omegyu.Evm.Law.Creation

/-!
# Installed code survives execution

A nonzero nonce protects even an empty image while a constructor runs.
Once code is present it protects its own address. This holds through
callbacks, delegation and creation, independently of the code executed.

Mutation checks on isolated definitions, with passing controls

| Change | Rejected at |
|---|---|
| Clear code on a storage write | `sstore` |
| Ignore existing code in the creation collision check | `start` |
| Clear the executing account's code on return or when resuming a child | `run` |
-/

namespace Omegyu.Evm

/-- An occupied address with these exact bytes. -/
structure World.CodeAt (w : World) (a : Address) (image : ByteArray) : Prop where
  code : (w.account a).code = image
  occupied : (w.account a).nonce ≠ 0 ∨ (w.account a).code.size ≠ 0

namespace World.CodeAt

variable {a : Address} {image : ByteArray} {w : World}

private theorem insert (h : w.CodeAt a image) (b : Address) (acct : Account)
    (same : acct.code = (w.account b).code) (nonce : acct.nonce = (w.account b).nonce) :
    World.CodeAt { w with accounts := w.accounts.insert b acct } a image := by
  constructor <;> rw [account_insert] <;> split
  · subst b; exact same.trans h.code
  · exact h.code
  · subst b; rw [nonce, same]; exact h.occupied
  · exact h.occupied

theorem credit (h : w.CodeAt a image) (b : Address) (v : U256) :
    (w.credit b v).CodeAt a image :=
  h.insert b _ rfl rfl

private theorem sameAccounts (h : w.CodeAt a image) {u : World} (_eq : u.accounts = w.accounts) :
    u.CodeAt a image := by
  constructor
  · simpa only [account, _eq] using h.code
  · simpa only [account, _eq] using h.occupied

private theorem sstore (h : w.CodeAt a image) (b : Address) (k v : U256) :
    (w.sstore b k v).CodeAt a image :=
  h.insert b _ rfl rfl

private theorem transfer (h : w.CodeAt a image) {b c : Address} {v : U256} {paid : World}
    (sent : w.transfer b c v = some paid) : paid.CodeAt a image := by
  simp only [World.transfer] at sent
  split at sent
  · cases sent
  cases sent
  exact (h.insert b { w.account b with balance := (w.account b).balance - v } rfl rfl).credit c v

private theorem bump (h : w.CodeAt a image) {b : Address} (room : (w.account b).nonce ≠ -1) :
    (w.bump b room).CodeAt a image := by
  have inc := bump_nonce room
  by_cases same : b = a
  · subst b
    refine ⟨?_, .inl ?_⟩
    · simpa only [World.bump, account_insert, ↓reduceIte] using h.code
    · intro zero
      rw [zero] at inc
      change 0 = _ at inc
      omega
  constructor <;> simp only [World.bump, account_insert, same, ↓reduceIte]
  · exact h.code
  · exact h.occupied

private theorem elsewhere (h : w.CodeAt a image) {b : Address} (other : b ≠ a)
    (acct : Account) : World.CodeAt { w with accounts := w.accounts.insert b acct } a image := by
  constructor <;> rw [account_insert, ite_eq_right other]
  · exact h.code
  · exact h.occupied

private theorem start (h : w.CodeAt a image) (creator target : Address) (value : U256) :
    match w.beginCreation creator target value with
    | .refused rollback => rollback.CodeAt a image
    | .enter rollback initial =>
      rollback.CodeAt a image ∧ initial.CodeAt a image ∧ target ≠ a := by
  by_cases full : (w.account creator).nonce = -1
  · rw [beginCreation_full full]; exact h
  have room := full
  simp only [World.beginCreation, dite_eq_right full]
  cases sent : (w.bump creator room).transfer creator target value
  · exact h
  rename_i paid
  by_cases taken : (w.account target).nonce ≠ 0 ∨ (w.account target).code.size ≠ 0
  · simp only [taken, ↓reduceIte]; exact h.bump room
  have free := taken
  simp only [free, ↓reduceIte]
  have other : target ≠ a := by rintro rfl; exact free h.occupied
  exact ⟨h.bump room, ((h.bump room).transfer sent).elsewhere other _, other⟩

private inductive Preserves : Effect → Prop where
  | halt (out) : Preserves (.halt out)
  | next (xs) {s} (same : s.world.CodeAt a image) : Preserves (.next xs s)
  | invoke (msg) {child resume} (initial : child.CodeAt a image)
      (kept : ∀ o w, w.CodeAt a image → (resume o w).2.world.CodeAt a image) :
      Preserves (.invoke msg child resume)

private theorem call {s : Scene} (h : s.world.CodeAt a image) (msg : Message)
    {child : World} (sent : child.CodeAt a image) (off size : Nat) :
    Preserves (a := a) (image := image) (.call msg child s off size) := by
  refine .invoke _ sent fun o w after => ?_
  cases o <;> simp only [Scene.afterCall, Scene.resumed] <;> assumption

private theorem create {s : Scene} (h : s.world.CodeAt a image) (msg : Message)
    (value : U256) (init : ByteArray) (salt : Option U256) :
    Preserves (a := a) (image := image) (.create msg s value init salt) := by
  simp only [Effect.create]
  generalize Creation.address _ _ _ _ = target
  have begun := h.start msg.self target value
  generalize s.world.beginCreation _ _ _ = st at begun ⊢
  cases st with
  | refused rollback =>
    change rollback.CodeAt a image at begun
    refine .invoke _ h fun o w after => ?_
    cases o with
    | failed fault => cases fault <;> simp only [Scene.afterCreate] <;> assumption
    | _ => simp only [Scene.afterCreate]; assumption
  | enter rollback initial =>
    obtain ⟨back, entered, other⟩ := begun
    refine .invoke _ entered fun o w after => ?_
    cases o with
    | failed fault => cases fault <;> simp only [Scene.afterCreate] <;> assumption
    | reverted => simp only [Scene.afterCreate]; assumption
    | returned code =>
      simp only [Scene.afterCreate]
      split
      · exact back
      · exact after.elsewhere other _

private theorem perform {ranges : List (Nat × Nat)} {e : Unit → Effect} {limits : Limits}
    (kept : Preserves (a := a) (image := image) (e ())) :
    Preserves (a := a) (image := image) (limits.perform (.reach ranges e)) := by
  simp only [Limits.perform]
  split
  · exact kept
  · exact .halt _

private theorem plan (op : Op) (msg : Message) (block : Block) (s : Scene)
    (args : List U256) (limits : Limits) (h : s.world.CodeAt a image) :
    Preserves (a := a) (image := image) (limits.perform (op.plan msg block s args)) := by
  cases op <;> dsimp only [Op.plan]
  all_goals try split
  all_goals
    first
    | apply perform
    | exact .halt _
    | split <;> first
      | apply perform
      | exact .halt _
      | split <;> first | apply perform | exact .halt _
  all_goals
    first
    | with_reducible exact .next _ h
    | with_reducible exact .halt _
    | with_reducible apply create <;> exact h
    | with_reducible apply call <;> exact h
    | with_reducible refine .next _ ?_
      first
      | with_reducible exact h.sstore _ _ _
      | apply sameAccounts h; rfl
    | split <;> first
      | with_reducible refine .next _ ?_
        try dsimp only [Scene.resumed]
        exact h
      | rename_i sent
        with_reducible apply call
        · dsimp only; exact h
        · first | exact h | exact h.transfer sent

private inductive Keeps : Step → Prop where
  | halt (o) : Keeps (.halt o)
  | next {f : Frame} (h : f.world.CodeAt a image) : Keeps (.next f)
  | call {sub : Subcall} (initial : sub.world.CodeAt a image)
      (kept : ∀ o w, w.CodeAt a image → (sub.resume o w).world.CodeAt a image) :
      Keeps (.call sub)

private theorem operate (f : Frame) (op : Op) (limits : Limits) (h : f.world.CodeAt a image) :
    Keeps (a := a) (image := image) (f.operate limits op) := by
  simp only [Frame.operate]
  split
  · exact .halt _
  rename_i args rest _
  have effects := plan op f.msg f.block f.toScene args limits h
  generalize limits.perform (op.plan _ _ f.toScene _) = effect at effects ⊢
  cases effects with
  | halt => exact .halt _
  | next _ kept =>
    simp only [Frame.advance]
    split
    · exact .halt _
    · exact .next kept
  | invoke _ initial kept =>
    exact .call initial kept

private theorem step_keeps (f : Frame) (limits : Limits) (h : f.world.CodeAt a image) :
    Keeps (a := a) (image := image) (step f limits) := by
  simp only [step, Frame.advance]
  split <;> repeat' first
    | exact .halt _
    | exact .next h
    | exact operate f _ limits h
    | split

private theorem answer_keeps {budget : Option Nat} {msg : Message} {depth : Nat} {callee : Unit → Result}
    (initial : w.CodeAt a image) (child : (callee ()).world.CodeAt a image) :
    match answer budget depth msg w callee with
    | .error _ => True
    | .ok (_, after) => after.CodeAt a image := by
  simp only [answer, Result.settle]
  split
  · trivial
  rename_i o after eq
  split at eq
  · cases eq; exact initial
  split at eq
  · cases eq; exact initial
  split at eq
  · cases eq
  · cases eq; exact child

private theorem run {limits : Limits} {fuel depth : Nat} {f : Frame}
    (start : w.CodeAt a image) (current : f.world.CodeAt a image) :
    (Frame.run limits fuel depth w f).world.CodeAt a image := by
  induction fuel generalizing depth w f with
  | zero => exact start
  | succ fuel ih =>
    have kept := step_keeps f limits current
    rw [Frame.run]
    generalize step f limits = action at kept ⊢
    cases kept with
    | next same => exact ih start same
    | halt o =>
      cases o
      · exact current
      · exact start
      · exact start
    | @call sub initial resume =>
      simp only
      let callee (_ : Unit) :=
        Frame.run limits fuel (depth + 1) sub.world (.enter f.block sub.msg sub.world)
      have child : (callee ()).world.CodeAt a image :=
        ih initial (f := .enter f.block sub.msg sub.world) initial
      have supplied := answer_keeps (budget := sub.budget) (msg := sub.msg) (depth := depth) (callee := callee) initial child
      generalize answer sub.budget depth sub.msg sub.world callee = reply at supplied ⊢
      cases reply with
      | error => exact start
      | ok pair =>
        obtain ⟨o, after⟩ := pair
        exact ih start (resume o after supplied)

/-- Any execution preserves every already occupied account's code, including
when it calls other accounts or attempts to create a contract there. -/
theorem execute (h : w.CodeAt a image) (fuel : Nat) (block : Block) (msg : Message)
    (limits : Limits := .machine) :
    (Evm.execute fuel block msg w limits).world.CodeAt a image := by
  unfold Evm.execute
  split
  · exact h
  · exact run h h

end World.CodeAt
end Omegyu.Evm
