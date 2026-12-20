import Omegyu.Lang.World
import Omegyu.Logic.Bytes
import Omegyu.Logic.Policy

/-!
# A call on the wire is a call through a signature

`Contract.call` reads the bytes of a call: it selects a method by their first
four bytes and reads the arguments from the words after them.
`Contract.answer`, what a `Chain` runs, takes a signature and the words of
the arguments, and selects the method with the signature's name and
parameter types.  `Contract.call_answer`: sent the signature's selector and
the words as bytes, as `Check.calldata` builds them, a contract does what it
does through the signature, and returns the same words as bytes.
`Contract.call_empty`: no bytes are ether sent alone; `Contract.call_respond`
also covers raw requests whose bytes pass through unchanged.

The theorem has two premises about the contract and the signature, and is
false without either:

* Every method whose selector is the signature's is reached by it.
  Selectors are four bytes of a hash and collide: `burn(uint256)` and
  `collate_propagate_storage(bytes16)` are both `0x42966c68`, so a contract
  with a `burn` runs it on the wire for a call of the other, which `answer`
  refuses.  The premise covers every method, also those after the first the
  signature reaches, which do not matter, so that `decide +kernel` proves
  it of a concrete contract, hashing in the kernel; `route_selector` is
  what the proof takes from it.
* A view signature reaches a view: through it, `answer` refuses a method
  that is not one, which the wire runs.

Nothing is assumed of the arguments: the bytes after the selector are
whole words, as many as the arguments, and both sides decode those by
`Values.decode`.

Mutations rejected by the proofs, including a change to `Request.data`
in an isolated copy of this file.

| Change | Rejected by |
|---|---|
| Reverse raw calldata on the wire | `call_respond` |
| `Contract.call` reads the arguments from offset 0 | `call_answer` |
| `Contract.route` takes the last method with the selector | `route_selector` |
| `selectorBytes` takes the first four bytes of the word | `ofBytes_selectorBytes` |
-/

namespace Omegyu

private theorem foldl_append_toBytes (ws : List U256) (acc : ByteArray) :
    (ws.foldl (fun out w => out ++ w.toBytes) acc).data.toList =
      acc.data.toList ++ Bytes.unpack ws := by
  induction ws generalizing acc with
  | nil => simp [Bytes.unpack]
  | cons w ws ih => simp [ih, Bytes.unpack, U256.toList_toBytes]

/-- The bytes of some words, as a list. -/
theorem toList_wordBytes (ws : List U256) : (wordBytes ws).data.toList = Bytes.unpack ws := by
  simp [wordBytes, foldl_append_toBytes]

/-- The bytes of some words are 32 for each. -/
theorem size_wordBytes (ws : List U256) : (wordBytes ws).size = 32 * ws.length := by
  rw [← Bytes.length_unpack, ← toList_wordBytes]
  exact Array.length_toList.symm

private theorem foldl_push {α : Type} (f : α → UInt8) (l : List α) (b : ByteArray) :
    (l.foldl (fun acc i => acc.push (f i)) b).data.toList = b.data.toList ++ l.map f := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [ih]

/-- The bytes a slice reads, zero beyond the end. -/
theorem toList_slicePadded (b : ByteArray) (start n : Nat) :
    (ByteArray.slicePadded b start n).data.toList =
      (List.range n).map fun i => b.data.toList.getD (start + i) 0 := by
  unfold ByteArray.slicePadded
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind]
  change (List.foldl _ _ _ : ByteArray).data.toList = _
  rw [foldl_push]
  simp only [Std.Legacy.Range.size, ← List.range_eq_range']
  have empty : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl
  simp only [empty, List.nil_append, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  congr 1
  funext i
  split
  · next h =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [Array.length_toList])]
    simp [ByteArray.getElem_eq_getElem_data]
  · next h =>
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [Array.length_toList]; exact Nat.le_of_not_lt h)]
    rfl

/-- The word read at an offset is the word of the bytes from there. -/
theorem ofBytes_slicePadded (b : ByteArray) (start : Nat) :
    U256.ofBytes (ByteArray.slicePadded b start 32) =
      Bytes.toWord (b.data.toList.drop start) := by
  rw [U256.ofBytes_eq, toList_slicePadded, Bytes.toWord]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Words after some bytes are read back from their offset. -/
theorem bytesWords_append (pre : ByteArray) (ws : List U256) :
    bytesWords (pre ++ wordBytes ws) pre.size ws.length = ws := by
  apply List.ext_getElem (by simp [bytesWords])
  intro i hi hi'
  have tail : (ws.drop i) = ws[i] :: ws.drop (i + 1) := List.drop_eq_getElem_cons hi'
  simp only [bytesWords, List.getElem_map, List.getElem_range, ofBytes_slicePadded,
    ByteArray.data_append, Array.toList_append, toList_wordBytes]
  rw [show pre.size = pre.data.toList.length from Array.length_toList.symm, List.drop_append,
    List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    Bytes.drop_unpack, tail, Bytes.unpack, List.flatMap_cons, Bytes.toWord_ofWord_append]

/-- A word below `2 ^ 32` is read back from its last four bytes. -/
theorem U256.ofBytes_extract_toBytes (w : U256) (fits : w.toNat < 2 ^ 32) :
    U256.ofBytes (w.toBytes.extract 28 32) = w := by
  rw [U256.ofBytes_eq, ByteArray.data_extract, Array.toList_extract, U256.toList_toBytes]
  have last : (Bytes.ofWord w).extract 28 32 = [28, 29, 30, 31].map (Bytes.ofWordAt w) := rfl
  rw [last]
  apply BitVec.eq_of_toNat_eq
  simp [Bytes.toNat, Bytes.ofWordAt]
  omega

/-- A selector fits in four bytes. -/
theorem selector_lt (name : String) (params : List Ty) :
    (selector name params).toNat < 2 ^ 32 := by
  simp only [selector, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (signatureHash name params).isLt
  omega

/-- The four bytes of a selector are read back as the selector. -/
theorem ofBytes_selectorBytes (name : String) (params : List Ty) :
    U256.ofBytes (selectorBytes name params) = selector name params := by
  rw [selectorBytes, U256.ofBytes_extract_toBytes _ (selector_lt name params)]

/-- A selector is four bytes. -/
theorem size_selectorBytes (name : String) (params : List Ty) :
    (selectorBytes name params).size = 4 := by
  simp [selectorBytes, ByteArray.size_extract, U256.size_toBytes]

namespace Contract

private theorem find?_congr {α : Type _} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, agree => by
    rw [List.find?_cons, List.find?_cons, agree x List.mem_cons_self,
      find?_congr fun y hy => agree y (List.mem_cons_of_mem _ hy)]

/-- A signature's selector routes to the method the signature reaches, when
every method with that selector is reached by it. -/
theorem route_selector (C : Contract) (sig : Sig)
    (distinct : ∀ m ∈ C.methods, m.selector = selector sig.name sig.params → sig.reaches m) :
    C.route (selector sig.name sig.params) = C.methods.find? sig.reaches := by
  unfold route
  apply find?_congr
  intro m mem
  by_cases reached : sig.reaches m
  · have same : m.name = sig.name ∧ m.params = sig.params := by
      simpa [Sig.reaches] using reached
    simp [Method.selector, same.1, same.2, reached]
  · have apart : m.selector ≠ selector sig.name sig.params :=
      fun same => reached (distinct m mem same)
    simp [apart, reached]

/-- Sent the bytes of a signature's selector and of the words of the
arguments, a contract does what it does with a call through the signature,
the words it returns sent as bytes. -/
theorem call_answer (C : Contract) (sig : Sig) (args : List U256) (ctx : Context) (s : State)
    (distinct : ∀ m ∈ C.methods, m.selector = selector sig.name sig.params → sig.reaches m)
    (view : ∀ m ∈ C.methods.find? sig.reaches, sig.view → m.mutability = .view)
    (static : Bool := false) :
    C.call ctx (selectorBytes sig.name sig.params ++ wordBytes args) s static =
      (C.answer sig args ctx s static).map fun (out, s') => (wordBytes out, s') := by
  have size : (selectorBytes sig.name sig.params ++ wordBytes args).size =
      4 + 32 * args.length := by
    rw [ByteArray.size_append, size_selectorBytes, size_wordBytes]
  have head : U256.ofBytes ((selectorBytes sig.name sig.params ++ wordBytes args).extract 0 4) =
      selector sig.name sig.params := by
    rw [ByteArray.extract_append_eq_left (size_selectorBytes _ _).symm, ofBytes_selectorBytes]
  have read : ∀ τs, Values.read τs (selectorBytes sig.name sig.params ++ wordBytes args) 4 =
      Values.decode τs args := by
    intro τs
    have words := bytesWords_append (selectorBytes sig.name sig.params) args
    rw [size_selectorBytes] at words
    rw [Values.read, ite_eq_right (by omega), size,
      show (4 + 32 * args.length - 4) / 32 = args.length by omega, words]
  have nonempty : ¬4 + 32 * args.length = 0 := by omega
  have long : ¬4 + 32 * args.length < 4 := by omega
  simp only [Contract.call, Contract.dispatch, Contract.answer, Request.data, size, head,
    route_selector C sig distinct, read, nonempty, long, ↓reduceIte]
  cases found : C.methods.find? sig.reaches with
  | none => rfl
  | some m =>
    have readable : (sig.view && decide (m.mutability ≠ .view)) = false := by
      cases asked : sig.view
      · rfl
      · simp [view m found asked]
    simp only [readable]
    by_cases paid : (!m.payable && decide (ctx.callvalue ≠ 0)) = true
    · simp only [paid, ↓reduceIte]
      rfl
    · simp only [paid, ↓reduceIte, Bool.false_eq_true]
      cases Values.decode m.params args with
      | none => rfl
      | some values =>
        dsimp only
        cases m.call values {ctx with input := selectorBytes sig.name sig.params ++ wordBytes args} s static with
        | ok r => rfl
        | error f => rfl

/-- A call without data is ether sent alone. -/
theorem call_empty (C : Contract) (ctx : Context) (s : State) (static : Bool := false) :
    C.call ctx .empty s static = (C.accept ctx s static).map fun s' => (.empty, s') := by
  simp only [Contract.call, Contract.dispatch, ByteArray.size_empty, ↓reduceIte]
  cases C.accept ctx s static <;> rfl

/-- Check the installed dispatch table before treating a child as a view.
Unknown selectors and short inputs are safe because they revert before
entering a handler. A receiver has no read-only declaration. -/
def staticEntry (C : Contract) (data : ByteArray) : Bool :=
  if data.size = 0 then C.receive.isNone
  else if data.size < 4 then true
  else match C.route (U256.ofBytes (data.extract 0 4)) with
    | none => true
    | some m => decide (m.mutability = .view)

/-- A statically admissible selector has the same response in either
execution mode. This includes decoding failures and unknown selectors.
Accepting payable methods in place of views broke the proof. -/
theorem call_static (C : Contract) (ctx : Context) (data : ByteArray) (s : State)
    (static : Bool) (safe : static → C.staticEntry data) :
    C.call ctx data s static = C.call ctx data s false := by
  cases static
  · rfl
  have h := safe rfl
  unfold staticEntry at h
  by_cases empty : data.size = 0
  · simp only [empty, ↓reduceIte, Option.isNone_iff_eq_none] at h
    simp only [call, dispatch, empty, ↓reduceIte, accept, h]
  by_cases short : data.size < 4
  · simp only [call, dispatch, empty, short, ↓reduceIte]
    rfl
  simp only [empty, short, ↓reduceIte] at h
  cases found : C.route (U256.ofBytes (data.extract 0 4)) with
  | none => simp only [call, dispatch, empty, short, ↓reduceIte, found]
  | some m =>
    rw [found] at h
    have view : m.mutability = .view := of_decide_eq_true h
    have same (args : Values m.params) (c : Context) :
        m.call args c s true = m.call args c s false :=
      ((m.reads view).apply args).indexed.static_eq c s
    simp only [call, dispatch, empty, short, ↓reduceIte, found, same]

/-- A successful static call to a checked selector leaves the whole source
state intact. The caller needs no additional assumption about the reply.
The proof rejected a postcondition that credited one extra wei. -/
theorem static_state (C : Contract) (ctx : Context) (data : ByteArray) (s : State)
    (safe : C.staticEntry data) (out : ByteArray) (post : State)
    (ran : C.call ctx data s true = .ok (out, post)) : post = s := by
  rw [C.call_static ctx data s true (fun _ => safe)] at ran
  unfold staticEntry at safe
  by_cases empty : data.size = 0
  · simp only [empty, ↓reduceIte, Option.isNone_iff_eq_none] at safe
    simp [call, dispatch, empty, accept, safe, Except.map, bind, Except.bind] at ran
  by_cases short : data.size < 4
  · simp [call, dispatch, empty, short, Except.map, bind, Except.bind] at ran
  simp only [empty, short, ↓reduceIte] at safe
  cases found : C.route (U256.ofBytes (data.extract 0 4)) with
  | none => simp [call, dispatch, empty, short, found, Except.map] at ran
  | some m =>
    rw [found] at safe
    have view : m.mutability = .view := of_decide_eq_true safe
    simp only [call, dispatch, empty, short, ↓reduceIte, found] at ran
    split at ran
    · cases ran
    split at ran
    next args _ =>
      cases result : m.call args {ctx with input := data} s with
      | error =>
        rw [result] at ran
        cases ran
      | ok pair =>
        rw [result] at ran
        cases ran
        exact m.view_state view result
    · cases ran

end Contract

/-- On the wire a contract does what it does with a request, its words
returned as bytes, when every call through a signature meets the premises
of `call_answer`. -/
theorem Contract.call_respond (C : Contract) (request : Request) (ctx : Context) (s : State)
    (wired : ∀ sig args, request = .method sig args →
      (∀ m ∈ C.methods, m.selector = selector sig.name sig.params → sig.reaches m) ∧
        ∀ m ∈ C.methods.find? sig.reaches, sig.view → m.mutability = .view)
    (static : Bool := false) :
    C.call ctx request.data s static =
      (C.respond static .plain request ctx s).map fun (out, s') => (wordBytes out, s') := by
  cases request with
  | method sig args =>
    obtain ⟨distinct, view⟩ := wired sig args rfl
    exact C.call_answer sig args ctx s distinct view static
  | raw _ => rfl
  | ether =>
    rw [Request.data, C.call_empty ctx s static, Contract.respond]
    cases C.accept ctx s static <;> rfl

end Omegyu
