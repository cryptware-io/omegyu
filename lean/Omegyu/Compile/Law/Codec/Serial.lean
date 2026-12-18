import Omegyu.Compile.Law.Codec.SerialLoop

/-!
# Serialization of an arbitrary DSL type

Mapping keys include byte lengths and array counts at every nesting
depth. Event topics omit both. The same traversal handles each format.

The isolated traversal and proofs checked unchanged. Each mutation below
left a well-typed writer and broke the indicated proof.

| Change | Rejected by |
|---|---|
| Write zero for the tag | `serial_sum` |
| Consume an extra leaf per fixed-array element | `serialEach_law` |
| Reuse the first component's leaves for the rest | `serials_cons` |
| Copy from the length word in an indexed byte string | `text_serial` |
| Swap the sources for arrays of static elements | `serial_array` |
| Continue at the old cursor in a dynamic loop | `serial_array` |
| Write a zero count for a dynamic array key | `serial_array` |
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

variable {counted : Bool} {a : Ty}

/-- The header writer for an array with dynamically sized elements. -/
def serialElements (counted : Bool) (a : Ty) : HeaderWriter := fun p to n use =>
  (fun values => if counted then Ir.Code.mstore to n values else values) <$>
    repeated n [if counted then plus to 32 else to]
      (fun i state continue_ => do
        let cursor ← oneWord "a cursor" state
        loadAt (itemAt p i a.size) a.size fun ws =>
          serial counted a ws cursor fun next => continue_ [next])
      fun state => do use (← oneWord "a cursor" state)

theorem array_dynamic_serial (ih : SerialLaw counted a) (xs : List a.denote) :
    HeaderLaw (serialElements counted a) (ArrayAt a xs) xs.length
      (if counted then (Ty.array a).encode xs else (Ty.array a).inPlace xs) := by
  intro c post p to n P B lo use g pre stable rp dest _ eval cont
  unfold serialElements
  rw [← bind_pure_comp]
  cases counted
  · refine Sat.bind ((serial_loop ih xs p to n P B lo use g pre stable rp ?_ cont).mono
      fun _ _ d => Sat.pure' d)
    intro s m hp
    obtain ⟨ptr, pos, len, arr, clear, _, _, above, fits⟩ := eval s m hp
    exact ⟨⟨ptr, arr, clear, above, fits⟩, pos, len⟩
  · let tag := BitVec.ofNat 256 xs.length
    let started := Serialized c pre B [tag] (plus to 32)
    have st : Stable g.nextVar started := Serialized.stable stable (Reads.plus dest _)
    refine Sat.bind ((serial_loop ih xs p (plus to 32) n P (B + 32) lo use g started st rp
      ?_ (fun stop g₁ le r => (cont stop g₁ le r).mono fun _ _ d =>
        d.weaken fun _ _ done => Serialized.append (x := [tag]) done)).mono
      fun _ _ d => Sat.pure' ?_)
    · rintro s m₁ ⟨m, hp, w, _, pos⟩
      obtain ⟨ptr, _, len, arr, clear, _, _, above, fits⟩ := eval s m hp
      have heap : m₁.heap = m.heap := by rw [w.rest]
      refine ⟨⟨ptr, arr.wrote w (fun i h => Nat.le_trans above h.1), clear, by omega, ?_⟩,
        pos, len⟩
      change B + 32 * (tag :: xs.flatMap (serialWords true a)).length < 2 ^ 256 at fits
      rw [List.length_cons] at fits
      omega
    · intro s m hp
      obtain ⟨_, pos, len, _, clear, low, _, above, fits⟩ := eval s m hp
      have free : ∀ cell, c.cells = some cell → cell.hi ≤ B :=
        fun cell hc => by have := clear cell hc; omega
      simp only [↓reduceIte, Ir.Code.run, pos, toNat_ofNat_lt (show B < 2 ^ 256 by omega),
        hit_above free, Bool.false_eq_true, len]
      refine d s _ ⟨m, hp, Wrote.storeWord m B tag, wordsAt_storeWord _ _ _, ?_⟩
      rw [eval_plus, pos, ← BitVec.ofNat_add]
      rfl

theorem serial_array (ih : SerialLaw counted a) : SerialLaw counted (.array a) := by
  intro xs
  have lift (write : HeaderWriter) (law : HeaderLaw write (ArrayAt a xs) xs.length
      (if counted then (Ty.array a).encode xs else (Ty.array a).inPlace xs)) :=
    header_writes "an array" (fun _ _ _ _ h => ⟨h.1, h.header⟩) law
  cases dyn : a.dynamic
  · have h := lift _ (array_static_serial dyn counted xs)
    have eq : serial counted (.array a) = (fun ws to use => do
        let p ← oneWord "an array" ws
        named p fun p => named to fun to => do
          let count ← freshVar
          let n : Ir.Expr := .var count
          let written ← named (plus (times n (32 * a.size)) (if counted then 32 else 0))
            fun size => do
              return .mcopy to (if counted then p else plus p 32) size
                (← named (.bin .add to size) use)
          return .mload count p written) := by
      funext ws to use
      simp only [serial, dyn, Bool.false_eq_true, ↓reduceIte]
    rw [eq]
    exact h
  · have h := lift _ (array_dynamic_serial ih xs)
    have eq : serial counted (.array a) = (fun ws to use => do
        let p ← oneWord "an array" ws
        named p fun p => named to fun to => do
          let count ← freshVar
          let written ← serialElements counted a p to (.var count) use
          return .mload count p written) := by
      funext ws to use
      simp only [serial, dyn, ↓reduceIte, serialElements]
    rw [eq]
    exact h

mutual
theorem serialLaw (counted : Bool) : (τ : Ty) → SerialLaw counted τ
  | .tuple τs _ => fun xs => serialsLaw counted τs xs
  | .sum τs _ _ => serial_sum (serialsLaw counted τs)
  | .vector a _ _ => serial_vector (serialLaw counted a)
  | .array a => serial_array (serialLaw counted a)
  | .bytes | .string => text_serial counted
  | .uint _ | .int _ | .address | .bool | .fixed _ | .wide _ => by
    intro x
    simp only [Ty.inPlace, ite_self]
    exact Writes.raw _

theorem serialsLaw (counted : Bool) : (τs : List Ty) → SerialsLaw counted τs
  | [] => serials_nil
  | a :: τs => serials_cons (serialLaw counted a) (serialsLaw counted τs)
end

end Omegyu.Compile.Codec
