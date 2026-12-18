import Omegyu.Data.Rlp

/-!
# RLP laws

An arbitrary suffix is untouched by reading a header. Each list header
strictly reduces the available payload length. Thus the input length
suffices for every nesting depth, with no external recursion assumption.

Mutation checks, each applied separately and reverted:
* Incrementing every emitted digit broke `number_digits`.
* Ending short form at 54 bytes broke `frame_iff`.
* Excluding 0x7f from direct decoding broke `frame_bounds`.
* Halving the scan bound broke `decode_encode`.
* Reversing sibling order broke `payload_iff` and `scan_payload`.
-/

namespace Omegyu.Rlp

theorem number_digits (n : Nat) : number (digits n) = n := by
  induction n using digits.induct with
  | case1 => simp_all [digits, number]
  | case2 n nz ih =>
    rw [digits, dite_eq_right nz]
    simp only [number, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    simp at *
    omega

theorem digits_length (n w : Nat) : (digits n).length ≤ w ↔ n < 256 ^ w := by
  induction w generalizing n with
  | zero =>
    rw [digits]
    split <;> simp_all
  | succ w ih =>
    rw [digits, Nat.pow_succ]
    split
    · subst n
      simp [Nat.pow_pos]
    · simp only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right, ih]
      omega

theorem asNat_iff (x : Rlp) (n : Nat) : asNat? x = some n ↔ x = uint n := by
  cases x with
  | list => simp [asNat?, uint]
  | bytes bs =>
    simp only [asNat?, beq_iff_eq, uint, bytes.injEq]
    split
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact Eq.symm (by assumption)
      · intro h
        rw [h, number_digits]
    · constructor
      · simp
      · intro h
        subst bs
        simp_all [number_digits]

/-- Wire grammar for one RLP item. Long lengths encode the byte count
of the payload as an unsigned integer, in one to eight bytes. -/
inductive Framed : Kind → Bytes → Bytes → Prop
  | direct (b : UInt8) (low : b.toNat < 128) : Framed .string [b] [b]
  | short (k : Kind) (body : Bytes) (size : body.length < 56)
      (prefixed : ∀ b : UInt8, k = .string → body = [b] → 128 ≤ b.toNat) :
      Framed k body (UInt8.ofNat (k.base + body.length) :: body)
  | long (k : Kind) (body width : Bytes) (size : 56 ≤ body.length)
      (len : asNat? (.bytes width) = some body.length) (fits : width.length ≤ 8) :
      Framed k body (UInt8.ofNat (k.base + 55 + width.length) :: (width ++ body))

theorem frame_iff (k : Kind) (body wire : Bytes) :
    frame k body = some wire ↔ Framed k body wire := by
  constructor
  · unfold frame
    split
    · rename_i one
      cases k with
      | sequence => simp [single] at one
      | string =>
        match body with
        | [] | _ :: _ :: _ => simp [single] at one
        | [b] =>
          simp [single] at one
          rintro ⟨⟩
          exact .direct b one
    · rename_i other
      split
      · rename_i short
        rintro ⟨⟩
        refine .short k body (by omega) ?_
        rintro b rfl rfl
        simp [single] at other
        exact other
      · split
        · rename_i long fits
          rintro ⟨⟩
          exact .long k body _ (by omega) ((asNat_iff _ _).mpr rfl) ((digits_length _ 8).mpr fits)
        · simp
  · intro h
    cases h with
    | direct b low => simp [frame, single, low]
    | short k body size prefixed =>
      have other : ¬single k body := by
        cases k with
        | sequence => simp [single]
        | string =>
          match body with
          | [] | _ :: _ :: _ => simp [single]
          | [b] => simpa [single] using prefixed b rfl rfl
      simp [frame, other, show body.length ≤ 55 by omega]
    | long k body width size len fits =>
      have other : ¬single k body := by
        match body with
        | [] | [_] => simp at size
        | _ :: _ :: _ => cases k <;> simp [single]
      have hw := (asNat_iff _ _).mp len
      change Rlp.bytes width = .bytes (digits body.length) at hw
      cases Rlp.bytes.inj hw
      have small : body.length < 2 ^ 64 := (digits_length _ 8).mp fits
      simp [frame, other, show ¬body.length ≤ 55 by omega, small]

private theorem readTag (k : Kind) (d : Nat) (hd : d < 64) :
    let tag := UInt8.ofNat (k.base + d)
    128 ≤ tag.toNat ∧ (if tag.toNat < 192 then Kind.string else .sequence) = k ∧
      tag.toNat - k.base = d := by
  cases k <;> simp [Kind.base] <;> omega

theorem frame_bounds (k : Kind) (body wire suffix : Bytes) (h : frame k body = some wire) :
    ∃ tag tail, wire = tag :: tail ∧ bounds tag (tail ++ suffix) = (k, body.length, body ++ suffix) ∧
      (k = .sequence → body.length < wire.length) := by
  unfold frame at h
  split at h
  · rename_i one
    cases k with
    | sequence => simp [single] at one
    | string =>
      match body with
      | [] | _ :: _ :: _ => simp [single] at one
      | [b] =>
        simp [single] at one
        obtain rfl := Option.some.inj h
        exact ⟨b, [], rfl, by simp [bounds, one], by simp⟩
  split at h
  · rename_i short
    obtain rfl := Option.some.inj h
    obtain ⟨lo, kind, len⟩ := readTag k body.length (by omega)
    refine ⟨_, _, rfl, ?_, by simp⟩
    simp only [bounds, ite_eq_right (Nat.not_lt.mpr lo), kind, len, ite_eq_left short]
  split at h
  · rename_i long valid
    obtain rfl := Option.some.inj h
    have le : (digits body.length).length ≤ 8 :=
      (digits_length _ 8).mpr (by exact valid)
    have pos : 0 < (digits body.length).length := by
      have := digits_length body.length 0
      simp only [Nat.pow_zero] at this
      omega
    obtain ⟨lo, kind, len⟩ := readTag k (55 + (digits body.length).length) (by omega)
    refine ⟨_, _, rfl, ?_, by simp; omega⟩
    rw [Nat.add_assoc k.base]
    simp only [bounds, ite_eq_right (Nat.not_lt.mpr lo), kind, len,
      ite_eq_right (show ¬55 + (digits body.length).length ≤ 55 by omega)]
    simp [List.append_assoc, number_digits]
  contradiction

private theorem encode_frame {x : Rlp} {wire : Bytes} (ok : encode x = some wire) :
    ∃ k body, frame k body = some wire ∧
      (match k with
       | .string => x = .bytes body
       | .sequence => ∃ xs, x = .list xs ∧ payload xs = some body) := by
  cases x with
  | bytes bs => exact ⟨.string, bs, ok, rfl⟩
  | list xs =>
    simp only [encode, Option.bind_eq_some_iff] at ok
    obtain ⟨body, inside, ok⟩ := ok
    exact ⟨.sequence, body, ok, xs, rfl, inside⟩

theorem scan_payload {xs : List Rlp} {wire : Bytes} {fuel : Nat}
    (ok : payload xs = some wire) (enough : wire.length ≤ fuel) :
    scan fuel wire = some xs := by
  induction fuel using Nat.strongRecOn generalizing xs wire with
  | ind fuel ih =>
    cases xs with
    | nil =>
      simp [payload] at ok
      subst wire
      simp [scan]
    | cons x xs =>
      obtain ⟨first, hx⟩ : ∃ first, encode x = some first := by
        cases e : encode x <;> simp_all [payload]
      obtain ⟨rest, hxs⟩ : ∃ rest, payload xs = some rest := by
        cases e : payload xs <;> simp_all [payload]
      simp [payload, hx, hxs] at ok
      subst wire
      obtain ⟨k, body, framed, shape⟩ := encode_frame hx
      obtain ⟨tag, tail, rfl, head, shorter⟩ := frame_bounds _ _ _ rest framed
      simp only [List.length_append, List.length_cons] at enough
      obtain _ | fuel := fuel
      · omega
      have more := ih fuel (by omega) hxs (by omega)
      simp only [List.cons_append, scan, head, List.take_left, List.drop_left]
      cases k with
      | string =>
        change x = .bytes body at shape
        simp [shape, more]
      | sequence =>
        obtain ⟨items, rfl, inside⟩ := shape
        have tiny := shorter rfl
        simp only [List.length_cons] at tiny
        simp [ih fuel (by omega) inside (by omega), more]

theorem decode_encode {x : Rlp} {wire : Bytes} (ok : encode x = some wire) :
    decode wire = some x := by
  have payloadOk : payload [x] = some wire := by simp [payload, ok]
  have parsed := scan_payload payloadOk (Nat.le_refl _)
  simp [decode, checked, parsed, ok]

theorem encode_decode {x : Rlp} {wire : Bytes} (ok : decode wire = some x) :
    encode x = some wire := by
  obtain ⟨⟨y, proof⟩, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact proof

theorem decode_iff {x : Rlp} {wire : Bytes} :
    decode wire = some x ↔ encode x = some wire :=
  ⟨encode_decode, decode_encode⟩

theorem encode_list_iff (xs : List Rlp) (wire : Bytes) :
    encode (.list xs) = some wire ↔
      ∃ body, payload xs = some body ∧ Framed .sequence body wire := by
  simp only [encode, Option.bind_eq_some_iff, frame_iff]

theorem encode_bytes_iff (bs wire : Bytes) :
    encode (.bytes bs) = some wire ↔ Framed .string bs wire :=
  frame_iff _ _ _

/- The wire grammar has no parser, length budget or encoding algorithm.
A list contains precisely the concatenated encodings of its children. -/
mutual
  inductive Encodes : Rlp → Bytes → Prop
    | bytes {bs wire} (framed : Framed .string bs wire) : Encodes (.bytes bs) wire
    | list {xs body wire} (inside : Sequence xs body) (framed : Framed .sequence body wire) :
        Encodes (.list xs) wire

  inductive Sequence : List Rlp → Bytes → Prop
    | nil : Sequence [] []
    | cons {x xs first rest} (head : Encodes x first) (tail : Sequence xs rest) :
        Sequence (x :: xs) (first ++ rest)
end

mutual
  theorem encode_iff (x : Rlp) (wire : Bytes) : encode x = some wire ↔ Encodes x wire := by
    cases x with
    | bytes bs =>
      rw [encode_bytes_iff]
      exact ⟨Encodes.bytes, fun h => by cases h; assumption⟩
    | list xs =>
      rw [encode_list_iff]
      constructor
      · rintro ⟨body, ok, frame⟩
        exact .list ((payload_iff xs body).mp ok) frame
      · intro h
        cases h with
        | list inside framed => exact ⟨_, (payload_iff xs _).mpr inside, framed⟩

  theorem payload_iff (xs : List Rlp) (wire : Bytes) : payload xs = some wire ↔ Sequence xs wire := by
    cases xs with
    | nil =>
      constructor
      · rintro ⟨⟩
        exact .nil
      · intro h
        cases h
        rfl
    | cons x xs =>
      constructor
      · intro h
        cases hx : encode x with
        | none => simp [payload, hx] at h
        | some first =>
          cases ht : payload xs with
          | none => simp [payload, ht] at h
          | some rest =>
            simp [payload, hx, ht] at h
            subst wire
            exact .cons ((encode_iff x first).mp hx) ((payload_iff xs rest).mp ht)
      · intro h
        cases h with
        | cons head tail => simp [payload, (encode_iff x _).mpr head, (payload_iff xs _).mpr tail]
end

theorem decode_iff_encodes (x : Rlp) (wire : Bytes) :
    decode wire = some x ↔ Encodes x wire :=
  decode_iff.trans (encode_iff x wire)

end Omegyu.Rlp
