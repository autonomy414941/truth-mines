-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Tally

/-!
# Ordinary binary membership queries

A raw query uses a zero, the row and the location. A coded query uses a one,
the terminated header, the slot bit and the location. The only admissible
raw lengths are 2n+1 with n positive. Malformed inputs have answer false.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Switch
noncomputable section

def digit (b : Bool) : ℕ := if b then 1 else 0

def binary : {n : ℕ} → Cube (Fin n) → ℕ
  | 0, _ => 0
  | _+1, x => digit (x 0) + 2 * binary (fun j ↦ x j.succ)

lemma digit_inj : Function.Injective digit := by
  intro b c
  cases b <;> cases c <;> simp [digit]

lemma binary_inj {n : ℕ} : Function.Injective (@binary n) := by
  induction n with
  | zero =>
    intro x y _
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    intro x y he
    rw [binary,binary] at he
    have hh : digit (x 0) = digit (y 0) ∧
        binary (fun j : Fin n ↦ x j.succ) = binary (fun j : Fin n ↦ y j.succ) := by
      cases h1 : x 0 <;> cases h2 : y 0 <;> simp [h1,h2,digit] at he ⊢ <;> omega
    have ht := ih hh.2
    funext j
    exact Fin.cases (digit_inj hh.1) (fun l ↦ congrFun ht l) j

lemma binary_lt {n : ℕ} (x : Cube (Fin n)) : binary x < 2^n := by
  induction n with
  | zero => simp [binary]
  | succ n ih =>
    rw [binary,pow_succ]
    have hh := ih (fun i ↦ x i.succ)
    have hl : digit (x 0) ≤ 1 := by cases h : x 0 <;> simp [digit]
    omega

abbrev Block (n : ℕ) := Cube (Fin n)

def payloadLen (z : Key) := pad z.1 - 2*z.1 - 3

lemma fits_slot (z : Key) : 2*z.1+3+payloadLen z = pad z.1 := by
  unfold payloadLen pad
  have h : 2*z.1+3 ≤ (z.1+10)^2 := by nlinarith
  omega

def location (l : List Bool) := binary (word l).2

def decodeRaw (b : Bool) (l : List Bool) : Point :=
  let k := l.length / 2
  (raw (k+1) (b,resize (word (l.take k)) k),location (l.drop k))

def parseBits : List Bool → Option Point
  | false::b::l => some (decodeRaw b l)
  | true::l =>
    let u := unpack l
    match u.2 with
    | b::w =>
      if w.length = payloadLen (word u.1) then some (slot (word u.1) b,location w)
      else none
    | [] => none
  | _ => none

def address (x : Key) : Option Point :=
  (parseBits (bits x)).bind fun p ↦ if height p.1 = x.1 then some p else none

lemma address_height {x : Key} {p : Point} (h : address x = some p) : height p.1 = x.1 := by
  obtain ⟨q,_,he⟩ := Option.bind_eq_some_iff.mp h
  split at he
  · cases he; assumption
  · contradiction

def readBit (A : Table) (x : Key) := ((address x).map A).getD false

def rawKey {n : ℕ} (i : Row n) (w : Block n) : Key :=
  word (false :: i.1 :: (bits ⟨n-1,i.2⟩ ++ bits ⟨n,w⟩))

def slotKey (z : Key) (b : Bool) (w : Block (payloadLen z)) : Key :=
  word (true :: (quoteBits (bits z) ++ (b :: bits ⟨_,w⟩)))

@[simp] lemma rawKey_length {n : ℕ} (hn : 1 ≤ n) (i : Row n) (w : Block n) :
    (rawKey i w).1 = 2*n+1 := by
  simp [rawKey]; omega

@[simp] lemma slotKey_length (z : Key) (b : Bool) (w : Block (payloadLen z)) :
    (slotKey z b w).1 = pad z.1 := by
  have h := fits_slot z
  simp [slotKey]; omega

@[simp] lemma location_bits (x : Key) : location (bits x) = binary x.2 := by
  unfold location
  rw [word_bits]

lemma decode_raw {n : ℕ} (hn : 1 ≤ n) (i : Row n) (w : Block n) :
    decodeRaw i.1 (bits ⟨n-1,i.2⟩ ++ bits ⟨n,w⟩) = (raw n i,binary w) := by
  cases n with
  | zero => omega
  | succ k =>
    let a : Key := ⟨k,i.2⟩
    let b : Key := ⟨k+1,w⟩
    have h : (bits a ++ bits b).length / 2 = (bits a).length := by
      simp [a,b]; omega
    change decodeRaw i.1 (bits a ++ bits b) = _
    unfold decodeRaw
    rw [h]
    simp only [List.take_left,List.drop_left,word_bits,location_bits]
    rw [bits_length,resize_self]

@[simp] lemma address_raw {n : ℕ} (hn : 1 ≤ n) (i : Row n) (w : Block n) :
    address (rawKey i w) = some (raw n i,binary w) := by
  have h : parseBits (bits (rawKey i w)) = some (raw n i,binary w) := by
    rw [rawKey,bits_word,parseBits,decode_raw hn]
  simp [address,h,rawKey_length hn]

@[simp] lemma address_slot (z : Key) (b : Bool) (w : Block (payloadLen z)) :
    address (slotKey z b w) = some (slot z b,binary w) := by
  have h : parseBits (bits (slotKey z b w)) = some (slot z b,binary w) := by
    simp [slotKey,parseBits]
  simp [address,h]

lemma binary_onto {n l : ℕ} (hl : l < 2^n) : ∃ w : Block n, binary w = l := by
  let f (w : Block n) : Fin (2^n) := ⟨binary w,binary_lt w⟩
  have h : Function.Injective f := fun _ _ e ↦ binary_inj (congrArg Fin.val e)
  have hc : Fintype.card (Block n) = Fintype.card (Fin (2^n)) := by
    simp [Block,Cube]
  obtain ⟨w,hw⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,hc⟩).2 ⟨l,hl⟩
  exact ⟨w,congrArg Fin.val hw⟩

variable {A : Table} {P : Library}

theorem slot_witness (A : Table) (z : Key) (b : Bool) :
    mark (slot z b) A = true ↔ ∃ w : Block (payloadLen z), readBit A (slotKey z b w) = true := by
  simp only [mark_iff,readBit,address_slot,Option.map_some,Option.getD_some]
  constructor
  · rintro ⟨l,hl,he⟩
    obtain ⟨w,rfl⟩ := binary_onto (n := payloadLen z) hl
    exact ⟨w,he⟩
  · exact fun ⟨w,hw⟩ ↦ ⟨_,binary_lt w,hw⟩

theorem Valid.slot_unique (ha : Valid P A) (z : Key) (b : Bool)
    {w v : Block (payloadLen z)} (hw : readBit A (slotKey z b w) = true)
    (hv : readBit A (slotKey z b v) = true) : w = v := by
  simp only [readBit,address_slot,Option.map_some,Option.getD_some] at hw hv
  exact binary_inj ((ha.orderly _).2 _ _ hw hv)

theorem raw_witness (A : Table) {n : ℕ} (hn : 1 ≤ n) (i : Row n) :
    mark (raw n i) A = true ↔ ∃ w : Block n, readBit A (rawKey i w) = true := by
  have h : capacity (raw n i) = 2^n := ite_eq_right (Nat.ne_of_gt hn)
  simp only [mark_iff,readBit,address_raw hn,Option.map_some,Option.getD_some,h]
  constructor
  · rintro ⟨l,hl,he⟩
    obtain ⟨w,rfl⟩ := binary_onto hl
    exact ⟨w,he⟩
  · exact fun ⟨w,hw⟩ ↦ ⟨_,binary_lt w,hw⟩

theorem Valid.raw_unique (ha : Valid P A) {n : ℕ} (hn : 1 ≤ n) (i : Row n)
    {w v : Block n} (hw : readBit A (rawKey i w) = true)
    (hv : readBit A (rawKey i v) = true) : w = v := by
  simp only [readBit,address_raw hn,Option.map_some,Option.getD_some] at hw hv
  exact binary_inj ((ha.orderly _).2 _ _ hw hv)

lemma address_onto (p : Point) (hp : p.2 < capacity p.1) :
    ∃ x, address x = some p := by
  rcases p with ⟨⟨n,i⟩|⟨z,b⟩,l⟩
  · cases n with
    | zero => exact False.elim (Nat.not_lt_zero l hp)
    | succ n =>
      obtain ⟨w,rfl⟩ := binary_onto (n := n+1) hp
      exact ⟨rawKey i w,address_raw (Nat.succ_pos n) i w⟩
  · obtain ⟨w,rfl⟩ := binary_onto (n := payloadLen z) hp
    exact ⟨slotKey z b w,address_slot z b w⟩

theorem Valid.recover (ha : Valid P A) (p : Point) :
    A p = true ↔ ∃ x, address x = some p ∧ readBit A x = true := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := address_onto p ((ha.orderly p.1).1 p.2 h)
    exact ⟨x,hx,by simp [readBit,hx,h]⟩
  · rintro ⟨x,hx,he⟩
    simpa [readBit,hx] using he

end
end TruthMines.BooleanOracle.Oracle
