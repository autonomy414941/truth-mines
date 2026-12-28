module

public import TruthMines.Results.FanSubfieldObstruction.GlynnPackedMatrices

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnFast

open GlynnPacked

def radix : Nat := 4096^77


def bitsWord (width : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bitsWord width f n + (f n <<< (width*n))

def planeWord (v : Planes 77) : Nat :=
  bitsWord 12 (fun j => if v.1.toNat.testBit j then 1 else if v.2.toNat.testBit j then 2 else 0) 77

def encode (v : Row 77) : Nat := planeWord v.1 + radix * planeWord v.2


def coeff (d : Nat) : F9 := ⟨(d % 3 : Nat), (d / 3 % 3 : Nat)⟩


def entry (c j : Nat) := (c >>> (4*j)) % 16

def mulWord (d x : Nat) :=
  (d%3)*x + (d/3%3)*(2*(x/radix) + radix*(x%radix))


def product (c : Nat) (M : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let d := entry c n
    if d = 0 then product c M n else product c M n + mulWord d (M n)


def lane (x j : Nat) := (x >>> (12*j)) % 4096


def small (x : Nat) := bitsWord 2 (fun j => (lane x j) % 3) 77


def compressed (x : Nat) := (small (x%radix), small (x/radix))


def checkRow (n c : Nat) (M : Nat → Nat) (d y : Nat) : Prop :=
  compressed (product c M n) = compressed (mulWord d y)


instance (n c : Nat) (M : Nat → Nat) (d y : Nat) : Decidable (checkRow n c M d y) :=
  inferInstanceAs (Decidable (_ = _))


def unitWord (j : Fin 77) : Nat := 1 <<< (12*j.val)

private theorem bitsWord_zero (w n : Nat) : bitsWord w (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitsWord, ih]

theorem bitsWord_congr (w : Nat) (f g : Nat → Nat) (n : Nat)
    (h : ∀ k < n, f k = g k) : bitsWord w f n = bitsWord w g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitsWord, h n (Nat.lt_succ_self n), ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

private theorem bitsWord_single (w j n : Nat) (hj : j < n) (f : Nat → Nat)
    (hf : ∀ k < n, f k = if k = j then 1 else 0) :
    bitsWord w f n = 1 <<< (w * j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bitsWord]
    by_cases hjn : j = n
    · subst hjn
      have hpre : bitsWord w f j = 0 :=
        (bitsWord_congr w f (fun _ => 0) j fun k hk => by
          rw [hf k (Nat.lt_succ_of_lt hk), ite_eq_right (Nat.ne_of_lt hk)]).trans (bitsWord_zero w j)
      rw [hpre, hf j (Nat.lt_succ_self j), ite_eq_left rfl, Nat.zero_add]
    · have hj' : j < n := by omega
      rw [ih hj' (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf n (Nat.lt_succ_self n),
        ite_eq_right (Ne.symm hjn), Nat.zero_shiftLeft, Nat.add_zero]

theorem unitWord_eq_encode : ∀ j : Fin 77,
    unitWord j = encode (GlynnBoundary.packedUnit j) := by
  intro j
  unfold unitWord encode GlynnBoundary.packedUnit planeWord
  have hzero : bitsWord 12
      (fun k => if (0 : BitVec 77).toNat.testBit k then 1
                else if (0 : BitVec 77).toNat.testBit k then 2 else 0) 77 = 0 :=
    (bitsWord_congr 12 _ (fun _ => 0) 77 fun _ _ => by simp).trans (bitsWord_zero 12 77)
  rw [hzero, Nat.mul_zero, Nat.add_zero]
  symm
  apply bitsWord_single 12 j.val 77 j.isLt
  intro k hk
  have htb : (BitVec.twoPow 77 j.val).toNat.testBit k = decide (j.val = k) := by
    have h1 := BitVec.getLsbD_twoPow (w := 77) (i := j.val) (j := k)
    simpa [BitVec.getLsbD, hk] using h1
  simp only [htb]
  by_cases hkj : k = j.val
  · simp [hkj]
  · simp [hkj, Ne.symm hkj]

end TruthMines.FanSubfieldObstruction.GlynnFast
