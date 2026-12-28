module

public import TruthMines.Results.FanSubfieldObstruction.GlynnPackedMatrices

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Matrix GlynnPacked

private def packBitsTree (f : Nat → Nat) (bit : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, len => if len == 0 then 0 else (f lo >>> bit) &&& 1
  | fuel + 1, lo, len =>
    if len == 0 then 0
    else if len == 1 then (f lo >>> bit) &&& 1
    else
      let h := len / 2
      packBitsTree f bit fuel lo h ||| (packBitsTree f bit fuel (lo + h) (len - h) <<< h)

private theorem testBit_packBitsTree (f : Nat → Nat) (bit : Nat) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → ∀ i,
      (packBitsTree f bit fuel lo len).testBit i =
        if i < len then (f (lo + i)).testBit bit else false := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hlen i
    have hcases : len = 0 ∨ len = 1 := by omega
    rcases hcases with rfl | rfl
    · simp [packBitsTree]
    · simp only [packBitsTree, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte,
        Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hi : i = 0
      · subst hi; simp [show (1 : Nat).testBit 0 = true from rfl]
      · have hgt : ¬ i < 1 := by omega
        have h1 : (1 : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right Nat.two_pos (by omega)))
        simp [hgt, h1]
  | succ fuel ih =>
    intro lo len hlen i
    by_cases h0 : len = 0
    · subst h0; simp [packBitsTree]
    · by_cases h1 : len = 1
      · subst h1
        simp only [packBitsTree, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte,
          Nat.testBit_and, Nat.testBit_shiftRight]
        by_cases hi : i = 0
        · subst hi; simp [show (1 : Nat).testBit 0 = true from rfl]
        · have hgt : ¬ i < 1 := by omega
          have ht1 : (1 : Nat).testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
              (Nat.pow_le_pow_right Nat.two_pos (by omega)))
          simp [hgt, ht1]
      · have h0b : (len == 0) = false := beq_false_of_ne h0
        have h1b : (len == 1) = false := beq_false_of_ne h1
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        simp only [packBitsTree, h0b, h1b, Bool.false_eq_true, ↓reduceIte,
          Nat.testBit_or, Nat.testBit_shiftLeft]
        rw [ih lo (len / 2) (by omega), ih (lo + len / 2) (len - len / 2) (by omega)]
        by_cases hi : i < len / 2
        · have hge : ¬ len / 2 ≤ i := by omega
          have hlt : i < len := by omega
          simp [hi, hge, hlt]
        · have hge : len / 2 ≤ i := by omega
          by_cases hlt : i < len
          · have hsub : i - len / 2 < len - len / 2 := by omega
            have hidx : lo + len / 2 + (i - len / 2) = lo + i := by omega
            simp [hi, hge, hlt, hsub, hidx]
          · have hsub : ¬ i - len / 2 < len - len / 2 := by omega
            simp [hi, hge, hlt, hsub]

private def checkColsTree (f g : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, lo, len => if len == 0 then true else packBitsTree f lo 8 0 252 == g lo
  | fuel + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then packBitsTree f lo 8 0 252 == g lo
    else
      let h := len / 2
      checkColsTree f g fuel lo h && checkColsTree f g fuel (lo + h) (len - h)

private theorem checkColsTree_sound (f g : Nat → Nat) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → checkColsTree f g fuel lo len = true →
      ∀ k, lo ≤ k → k < lo + len → ∀ i < 252, (g k).testBit i = (f i).testBit k := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hlen hc k hk1 hk2 i hi
    have hlen1 : len = 1 := by omega
    subst hlen1
    have hkeq : k = lo := by omega
    subst hkeq
    simp only [checkColsTree, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hc
    have htb := congrArg (fun x => x.testBit i) hc
    rw [testBit_packBitsTree f k 8 0 252 (by decide) i, ite_eq_left hi, Nat.zero_add] at htb
    exact htb.symm
  | succ fuel ih =>
    intro lo len hlen hc k hk1 hk2 i hi
    have h0 : len ≠ 0 := by omega
    by_cases h1 : len = 1
    · subst h1
      have hkeq : k = lo := by omega
      subst hkeq
      simp only [checkColsTree, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hc
      have htb := congrArg (fun x => x.testBit i) hc
      rw [testBit_packBitsTree f k 8 0 252 (by decide) i, ite_eq_left hi, Nat.zero_add] at htb
      exact htb.symm
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      have h1b : (len == 1) = false := beq_false_of_ne h1
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      simp only [checkColsTree, h0b, h1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
      by_cases hlt : k < lo + len / 2
      · exact ih lo (len / 2) (by omega) hc.1 k hk1 hlt i hi
      · exact ih (lo + len / 2) (len - len / 2) (by omega) hc.2 k (by omega) (by omega) i hi

private theorem check_basisOne :
    checkColsTree GlynnPackedBasisData.rowOne GlynnIncidenceData.basisOne 7 0 77 = true := rfl

private theorem check_basisTwo :
    checkColsTree GlynnPackedBasisData.rowTwo GlynnIncidenceData.basisTwo 7 0 77 = true := rfl

theorem read_basis : ∀ d k, read (packedBasis d) k = basisEntry d k := by
  intro d k
  have hb1 := checkColsTree_sound GlynnPackedBasisData.rowOne GlynnIncidenceData.basisOne
    7 0 77 (by decide) check_basisOne k.val (Nat.zero_le _) k.isLt d.val d.isLt
  have hb2 := checkColsTree_sound GlynnPackedBasisData.rowTwo GlynnIncidenceData.basisTwo
    7 0 77 (by decide) check_basisTwo k.val (Nat.zero_le _) k.isLt d.val d.isLt
  have h0 : (0 : BitVec 77).getLsbD k.val = false := by simp
  rw [basisEntry_eq, GlynnPacked.read, packedBasis, GlynnPacked.trit, GlynnPacked.trit]
  dsimp only
  simp only [h0, BitVec.getLsbD_ofNat, k.isLt, decide_true, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, ← hb1, ← hb2]
  cases (GlynnIncidenceData.basisOne k.val).testBit d.val <;>
    cases (GlynnIncidenceData.basisTwo k.val).testBit d.val <;> decide

theorem read_mixed (h : Fin 10 → F9) (s : Fin 210) (k : Fin 77) :
    read (packedMixed h s) k = mixed h s k := by
  simp only [packedMixed,read_product,read_basis,mixed,mul_comm]

theorem packed_factor (a : Fin 10 → F9) (A : Fin 210 → Row 77) (Q : Fin 77 → Row 77)
    (P : Matrix (Fin 77) (Fin 210) F9) (l : Fin 77 → F9)
    (hA : ∀ s, A s = packedMixed a s) (hP : ∀ j, product (P j) A = scale (l j) (Q j)) :
    P * mixed a = diagonal l * (Matrix.of (fun j => read (Q j))) := by
  apply Matrix.ext
  intro j k
  rw [Matrix.diagonal_mul,Matrix.mul_apply]
  calc
    _ = ∑ s, P j s * read (A s) k := Finset.sum_congr rfl fun s _ =>
      congrArg (P j s * ·) ((read_mixed a s k).symm.trans (congrArg (fun v => read v k) (hA s).symm))
    _ = read (product (P j) A) k := (read_product (P j) A k).symm
    _ = read (scale (l j) (Q j)) k := congrArg (fun v => read v k) (hP j)
    _ = _ := read_scale (l j) (Q j) k

/-- Replay all matrix equations of a split certificate by 77 simultaneous
column operations per packed row. Cached matrices are checked against the
actual mixed height residuals. -/
def splitOfPacked (a b : Fin 10 → F9)
    (A B : Fin 210 → Row 77) (Q : Fin 77 → Row 77)
    (P : Matrix (Fin 77) (Fin 210) F9) (undo : Matrix (Fin 77) (Fin 77) F9)
    (l r : Fin 77 → F9)
    (hA : ∀ s, A s = packedMixed a s) (hB : ∀ s, B s = packedMixed b s)
    (hP : ∀ j, product (P j) A = scale (l j) (Q j))
    (hR : ∀ j, product (P j) B = scale (r j) (Q j))
    (hU : ∀ j, product (undo j) Q = packedUnit j)
    (hn : ∀ j, l j ≠ 0 ∨ r j ≠ 0) :
    SplitRowCertificate (mixed a) (mixed b) where
  combine := P
  rows := fun j => read (Q j)
  left := l
  right := r
  left_eq := packed_factor a A Q P l hA hP
  right_eq := packed_factor b B Q P r hB hR
  nonzero := hn
  independent := Matrix.det_ne_zero_of_left_inverse (B := undo) (by
    apply Matrix.ext
    intro j k
    exact (read_product (undo j) Q k).symm.trans
      ((congrArg (fun v => read v k) (hU j)).trans (read_packedUnit j k)))

end TruthMines.FanSubfieldObstruction.GlynnBoundary
