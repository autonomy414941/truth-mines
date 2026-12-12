import TruthMines.HadamardMaximalDeterminant.CosineInterval
import TruthMines.HadamardMaximalDeterminant.ExactSpectrum

/-!
# Exact bordered bicirculant determinant certificates

A witness stores the sign generators, the positive nonzero autocorrelation
lags and the nonzero Fourier product. The checker recomputes all lags from the
signs, checks the product by cyclic evaluation and accounts for the border
via the zero frequency. The determinant comparison is entirely integral.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HadamardMaximalDeterminant
open TruthMines.KernelFixedPoint

/-- The order is 1 + (k + 1) + (k + 1). Read the k+1 bits of each generator
from left to right, with 1 for a positive sign. Bit s of positiveLags is set
for each nonzero shift with joint autocorrelation +2. -/
structure ExactWitness (k : ℕ) where
  left : ℕ
  right : ℕ
  positiveLags : ℕ
  fourierProduct : ℕ

namespace ExactWitness

variable {k : ℕ}

def bit (n i : ℕ) : ℕ := Nat.mod (Nat.div n (Nat.pow 2 i)) 2

def signs (n : ℕ) : ℕ → List Bool
  | 0 => []
  | i + 1 => Nat.beq (bit n i) 1 :: signs n i

def matrix (w : ExactWitness k) :=
  borderedBicirculant (signVecOfBools (k+1) (signs w.left (k+1)))
    (signVecOfBools (k+1) (signs w.right (k+1)))

theorem isSign (w : ExactWitness k) : IsSignMatrix w.matrix :=
  isSignMatrix_borderedBicirculant (signVecOfBools_isSign _ _) (signVecOfBools_isSign _ _)

/-- The shifted joint autocorrelation, including the zero shift. -/
def raised (w : ExactWitness k) (s : ℕ) : ℕ :=
  if Nat.beq s 0 then Nat.add (Nat.mul 2 (Nat.add k 1)) 2
  else Nat.mul 4 (bit w.positiveLags s)

def checkLags (w : ExactWitness k) : Bool :=
  let m := Nat.add k 1
  -- Putting +2 first gives a positive zero when the two magnitudes cancel.
  treeAllBool (fun i =>
    let v := sAdd (sOfNat 2) (fastPafSum m i (signs w.left m) (signs w.right m))
    Bool.and (!v.neg) (Nat.beq v.mag (w.raised i))) 8 0 m

def borderFactor (w : ExactWitness k) : SInt :=
  let m := Nat.add k 1
  let a := fastSeqSum (signs w.left m) m
  let b := fastSeqSum (signs w.right m) m
  sAdd (sAdd (sMul a a) (sMul b b)) (sMulNat b (Nat.mul 2 m))

def determinant (w : ExactWitness k) : ℕ := Nat.mul w.borderFactor.mag w.fourierProduct

private theorem lags_correct (w : ExactWitness k) (hm : k + 1 ≤ 256)
    (h : w.checkLags = true) (i : Fin (k+1)) :
    (w.raised i.val : ℤ) = pafSum
      (signVecOfBools (k+1) (signs w.left (k+1)))
      (signVecOfBools (k+1) (signs w.right (k+1))) i + 2 := by
  let a := signs w.left (k+1)
  let b := signs w.right (k+1)
  let v := sAdd (sOfNat 2) (fastPafSum (k+1) i.val a b)
  unfold checkLags at h
  have hi := treeAllBool_sound _ 8 0 (k+1) hm h i.val i.isLt
  rw [Nat.zero_add] at hi
  change Bool.and (!v.neg) (Nat.beq v.mag (w.raised i.val)) = true at hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_def, beq_iff_eq] at hi
  have hr : (w.raised i.val : ℝ) = v.toReal := by
    rw [SInt.toReal, hi.1, hi.2]; rfl
  unfold v at hr
  rw [sAdd_toReal, sOfNat_toReal, fastPafSum_eq_pafSum hm a b, add_comm (↑(2 : ℕ) : ℝ)] at hr
  exact_mod_cast hr

theorem det_eq (w : ExactWitness k) (hk : 0 < k) (hm : k + 1 ≤ 256)
    (h : w.checkLags = true)
    (hp : Cyclic.checkProduct k w.raised w.fourierProduct = true) :
    w.matrix.det.natAbs = w.determinant := by
  let a := signVecOfBools (k+1) (signs w.left (k+1))
  let b := signVecOfBools (k+1) (signs w.right (k+1))
  have hz : w.borderFactor.toInt = seqSum a ^ 2 + seqSum b ^ 2 + 2 * (k+1 : ℤ) * seqSum b := by
    apply Int.cast_injective (α := ℝ)
    rw [cast_sInt_toInt]
    unfold borderFactor
    simp only [nat_add_def, sAdd_toReal, sMul_toReal, sMulNat_toReal,
      fastSeqSum_eq_seqSum hm, nat_mul_def]
    push_cast
    dsimp [a, b]
    ring
  have hspec := Cyclic.product_of_check hk (pafSum a b) (w.lags_correct hm h) hp
  have hs := sq_det_borderedBicirculant_complex a b
  rw [hspec] at hs
  have he : w.matrix.det ^ 2 = (w.borderFactor.toInt * (w.fourierProduct : ℤ)) ^ 2 := by
    apply Int.cast_injective (α := ℂ)
    rw [hz, mul_pow]
    push_cast at hs ⊢
    exact hs
  have hmagn : w.borderFactor.toInt.natAbs = w.borderFactor.mag := by
    unfold SInt.toInt
    split <;> simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he <;>
    simp [he, Int.natAbs_mul, hmagn, determinant]

/-- A lower bound on the maximal determinant at this order, with an exact
determinant for the given witness and a strict ratio in trillionths. -/
def Certified (w : ExactWitness k) (r : ℕ) : Prop :=
  let n := 1 + (k+1) + (k+1)
  w.matrix.det.natAbs = w.determinant ∧
  HadamardMaxDetLowerBound n w.determinant ∧
  r ^ 2 * ehlichSquaredNumerator n <
    1000000000000 ^ 2 * ehlichSquaredDenominator * w.determinant ^ 2

theorem certify (w : ExactWitness k) (r : ℕ) (hk : 0 < k) (hn : 1 + (k+1) + (k+1) ≤ 260)
    (h : w.checkLags = true)
    (hp : Cyclic.checkProduct k w.raised w.fourierProduct = true)
    (hr : checkEhlichRatio (1 + (k+1) + (k+1)) r 1000000000000 w.determinant = true) :
    w.Certified r := by
  have he := w.det_eq hk (by omega) h hp
  exact ⟨he, ⟨w.matrix, w.isSign, he.ge⟩, ehlichRatio_of_check (Nat.ble_eq.mpr hn) hr⟩

end ExactWitness
end TruthMines.HadamardMaximalDeterminant
