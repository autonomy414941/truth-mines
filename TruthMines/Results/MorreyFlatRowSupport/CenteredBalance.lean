module

public import TruthMines.Results.MorreyFlatRowSupport.OnlyIfBalance
public import TruthMines.Results.MorreyFlatRowSupport.CrossingPair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A determinant measure produces a balanced system of signed affine lines
on the second-row plane. The proof uses the actual minors and first moments. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

private def polar (Z : Mat₂) : Mat₂ →ₗ[ℝ] ℝ where
  toFun A := A 0 0*Z 1 1 + Z 0 0*A 1 1 - A 0 1*Z 1 0 - Z 0 1*A 1 0
  map_add' := by intro A B; simp only [Matrix.add_apply]; ring
  map_smul' := by intro x A; simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem shifted_minor (A Z : Mat₂) :
    (A-Z).det = A.det + Z.det - polar Z A := by
  simp [polar,Matrix.det_fin_two]
  ring

/-- Commutation with determinant persists after any translation of a
matrix-valued law. -/
theorem shifted_detMoment (μ : AtomicMass) (A Z : Mat₂)
    (hm : μ.moment = μ.mass • A) (hd : μ.detMoment = μ.mass * A.det) :
    μ.sum (fun B w => w * (B-Z).det) = μ.mass * (A-Z).det := by
  classical
  have hl : μ.sum (fun B w => w*polar Z B) = polar Z μ.moment := by
    unfold AtomicMass.moment Finsupp.sum
    rw [map_sum]
    simp
  rw [shifted_minor A Z]
  simp only [Finsupp.sum, shifted_minor, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  change μ.detMoment + μ.mass*Z.det - μ.sum (fun B w => w*polar Z B) =
    μ.mass*A.det + μ.mass*Z.det-μ.mass*polar Z A
  rw [hl,hm,hd,map_smul,smul_eq_mul]

theorem balanced_lineValues (μ : AtomicMass) (A : Mat₂)
    (hm : μ.moment = μ.mass • A) (hd : μ.detMoment = μ.mass*A.det) (z : Row) :
    μ.sum (fun B w => lineValue (A 0) w (B 0) (B 1) z) = 0 := by
  have h := shifted_detMoment μ A (rows (A 0) z) hm hd
  have hzero : (A - rows (A 0) z).det = 0 := by simp [Matrix.det_fin_two,rows]
  rw [hzero,mul_zero] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro B _
  simp [lineValue,area,Matrix.det_fin_two,rows]

end TruthMines.Results.MorreyFlatRowSupport
end
