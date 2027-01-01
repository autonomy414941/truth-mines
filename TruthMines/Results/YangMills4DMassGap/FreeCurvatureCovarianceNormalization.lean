/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.FreeCurvatureCycles

/-! # Literal separated curvature covariance normalization. -/

@[expose] public section
set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace TruthMines.Results.YangMills4DMassGap
noncomputable section

/-- The literal inversion reflection in the hyperplane perpendicular to
the separation vector, in the ordinary four-coordinate basis. -/
def freeInversion (x : FourVector) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (if i=j then 1 else 0)-2*x i*x j/freeDistanceSq x

theorem freeDistanceSq_pos {x : FourVector} (hx : x≠0) : 0<freeDistanceSq x := by
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by
    by_contra! h
    exact hx (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i))

theorem freeInversionNumerator_eq {x : FourVector} (hx : x≠0) :
    freeInversionNumerator x=freeDistanceSq x • freeInversion x := by
  ext i j
  have hp := (freeDistanceSq_pos hx).ne'
  simp only [freeInversionNumerator,freeInversion,Matrix.smul_apply,smul_eq_mul]
  split <;> simp_all <;> field_simp [hp]

/-- Exact physical covariance entry for the two specified bivectors.
The denominator is π²|x|⁴, not the higher degree of the polynomial
numerator used for its algebraic Hodge proof. -/
theorem freeCurvatureCovariance_apply {x : FourVector} (hx : x≠0) (i j : Fin 6) :
    freeCurvatureCovariance x i j=
      (freeInversion x (planeFirst i) (planeFirst j)*
        freeInversion x (planeSecond i) (planeSecond j)-
       freeInversion x (planeFirst i) (planeSecond j)*
        freeInversion x (planeSecond i) (planeFirst j))/
        (Real.pi^2*(freeDistanceSq x)^2) := by
  have hp := (freeDistanceSq_pos hx).ne'
  simp only [freeCurvatureCovariance,curvatureNumerator,Matrix.smul_apply,smul_eq_mul,
    freeInversionNumerator_eq hx]
  field_simp [Real.pi_ne_zero,hp]

end
end TruthMines.Results.YangMills4DMassGap
