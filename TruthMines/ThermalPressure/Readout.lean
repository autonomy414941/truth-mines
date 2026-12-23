module

public import TruthMines.ThermalPressure.Measured

/-!
# Spectral calculation of joint readout moments
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Ensemble

variable (R : Ensemble H I) (E : Measurement H X)

omit [Fintype I] in
private lemma exchange (f : X → X → Y → Y → ℂ) :
    ∑ x, ∑ y, ∑ i, ∑ j, f x y i j = ∑ i, ∑ j, ∑ x, ∑ y, f x y i j := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (X × X)))
    (t := (Finset.univ : Finset (Y × Y)))
    (f := fun x i => f x.1 x.2 i.1 i.2)
  simpa only [Fintype.sum_prod_type] using h

theorem matrix_flip (x : X) (i j : I) :
    conj (R.matrix (E.op x) i j) = R.matrix (E.op x) j i := by
  rw [matrix_apply, matrix_apply, inner_conj_symm, (E.positive x).inner_left_eq_inner_right]

theorem joint_cast (x y : X) :
    ((R.jointLaw E).w (x,y) : ℂ) =
    ∑ i, ∑ j, (R.u i : ℂ) * R.u j * (R.matrix (E.op x) i j *
      conj (R.matrix (E.op y) i j)) := by
  rw [R.joint_entry]
  suffices h :
      conj (∑ i, ∑ j, (R.u i : ℂ) * R.u j * (R.matrix (E.op x) i j *
        conj (R.matrix (E.op y) i j))) =
      ∑ i, ∑ j, (R.u i : ℂ) * R.u j * (R.matrix (E.op x) i j *
        conj (R.matrix (E.op y) i j)) by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      have hi := congrArg Complex.im h
      rw [Complex.conj_im] at hi
      linarith
  simp only [map_sum, map_mul, Complex.conj_ofReal, R.matrix_flip]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matrix_readout (h : X → ℂ) (i j : I) :
    R.matrix (E.readout h) i j = ∑ x, h x * R.matrix (E.op x) i j := by
  simp only [matrix_apply, E.readout_apply, inner_sum, inner_smul_right]

/-- The moment across the two halves of a purification. -/
def affinity (A : H →L[ℂ] H) : ℝ :=
  ∑ i, ∑ j, R.u i * R.u j * ‖R.matrix A i j‖ ^ 2

theorem affinity_nonneg (A : H →L[ℂ] H) : 0 ≤ R.affinity A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (R.nonneg i) (R.nonneg j)) (sq_nonneg _)

theorem readout_moment (h : X → ℂ) :
    (R.jointLaw E).mean (fun xy => (h xy.1 * conj (h xy.2)).re) =
      R.affinity (E.readout h) := by
  have hm : ∑ x, ∑ y, ((R.jointLaw E).w (x,y) : ℂ) * (h x * conj (h y)) =
      (R.affinity (E.readout h) : ℂ) := by
    simp only [R.joint_cast, Finset.sum_mul]
    rw [exchange]
    simp only [affinity, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.mul_conj', R.matrix_readout, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  simpa [Law.mean, Fintype.sum_prod_type, Complex.re_sum] using congrArg Complex.re hm

theorem joint_reduce (F : Measurement H Y) [CompleteSpace H]
    (hc : ∀ x y, Commute (E.op x) (F.op y)) (x z : X) :
    ∑ y, ∑ w, (R.jointLaw (E.joint F hc)).w ((x,y),(z,w)) =
      (R.jointLaw E).w (x,z) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, joint_cast]
  rw [exchange]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, ← Matrix.sum_apply,
    ← R.matrix_sum, E.joint_sum F hc]

end Ensemble

end TruthMines.ThermalPressure
