/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.SpinThree.SpinConnection
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The untwisted three-dimensional Lichnerowicz formula

This is the moving orthonormal-frame formula on a spatial spin patch. The
metric connection gives the rotation form; differentiation is the actual
manifold derivative. Both the rough Laplacian and scalar curvature include
the Levi-Civita correction. The proof makes no integrability assumption
on a stationary spacetime's horizontal distribution. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.SpinThree
open scoped TruthMines.Core.Geometry.Lorentzian.SpinThree
open CurvatureOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "SmoothSpin" f => ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f
namespace FramedGeometry
variable (A : FramedGeometry E M)

/-- Untwisted spatial Dirac operator, with skew-adjoint Clifford symbols. -/
def dirac (ψ : M → Spinor) (p : M) : Spinor :=
  ∑ i, cliff i * A.spinAlong (A.frame i) ψ p

theorem dirac_smooth (ψ : M → Spinor) (hψ : SmoothSpin ψ) : SmoothSpin (A.dirac ψ) := by
  have h (i : Fin 3) : SmoothSpin (fun q => cliff i * A.spinAlong (A.frame i) ψ q) :=
    contMDiff_const.mul (A.spinAlong_smooth _ (A.frame_smooth i) ψ hψ)
  have he : A.dirac ψ = fun q => cliff 0*A.spinAlong (A.frame 0) ψ q +
      cliff 1*A.spinAlong (A.frame 1) ψ q + cliff 2*A.spinAlong (A.frame 2) ψ q := by
    funext q
    simp [dirac,Fin.sum_univ_three]
  rw [he]
  exact spinor_smooth_add _ _ (spinor_smooth_add _ _ (h 0) (h 1)) (h 2)

/-- Covariant Hessian in the moving frame. The correction differentiates
the genuine spatial tangent frame, not a set of commuting coordinates. -/
def spinHessian (ψ : M → Spinor) (p : M) (i j : Fin 3) : Spinor :=
  A.spinAlong (A.frame i) (A.spinAlong (A.frame j) ψ) p -
    A.spinAt p (A.cov (A.frame j) p (A.frame i p)) ψ

/-- The positive-sign rough Laplacian, the negative metric trace of the
corrected Hessian. This is the differential expression conventionally
denoted `∇*∇`; no global unbounded Hilbert-space adjoint is claimed. -/
def roughLaplacian (ψ : M → Spinor) (p : M) : Spinor :=
  - ∑ i, A.spinHessian ψ p i i

private theorem spinAlong_dirac (X : Field) (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    A.spinAlong X (A.dirac ψ) p =
      ∑ j, (cliff j * A.spinAlong X (A.spinAlong (A.frame j) ψ) p +
        (∑ k, A.gamma p (X p) k j • cliff k) * A.spinAlong (A.frame j) ψ p) := by
  let S (i : Fin 3) := A.spinAlong (A.frame i) ψ
  have hs (i : Fin 3) : SmoothSpin (S i) := A.spinAlong_smooth _ (A.frame_smooth i) _ hψ
  have sm (i : Fin 3) : SmoothSpin (fun q => cliff i * S i q) := contMDiff_const.mul (hs i)
  have he : A.dirac ψ = fun q => cliff 0 * S 0 q + cliff 1 * S 1 q + cliff 2 * S 2 q := by
    funext q
    simp [dirac,Fin.sum_univ_three,S]
  rw [he,A.spinAlong_add X _ _ (spinor_smooth_add _ _ (sm 0) (sm 1)) (sm 2),
    A.spinAlong_add X _ _ (sm 0) (sm 1)]
  rw [A.spinAlong_cliff X 0 (S 0) (hs 0),A.spinAlong_cliff X 1 (S 1) (hs 1),
    A.spinAlong_cliff X 2 (S 2) (hs 2)]
  simp only [Fin.sum_univ_three,S]

private theorem spinHessian_correction (ψ : M → Spinor) (p : M) (i j : Fin 3) :
    A.spinAt p (A.cov (A.frame j) p (A.frame i p)) ψ =
      ∑ k, A.gamma p (A.frame i p) k j • A.spinAlong (A.frame k) ψ p :=
  A.spinAt_frame_components p _ ψ

/-- Skew frame coefficients cancel the connection term when differentiating
the Clifford trace. This is the moving-frame Hessian formula for D². -/
theorem dirac_square_hessian (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    A.dirac (A.dirac ψ) p =
      ∑ i, ∑ j, (cliff i * cliff j) * A.spinHessian ψ p i j := by
  -- Retain the inner Dirac operator as a function where the first
  -- differentiation is taken.
  change (∑ i, cliff i * A.spinAlong (A.frame i) (A.dirac ψ) p) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [A.spinAlong_dirac (A.frame i) ψ hψ]
  let G (k j : Fin 3) := A.gamma p (A.frame i p) k j
  let T (j : Fin 3) := A.spinAlong (A.frame j) ψ p
  let Q (j : Fin 3) := A.spinAlong (A.frame i) (A.spinAlong (A.frame j) ψ) p
  have hs (k j : Fin 3) : G k j = -G j k := A.gamma_skew p (A.frame i p) k j
  simp only [spinHessian,A.spinHessian_correction]
  change cliff i * (∑ j, (cliff j * Q j + (∑ k, G k j • cliff k) * T j)) =
       ∑ j, (cliff i * cliff j) * (Q j - ∑ k, G k j • T k)
  have hshift :
      (∑ j, (∑ k, G k j • cliff k) * T j) =
        - ∑ j, cliff j * (∑ k, G k j • T k) := by
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm]
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hs j k,neg_smul]
  rw [Finset.sum_add_distrib,hshift,← sub_eq_add_neg,mul_sub]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  noncomm_ring <;> simp only [Finset.mul_sum,mul_smul_comm]

/-- Torsion-freeness of the spatial Levi-Civita derivative is what relates
the corrected Hessian's alternating part to spin curvature. The vertical
bracket defect of a lifted stationary frame is not used as torsion here. -/
theorem spinHessian_alternating (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) (i j : Fin 3) :
    A.spinHessian ψ p i j - A.spinHessian ψ p j i =
      spinLift (A.axialCurvature p (A.frame i p) (A.frame j p)) * ψ p := by
  have hi : MDiffAt (T% (A.frame i)) p := (A.frame_smooth i p).mdifferentiableAt (by simp)
  have hj : MDiffAt (T% (A.frame j)) p := (A.frame_smooth j p).mdifferentiableAt (by simp)
  have tor := A.cov.torsion_eq_zero_iff.mp A.torsionFree hi hj
  have hc := A.spin_curvature (A.frame i) (A.frame j) (A.frame_smooth i) (A.frame_smooth j) ψ hψ p
  have hb : A.spinAt p (A.cov (A.frame j) p (A.frame i p)) ψ -
      A.spinAt p (A.cov (A.frame i) p (A.frame j p)) ψ =
        A.spinAlong (VectorField.mlieBracket I₀ (A.frame i) (A.frame j)) ψ p := by
    rw [← A.spinAt_sub,tor,spinAlong_eq]
  unfold spinHessian
  rw [← hc,← hb]
  abel

/-- Pure Clifford expansion of the second-order trace. The cyclic order
(23,31,12) has the three positive pure quaternion generators. -/
private theorem cliff_hessian_trace (H : Fin 3 → Fin 3 → Spinor) :
    (∑ i, ∑ j, (cliff i * cliff j) * H i j) =
      - (∑ i, H i i) +
      cliff 0 * (H 1 2 - H 2 1) +
      cliff 1 * (H 2 0 - H 0 2) +
      cliff 2 * (H 0 1 - H 1 0) := by
  ext <;> simp [Fin.sum_univ_three,cliff_eq, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- The classical Lichnerowicz formula on a genuine smooth spatial spin
trivialization. The proof includes the curvature contraction and the
actual differential commutator of the untwisted spin connection. -/
theorem lichnerowicz (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    A.dirac (A.dirac ψ) p = A.roughLaplacian ψ p + (A.scalarCurvature p / 4) • ψ p := by
  rw [A.dirac_square_hessian ψ hψ,cliff_hessian_trace]
  simp only [A.spinHessian_alternating ψ hψ, roughLaplacian]
  have h := A.spin_curvature_contraction p (ψ p)
  have hcl : ((cliff 0 * spinLift (A.axialCurvature p (A.frame 1 p) (A.frame 2 p)) +
      cliff 1 * spinLift (A.axialCurvature p (A.frame 2 p) (A.frame 0 p)) +
      cliff 2 * spinLift (A.axialCurvature p (A.frame 0 p) (A.frame 1 p))) * ψ p)
      = (A.scalarCurvature p / 4) • ψ p := by
    simpa [cliff_eq,curvatureMatrix] using h
  rw [← hcl]
  simp only [add_mul,mul_assoc]
  abel

end FramedGeometry
end TruthMines.Core.Geometry.Lorentzian.SpinThree
end
