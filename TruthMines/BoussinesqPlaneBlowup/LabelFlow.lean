import TruthMines.BoussinesqPlaneBlowup.EnergyStability
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Boussinesq flows in label variables

A flow is given by the positions `X t a`, velocities `V t a` and accelerations `A t a` of the
particles `a`. The density `ϑ` is a function of the label. The equations are `det DX = 1` and the
closedness of the 1-form `b ↦ ⟪ϑ e₂ - A, DX b⟫`, whose primitive is the pressure in label variables.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace TruthMines.BoussinesqPlaneBlowup

/-- An exact flow of the inviscid Boussinesq equations on `[0, S]`, in label variables. -/
structure LabelFlow (S : ℝ) (X V A : ℝ → Plane → Plane) (ϑ : Plane → ℝ) : Prop where
  init : ∀ a, X 0 a = a
  contDiff_X : ∀ t ∈ Icc 0 S, ContDiff ℝ 2 (X t)
  contDiff_V : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (V t)
  contDiff_A : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (A t)
  contDiff_ϑ : ContDiff ℝ 1 ϑ
  deriv_X : ∀ t ∈ Icc 0 S, ∀ a, HasDerivWithinAt (fun s => X s a) (V t a) (Icc 0 S) t
  deriv_V : ∀ t ∈ Icc 0 S, ∀ a, HasDerivWithinAt (fun s => V s a) (A t a) (Icc 0 S) t
  deriv_DX : ∀ t ∈ Icc 0 S, ∀ a,
    HasDerivWithinAt (fun s => fderiv ℝ (X s) a) (fderiv ℝ (V t) a) (Icc 0 S) t
  continuousOn_A : ContinuousOn (Function.uncurry A) (Icc 0 S ×ˢ univ)
  continuousOn_DV : ContinuousOn (Function.uncurry fun t a => fderiv ℝ (V t) a) (Icc 0 S ×ˢ univ)
  bound : ∃ B, ∀ t ∈ Icc 0 S, ∀ a, ‖V t a‖ ≤ B ∧ ‖fderiv ℝ (X t) a‖ ≤ B ∧
    ‖fderiv ℝ (fderiv ℝ (X t)) a‖ ≤ B
  energy : ∃ C, ∀ t ∈ Icc 0 S, Integrable (fun a => ‖X t a - a‖ ^ 2) ∧
    Integrable (fun a => ‖V t a‖ ^ 2) ∧ Integrable (fun a => ‖A t a‖ ^ 2) ∧
    (∫ a, ‖X t a - a‖ ^ 2) ≤ C ∧ (∫ a, ‖V t a‖ ^ 2) ≤ C ∧ (∫ a, ‖A t a‖ ^ 2) ≤ C
  integrable_ϑ : Integrable (fun a => ϑ a ^ 2)
  /-- The flow preserves area. -/
  area : ∀ t ∈ Icc 0 S, ∀ a,
    fderiv ℝ (X t) a (EuclideanSpace.single 0 1) 0 *
        fderiv ℝ (X t) a (EuclideanSpace.single 1 1) 1 -
      fderiv ℝ (X t) a (EuclideanSpace.single 1 1) 0 *
        fderiv ℝ (X t) a (EuclideanSpace.single 0 1) 1 = 1
  /-- The pressure gradient in label variables is curl free. -/
  closed : ∀ t ∈ Icc 0 S, ∀ a,
    fderiv ℝ (fun a => ⟪ϑ a • e₂ - A t a, fderiv ℝ (X t) a (EuclideanSpace.single 1 1)⟫) a
      (EuclideanSpace.single 0 1) =
    fderiv ℝ (fun a => ⟪ϑ a • e₂ - A t a, fderiv ℝ (X t) a (EuclideanSpace.single 0 1)⟫) a
      (EuclideanSpace.single 1 1)

section Algebra

/-- The adjugate of a linear map of the plane, applied to a vector. -/
noncomputable def labelFlowAdj (M : Plane →L[ℝ] Plane) (w : Plane) : Plane :=
  (M (EuclideanSpace.single 1 1) 1 * w 0 - M (EuclideanSpace.single 1 1) 0 * w 1) •
      EuclideanSpace.single 0 1 +
    (M (EuclideanSpace.single 0 1) 0 * w 1 - M (EuclideanSpace.single 0 1) 1 * w 0) •
      EuclideanSpace.single 1 1

theorem labelFlowAdj_zero (M : Plane →L[ℝ] Plane) (w : Plane) : labelFlowAdj M w 0 =
    M (EuclideanSpace.single 1 1) 1 * w 0 - M (EuclideanSpace.single 1 1) 0 * w 1 := by
  simp [labelFlowAdj]

theorem labelFlowAdj_one (M : Plane →L[ℝ] Plane) (w : Plane) : labelFlowAdj M w 1 =
    M (EuclideanSpace.single 0 1) 0 * w 1 - M (EuclideanSpace.single 0 1) 1 * w 0 := by
  simp [labelFlowAdj]

theorem labelFlow_apply (M : Plane →L[ℝ] Plane) (w : Plane) (i : Fin 2) :
    M w i = w 0 * M (EuclideanSpace.single 0 1) i + w 1 * M (EuclideanSpace.single 1 1) i := by
  conv_lhs => rw [plane_eq w]
  simp

theorem labelFlow_det (M : Plane →L[ℝ] Plane) : M.det =
    M (EuclideanSpace.single 0 1) 0 * M (EuclideanSpace.single 1 1) 1 -
      M (EuclideanSpace.single 1 1) 0 * M (EuclideanSpace.single 0 1) 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The adjugate inverts maps of determinant one. -/
theorem labelFlow_apply_adj {M : Plane →L[ℝ] Plane} (hM : M (EuclideanSpace.single 0 1) 0 *
    M (EuclideanSpace.single 1 1) 1 - M (EuclideanSpace.single 1 1) 0 *
      M (EuclideanSpace.single 0 1) 1 = 1) (w : Plane) : M (labelFlowAdj M w) = w := by
  ext i
  rw [labelFlow_apply, labelFlowAdj_zero, labelFlowAdj_one]
  fin_cases i
  · simp only [Fin.zero_eta]; linear_combination w 0 * hM
  · simp only [Fin.mk_one]; linear_combination w 1 * hM

theorem labelFlowAdj_apply {M : Plane →L[ℝ] Plane} (hM : M (EuclideanSpace.single 0 1) 0 *
    M (EuclideanSpace.single 1 1) 1 - M (EuclideanSpace.single 1 1) 0 *
      M (EuclideanSpace.single 0 1) 1 = 1) (w : Plane) : labelFlowAdj M (M w) = w := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [labelFlowAdj_zero, labelFlow_apply M w 0, labelFlow_apply M w 1]
    linear_combination w 0 * hM
  · simp only [Fin.mk_one]
    rw [labelFlowAdj_one, labelFlow_apply M w 0, labelFlow_apply M w 1]
    linear_combination w 1 * hM

theorem norm_labelFlowAdj_le (M : Plane →L[ℝ] Plane) (w : Plane) :
    ‖labelFlowAdj M w‖ ≤ 4 * ‖M‖ * ‖w‖ := by
  have h1 : ∀ i j : Fin 2, |M (EuclideanSpace.single i 1) j| ≤ ‖M‖ := fun i j => by
    refine (PiLp.norm_apply_le (M (EuclideanSpace.single i 1)) j).trans ?_
    simpa using M.le_opNorm (EuclideanSpace.single i 1)
  have h2 : ∀ i : Fin 2, |w i| ≤ ‖w‖ := fun i => PiLp.norm_apply_le w i
  have h3 : ∀ x y z u : ℝ, |x| ≤ ‖M‖ → |y| ≤ ‖w‖ → |z| ≤ ‖M‖ → |u| ≤ ‖w‖ →
      |x * y - z * u| ≤ 2 * (‖M‖ * ‖w‖) := fun x y z u hx hy hz hu => by
    calc _ ≤ |x * y| + |z * u| := abs_sub _ _
      _ = |x| * |y| + |z| * |u| := by rw [abs_mul, abs_mul]
      _ ≤ ‖M‖ * ‖w‖ + ‖M‖ * ‖w‖ := by gcongr
      _ = _ := by ring
  have h4 : ∀ i : Fin 2, ‖(EuclideanSpace.single i (1 : ℝ) : Plane)‖ = 1 := fun i => by simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, h4, h4, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have a := h3 _ _ _ _ (h1 1 1) (h2 0) (h1 1 0) (h2 1)
  have b := h3 _ _ _ _ (h1 0 0) (h2 1) (h1 0 1) (h2 0)
  linarith

end Algebra

section Divergence

theorem divergence_eq_components {w : Plane → Plane} {a : Plane} (hw : DifferentiableAt ℝ w a) :
    divergence w a = fderiv ℝ (fun y => w y 0) a (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y => w y 1) a (EuclideanSpace.single 1 1) := by
  have h : ∀ i : Fin 2, fderiv ℝ (fun y => w y i) a =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ w a) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp a hw.hasFDerivAt).fderiv
  rw [divergence, Fin.sum_univ_two, h, h]
  rfl

/-- Derivative of one entry of the gradient. -/
theorem hasFDerivAt_entry {X : Plane → Plane} (hX : ContDiff ℝ 2 X) (a e : Plane) (i : Fin 2) :
    HasFDerivAt (fun y => fderiv ℝ X y e i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ (fderiv ℝ X) a).flip e)) a := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ X) a :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero a
  have h2 := h1.hasFDerivAt.clm_apply (hasFDerivAt_const e a)
  rw [ContinuousLinearMap.comp_zero, zero_add] at h2
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp a h2

/-- The Piola identity: the divergence of `adj(DX) u` contains no second derivatives of `X`. -/
theorem divergence_labelFlowAdj {X u : Plane → Plane} (hX : ContDiff ℝ 2 X) {a : Plane}
    (hu : DifferentiableAt ℝ u a) :
    divergence (fun y => labelFlowAdj (fderiv ℝ X y) (u y)) a =
      fderiv ℝ X a (EuclideanSpace.single 1 1) 1 * fderiv ℝ u a (EuclideanSpace.single 0 1) 0 -
      fderiv ℝ X a (EuclideanSpace.single 1 1) 0 * fderiv ℝ u a (EuclideanSpace.single 0 1) 1 +
      (fderiv ℝ X a (EuclideanSpace.single 0 1) 0 * fderiv ℝ u a (EuclideanSpace.single 1 1) 1 -
      fderiv ℝ X a (EuclideanSpace.single 0 1) 1 * fderiv ℝ u a (EuclideanSpace.single 1 1) 0) := by
  have hE := fun e i => hasFDerivAt_entry hX a e i
  have hU : ∀ i : Fin 2, HasFDerivAt (fun y => u y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ u a)) a := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp a hu.hasFDerivAt
  have h0 := ((hE (EuclideanSpace.single 1 1) 1).mul (hU 0)).sub
    ((hE (EuclideanSpace.single 1 1) 0).mul (hU 1))
  have h1 := ((hE (EuclideanSpace.single 0 1) 0).mul (hU 1)).sub
    ((hE (EuclideanSpace.single 0 1) 1).mul (hU 0))
  have hd : DifferentiableAt ℝ (fun y => labelFlowAdj (fderiv ℝ X y) (u y)) a :=
    (h0.differentiableAt.smul_const _).add (h1.differentiableAt.smul_const _)
  have hsymm : ∀ b c : Plane, fderiv ℝ (fderiv ℝ X) a b c = fderiv ℝ (fderiv ℝ X) a c b :=
    fun b c => (hX.contDiffAt.isSymmSndFDerivAt (by simp)) b c
  rw [divergence_eq_components hd]
  have e0 := h0.congr_of_eventuallyEq (f₁ := fun y => labelFlowAdj (fderiv ℝ X y) (u y) 0)
    (Eventually.of_forall fun y => labelFlowAdj_zero _ _)
  have e1 := h1.congr_of_eventuallyEq (f₁ := fun y => labelFlowAdj (fderiv ℝ X y) (u y) 1)
    (Eventually.of_forall fun y => labelFlowAdj_one _ _)
  rw [e0.fderiv, e1.fderiv]
  have hp : ∀ (i : Fin 2) (x : Plane), EuclideanSpace.proj (𝕜 := ℝ) i x = x i := fun _ _ => rfl
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hp, smul_eq_mul]
  rw [hsymm (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)]
  ring

end Divergence

end TruthMines.BoussinesqPlaneBlowup
