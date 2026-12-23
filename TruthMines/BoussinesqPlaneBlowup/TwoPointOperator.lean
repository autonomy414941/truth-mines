import TruthMines.BoussinesqPlaneBlowup.TimeEnergy
import TruthMines.BoussinesqPlaneBlowup.OrbitInverse

/-!
# The linear problem with both time endpoints prescribed

The unknown is `h = w'' + Q` with `w'' = P h`, `Q = h - P h`, `w(0) = w(τ) = 0`. The operator is
`h ↦ F* (F w)'' + B w + Q`. It is a bounded bijection of `C([0, τ]; H)` if the form of `B` is
bounded by `μ(t) ‖F w‖²` with `τ ∫ μ ≤ 1/2`. The proof is an energy estimate, uniform along the
segment that joins the operator to the identity.
-/

set_option autoImplicit false

open MeasureTheory Set intervalIntegral
open scoped RealInnerProductSpace NNReal

namespace TruthMines.BoussinesqPlaneBlowup

section Apply

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {τ : ℝ}

/-- Apply a time-dependent operator to a time-dependent vector. -/
noncomputable def applyTime (τ : ℝ) :
    C(Time τ, E →L[ℝ] F) →L[ℝ] C(Time τ, E) →L[ℝ] C(Time τ, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(Time τ, E →L[ℝ] F)) (y : C(Time τ, E)) =>
        (⟨fun t => A t (y t), by fun_prop⟩ : C(Time τ, F)))
      (fun A B y => by ext t; rfl) (fun c A y => by ext t; rfl)
      (fun A y z => by ext t; exact (A t).map_add _ _)
      (fun c A y => by ext t; exact (A t).map_smul _ _))
    1 (fun A y => by
      rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
      intro t
      calc ‖A t (y t)‖ ≤ ‖A t‖ * ‖y t‖ := (A t).le_opNorm _
        _ ≤ ‖A‖ * ‖y‖ := by
          gcongr
          exacts [A.norm_coe_le_norm t, y.norm_coe_le_norm t])

theorem applyTime_apply (A : C(Time τ, E →L[ℝ] F)) (y : C(Time τ, E)) (t : Time τ) :
    applyTime τ A y t = A t (y t) := rfl

theorem norm_applyTime_le (A : C(Time τ, E →L[ℝ] F)) (y : C(Time τ, E)) :
    ‖applyTime τ A y‖ ≤ ‖A‖ * ‖y‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  calc ‖A t (y t)‖ ≤ ‖A t‖ * ‖y t‖ := (A t).le_opNorm _
    _ ≤ ‖A‖ * ‖y‖ := by
      gcongr
      exacts [A.norm_coe_le_norm t, y.norm_coe_le_norm t]

theorem IsTimeDeriv.applyTime {hτ : 0 < τ} {A A' : C(Time τ, E →L[ℝ] F)} {y y' : C(Time τ, E)}
    (hA : IsTimeDeriv hτ A A') (hy : IsTimeDeriv hτ y y') :
    IsTimeDeriv hτ (applyTime τ A y)
      (BoussinesqPlaneBlowup.applyTime τ A' y + BoussinesqPlaneBlowup.applyTime τ A y') :=
  fun t ht => (hA t ht).clm_apply (hy t ht)

end Apply

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ}

/-- The operator `h ↦ M₀ w'' + 2 M₁ w' + M₂ w + (h - P h)` with `w'' = P h`, `w(0) = w(τ) = 0`. -/
noncomputable def twoPointOp (hτ : 0 < τ) (P : H →L[ℝ] H) (M₀ M₁ M₂ : C(Time τ, H →L[ℝ] H)) :
    C(Time τ, H) →L[ℝ] C(Time τ, H) :=
  (applyTime τ M₀).comp (mapTime τ P) +
    (2 : ℝ) • (applyTime τ M₁).comp ((greenDeriv hτ).comp (mapTime τ P)) +
    (applyTime τ M₂).comp ((green hτ).comp (mapTime τ P)) +
    (ContinuousLinearMap.id ℝ _ - mapTime τ P)

/-- Coefficients of a coercive problem: `M₀ = F* F`, `M₁ = F* F'`, `M₂ = F* F'' + B`, with all
bounds expressed by one number `R`. -/
structure CoerciveProblem (hτ : 0 < τ) (P : H →L[ℝ] H) (M₀ M₁ M₂ : C(Time τ, H →L[ℝ] H))
    (R : ℝ) where
  (F F' F'' Fs B : C(Time τ, H →L[ℝ] H))
  μ : C(Time τ, ℝ)
  one_le : 1 ≤ R
  time_le : τ ≤ R
  proj : ∀ x, P (P x) = P x
  symm : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫
  deriv : IsTimeDeriv hτ F F'
  deriv' : IsTimeDeriv hτ F' F''
  adj : ∀ t x y, ⟪Fs t x, y⟫ = ⟪x, F t y⟫
  eq₀ : ∀ t x, M₀ t x = Fs t (F t x)
  eq₁ : ∀ t x, M₁ t x = Fs t (F' t x)
  eq₂ : ∀ t x, M₂ t x = Fs t (F'' t x) + B t x
  lower : ∀ t x, ‖x‖ ≤ R * ‖F t x‖
  bound' : ∀ t x, ‖F' t x‖ ≤ R * ‖x‖
  bound₀ : ∀ t x, ‖M₀ t x‖ ≤ R ^ 2 * ‖x‖
  bound₁ : ∀ t x, ‖M₁ t x‖ ≤ R ^ 2 * ‖x‖
  bound₂ : ∀ t x, ‖M₂ t x‖ ≤ 2 * R ^ 2 * ‖x‖
  nonneg : ∀ t, 0 ≤ μ t
  form_le : ∀ t x, ⟪B t x, x⟫ ≤ μ t * ‖F t x‖ ^ 2
  small : τ * ∫ s in (0 : ℝ)..τ, lift hτ μ s ≤ 1 / 2

omit [CompleteSpace H] in
/-- Integration by parts for a function that vanishes at both ends. -/
theorem integral_inner_deriv {hτ : 0 < τ} {u v w : C(Time τ, H)} (h : IsTimeDeriv hτ u v)
    (h' : IsTimeDeriv hτ v w) (h0 : u (initialTime hτ) = 0) (h1 : u (finalTime hτ) = 0) :
    ∫ s in (0 : ℝ)..τ, ⟪lift hτ w s, lift hτ u s⟫ = -∫ s in (0 : ℝ)..τ, ‖lift hτ v s‖ ^ 2 := by
  have cu := continuous_lift hτ u
  have cv := continuous_lift hτ v
  have cw := continuous_lift hτ w
  have h2 : ∫ s in (0 : ℝ)..τ, (⟪lift hτ v s, lift hτ v s⟫ + ⟪lift hτ w s, lift hτ u s⟫) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt_of_le hτ.le (cv.inner cu).continuousOn (fun s hs => ?_)
      (((cv.inner cv).add (cw.inner cu)).intervalIntegrable _ _),
      lift_of_mem hτ u (left_mem_Icc.mpr hτ.le), lift_of_mem hτ u (right_mem_Icc.mpr hτ.le)]
    · change ⟪_, u (finalTime hτ)⟫ - ⟪_, u (initialTime hτ)⟫ = 0
      rw [h0, h1, inner_zero_right, inner_zero_right, sub_zero]
    · have hn := Icc_mem_nhds hs.1 hs.2
      exact ((h' s (Ioo_subset_Icc_self hs)).hasDerivAt hn).inner ℝ
        ((h s (Ioo_subset_Icc_self hs)).hasDerivAt hn)
  rw [integral_add ((cv.inner cv).intervalIntegrable _ _)
    ((cw.inner cu).intervalIntegrable _ _)] at h2
  simp only [real_inner_self_eq_norm_sq] at h2
  linarith

end TruthMines.BoussinesqPlaneBlowup
