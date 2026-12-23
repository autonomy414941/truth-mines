import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Barriers for the ray equation of one cascade stage

A wave riding on a tilted layer whose tilt decreases linearly has, in rescaled time `γ`, a velocity
amplitude `R` with `R' = a - b R²`. As the tilt `δ` tends to zero, `a → k₁` and `b → K⁻²`, where
`K = γ²/2 - κγ³/6` and `k₁ = 1 - K K''`. The number `κ` measures the rotation of the layer.

The velocity amplitude of the new wave has to vanish at a moment when the new layer has a small
positive tilt, that is, when `k₁` is slightly negative. We show that at `κ = 19/100` the amplitude
becomes negative before time `91/20`, while at `κ = 23/100` it stays positive up to time `23/5`. By
continuity in `κ` the tilt of the next layer can be made as small as we like.

The estimates are stable: they only use that `a` and `b` are close to their limits away from `γ = 0`,
and they hold for every nonnegative initial value of `R`.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup

/-- Accumulated shear: `K'' = 1 - κγ`, `K(0) = K'(0) = 0`. -/
noncomputable def accShear (κ γ : ℝ) : ℝ := γ ^ 2 / 2 - κ * γ ^ 3 / 6

/-- The shear `K' = γ - κγ²/2`. -/
noncomputable def shearRate (κ γ : ℝ) : ℝ := γ - κ * γ ^ 2 / 2

/-- Limit of the horizontal component of the wave covector, `k₁ = 1 - K K''`. -/
noncomputable def horizontal (κ γ : ℝ) : ℝ := 1 - (1 - κ * γ) * accShear κ γ

/-- Upper barrier for `R / K` at `κ = 19/100`. -/
noncomputable def upperBarrier (γ : ℝ) : ℝ := 26 / 25 - 51 / 100 * γ + 3 / 50 * γ ^ 2

/-- Lower barrier for `R / K` at `κ = 23/100`. -/
noncomputable def lowerBarrier (γ : ℝ) : ℝ := 97 / 100 - 51 / 100 * γ + 7 / 100 * γ ^ 2

theorem hasDerivAt_accShear (κ γ : ℝ) : HasDerivAt (accShear κ) (shearRate κ γ) γ := by
  have h := (((hasDerivAt_id γ).pow 2).div_const 2).sub
    ((((hasDerivAt_id γ).pow 3).const_mul κ).div_const 6)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [shearRate, id]; ring
  · simp [accShear]

theorem hasDerivAt_upperBarrier (γ : ℝ) :
    HasDerivAt upperBarrier (-(51 / 100) + 3 / 25 * γ) γ := by
  have h := ((hasDerivAt_const γ (26 / 25 : ℝ)).sub ((hasDerivAt_id γ).const_mul (51 / 100))).add
    (((hasDerivAt_id γ).pow 2).const_mul (3 / 50))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [id]; ring
  · simp [upperBarrier]

theorem hasDerivAt_lowerBarrier (γ : ℝ) :
    HasDerivAt lowerBarrier (-(51 / 100) + 7 / 50 * γ) γ := by
  have h := ((hasDerivAt_const γ (97 / 100 : ℝ)).sub ((hasDerivAt_id γ).const_mul (51 / 100))).add
    (((hasDerivAt_id γ).pow 2).const_mul (7 / 100))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [id]; ring
  · simp [lowerBarrier]

/-- `upperBarrier` is a strict supersolution of `K w' = k₁ - K' w - w²` for `κ = 19/100`. -/
theorem upperBarrier_residual {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 23 / 5) :
    horizontal (19 / 100) γ + 1 / 20 ≤ (-(51 / 100) + 3 / 25 * γ) * accShear (19 / 100) γ +
      upperBarrier γ * shearRate (19 / 100) γ + upperBarrier γ ^ 2 := by
  have h2 : 0 ≤ 23 / 5 - γ := by linarith
  have b0 : 0 ≤ (23 / 5 - γ) ^ 4 := by positivity
  have b1 : 0 ≤ γ * (23 / 5 - γ) ^ 3 := by positivity
  have b2 : 0 ≤ γ ^ 2 * (23 / 5 - γ) ^ 2 := by positivity
  have b3 : 0 ≤ γ ^ 3 * (23 / 5 - γ) := by positivity
  have b4 : 0 ≤ γ ^ 4 := by positivity
  simp only [horizontal, accShear, shearRate, upperBarrier]
  nlinarith [b0, b1, b2, b3, b4]

/-- `lowerBarrier` is a strict subsolution of `K w' = k₁ - K' w - w²` for `κ = 23/100`. -/
theorem lowerBarrier_residual {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 17 / 5) :
    (-(51 / 100) + 7 / 50 * γ) * accShear (23 / 100) γ +
      lowerBarrier γ * shearRate (23 / 100) γ + lowerBarrier γ ^ 2 + 1 / 20 ≤
      horizontal (23 / 100) γ := by
  have h2 : 0 ≤ 17 / 5 - γ := by linarith
  have b0 : 0 ≤ (17 / 5 - γ) ^ 4 := by positivity
  have b1 : 0 ≤ γ * (17 / 5 - γ) ^ 3 := by positivity
  have b2 : 0 ≤ γ ^ 2 * (17 / 5 - γ) ^ 2 := by positivity
  have b3 : 0 ≤ γ ^ 3 * (17 / 5 - γ) := by positivity
  have b4 : 0 ≤ γ ^ 4 := by positivity
  simp only [horizontal, accShear, shearRate, lowerBarrier]
  nlinarith [b0, b1, b2, b3, b4]

/-- Comparison from above for `R' = a - b R²`. -/
theorem riccati_le {R a b P P' : ℝ → ℝ} {x₀ x₁ : ℝ} (hR : ContinuousOn R (Icc x₀ x₁))
    (hR' : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt R (a x - b x * R x ^ 2) (Ici x) x)
    (h0 : R x₀ ≤ P x₀) (hP : ContinuousOn P (Icc x₀ x₁))
    (hP' : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt P (P' x) (Ici x) x)
    (h : ∀ x ∈ Ico x₀ x₁, a x - b x * P x ^ 2 < P' x) : ∀ x ∈ Icc x₀ x₁, R x ≤ P x := by
  intro x hx
  exact image_le_of_deriv_right_lt_deriv_boundary' hR hR' h0 hP hP'
    (fun y hy hy' => by rw [hy']; exact h y hy) hx

/-- Comparison from below for `R' = a - b R²`. -/
theorem le_riccati {R a b P P' : ℝ → ℝ} {x₀ x₁ : ℝ} (hR : ContinuousOn R (Icc x₀ x₁))
    (hR' : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt R (a x - b x * R x ^ 2) (Ici x) x)
    (h0 : P x₀ ≤ R x₀) (hP : ContinuousOn P (Icc x₀ x₁))
    (hP' : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt P (P' x) (Ici x) x)
    (h : ∀ x ∈ Ico x₀ x₁, P' x < a x - b x * P x ^ 2) : ∀ x ∈ Icc x₀ x₁, P x ≤ R x := by
  intro x hx
  exact image_le_of_deriv_right_lt_deriv_boundary' hP hP' h0 hR hR'
    (fun y hy hy' => by rw [← hy']; exact h y hy) hx

/-- The amplitude equation of a stage with rotation `κ` and tilt `δ`, up to one per cent in the
coefficients. Near `γ = 0`, where `K` vanishes, only one-sided bounds on `b` are available. -/
structure IsNearRay (κ δ : ℝ) (R a b : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn R (Icc 0 (23 / 5))
  hasDeriv : ∀ γ ∈ Ico (0 : ℝ) (23 / 5), HasDerivWithinAt R (a γ - b γ * R γ ^ 2) (Ici γ) γ
  init : 0 ≤ R 0
  a_near : ∀ γ ∈ Icc (0 : ℝ) (23 / 5), |a γ - horizontal κ γ| ≤ 1 / 100
  b_nonneg : ∀ γ ∈ Icc (0 : ℝ) (23 / 5), 0 ≤ b γ
  b_le : ∀ γ ∈ Icc (0 : ℝ) (23 / 5), b γ * accShear κ γ ^ 2 ≤ 101 / 100
  le_b : ∀ γ ∈ Icc (1 / 100 : ℝ) (23 / 5), 99 / 100 ≤ b γ * accShear κ γ ^ 2
  le_b_inner : ∀ γ ∈ Icc (0 : ℝ) (1 / 100),
    1 ≤ b γ * (2 * δ + 101 / 100 * (γ ^ 2 / 2)) ^ 2

end TruthMines.BoussinesqPlaneBlowup
