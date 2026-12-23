module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A smooth truncation

`trunc a` is the identity on `[-a, a]` and constant on each side of `[-2a, 2a]`. Its values are
`O(a)`, its derivative lies in `[0, 1]`, and its second derivative is `O(1/a)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace TruthMines.NoSlipInviscidLimit

/-- A smooth function equal to one on `[-1, 1]` and to zero outside `[-2, 2]`. -/
def plateau (s : ℝ) : ℝ := Real.smoothTransition (2 - s) * Real.smoothTransition (2 + s)

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem plateau_nonneg (s : ℝ) : 0 ≤ plateau s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem plateau_le_one (s : ℝ) : plateau s ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem plateau_eq_one {s : ℝ} (hs : |s| ≤ 1) : plateau s = 1 := by
  rw [abs_le] at hs
  rw [plateau, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem plateau_eq_zero {s : ℝ} (hs : 2 ≤ |s|) : plateau s = 0 := by
  rcases le_abs.mp hs with h | h
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - s ≤ 0), zero_mul]
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + s ≤ 0), mul_zero]

theorem hasCompactSupport_plateau : HasCompactSupport plateau :=
  HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun s hs =>
    plateau_eq_zero <| by
      by_contra hcon
      rw [not_le, abs_lt] at hcon
      exact hs ⟨hcon.1.le, hcon.2.le⟩

/-- A smooth truncation at level `a`. -/
def trunc (a s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, plateau (r / a)

theorem trunc_zero (a : ℝ) : trunc a 0 = 0 := intervalIntegral.integral_same

theorem continuous_plateau_div (a : ℝ) : Continuous fun r : ℝ => plateau (r / a) :=
  contDiff_plateau.continuous.comp (continuous_id.div_const a)

theorem hasDerivAt_trunc (a s : ℝ) : HasDerivAt (trunc a) (plateau (s / a)) s :=
  ((continuous_plateau_div a).integral_hasStrictDerivAt 0 s).hasDerivAt

theorem deriv_trunc (a : ℝ) : deriv (trunc a) = fun s => plateau (s / a) :=
  funext fun s => (hasDerivAt_trunc a s).deriv

theorem contDiff_trunc (a : ℝ) : ContDiff ℝ ∞ (trunc a) := by
  rw [contDiff_infty_iff_deriv, deriv_trunc]
  exact ⟨fun s => (hasDerivAt_trunc a s).differentiableAt,
    contDiff_plateau.comp (contDiff_id.div_const a)⟩

theorem deriv_trunc_nonneg (a s : ℝ) : 0 ≤ deriv (trunc a) s := by
  rw [deriv_trunc]
  exact plateau_nonneg _

theorem deriv_trunc_le_one (a s : ℝ) : deriv (trunc a) s ≤ 1 := by
  rw [deriv_trunc]
  exact plateau_le_one _

theorem deriv_trunc_eq_one {a s : ℝ} (ha : 0 < a) (hs : |s| ≤ a) : deriv (trunc a) s = 1 := by
  rw [deriv_trunc]
  refine plateau_eq_one ?_
  rwa [abs_div, abs_of_pos ha, div_le_one ha]

theorem deriv_deriv_trunc_eq_zero {a s : ℝ} (ha : 0 < a) (hs : |s| < a) :
    deriv (deriv (trunc a)) s = 0 := by
  have hev : deriv (trunc a) =ᶠ[𝓝 s] fun _ => 1 := by
    have h : {r : ℝ | |r| < a} ∈ 𝓝 s := (isOpen_lt continuous_abs continuous_const).mem_nhds hs
    filter_upwards [h] with r hr using deriv_trunc_eq_one ha (le_of_lt hr)
  rw [hev.deriv_eq, deriv_const]

theorem deriv_deriv_trunc (a s : ℝ) : deriv (deriv (trunc a)) s = deriv plateau (s / a) / a := by
  have h1 : HasDerivAt plateau (deriv plateau (s / a)) (s / a) :=
    ((contDiff_plateau.differentiable (by simp)) _).hasDerivAt
  have h2 : HasDerivAt (fun r : ℝ => r / a) (1 / a) s := (hasDerivAt_id s).div_const a
  have h3 := HasDerivAt.comp (h₂ := plateau) (h := fun r : ℝ => r / a) s h1 h2
  rw [deriv_trunc, show (fun r : ℝ => plateau (r / a)) = plateau ∘ fun r => r / a from rfl,
    h3.deriv, mul_one_div]

theorem abs_trunc_le {a : ℝ} (ha : 0 < a) (s : ℝ) : |trunc a s| ≤ (∫ r, plateau r) * a := by
  have hi : Integrable fun r : ℝ => plateau (r / a) :=
    (contDiff_plateau.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_plateau).comp_div ha.ne'
  calc |trunc a s| ≤ ∫ r in Ι 0 s, ‖plateau (r / a)‖ := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ r, ‖plateau (r / a)‖ :=
        setIntegral_le_integral hi.norm (Eventually.of_forall fun r => norm_nonneg _)
    _ = ∫ r, plateau (r / a) := by simp_rw [Real.norm_of_nonneg (plateau_nonneg _)]
    _ = (∫ r, plateau r) * a := by
        rw [Measure.integral_comp_div, abs_of_pos ha, smul_eq_mul, mul_comm]

/-- Bounds for the truncation and its second derivative, with one constant for all levels. -/
theorem exists_trunc_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ a, 0 < a → ∀ s,
    |trunc a s| ≤ C * a ∧ |deriv (deriv (trunc a)) s| ≤ C / a := by
  obtain ⟨D, hD⟩ := (contDiff_plateau.continuous_deriv (by simp)).bounded_above_of_compact_support
    hasCompactSupport_plateau.deriv
  refine ⟨max 1 (max (∫ r, plateau r) D), le_max_left _ _, fun a ha s => ⟨?_, ?_⟩⟩
  · refine (abs_trunc_le ha s).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [deriv_deriv_trunc, abs_div, abs_of_pos ha]
    gcongr
    exact (hD _).trans ((le_max_right _ _).trans (le_max_right _ _))

end TruthMines.NoSlipInviscidLimit
