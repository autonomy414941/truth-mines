module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.TimeWindow

/-!
# Continuous upper and lower tests for low energy

A continuous ramp between exp(−B) and exp(−A), divided by the time
coordinate on its support, undoes the positive-time weighting. At zero
the test vanishes identically in a neighborhood.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open Set

/-- A sharp rescaled energy cutoff, defined even at spectral value zero. -/
def low (r : ℕ) (A : ℝ) : Set unitInterval :=
  {x | Real.exp (-A) ≤ x.val ^ r}

theorem measurableSet_low (r : ℕ) (A : ℝ) : MeasurableSet (low r A) :=
  (isClosed_le continuous_const (by fun_prop : Continuous (fun x : unitInterval =>
    x.val ^ r))).measurableSet

/-- Measure of the spectral region E ≤ A/r after rescaling the weight by r⁸. -/
def lowMass (r : ℕ) (ν : Measure unitInterval) (A : ℝ) : ℝ :=
  (r : ℝ) ^ 8 * ν.real (low r A)

def ramp (A B t : ℝ) := min 1 (max 0 ((t - Real.exp (-B)) / (Real.exp (-A) - Real.exp (-B))))

def probe (A B : ℝ) (t : unitInterval) := ramp A B t.val / max t.val (Real.exp (-B))

theorem continuous_probe (A B : ℝ) : Continuous (probe A B) := by
  have hp : ∀ t : unitInterval, max t.val (Real.exp (-B)) ≠ 0 :=
    fun t => ((Real.exp_pos _).trans_le (le_max_right _ _)).ne'
  unfold probe ramp
  exact Continuous.div (by fun_prop) (by fun_prop) hp

theorem ramp_nonneg (A B t : ℝ) : 0 ≤ ramp A B t :=
  le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (A B t : ℝ) : ramp A B t ≤ 1 := min_le_left _ _

variable {A B t : ℝ}

theorem ramp_left (h : A < B) (ht : Real.exp (-A) ≤ t) : ramp A B t = 1 := by
  have hc := Real.exp_lt_exp.mpr (neg_lt_neg h)
  exact min_eq_left (((le_div_iff₀ (sub_pos.mpr hc)).mpr
    (by linarith only [ht])).trans (le_max_right _ _))

theorem ramp_right (h : A < B) (ht : t ≤ Real.exp (-B)) : ramp A B t = 0 := by
  have hc := Real.exp_lt_exp.mpr (neg_lt_neg h)
  exact (show min (1 : ℝ) (max 0 ((t - Real.exp (-B)) /
    (Real.exp (-A) - Real.exp (-B)))) = 0 by
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ht) (sub_nonneg.mpr hc.le)), min_eq_right zero_le_one])

theorem mul_probe (h : A < B) (s : unitInterval) : s.val * probe A B s = ramp A B s.val := by
  unfold probe
  rcases le_total s.val (Real.exp (-B)) with hs | hs
  · rw [ramp_right h hs, zero_div, mul_zero]
  · rw [max_eq_left hs, mul_div_cancel₀ _ ((Real.exp_pos _).trans_le hs).ne']

/-- Use a continuous test to bracket the raw transfer mass. -/
theorem low_test (r : ℕ) (ν : Measure unitInterval) [IsFiniteMeasure ν] (h : A < B) :
    lowMass r ν A ≤ (∫ t, probe A B t ∂(rescaled r ν : Measure unitInterval)) ∧
    (∫ t, probe A B t ∂(rescaled r ν : Measure unitInterval)) ≤ lowMass r ν B := by
  let g : unitInterval → ℝ := fun x => ramp A B (x.val ^ r)
  have hg : Continuous g := by unfold g ramp; fun_prop
  have hi := hg.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have he : (∫ t, probe A B t ∂(rescaled r ν : Measure unitInterval)) =
      (r : ℝ) ^ 8 * ∫ x, g x ∂ν := by
    rw [rescaled_integral _ _ (continuous_probe A B)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => mul_probe h (timePower r x))
  have hind (C : ℝ) : Integrable ((low r C).indicator fun _ => (1 : ℝ)) ν :=
    (integrable_const _).indicator (measurableSet_low _ _)
  have hind' (C : ℝ) : (∫ x, (low r C).indicator (fun _ => (1 : ℝ)) x ∂ν) =
      ν.real (low r C) := by
    exact integral_indicator_one (measurableSet_low _ _)
  rw [he, lowMass, lowMass, ← hind', ← hind']
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine integral_mono (hind A) hi (fun x => ?_)
    by_cases hx : x ∈ low r A
    · rw [indicator_of_mem hx]
      exact (ramp_left h hx).ge
    rw [indicator_of_notMem hx]
    exact ramp_nonneg _ _ _
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine integral_mono hi (hind B) (fun x => ?_)
    by_cases hx : x ∈ low r B
    · rw [indicator_of_mem hx]
      exact ramp_le_one _ _ _
    rw [indicator_of_notMem hx]
    exact (ramp_right h (le_of_not_ge (show ¬ Real.exp (-B) ≤ x.val ^ r from hx))).le

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
