module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedBlend
import Mathlib.Tactic

/-!
# Refreshing hidden endpoints independently

At each endpoint the old state is kept with probability t.
The complementary draw has the original marginal distribution.
The trial is unchanged and the centered cubic trace scales by t^6.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def refreshed (t : ℝ) (K : Form X) : Form X :=
  ⟨fun p => t^2 * K p + (t*(1-t)) * (act μ K 1 p.1 + act μ K 1 p.2) +
      (1-t)^2 * energy μ K 1, by fun_prop⟩

variable {t : ℝ} {K J : Form X}

theorem refreshed_apply (t : ℝ) (K : Form X) (x y : X) : refreshed μ t K (x,y) =
    t^2*K (x,y) + (t*(1-t)) * (act μ K 1 x + act μ K 1 y) +
      (1-t)^2 * energy μ K 1 := rfl

theorem refresh_sym (t : ℝ) (h : Sym K) : Sym (refreshed μ t K) := by
  intro x y
  rw [refreshed_apply, refreshed_apply, h x y]
  ring

theorem row_average (K : Form X) :
    (∫ x, act μ K 1 x ∂μ) = energy μ K 1 := by
  simp only [evaluate, dot, ContinuousMap.one_apply, one_mul]

theorem refresh_row (t : ℝ) (K : Form X) (x : X) :
    act μ (refreshed μ t K) 1 x = t * act μ K 1 x + (1-t) * energy μ K 1 := by
  rw [act_apply]
  simp only [ContinuousMap.one_apply, mul_one, refreshed_apply]
  rw [integral_add (finite (by fun_prop)) (finite (by fun_prop)),
    integral_add (finite (by fun_prop)) (finite (by fun_prop)), integral_const_mul,
    integral_const_mul, integral_add (finite (by fun_prop)) (finite (by fun_prop)),
    row_average, integral_const, integral_const, probReal_univ]
  simp only [act_apply, ContinuousMap.one_apply, mul_one, one_smul]
  ring

theorem refresh_mean (t : ℝ) (K : Form X) :
    energy μ (refreshed μ t K) 1 = energy μ K 1 := by
  rw [← row_average]
  simp_rw [refresh_row]
  rw [integral_add (finite (by fun_prop)) (integrable_const _), integral_const_mul,
    row_average, integral_const, probReal_univ, one_smul]
  ring

theorem refresh_center (t : ℝ) (K : Form X) :
    center μ (refreshed μ t K) = (t^2) • center μ K := by
  ext ⟨x,y⟩
  rw [center_apply, refresh_row, refresh_row, refresh_mean, refreshed_apply,
    ContinuousMap.smul_apply, smul_eq_mul, center_apply]
  ring

theorem refresh_cube (t : ℝ) (K : Form X) :
    cube μ (center μ (refreshed μ t K)) = t^6 * cube μ (center μ K) := by
  rw [refresh_center]
  unfold cube triple
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [walk, ContinuousMap.smul_apply, smul_eq_mul]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
