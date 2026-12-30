module

public import TruthMines.Results.FourierCritical.Grid

/-!
# Geometric summation of a two-sided Fourier bound
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.SlicingSharpness
open TruthMines.FourierTransport

namespace Examples

open Finset

def pulse (x : ℝ) := min x x⁻¹

def step (x : ℝ) := x/(1+x)

variable {x y p : ℝ} {k : ℕ}

lemma step_le (hx : 0 ≤ x) (hxy : x ≤ y) : step x ≤ step y := by
  have := hx.trans hxy
  rw [step,step,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma pulse_le (hx : 0 ≤ x) (hxy : 2*x ≤ y) :
    pulse x ≤ 6 * (step y - step x) := by
  refine le_trans (b := 6 * (step (2*x) - step x)) ?_
    (mul_le_mul_of_nonneg_left (sub_le_sub (step_le (by positivity) hxy) le_rfl)
      (by norm_num))
  have he : step (2*x) - step x = x/((1+2*x)*(1+x)) := by
    unfold step
    field_simp
    ring
  rw [he,← mul_div_assoc]
  rcases le_total x 1 with h|h
  · refine (min_le_left x x⁻¹).trans ?_
    rw [le_div_iff₀ (by positivity),mul_comm 6]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hx
  have hp := zero_lt_one.trans_le h
  refine (min_le_right x x⁻¹).trans ?_
  rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ hp]
  nlinarith

lemma pulse_sum (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hg : ∀ i, 2 * u i ≤ u (i+1)) (N : ℕ) :
    (∑ i ∈ range N, pulse (u i)) ≤ 6 := by
  refine (sum_le_sum (s := range N) fun i _ => pulse_le (hu i) (hg i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub (fun i => step (u i))]
  have hh : step (u N) ≤ 1 := (div_le_one (by linarith [hu N] : 0 < 1+u N)).mpr (by linarith)
  have he : 0 ≤ step (u 0) := div_nonneg (hu 0) (by linarith [hu 0])
  linarith

lemma pulse_power {b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hp : b ≤ p) (hk : p+b ≤ k+1) :
    min 1 (x^(k+1)) ≤ x^p * pulse (x^b) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [pulse,Real.zero_rpow hb.ne']
  have he := Real.rpow_pos_of_pos hx b
  rcases le_total x 1 with h|h
  · have hh := Real.rpow_le_one hx.le h hb.le
    rw [pulse,min_eq_left (hh.trans ((one_le_inv₀ he).mpr hh)),← Real.rpow_add hx]
    refine (min_le_right ..).trans ?_
    rw [← Real.rpow_natCast,Nat.cast_succ]
    exact Real.rpow_le_rpow_of_exponent_ge hx h hk
  have hh := Real.one_le_rpow h hb.le
  rw [pulse,min_eq_right ((inv_le_one_of_one_le₀ hh).trans hh),← div_eq_mul_inv]
  exact (min_le_left ..).trans ((one_le_div he).mpr (Real.rpow_le_rpow_of_exponent_le h hp))

lemma pulse_bound (hx : 0 ≤ x) (hp : 1 ≤ p) (hk : p ≤ k) :
    min 1 (x^(k+1)) ≤ x^p * pulse x := by
  simpa only [Real.rpow_one] using pulse_power hx zero_lt_one hp (add_le_add_left hk 1)

end Examples

end TruthMines.FourierCritical
