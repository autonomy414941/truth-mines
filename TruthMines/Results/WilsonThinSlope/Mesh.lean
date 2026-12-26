module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Boxes


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def rays (y : Y) : Y := (2*π) • y

lemma norm_rays (y : Y) : ‖rays y‖ = 2*π*‖y‖ := by
  rw [rays, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma cube_norm {y : Y} (hy : y ∈ cube) : ‖y‖ ≤ 1/2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  intro t
  rw [Real.norm_eq_abs, abs_le]
  have ht := hy t (mem_univ t)
  change -(1:ℝ)/2 ≤ y t ∧ y t < 1/2 at ht
  constructor <;> linarith

lemma pixel_error {n : ℕ} (hn : 2 ≤ n) (y : Y) (t : Fin 3) :
    |(pixel n y t:ℝ) / n - y t| ≤ (n:ℝ)⁻¹ := by
  have hn' := cast_pos hn
  have h₁ : (2:ℝ)*(n/2:ℕ) ≤ n := by exact_mod_cast (by omega : 2*(n/2) ≤ n)
  have h₂ : (n:ℝ) ≤ 2*(n/2:ℕ)+1 := by exact_mod_cast (by omega : n ≤ 2*(n/2)+1)
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', ← one_div,
    div_le_div_iff_of_pos_right hn', abs_le, pixel, Int.cast_sub, Int.cast_natCast]
  have h₃ := Int.floor_le ((y t+1/2)*n)
  have h₄ := Int.lt_floor_add_one ((y t+1/2)*n)
  constructor <;> linarith

lemma foot_error {n : ℕ} (hn : 2 ≤ n) (y : Y) :
    ‖foot n (pixel n y) - rays y‖ ≤ 2*π/n := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro t
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have he : foot n (pixel n y) t - rays y t =
      (2*π) * ((pixel n y t:ℝ)/n-y t) := by
    simp [foot, sample, rays]
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2*π), div_eq_mul_inv (2*π)]
  exact mul_le_mul_of_nonneg_left (pixel_error hn y t) (by positivity)

lemma span_mesh {n : ℕ} (hn : 2 ≤ n) (y : Y) : ‖y‖ ≤ span₃ n (pixel n y) := by
  have h := norm_sub_norm_le (rays y) (foot n (pixel n y))
  rw [norm_sub_rev, norm_rays] at h
  have hl : ‖foot n (pixel n y)‖ ≤ span₃ n (pixel n y) := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi (norm_nonneg y),
    foot_error hn y, span_floor n (pixel n y),
    show 2*π/(n:ℝ) = 2*(π/n) by ring, norm_nonneg y]

lemma inv_nat_limit : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

lemma foot_limit (y : Y) :
    Tendsto (fun n => foot n (pixel n y)) atTop (𝓝 (rays y)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun n : ℕ => 2*π/n) (Eventually.of_forall fun n => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn using foot_error hn y
  · simpa [div_eq_mul_inv] using inv_nat_limit.const_mul (2*π)

lemma pixel_limit {y : Y} (hy : y ≠ 0) :
    ∀ᶠ n : ℕ in atTop, pixel n y ≠ 0 := by
  have h₁ : rays y ≠ 0 := by
    rw [rays]
    exact smul_ne_zero (by positivity) hy
  filter_upwards [(foot_limit y).eventually (eventually_ne_nhds h₁)] with n hn
  intro e
  simp [e] at hn

lemma span_limit {y : Y} (hy : y ≠ 0) :
    Tendsto (fun n => span₃ n (pixel n y)) atTop (𝓝 ‖rays y‖) := by
  refine Tendsto.congr' ?_ (foot_limit y).norm
  filter_upwards [eventually_ge_atTop 2, pixel_limit hy] with n hn hj using
    (span_eq hn hj).symm

lemma rays_disp {y : Y} (hy : y ∈ cube) (h0 : y ≠ 0) : 0 < disp₃ (rays y) := by
  obtain ⟨c,hc,_,hs⟩ := sinc_floor
  have hh : 0 < ‖rays y‖ := by rw [norm_rays]; exact mul_pos (by positivity) (norm_pos_iff.mpr h0)
  apply lt_of_lt_of_le (pow_pos (mul_pos hc hh) 2)
  apply disp₃_lower hc hs
  rw [norm_rays]
  nlinarith [mul_le_mul_of_nonneg_left (cube_norm hy) Real.pi_pos.le]
end

end TruthMines.Results.WilsonThinSlope
