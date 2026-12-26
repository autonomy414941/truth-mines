module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Mesh


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def guard₃ (y : Y) : ℝ := (Ioc (0:ℝ) 1).indicator (fun t => (t^2)⁻¹) ‖y‖

lemma guard₃_int : Integrable guard₃ := by
  have hd : Module.finrank ℝ Y = 3 := by simp [Y]
  unfold guard₃
  rw [integrable_fun_norm_addHaar volume (f := (Ioc (0:ℝ) 1).indicator
    (fun t => (t^2)⁻¹)), hd]
  have hi : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by rw [Real.volume_Ioc]; finiteness))
  refine hi.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  by_cases h : t ∈ Ioc (0:ℝ) 1
  · simp only [indicator_of_mem h, smul_eq_mul]
    norm_num
    exact (mul_inv_cancel₀ (pow_ne_zero 2 h.1.ne')).symm
  · simp [h]

lemma guard₃_nn (y : Y) : 0 ≤ guard₃ y := by
  unfold guard₃ indicator
  split <;> positivity

lemma grid_limit (f : ℕ → L3 → ℝ) (g : Y → ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ n, 2 ≤ n → ∀ j ∈ slab n, |f n j| ≤ A / (span₃ n j)^2)
    (ht : ∀ y ∈ cube, y ≠ 0 → Tendsto (fun n => f n (pixel n y)) atTop (𝓝 (g y))) :
    Tendsto (fun n => gridMean n (f n)) atTop (𝓝 (∫ y in cube, g y)) := by
  have hm : MeasurableSet cube :=
    (measurableSet_pi (Set.to_countable _)).mpr (.inl (fun _ _ => measurableSet_Ico))
  have hne : ∀ᵐ y : Y, y ≠ 0 := by rw [ae_iff]; simp
  rw [← integral_indicator hm]
  refine Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun n => stepped n (f n)) (f := cube.indicator g)
    (fun y => A * guard₃ y) ?_ ?_ (guard₃_int.const_mul A) ?_)
  · filter_upwards [eventually_ge_atTop 2] with n hn using integral_step hn (f n)
  · filter_upwards [eventually_ge_atTop 2] with n hn using
      (step_integrable hn (f n)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 2] with n hn
    filter_upwards [hne] with y h0
    by_cases hy : y ∈ cube
    · have h₁ : ‖y‖ ∈ Ioc (0:ℝ) 1 :=
        ⟨norm_pos_iff.mpr h0, (cube_norm hy).trans (by norm_num)⟩
      rw [stepped, indicator_of_mem hy, Real.norm_eq_abs, guard₃, indicator_of_mem h₁,
        ← div_eq_mul_inv]
      apply (hb n hn (pixel n y) ((pixel_mem hn _).mpr hy)).trans
      gcongr
      · exact span_mesh hn _
    · rw [stepped, indicator_of_notMem hy, norm_zero]
      exact mul_nonneg hA (guard₃_nn _)
  · filter_upwards [hne] with y h0
    by_cases hy : y ∈ cube
    · simpa only [stepped, indicator_of_mem hy] using ht y hy h0
    · simp [stepped,hy]

def cutoff (n : ℕ) (j : L3) : ℝ :=
  min ((span₃ n j)^2)⁻¹ (π^2 / ((n:ℝ) * (span₃ n j)^4))

lemma cutoff_nn (n : ℕ) (j : L3) : 0 ≤ cutoff n j := by
  unfold cutoff
  positivity

lemma cutoff_zero {n : ℕ} (hn : 2 ≤ n) : cutoff n 0 = ((span₃ n 0)^2)⁻¹ := by
  have hn' := cast_pos hn
  have hs : span₃ n 0 = π/n := by
    simp [span₃, max_eq_left (show 0 ≤ π/(n:ℝ) by positivity)]
  rw [cutoff, min_eq_left_iff, hs]
  field_simp
  exact_mod_cast (by omega : 1 ≤ n)

lemma cutoff_lim :
    Tendsto (fun n => gridMean n (cutoff n)) atTop (𝓝 0) := by
  have h := grid_limit cutoff (fun _ => 0) zero_le_one
  simp only [integral_zero] at h
  refine h ?_ ?_
  · intro n hn j _
    rw [abs_of_nonneg (cutoff_nn _ _), one_div]
    exact min_le_left _ _
  · intro y _ hy
    have hr := norm_rays y
    have hr' : 0 < ‖rays y‖ := by rw [hr]; exact mul_pos (by positivity) (norm_pos_iff.mpr hy)
    have h₁ := ((inv_nat_limit.const_mul (π^2)).div ((span_limit hy).pow 4)
      (pow_ne_zero _ hr'.ne'))
    simp only [mul_zero, zero_div] at h₁
    refine squeeze_zero' (Eventually.of_forall fun n => cutoff_nn _ _) ?_ h₁
    refine Eventually.of_forall fun n => (min_le_right _ _).trans ?_
    simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
end

end TruthMines.Results.WilsonThinSlope
