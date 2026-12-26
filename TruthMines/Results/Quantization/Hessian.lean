module

public import TruthMines.Results.Quantization.Variation

/-!
# Second variation and necessary optimality
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def acceleration (r : ℝ) (c h : ι → E) (t : ℝ) (i : ι) (x : E) :=
  -(r*‖h i‖^2) * win (score r (moved c h t) x) i +
    ∑ j ∈ others i, speed r c h t x i * ((speed r c h t x i - speed r c h t x j) *
      tie (score r (moved c h t) x) i j)

theorem term_deriv (r : ℝ) (c h : ι → E) (i : ι) (x : E) (t : ℝ) :
    HasDerivAt (fun z => slopeTerm r c h z i x) (acceleration r c h t i x) t := by
  have hd : HasDerivAt (fun z => speed r c h z x i) (-(r*‖h i‖^2)) t := by
    simpa [speed] using! (((hasDerivAt_id' t).mul_const (r*‖h i‖^2)).const_sub
      (⟪h i,x⟫ - r*⟪c i,h i⟫))
  rw [acceleration, ← mul_sum]
  exact hd.fun_mul (win_deriv i (v := fun z => speed r c h z x)
    (fun _ => by unfold speed; fun_prop) (moved_deriv r c h x) t)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

private def limit2 (r : ℝ) (c h : ι → E) (i : ι) (x : E) :=
  ‖-(r*‖h i‖^2)‖ + ∑ j ∈ others i, speedLimit r c h 1 i x *
    (speedLimit r c h 1 i x + speedLimit r c h 1 j x)

private theorem limit2_int (r : ℝ) (c h : ι → E) (i : ι) :
    Integrable (limit2 r c h i) γ :=
  (integrable_const _).fun_add (integrable_finsetSum (others i) fun j _ =>
    (limit_lp r c h 1 i).integrable_mul ((limit_lp r c h 1 i).add (limit_lp r c h 1 j)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem limit2_bound (r : ℝ) (c h : ι → E) (i : ι) (x : E)
    {t : ℝ} (ht : |t| ≤ 1) : ‖acceleration r c h t i x‖ ≤ limit2 r c h i x := by
  unfold acceleration limit2
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((win_weight ..).norm_le _)
  apply sum_le_sum
  intro j _
  rw [norm_mul, norm_mul]
  have hi := speed_bound r c h ht x i
  have hj := speed_bound r c h ht x j
  exact mul_le_mul hi ((mul_le_of_le_one_right (norm_nonneg _) ((tie_weight i j).norm_le _)).trans
    ((norm_sub_le _ _).trans (add_le_add hi hj))) (by positivity) ((norm_nonneg _).trans hi)

theorem changeValue_deriv (r : ℝ) (c h : ι → E) :
    HasDerivAt (changeValue r c h) (∑ i, ∫ x, acceleration r c h 0 i x ∂γ) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u => slopeTerm r c h u i) (F' := fun u => acceleration r c h u i)
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun _ => (slopeTerm_int ..).aestronglyMeasurable)
    (slopeTerm_int ..) ?_ ?_ (limit2_int r c h i) (ae_of_all _ fun x t _ => term_deriv ..)).2
  · apply Continuous.aestronglyMeasurable
    unfold acceleration speed
    fun_prop
  · exact ae_of_all _ fun x s hs => limit2_bound r c h i x (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)

private theorem second_nonpos {f g : ℝ → ℝ} {a : ℝ}
    (hm : ∀ t, f t ≤ f 0) (hd : ∀ t, HasDerivAt f (g t) t)
    (h0 : g 0 = 0) (he : HasDerivAt g a 0) : a ≤ 0 := by
  by_contra! h
  have hpos := he.tendsto_slope_zero_right.eventually (lt_mem_nhds h)
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at hpos
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpos
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨u, hu, hg⟩ := exists_hasDerivAt_eq_slope f g hb hc.continuousOn (fun t _ => hd t)
  have hgu : 0 < u⁻¹ * g u := hsub hu
  rw [hg] at hgu
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hu.1.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm b)) (sub_nonneg.mpr hb.le))) hgu

theorem Best.second [Nonempty ι] {r : ℝ} {c : ι → E} (hc : Best r c) (h : ι → E) :
    (∑ i, ∫ x, acceleration r c h 0 i x ∂γ) ≤ 0 :=
  second_nonpos (f := fun z => objective r (moved c h z))
    (fun t => by simpa using hc (moved c h t)) (objective_deriv r c h)
    (hc.first h) (changeValue_deriv ..)

end TruthMines.Results.Quantization
