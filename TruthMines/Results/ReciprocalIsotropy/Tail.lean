module

public import TruthMines.Results.ReciprocalIsotropy.Band

/-!
# Second and fourth moments above a height threshold

Restricting to directions with H > a preserves centering. The uniform
contraction in the fourth-moment law has at most (1-a) times as much
mass there, giving a lower bound tending to four times the defect.
-/

@[expose] public section

open MeasureTheory Set Real Finset

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {H D : α → ℝ}

private lemma pull_indicator (a : ℝ) (hH : Measurable H) :
    (∫ x, D x * (Ioi a).indicator (1 : ℝ → ℝ) (H x) ∂μ) =
      ∫ x in {x | a < H x}, D x ∂μ := by
  rw [← integral_indicator (measurableSet_lt measurable_const hH)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : a < H x <;> simp [Set.indicator, h]

private lemma observed_tail (a : ℝ) (hH : Measurable H)
    (hD : Measurable D) (hd : ∀ x, 0 ≤ D x) :
    (observed μ H D).real (Ioi a) = ∫ x in {x | a < H x}, D x ∂μ := by
  rw [← integral_indicator_one measurableSet_Ioi, observed_integral hH hD hd
    (measurable_one.indicator measurableSet_Ioi), pull_indicator a hH]

private lemma contracted_tail [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hH : ∀ᵐ x ∂μ, H x ∈ Icc (0 : ℝ) 1) :
    (μ.prod uniform).real {p | a < H p.1 * p.2} ≤ μ.real {x | a < H x} * (1 - a) := by
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hs : {p | a < H p.1 * p.2} ≤ᵐ[μ.prod uniform] ({x | a < H x} ×ˢ Ioi a) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hH,
      Measure.quasiMeasurePreserving_snd.ae ht] with p hp hq
    intro h
    exact ⟨lt_of_lt_of_le h (mul_le_of_le_one_right hp.1 hq.2),
      lt_of_lt_of_le h (mul_le_of_le_one_left hq.1.le hp.2)⟩
  have hb : uniform.real (Ioi a) = 1 - a := by
    rw [uniform, measureReal_restrict_apply measurableSet_Ioi, Set.inter_comm, Ioc_inter_Ioi,
      max_eq_right ha.le, volume_real_Ioc, max_eq_left (sub_nonneg.mpr ha'.le)]
  rw [← hb, ← measureReal_prod_prod]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)

namespace Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι]
    (A : Arrangement ι E) {Q : ι → ι → ℝ}

local notation "σ" => surface E

lemma tail_variance (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    2 * (1 + a) * A.defect Q * (surface E).real {x | a < A.height x} ≤
      ∫ x in {x | a < A.height x}, A.interaction Q x ^ 2 ∂σ := by
  let J := fun p : E × ℝ => A.height p.1 * p.2
  have hJ : Measurable J := by unfold J; fun_prop
  have hρ := observed_finite (H := A.height) (A.integrable_interaction_sq Q A.ae_surface_regular)
  have hτ := observed_finite (H := J)
    (integrable_const (μ := (surface E).prod uniform) (2 * A.defect Q))
  have hD := A.defect_nonneg Q
  have he := congrArg (fun m : Measure ℝ => m.real (Ioi a)) (A.surface_bias hs hd)
  change (_ + _ : Measure ℝ).real (Ioi a) = _ at he
  rw [Measure.real, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _), ← Measure.real, ← Measure.real,
    observed_tail a A.measurable_height (by fun_prop) (fun _ => sq_nonneg _),
    observed_tail a hJ measurable_const (fun _ => by positivity),
    observed_tail a A.measurable_height measurable_const (fun _ => by positivity),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at he
  unfold J at he
  have hb := mul_le_mul_of_nonneg_right (contracted_tail ha ha' A.ae_surface_height)
    (by positivity : 0 ≤ 2 * A.defect Q)
  linarith only [he, hb]

lemma tail_centered (hd : ∀ i, Q i i = 0) (a : ℝ) :
    (∫ x in {x | a < A.height x}, A.interaction Q x ∂σ) = 0 := by
  classical
  let f := (Ioi a).indicator (1 : ℝ → ℝ)
  have hf : Measurable f := measurable_one.indicator measurableSet_Ioi
  have hi : Integrable (fun x => f (A.height x)) σ := by
    refine Integrable.of_bound (hf.comp A.measurable_height).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun x => by by_cases h : a < A.height x <;> simp [f, h]
  let g i j x := (Q i j * √(A.w i) * √(A.w j)) * (A.Z i x * A.Z j x * f (A.height x))
  have hg (i j : ι) : Integrable (g i j) σ :=
    (A.Z_integrable A.ae_surface_regular i j hi).const_mul _
  have he (x : E) : A.interaction Q x * f (A.height x) = ∑ i, ∑ j, g i j x := by
    simp only [interaction, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold g Z edge
    ring_nf
    simp only [sq_sqrt (A.pos i).le, sq_sqrt (A.pos j).le]
    ring
  rw [← pull_indicator a A.measurable_height]
  change (∫ x, A.interaction Q x * f (A.height x) ∂σ) = 0
  simp_rw [he]
  have ht (i : ι) : Integrable (fun x => ∑ j, g i j x) σ :=
    integrable_finsetSum _ fun j _ => hg i j
  rw [integral_finsetSum _ (fun i _ => ht i)]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hg i j)]
  refine sum_eq_zero fun j _ => ?_
  unfold g
  rw [integral_const_mul, A.surface_isotropy i j hf hi]
  by_cases h : i = j <;> simp [h, hd]

end Arrangement
end TruthMines.ReciprocalIsotropy
