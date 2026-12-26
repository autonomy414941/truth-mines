module

public import TruthMines.Results.NeumannSlicing.Statement
public import TruthMines.Results.NeumannCount.Moments
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Overlap of two balls

For a ball of radius `R` and a shift `k` the integral of `(R² - ⟨x, x+k⟩)²` over the
points with `|x| < R` and `|x+k| < R` is at most `1.293` times its value at `k = 0`, in
every dimension. After centring the overlap and turning `k` to the first axis this is an
inequality on each line parallel to `k`, namely `(5/2) c² (1-c) - c⁵ ≤ 0.293` for
`0 ≤ c ≤ 1`, where `c` is half the shift divided by half the chord of the ball on that line.

`NeumannCount.lens_price` bounds the same integral by enlarging the overlap to a ball. Working
line by line gives the better constant used here.
-/

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

open NeumannCount

private lemma line_poly {r c : ℝ} (hc : 0 ≤ c) (hr : c ≤ r) :
    2 * ((r^2+c^2)^2 * (r-c) - 2/3 * (r^2+c^2) * (r-c)^3 + (r-c)^5/5) ≤
      overlapRatio * (16/15 * r^5) := by
  have h0 : 0 ≤ r := hc.trans hr
  have h1 : 0 ≤ (c - 5536/10000*r)^2 * (c^3 + 2*(5536/10000)*c^2*r +
      (2.5+3*(5536/10000)^2)*c*r^2 + (-2.5+5*(5536/10000)+4*(5536/10000)^3)*r^3) := by
    have : (0:ℝ) ≤ -2.5+5*(5536/10000)+4*(5536/10000)^3 := by norm_num
    positivity
  have h2 : 0 ≤ (r - c) * r^4 := mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ c * r^4 := by positivity
  have h4 : 0 ≤ r^5 := by positivity
  unfold overlapRatio
  nlinarith

/-- Integrand on the line at squared distance `t` from the axis, for half shift `c`. -/
private def line (R c a t : ℝ) : ℝ≥0∞ :=
  if (a - c)^2 + t < R^2 ∧ (a + c)^2 + t < R^2 then
    ENNReal.ofReal ((R^2 - (a^2 + t) + c^2)^2) else 0

private lemma line_value {r c : ℝ} (hr : c ≤ r) :
    ∫⁻ a in Ioo (-(r-c)) (r-c), ENNReal.ofReal ((r^2 - a^2 + c^2)^2) =
      ENNReal.ofReal (2 * ((r^2+c^2)^2 * (r-c) - 2/3 * (r^2+c^2) * (r-c)^3 + (r-c)^5/5)) := by
  have hcont : Continuous fun a : ℝ => (r^2 - a^2 + c^2)^2 := by fun_prop
  have hl : -(r-c) ≤ r-c := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc (a := -(r-c)) (b := r-c)).mono_set Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall fun a => sq_nonneg _)]
  congr 1
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hl]
  have hd (a : ℝ) : HasDerivAt
      (fun a => (r^2+c^2)^2 * a - 2/3 * (r^2+c^2) * a^3 + a^5/5) ((r^2 - a^2 + c^2)^2) a := by
    have h1 := (hasDerivAt_id a).const_mul ((r^2+c^2)^2)
    have h3 := (hasDerivAt_pow 3 a).const_mul (2/3 * (r^2+c^2))
    have h5 := (hasDerivAt_pow 5 a).div_const 5
    refine ((h1.sub h3).add h5).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a)
    (hcont.intervalIntegrable _ _)]
  ring

private lemma line_le (R : ℝ) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ∫⁻ a, line R c a t ≤ ENNReal.ofReal overlapRatio * ∫⁻ a, line R 0 a t := by
  by_cases ht : R^2 - t ≤ 0
  · have h (a : ℝ) : line R c a t = 0 := ite_eq_right fun h => by nlinarith [sq_nonneg (a - c), h.1]
    simp [h]
  push Not at ht
  set r := √(R^2 - t)
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr2 : r^2 = R^2 - t := Real.sq_sqrt ht.le
  have hform (c : ℝ) (hc : 0 ≤ c) : (fun a => line R c a t) =
      (Ioo (-(r-c)) (r-c)).indicator fun a => ENNReal.ofReal ((r^2 - a^2 + c^2)^2) := by
    funext a
    have hiff : ((a - c)^2 + t < R^2 ∧ (a + c)^2 + t < R^2) ↔ a ∈ Ioo (-(r-c)) (r-c) := by
      have e1 : (a - c)^2 + t < R^2 ↔ |a - c| < r := by
        rw [← sq_lt_sq₀ (abs_nonneg _) hr.le, sq_abs, hr2]
        constructor <;> intro h <;> linarith
      have e2 : (a + c)^2 + t < R^2 ↔ |a + c| < r := by
        rw [← sq_lt_sq₀ (abs_nonneg _) hr.le, sq_abs, hr2]
        constructor <;> intro h <;> linarith
      rw [e1, e2, abs_lt, abs_lt, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    unfold line
    by_cases h : a ∈ Ioo (-(r-c)) (r-c)
    · rw [ite_eq_left (hiff.mpr h), indicator_of_mem h, hr2]
      congr 2
      ring
    · rw [ite_eq_right (mt hiff.mp h), indicator_of_notMem h]
  rw [hform c hc, hform 0 le_rfl, lintegral_indicator measurableSet_Ioo,
    lintegral_indicator measurableSet_Ioo, line_value hr.le]
  by_cases hcr : c ≤ r
  · rw [line_value hcr, ← ENNReal.ofReal_mul (by norm_num [overlapRatio])]
    refine ENNReal.ofReal_le_ofReal ((line_poly hc hcr).trans (le_of_eq ?_))
    ring
  · push Not at hcr
    rw [Ioo_eq_empty (by linarith)]
    simp

private lemma line_measurable (R c : ℝ) : Measurable fun p : ℝ × ℝ => line R c p.1 p.2 := by
  unfold line
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  have h1 : Measurable fun p : ℝ × ℝ => (p.1 - c)^2 + p.2 := by fun_prop
  have h2 : Measurable fun p : ℝ × ℝ => (p.1 + c)^2 + p.2 := by fun_prop
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_const)

private lemma axis_split {m : ℕ} (R c : ℝ) :
    ∫⁻ p : Space (m+1), line R c (p 0) (∑ i : Fin m, p i.succ ^ 2) =
      ∫⁻ r : Fin m → ℝ, ∫⁻ a : ℝ, line R c a (∑ i, r i ^ 2) := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m+1))).symm
  rw [← h1.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm
  rw [← h2.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  rw [Measure.volume_eq_prod, lintegral_prod_symm]
  · rfl
  · have h3 : Measurable fun p : ℝ × (Fin m → ℝ) => ∑ i, p.2 i ^ 2 :=
      Finset.measurable_sum (f := fun i (p : ℝ × (Fin m → ℝ)) => p.2 i ^ 2) Finset.univ
        fun i _ => by fun_prop
    have : Measurable fun p : ℝ × (Fin m → ℝ) => line R c p.1 (∑ i, p.2 i ^ 2) :=
      (line_measurable R c).comp (measurable_fst.prodMk h3)
    exact this.aemeasurable

/-- Points of a ball which stay in it after the shift by `k`. -/
def overlap {n : ℕ} (R : ℝ) (k : Space n) : Set (Space n) := {x | ‖x‖ < R ∧ ‖x + k‖ < R}

theorem overlap_measurable {n : ℕ} (R : ℝ) (k : Space n) : MeasurableSet (overlap R k) := by
  have h1 : Measurable fun x : Space n => ‖x‖ := by fun_prop
  have h2 : Measurable fun x : Space n => ‖x + k‖ := by fun_prop
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_const)

private lemma to_axis {m : ℕ} {R : ℝ} (hR : 0 < R) (k : Space (m+1)) :
    ∫⁻ x in overlap R k, ENNReal.ofReal ((R^2 - ⟪x, x + k⟫_ℝ)^2) =
      ∫⁻ p : Space (m+1), line R (‖k‖/2) (p 0) (∑ i : Fin m, p i.succ ^ 2) := by
  set e : Space (m+1) := EuclideanSpace.single 0 1
  set c := ‖k‖/2
  have hc : 0 ≤ c := by positivity
  have hn : ‖(2:ℝ)⁻¹ • k‖ = ‖c • e‖ := by
    rw [norm_smul, norm_smul]
    simp [e, c]
    ring
  let L : Space (m+1) ≃ₗᵢ[ℝ] Space (m+1) := Submodule.reflection (ℝ ∙ ((2:ℝ)⁻¹ • k - c • e))ᗮ
  have hL : L ((2:ℝ)⁻¹ • k) = c • e := Submodule.reflection_sub hn
  rw [← lintegral_indicator (overlap_measurable R k),
    ← lintegral_sub_right_eq_self _ ((2:ℝ)⁻¹ • k), ← (L.symm.measurePreserving).lintegral_comp_emb
      L.symm.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun p => ?_
  have hLs : L.symm (c • e) = (2:ℝ)⁻¹ • k := by rw [← hL, L.symm_apply_apply]
  have hx : L.symm p - (2:ℝ)⁻¹ • k = L.symm (p - c • e) := by rw [map_sub, hLs]
  have hy : L.symm p - (2:ℝ)⁻¹ • k + k = L.symm (p + c • e) := by
    rw [map_add, hLs]
    module
  have hsq (s : ℝ) : ‖p + s • e‖^2 = (p 0 + s)^2 + ∑ i : Fin m, p i.succ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [e]
  have hsub : p - c • e = p + (-c) • e := by rw [neg_smul, sub_eq_add_neg]
  have h1 : ‖p - c • e‖^2 = (p 0 - c)^2 + ∑ i : Fin m, p i.succ ^ 2 := by
    rw [hsub, hsq]; ring
  have h0 := hsq 0
  rw [zero_smul, add_zero, add_zero] at h0
  have hin : ⟪p - c • e, p + c • e⟫_ℝ = p 0 ^ 2 + ∑ i : Fin m, p i.succ ^ 2 - c^2 := by
    have hp := norm_add_sq_real (p - c • e) (p + c • e)
    have hs : p - c • e + (p + c • e) = (2:ℝ) • p := by module
    rw [hs, norm_smul, mul_pow, h1, hsq c, h0] at hp
    norm_num at hp
    linarith
  have hmem : L.symm p - (2:ℝ)⁻¹ • k ∈ overlap R k ↔
      (p 0 - c)^2 + ∑ i : Fin m, p i.succ ^ 2 < R^2 ∧
        (p 0 + c)^2 + ∑ i : Fin m, p i.succ ^ 2 < R^2 := by
    change ‖_‖ < R ∧ ‖_‖ < R ↔ _
    rw [hy, hx, L.symm.norm_map, L.symm.norm_map, ← h1, ← hsq c,
      sq_lt_sq₀ (norm_nonneg _) hR.le, sq_lt_sq₀ (norm_nonneg _) hR.le]
  unfold line
  by_cases h : L.symm p - (2:ℝ)⁻¹ • k ∈ overlap R k
  · rw [indicator_of_mem h, ite_eq_left (hmem.mp h), hy, hx, L.symm.inner_map_map, hin]
    congr 2
    ring
  · rw [indicator_of_notMem h, ite_eq_right (mt hmem.mpr h)]

private lemma overlap_lintegral {m : ℕ} {R : ℝ} (hR : 0 < R) (k : Space (m+1)) :
    ∫⁻ x in overlap R k, ENNReal.ofReal ((R^2 - ⟪x, x + k⟫_ℝ)^2) ≤
      ENNReal.ofReal overlapRatio *
        ∫⁻ x in overlap R (0 : Space (m+1)), ENNReal.ofReal ((R^2 - ⟪x, x + 0⟫_ℝ)^2) := by
  rw [to_axis hR, to_axis hR, axis_split, axis_split, norm_zero, zero_div,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun r => line_le R (by positivity) _

theorem overlap_integrable {n : ℕ} (R : ℝ) (k : Space n) :
    IntegrableOn (fun x => (R^2 - ⟪x, x + k⟫_ℝ)^2) (overlap R k) :=
  (ball_int (f := fun x : Space n => (R^2 - ⟪x, x + k⟫_ℝ)^2) (by fun_prop) R).mono_set
    fun _ hx => mem_ball_zero_iff.mpr hx.1

/-- **Overlap inequality.** -/
theorem overlap_le {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) (k : Space n) :
    ∫ x in overlap R k, (R^2 - ⟪x, x + k⟫_ℝ)^2 ≤
      overlapRatio * ∫ x in ball (0 : Space n) R, (R^2 - ‖x‖^2)^2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  have hb : overlap R (0 : Space (m+1)) = ball 0 R := by
    ext x
    simp [overlap]
  have h := overlap_lintegral hR k
  have hi := overlap_integrable R (0 : Space (m+1))
  rw [← ofReal_integral_eq_lintegral_ofReal (overlap_integrable R k)
      (Filter.Eventually.of_forall fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num [overlapRatio])] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num [overlapRatio])
    (integral_nonneg fun x => sq_nonneg _))).mp h
  simpa only [hb, add_zero, real_inner_self_eq_norm_sq] using h'

end TruthMines.Results.NeumannSlicing
