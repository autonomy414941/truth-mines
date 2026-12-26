module

public import TruthMines.Results.ReciprocalCapacity.Statement
public import TruthMines.Results.ReciprocalCapacity.Collars

/-!
# Resolving the inverse-distance singularity into dyadic scales

Extended nonnegative reals give the integrand value infinity at a pole,
including a pole which carries an atom.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

private def tally (t : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, if t < radius n then (2 : ℝ≥0∞) ^ n else 0

private lemma sum_pow (n : ℕ) :
    1 + ∑ i ∈ Finset.range n, (2 : ℝ≥0∞) ^ i = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ, mul_two]

private lemma tally_bounds {t : ℝ} (ht : 0 ≤ t) :
    inverse t ≤ 1 + tally t ∧ tally t ≤ 2 * inverse t := by
  rcases ht.eq_or_lt with rfl | ht
  · have htop : tally 0 = ∞ := by
      apply top_unique
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)]
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [ite_eq_left (radius_pos i)]
      exact one_le_pow₀ (by norm_num)
    simp [htop, inverse]
  have hex : ∃ n, radius n ≤ t := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht (show (2 : ℝ)⁻¹ < 1 by norm_num)
    exact ⟨n, by simpa [radius, inv_pow] using hn.le⟩
  let n := Nat.find hex
  have hn : radius n ≤ t := Nat.find_spec hex
  have he : 1 + tally t = (2 : ℝ≥0∞) ^ n := by
    unfold tally
    rw [tsum_eq_sum (s := Finset.range n)]
    · refine (congrArg (1 + ·) (Finset.sum_congr rfl ?_)).trans (sum_pow n)
      intro i hi
      exact ite_eq_left (lt_of_not_ge <| Nat.find_min hex (Finset.mem_range.mp hi))
    · intro i hi
      have hin : n ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
      have hr : radius i ≤ radius n := by
        unfold radius
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (pow_le_pow_right₀ (by norm_num) hin)
      exact ite_eq_right (not_lt.mpr <| hr.trans hn)
  have he' : inverse t = ENNReal.ofReal t⁻¹ :=
    (ENNReal.ofReal_inv_of_pos ht).symm
  constructor
  · rw [he, he', ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    simpa [radius, one_div] using one_div_le_one_div_of_le (radius_pos n) hn
  · by_cases hn0 : n = 0
    · rw [hn0, pow_zero] at he
      have hz : tally t = 0 := by
        by_contra hp
        exact (ENNReal.lt_add_right ENNReal.one_ne_top hp).ne he.symm
      rw [hz]; exact bot_le
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hj' : t < radius j :=
      lt_of_not_ge <| Nat.find_min hex (show j < n by omega)
    apply le_trans (show tally t ≤ 1 + tally t from le_add_self)
    rw [he, hj, pow_succ', he']
    apply mul_le_mul_right
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [radius, one_div] using one_div_le_one_div_of_le ht hj'.le)

variable {X : Type*} [MeasurableSpace X]

def series (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (2 : ℝ≥0∞) ^ n * μ {x | f x < radius n}

private lemma integral_tally (μ : Measure X) {f : X → ℝ} (hf : Measurable f) :
    (∫⁻ x, tally (f x) ∂μ) = series μ f := by
  let g (n : ℕ) (x : X) := {y | f y < radius n}.indicator (1 : X → ℝ≥0∞) x
  have hg (n : ℕ) : Measurable (g n) :=
    measurable_one.indicator (measurableSet_lt hf measurable_const)
  have he (x : X) : tally (f x) = ∑' n : ℕ, (2 : ℝ≥0∞)^n * g n x := by
    refine tsum_congr fun n => ?_
    by_cases h : f x < radius n <;> simp [h,g,Set.indicator]
  simp_rw [he]
  rw [lintegral_tsum (f := fun n x => (2 : ℝ≥0∞)^n * g n x)
    (fun n => (measurable_const.mul (hg n)).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_const_mul _ (hg n), lintegral_indicator_one (measurableSet_lt hf measurable_const)]

theorem integral_inverse_finite_iff (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    (∫⁻ x, inverse (f x) ∂μ) < ∞ ↔ series μ f < ∞ := by
  rw [← integral_tally μ hf]
  constructor
  · intro h
    apply lt_of_le_of_lt (lintegral_mono fun x => (tally_bounds (hn x)).2)
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_lt_top (by norm_num) h
  · intro h
    apply lt_of_le_of_lt (lintegral_mono fun x => (tally_bounds (hn x)).1)
    rw [lintegral_add_left measurable_const, lintegral_one]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, h⟩

lemma factor_radius (d n : ℕ) :
    factor d n * ENNReal.ofReal (radius n) ^ d = 1 := by
  rw [factor, radius, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← mul_pow,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_pow]

lemma inverse_compare_ae {μ : Measure X} {f g : X → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ x ∂μ, f x ≤ a * g x) (hi : (∫⁻ x, inverse (f x) ∂μ) < ∞) :
    (∫⁻ x, inverse (g x) ∂μ) < ∞ := by
  have ha' := (ENNReal.ofReal_pos.mpr ha).ne'
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi (a := ENNReal.ofReal a))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  rw [← ENNReal.inv_mul_le_iff ha' ENNReal.ofReal_ne_top, inverse, inverse,
    ← ENNReal.mul_inv (Or.inl ha') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul ha.le, ENNReal.inv_le_inv]
  exact ENNReal.ofReal_le_ofReal hx

lemma inverse_compare {μ : Measure X} {f g : X → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ x, f x ≤ a * g x) (hi : (∫⁻ x, inverse (f x) ∂μ) < ∞) :
    (∫⁻ x, inverse (g x) ∂μ) < ∞ :=
  inverse_compare_ae ha (ae_of_all _ h) hi

end TruthMines.ReciprocalCapacity
