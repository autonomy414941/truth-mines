module

public import TruthMines.KorenblumKernelInequalities.Obstruction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Failure of the two-measure criterion

The integrals are taken over the two intervals in Wikström's Theorem 5.1.
The measures may be arbitrary finite measures on the real line since only
their restrictions to the indicated intervals occur. The possible atom at
the left endpoint of the circle interval is included.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.KorenblumKernelInequalities

open MeasureTheory Set

def MomentCriterion (c : ℝ) (μ ν : Measure ℝ) : Prop :=
  ∀ k : ℕ,
    (∫ t in Icc (c^2) 1, beta c t * t^k ∂μ) + (∫ s in Ioi 0, hardy c s k ∂ν) ≤
      1 / (k + 1 : ℝ) ∧
    1 / (k + 1 : ℝ) ≤
      (∫ t in Icc (c^2) 1, t^k ∂μ) + (∫ s in Ioi 0, hardy c s k ∂ν)

variable {c : ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {d : ℕ → ℝ} {S : Finset ℕ}

lemma measurable_beta (c : ℝ) : Measurable (beta c) := by
  have hp : Measurable (phi c) := by
    unfold phi
    apply Measurable.tprod (f := fun (i : ℕ) (t : ℝ) => chi (t * (c^2)^i))
    intro i
    unfold chi
    fun_prop
  unfold beta sigma
  have h : Measurable (fun t : ℝ => phi c (c^2 / t)) := hp.comp (measurable_const.div measurable_id)
  fun_prop

private lemma nonneg_pairing {w : ℕ → ℝ → ℝ}
    (hw : ∀ k, Measurable (w k)) (hb : ∀ᵐ t ∂μ, ∀ k, w k t ∈ Icc (0 : ℝ) 1)
    (h : ∀ᵐ t ∂μ, 0 ≤ ∑ k ∈ S, d k * w k t) :
    0 ≤ ∑ k ∈ S, d k * ∫ t, w k t ∂μ := by
  have hi (k : ℕ) : Integrable (w k) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hw k).aestronglyMeasurable
    filter_upwards [hb] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (ht k).1]
    exact (ht k).2
  have hsum : 0 ≤ ∫ t, ∑ k ∈ S, d k * w k t ∂μ := integral_nonneg_of_ae h
  rw [integral_finsetSum S (f := fun k t => d k * w k t) (fun k _ => (hi k).const_mul _)] at hsum
  simpa only [integral_const_mul] using hsum

private lemma kernel_pairing (hc : 0 < c) (hc1 : c < 1) (hd : KernelTests c d)
    (hfin : ∀ k ∉ S, d k = 0) :
    0 ≤ ∑ k ∈ S, d k * (∫ s in Ioi 0, hardy c s k ∂ν) := by
  apply nonneg_pairing (w := fun k s => hardy c s k)
  · intro k
    unfold hardy
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro k
    have hs0 : 0 < s := hs
    have hh : (c^2)^k ≤ 1 := pow_le_one₀ (sq_nonneg _) (by nlinarith)
    unfold hardy
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hh := hd s hs
    rwa [tsum_eq_sum (s := S) (fun k hk => by rw [hfin k hk, zero_mul])] at hh

private def side (c : ℝ) (d : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  if 0 ≤ d k then beta c t * t^k else t^k

private lemma circle_pairing (hc : 0 < c) (hc1 : c < 1) (hd : CircleTests c d)
    (hfin : ∀ k ∉ S, d k = 0) (hμ : μ {1} = 0) :
    0 ≤ ∑ k ∈ S, d k * (∫ t in Icc (c^2) 1, side c d k t ∂μ) := by
  have ha : ∀ᵐ t ∂μ.restrict (Icc (c^2) 1), t ∈ Ico (c^2) 1 := by
    have he : ∀ᵐ t ∂μ, t ≠ 1 := by simpa [ae_iff] using hμ
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae he] with t ht hn
    exact ⟨ht.1, ht.2.lt_of_ne hn⟩
  apply nonneg_pairing (w := side c d)
  · intro k
    unfold side
    by_cases h : 0 ≤ d k
    · simp only [ite_eq_left h]
      exact (measurable_beta c).mul (measurable_id.pow_const k)
    · simp only [ite_eq_right h]
      exact measurable_id.pow_const k
  · filter_upwards [ha] with t ht
    intro k
    have ht0 := (sq_nonneg c).trans ht.1
    have ht1 : t^k ≤ 1 := pow_le_one₀ ht0 ht.2.le
    have hb : 0 ≤ beta c t ∧ beta c t ≤ 1 := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, beta_inner hc]; exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨(beta_bounds hc hc1 h ht.2).1.le, (beta_bounds hc hc1 h ht.2).2.le⟩
    unfold side
    split
    · exact ⟨mul_nonneg hb.1 (by positivity),
        (mul_le_of_le_one_left (by positivity) hb.2).trans ht1⟩
    · exact ⟨by positivity, ht1⟩
  · filter_upwards [ha] with t ht
    have h := sub_nonneg.mpr (hd t ht.1 ht.2)
    rw [tsum_eq_sum (s := S) (fun k hk => by simp [hfin k hk]),
        tsum_eq_sum (s := S) (fun k hk => by simp [hfin k hk]),
        Finset.mul_sum, ← Finset.sum_sub_distrib] at h
    apply h.trans_eq
    apply Finset.sum_congr rfl
    intro k _
    unfold side
    split
    next hk => rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk)]; ring
    next hk =>
      rw [max_eq_right (not_le.mp hk).le, max_eq_left (neg_nonneg.mpr (not_le.mp hk).le)]
      ring

/-- Weak duality on any finite support, with the signed convention d = y − x. -/
lemma moment_nonneg (hc : 0 < c) (hc1 : c < 1)
    (hk : KernelTests c d) (hd : CircleTests c d) (hfin : ∀ k ∉ S, d k = 0)
    (hμ : μ {1} = 0) (h : MomentCriterion c μ ν) :
    0 ≤ ∑' k, d k / (k + 1 : ℝ) := by
  rw [tsum_eq_sum (s := S) (fun k hk => by rw [hfin k hk, zero_div])]
  have hp := add_nonneg (circle_pairing hc hc1 hd hfin hμ)
    (kernel_pairing (ν := ν) hc hc1 hk hfin)
  rw [← Finset.sum_add_distrib] at hp
  refine hp.trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_add, div_eq_mul_one_div (d k)]
  by_cases he : 0 ≤ d k
  · simp only [side, ite_eq_left he]
    exact mul_le_mul_of_nonneg_left (h k).1 he
  · simp only [side, ite_eq_right he]
    exact mul_le_mul_of_nonpos_left (h k).2 (not_le.mp he).le

/-- No pair of finite positive measures satisfies (27) throughout the
obstructed range, even if both measures are allowed to vary with c. -/
theorem no_moment_criterion (hc : 6911 / 13100 ≤ c) (hc1 : c < 1)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ {1} = 0) :
    ¬ MomentCriterion c μ ν := by
  intro h
  obtain ⟨d, hfin, hneg, hall⟩ := coefficient_obstruction
  obtain ⟨hk, hd, _⟩ := hall c hc hc1
  have hc0 := BergmanWitness.radius_pos.trans_le hc
  exact hneg.not_ge (moment_nonneg (S := Finset.range 31) hc0 hc1 hk hd
    (fun k h => hfin k (by simp at h; omega)) hμ h)

end TruthMines.KorenblumKernelInequalities
