module

public import TruthMines.Results.RepeatChannel.Converse

/-!
# Interpolation between adjacent matches and the long-distance reward
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {d u v r t A : ℝ}

/-- Select two fixed discounts. The attainable width coefficient approaches
the survival probability divided by the decay rate of a deletion streak. -/
theorem choose_discounts (hd : 0 < d) (hd' : d < 1)
    (hA : 0 < A) (ha : A < (1-d)/(-log d)) :
    ∃ r t : ℝ, 1/2 ≤ r ∧ r < 1 ∧ r < t ∧ t < 1 ∧
      A*(-log r) < (log (shift d t) - log (shift d r))/(-log d) := by
  have hp := sub_pos.mpr hd'
  have hf := neg_pos.mpr (log_neg hd hd')
  have hw := (lt_div_iff₀ hf).mp ha
  have hx : 0 < A*(-log d)/(1-d) := by positivity
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (by norm_num : (1:ℝ)/2 < 1)
    ((sqrt_lt hx.le zero_le_one).mpr (by rw [div_lt_iff₀ hp]; linarith)))
  have hr0 : 0 < r := by linarith [le_max_left ((1:ℝ)/2) (√(A * -log d / (1-d)))]
  have he := (sqrt_lt hx.le hr0.le).mp ((le_max_right _ _).trans_lt hr)
  have he' := (div_lt_iff₀ hp).mp he
  let t := r + r*(1-r)
  have ht : r < t := by unfold t; nlinarith
  have ht' : t < 1 := by unfold t; nlinarith
  refine ⟨r, t, (le_max_left _ _).trans hr.le, hr', ht, ht', ?_⟩
  let u := shift d r
  let v := shift d t
  have hu : 0 < u := by unfold u shift; positivity
  have hv : u < v := by
    unfold u v shift
    exact add_lt_add_right (mul_lt_mul_of_pos_left ht hp) _
  have hv₀ := hu.trans hv
  have hv₁ : v ≤ 1 := by unfold v shift; nlinarith
  have hlog := log_le_sub_one_of_pos (div_pos hu hv₀)
  rw [log_div hu.ne' hv₀.ne'] at hlog
  have hm : v - u ≤ 1 - u/v := by
    have := (div_le_iff₀ hv₀).mpr (show u ≤ (1-(v-u))*v by nlinarith)
    linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hr0)
  rw [log_inv] at hl
  have hr₂ : (-log r)*r ≤ 1-r := by
    apply (mul_le_mul_of_nonneg_right hl hr0.le).trans
    rw [sub_mul, inv_mul_cancel₀ hr0.ne', one_mul]
  have haux : A*(-log d)*(-log r) < v-u := by
    apply lt_of_mul_lt_mul_right _ hr0.le
    have hdiff : (v-u)*r = r^2*(1-d)*(1-r) := by unfold v u shift t; ring
    rw [hdiff, mul_assoc (A * -log d)]
    exact (mul_le_mul_of_nonneg_left hr₂ (mul_pos hA hf).le).trans_lt
      (mul_lt_mul_of_pos_right he' (sub_pos.mpr hr'))
  rw [lt_div_iff₀ hf]
  change A * -log r * -log d < log v - log u
  linarith only [hm, hlog, haux]

lemma shifted_bounds (hd : 0 < d) (hd' : d < 1) (hr : 0 < r) (hrt : r < t)
    (ht : t < 1) : 0 < shift d r ∧ shift d r < shift d t ∧ shift d t < 1 ∧ d < shift d r := by
  have hp := sub_pos.mpr hd'
  unfold shift
  exact ⟨by positivity, add_lt_add_right (mul_lt_mul_of_pos_left hrt hp) _,
    by nlinarith, by nlinarith⟩

/-- Cut at log log q divided by the deletion exponent. Before the cut use
the adjacent output pairs. From the cut onward use the slower discount. -/
lemma interpolate {L C ε : ℝ} (hd : 0 < d) (hd' : d < 1) (hu : d < u) (hv : u < v)
    (hv' : v < 1) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hC : C ≤ ε * exp (((log v - log u)/(-log d)) * L)) (i : ℕ) :
    C * u^i ≤ ε * exp L * d^i + v^i := by
  have hf := neg_pos.mpr (log_neg hd hd')
  have hu₀ := hd.trans hu
  have hv₀ := hu₀.trans hv
  have hpos := log_lt_log hu₀ hv
  have hneg := log_neg hv₀ hv'
  have he (z : ℝ) (hz : 0 < z) : z^i = exp (i * log z) := by
    rw [exp_nat_mul, exp_log hz]
  apply (mul_le_mul_of_nonneg_right hC (pow_nonneg hu₀.le i)).trans
  rw [mul_assoc, he u hu₀, ← exp_add]
  rcases le_total (i:ℝ) (L/(-log d)) with hi|hi
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_assoc, he d hd, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hε
    apply exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr (log_lt_log hd hu).le)
    have hw : (L/(-log d)) * (-log d) = L := div_mul_cancel₀ _ hf.ne'
    have hz := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hL hf.le) hneg.le
    simp only [div_eq_mul_inv] at *
    linarith only [ht, hw, hz]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [he v hv₀]
  apply (mul_le_of_le_one_left (exp_pos _).le hε').trans
  apply exp_le_exp.mpr
  have ht := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hpos.le)
  simp only [div_eq_mul_inv] at *
  linarith only [ht]

end

end TruthMines.Results.RepeatChannel
