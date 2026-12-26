module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Two bounded insertions for replica sewing

Suppose choosing one of two ways to join sheets at each of two distant
cuts changes the partition function from A to B. Insert at each cut the
opposite local weight divided by the sum of the two weights. This is
bounded, even with hard constraints. If interchanging sheets on the
intervening slab exchanges the two choices at both cuts, three matched
moments and a lower bound on overlap suffice. No transfer operator of
the modified law appears in the estimate.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ReplicaSeam

open _root_.MeasureTheory Set

/-- With zero total weight either value is harmless. We use zero. -/
noncomputable def insertion (a b : ℝ) := b / (a + b)

theorem insertion_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    insertion a b ∈ Icc (0 : ℝ) 1 := by
  unfold insertion
  refine ⟨div_nonneg hb (add_nonneg ha hb), ?_⟩
  rcases hb.eq_or_lt with h | h
  · simp [← h]
  · exact (div_le_iff₀ (by positivity : 0 < a+b)).mpr (by linarith)

/-- Pointwise overlap, without assuming mutual absolute continuity. -/
theorem match_weight (a b : ℝ) : a * insertion a b = b * insertion b a := by
  unfold insertion
  rw [← mul_div_assoc, ← mul_div_assoc, mul_comm a b, add_comm a b]

/-- The other factors can contain a second insertion, a cutoff, or both. -/
theorem match_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b w : Ω → ℝ) :
    (∫ x, (w x * a x) * insertion (a x) (b x) ∂μ) =
      ∫ x, (w x * b x) * insertion (b x) (a x) ∂μ := by
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_assoc, match_weight, ← mul_assoc]

/-- Once normalized, the common single and double insertions give three
identities. Subtraction cancels both disconnected contributions exactly. -/
theorem covariance_identity {u v t u' v' t' r : ℝ}
    (hu : r * u' = u) (hv : r * v' = v) (ht : r * t' = t) :
    (1-r)*t = (t-u*v) - r^2*(t'-u'*v') := by
  rw [← hu, ← hv, ← ht]
  ring

/-- r is B/A. The hypotheses on the second geometry only involve
bounded insertions. A fixed positive overlap at the first geometry
suffices even if it depends on all spatial periods. -/
theorem ratio_bound {u v t u' v' t' r c ε : ℝ}
    (hu : r * u' = u) (hv : r * v' = v) (ht : r * t' = t)
    (hr : r ∈ Icc (0 : ℝ) 2) (hc : 0 < c) (hcu : c ≤ u) (hcv : c ≤ v)
    (ha : |t-u*v| ≤ ε) (hb : |t'-u'*v'| ≤ ε) (he : 2*ε ≤ c^2) :
    |1-r| ≤ 10 * ε / c^2 := by
  have hn := (abs_nonneg _).trans ha
  have hp : c^2 ≤ u*v := by
    rw [sq]
    exact mul_le_mul hcu hcv hc.le (hc.le.trans hcu)
  have hlow : c^2 ≤ 2*t := by linarith [(abs_le.mp ha).1]
  have hr2 : r^2 ≤ 4 := by nlinarith [hr.1, hr.2]
  have h : |1-r| * |t| ≤ 5*ε := by
    rw [← abs_mul, covariance_identity hu hv ht]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    linarith [mul_le_mul hr2 hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)]
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  linarith [mul_le_mul_of_nonneg_left
    (hlow.trans (mul_le_mul_of_nonneg_left (le_abs_self t) (by norm_num))) (abs_nonneg (1-r))]

end TruthMines.Core.MeasureTheory.GaugeTheory.ReplicaSeam
