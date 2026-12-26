module

public import TruthMines.Results.ErasureMAC.Derivative

/-!
# The fair binary law is optimal only at two users
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureMAC

open Finset Function Real
open scoped Classical

open Filter Topology

variable {x : ℝ} {s : ℕ}

theorem gap_two (hx : 1/2 < x) (hu : x < 1) : gap 2 x < 0 := by
  have hp : 0 < x := by linarith
  have hy : 0 < 1-x := by linarith
  let v := x/(1-x)
  have hv : 1 < v := odds_gt hx hu
  have hvp : 0 < v := zero_lt_one.trans hv
  have he : erased 2 x = (2/v)*x^2 := by
    unfold erased v
    field_simp
    ring
  have hi : 1/v ≤ log v/(v-1) := by
    apply (le_div_iff₀ (by linarith : 0 < v-1)).mpr
    have hh := one_sub_inv_le_log_of_pos hvp
    rwa [show 1/v * (v-1) = 1-v⁻¹ by field_simp]
  have hl := log_le_sub_one_of_pos (show 0 < 2/v by positivity)
  unfold gap middle
  rw [he,log_mul (by positivity) (by positivity),log_pow]
  norm_num
  change _ < 2*(log x + log v/(v-1))
  linarith [show 2/v=2*(1/v) by ring]

theorem center_room (hs : 3 ≤ s) :
    3/2 < log (erased s (1/2) / ((1/2)^s)) := by
  have he : erased s (1/2) / ((1/2)^s) = 2^s - 2 := by
    unfold erased
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, one_div, inv_pow]
    field_simp
    ring
  have hh : (2:ℝ)^3 ≤ 2^s := pow_le_pow_right₀ (by norm_num) hs
  have hi := log_le_log (by norm_num : (0:ℝ)<2*3) (show (2:ℝ)*3 ≤ 2^s-2 by linarith)
  have hl := le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 2)
  rw [log_mul (by norm_num) (by norm_num)] at hi
  rw [show (1:ℝ)+2=3 by norm_num] at hl
  rw [he]
  linarith [log_two_lower]

theorem gap_pos (hs : 3 ≤ s) (hx : 1/2 < x) (hu : x < 1)
    (hi : 3/2 < log (erased s x / x^s)) : 0 < gap s x := by
  have hp : 0 < x := by linarith
  have hr := erased_pos (by omega : 2 ≤ s) hp hu
  let r := x/(1-x)
  have hh : 1 < r^(s-1) := odds_power hx hu (by omega)
  have hl := log_le_sub_one_of_pos (zero_lt_one.trans hh)
  rw [log_pow] at hl
  have hn : (3:ℝ) ≤ s := by exact_mod_cast hs
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hl
  have he : s * (log r / (r^(s-1)-1)) ≤ 3/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ s-3 by linarith)
      (log_nonneg (show 1 ≤ r from (odds_gt hx hu).le))]
  rw [log_div hr.ne' (pow_pos hp s).ne',log_pow] at hi
  unfold gap middle
  unfold r at he
  linarith

theorem center_suboptimal (hs : 3 ≤ s) :
    ∃ x ∈ Set.Icc (1/2:ℝ) 1, binary s (1/2) < binary s x := by
  have hp : 0 < erased s (1/2) := erased_pos (by omega) (by norm_num) (by norm_num)
  have hc : ContinuousAt (fun t ↦ log (erased s t / t^s)) (1/2) := by
    refine ContinuousAt.log ?_ (div_pos hp (by positivity)).ne'
    unfold erased
    fun_prop (disch := norm_num)
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (lt_mem_nhds (center_room hs)))
  let x := min (3/4:ℝ) (1/2+d/2)
  have hx : 1/2 < x := lt_min (by norm_num) (by linarith)
  have hu : x < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hm : StrictMonoOn (binary s) (Set.Icc (1/2) x) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (f' := fun t ↦ lead s t * gap s t) (binary_continuous s).continuousOn ?_ ?_ <;>
      rw [interior_Icc]
    · exact fun t ht ↦ (binary_deriv (by omega) ht.1 (ht.2.trans hu)).hasDerivWithinAt
    intro t ht
    have ht' := ht.2.trans hu
    refine mul_pos (lead_pos (by omega) ht.1 ht') (gap_pos hs ht.1 ht' (hd' ?_))
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2,show x ≤ 1/2+d/2 from min_le_right _ _]
  exact ⟨x, ⟨hx.le,hu.le⟩, hm (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx⟩

end TruthMines.Results.ErasureMAC
