import TruthMines.SquarefulTriples.SharpVariation

/-!
# The exponent of weighted total variation
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples

theorem error_exponent {σ : ℝ} (hσ : 0 ≤ σ) (hs : σ < 1/2) :
    Tendsto (fun B : ℝ => log (∑' f, error σ B f) / log B)
      atTop (𝓝 (5/12+σ/6)) := by
  let a := 5/12+σ/6
  have hc : 0 < 3/(8*π) := by positivity
  have hl := lower_variation hσ hs
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have ht := (isLittleO_log_rpow_atTop (show 0 < a-b from sub_pos.mpr hb)).tendsto_div_nhds_zero
    filter_upwards [eventually_gt_atTop 1,hl,ht.eventually (gt_mem_nhds hc)] with B hB hm h
    have hx := zero_lt_one.trans hB
    have hp := log_pos hB
    change log B / B^(a-b) < 3/(8*π) at h
    rw [rpow_sub hx,div_div_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm] at h
    have he : B^b < ∑' f, error σ B f :=
      lt_of_lt_of_le ((lt_div_iff₀ hp).mpr h) hm
    rw [lt_div_iff₀ hp,← log_rpow hx]
    exact log_lt_log (by positivity) he
  · intro b hb
    let ε := (b-a)/2
    have he : 0 < ε := half_pos (sub_pos.mpr hb)
    obtain ⟨K,hK,hu⟩ := sharp_variation hσ hs he
    have h₀ : a + ε + ε = b := by unfold ε; ring
    filter_upwards [eventually_gt_atTop 1,hl,(tendsto_rpow_atTop he).eventually
      (eventually_gt_atTop K)] with B hB hm hk
    have hx := zero_lt_one.trans hB
    have hp := log_pos hB
    have hn : 0 < ∑' f, error σ B f := lt_of_lt_of_le (by positivity) hm
    have ht : (∑' f, error σ B f) < B^b := by
      refine (hu B hB.le).2.trans_lt ?_
      rw [← h₀,rpow_add hx (a+ε),mul_comm]
      exact mul_lt_mul_of_pos_left hk (by positivity)
    rw [div_lt_iff₀ hp,← log_rpow hx]
    exact log_lt_log hn ht

end SquarefulTriples
