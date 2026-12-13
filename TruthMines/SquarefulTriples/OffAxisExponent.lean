import TruthMines.SquarefulTriples.OffAxisLower

/-!
# Sharp exponent off the two coordinate families

The four prime indices give a loss of only four powers of the logarithm.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples

variable {X σ : ℝ}

def offConstant := 12^4/(4194304*262144*π)

lemma offConstant_pos : 0 < offConstant := by unfold offConstant; positivity

lemma Rectangles.lower (hσ : 0 ≤ σ) (hs : σ < 1/2) (hx : 1 < X)
    (ht : 2097152 ≤ X/log X ∧ X/log X ≤ (#(Gap.block X):ℝ) ∧
      X/log X ≤ (#(Gap.block (2*X)):ℝ)) :
    offConstant * (X^12)^(1/3+σ/3) / (log (X^12))^4 ≤ ∑' f, offError σ (X^12) f := by
  obtain ⟨hl,ha,hb⟩ := ht
  have hx' := zero_lt_one.trans hx
  have hp := log_pos hx
  obtain ⟨j,hj⟩ := many_boxes colour (Gap.block X) (Gap.block (2*X)) (by linarith) (by linarith)
  have he : (X/log X)^2*(X/log X)^2 / 4194304 ≤
      (#(boxes colour (Gap.block X) (Gap.block (2*X)) j) : ℝ) :=
    le_trans (by gcongr) hj
  refine le_trans ?_ (from_boxes hσ hs hx.le j)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (by positivity))
  have hr : (X^12)^(1/3+σ/3) = X^4 * (X^4)^σ := by
    rw [← rpow_natCast_mul hx'.le,← rpow_natCast_mul hx'.le,
      ← rpow_natCast X 4,← rpow_add hx']
    congr 1
    push_cast
    ring
  rw [hr,log_pow,offConstant]
  push_cast
  ring

theorem off_lower (hσ : 0 ≤ σ) (hs : σ < 1/2) :
    ∀ᶠ B : ℝ in atTop, offConstant * B^(1/3+σ/3) / (log B)^4 ≤ ∑' f, offError σ B f := by
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 1/12 by norm_num)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 1),
    ht.eventually Rectangles.large_blocks] with B hB hx hp
  have h := Rectangles.lower hσ hs hx hp
  rwa [← rpow_mul_natCast hB.le,show (1:ℝ)/12 * ↑(12:ℕ) = 1 by norm_num,rpow_one] at h

theorem off_axis_exponent (hσ : 0 ≤ σ) (hs : σ < 1/2) :
    Tendsto (fun B : ℝ => log (∑' f, offError σ B f) / log B)
      atTop (𝓝 (1/3+σ/3)) := by
  let a := 1/3+σ/3
  have hc := offConstant_pos
  have hl := off_lower hσ hs
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hu := (isLittleO_log_rpow_atTop
      (show 0 < (a-b)/4 from div_pos (sub_pos.mpr hb) (by norm_num))).tendsto_div_nhds_zero
    have ht := hu.pow 4
    rw [zero_pow (by decide : 4 ≠ 0)] at ht
    filter_upwards [eventually_gt_atTop 1,hl,ht.eventually (gt_mem_nhds hc)] with B hB hm h
    have hx := zero_lt_one.trans hB
    have hp := log_pos hB
    change (log B / B^((a-b)/4))^4 < offConstant at h
    rw [div_pow,← rpow_mul_natCast hx.le,show (a-b)/4*↑(4:ℕ) = a-b by push_cast; ring,
      rpow_sub hx,div_div_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm] at h
    have he : B^b < ∑' f, offError σ B f :=
      lt_of_lt_of_le ((lt_div_iff₀ (by positivity)).mpr h) hm
    rw [lt_div_iff₀ hp,← log_rpow hx]
    exact log_lt_log (by positivity) he
  · intro b hb
    let ε := (b-a)/2
    have he : 0 < ε := half_pos (sub_pos.mpr hb)
    obtain ⟨K,hK,hu⟩ := off_upper hσ hs he
    have h₀ : a + ε + ε = b := by unfold ε; ring
    filter_upwards [eventually_gt_atTop 1,hl,(tendsto_rpow_atTop he).eventually
      (eventually_gt_atTop K)] with B hB hm hk
    have hx := zero_lt_one.trans hB
    have hp := log_pos hB
    have hn : 0 < ∑' f, offError σ B f := lt_of_lt_of_le (by positivity) hm
    have ht : (∑' f, offError σ B f) < B^b := by
      refine (hu B hB.le).2.trans_lt ?_
      rw [← h₀,rpow_add hx (a+ε),mul_comm]
      exact mul_lt_mul_of_pos_left hk (by positivity)
    rw [div_lt_iff₀ hp,← log_rpow hx]
    exact log_lt_log hn ht

end SquarefulTriples
