module

public import TruthMines.Results.AdderCorner.Statement
import TruthMines.Results.AdderCorner.Projection
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Unbalanced uniquely decodable code pairs

When the first rate tends to one, the second is at most 0.37965 bits
per use. We prove a family of finite bounds before taking the closure.
All numerical bounds use natural logarithms until converting rates.
-/

noncomputable section

namespace TruthMines.Results.AdderCorner

open Finset Filter Real TruthMines.AdderCorner TruthMines.Core.InformationTheory
open scoped Classical Topology

private theorem fixed_cost :
    0.76134 + log (3/2) + 0.8 * log (2 + exp (-(16 * log 2))) ≤
      1.8 * 1.37965 * log 2 := by
  have hh := TruthMines.Core.InformationTheory.Grid.log_upper (n := 3) (d := 2) (x := 405465200) (by decide +kernel)
  have hc := TruthMines.Core.InformationTheory.Grid.log_upper (n := 131073) (d := 65536) (x := 693154900) (by decide +kernel)
  have he : exp (-(16 * log 2)) = (1:ℝ)/65536 := by
    rw [exp_neg,show (16:ℝ)=↑(16:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [he,show (2:ℝ)+1/65536 = 131073/65536 by norm_num]
  norm_num [TruthMines.Core.InformationTheory.Grid.val,TruthMines.Core.InformationTheory.Grid.scale] at hh hc
  linarith only [hh,hc,log_two_gt_d9]

private theorem error_cost (n : ℕ) {t : ℝ} (ht : 0 < t) :
    n * (2 * log 2)^2/(8*(t/5)) + 0.8 * (n * (16 * log 2)^2/(8*(2*t))) ≤
      1.8 * (6*n*log 2/t) := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hh := mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) n)
  field_simp
  linarith only [hh,Nat.cast_nonneg (α := ℝ) n]

/-- A finite family of supporting inequalities, for any block length
and any finite nonempty message alphabets. -/
public theorem finite_bound : Claim.finite_bound := by
  intro I A B _ _ _ _ _ X Y h t ht
  have hp := keeps_projection h (16 * log 2)
    (by have := log_two_gt_d9; linarith) (t := 2*t) (by positivity)
  have hw := upper_weight h (t := t/5) (by positivity)
  have hc := mul_le_mul_of_nonneg_left fixed_cost (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith only [weighted_projection Y,hp,hw,hc,error_cost (Fintype.card I) ht]

public theorem outer : Claim.outer := by
  intro r s h t ht
  by_contra! hlt
  let d := s - (0.37965 + (1+t)*(1-r) + 6/t)
  have hd : 0 < d := sub_pos.mpr hlt
  let ε := d / (2*(2+t))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨n,hn,A,B,ha,hb,hc,hu,hv⟩ := h ε he
  have := ha.to_subtype
  have := hb.to_subtype
  have hh := finite_bound hc ht
  simp only [Fintype.card_fin,Fintype.card_coe] at hh
  have hk : 0 < (n:ℝ)*log 2 := mul_pos (by positivity) (log_pos (by norm_num))
  have hs : s ≤ 0.37965 + (1+t)*(1-r) + 6/t + (2+t)*ε := by
    apply (mul_le_mul_iff_left₀ hk).mp
    have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+t by positivity)
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh,hv,hu']
  have he' : ε * (2*(2+t)) = d := div_mul_cancel₀ _ (by positivity)
  unfold d at he'
  linarith only [he',hs,hlt]

/-- Corner of the zero-error region of the two-user binary adder. -/
public theorem corner : Claim.corner := by
  intro s h
  have hh : Tendsto (fun t : ℝ ↦ 0.37965 + 6/t) atTop (𝓝 0.37965) := by
    simpa using ((tendsto_const_nhds (x := (6:ℝ))).div_atTop
      (tendsto_id (α := ℝ))).const_add 0.37965
  apply ge_of_tendsto hh
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simpa using outer h ht

end TruthMines.Results.AdderCorner
