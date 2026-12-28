module

public import TruthMines.Results.FewDistances.ThreeDistance64.LocalZeroHeight
public import TruthMines.Results.FewDistances.ThreeDistance64.HexCoordinates

/-! # Universal and local norm envelopes on small-epsilon central sectors -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {r α β : ℝ} {lam : Fin 3 → ℝ}

/-- The largest apex weight is at most the sum of the two smaller
base weights. The smaller apex weight is at least half their
complement to epsilon. -/
theorem BipyramidBalance.sorted_weight_bounds
    (B : BipyramidBalance P U D lam α β) (h12 : lam 1≤lam 2) :
    max α β≤lam 0+lam 1 ∧ (1-lam 0)/2≤min α β ∧ (1/2:ℝ)-lam 0≤lam 1 := by
  have hS := B.base_sum
  rw [Fin.sum_univ_three] at hS
  constructor
  · exact max_le (by linarith only [hS,B.apex_sum,B.base_le_down 2])
      (by linarith only [hS,B.apex_sum,B.base_le_up 2])
  constructor
  · exact le_min (by linarith only [hS,h12,B.base_le_up 2])
      (by linarith only [hS,h12,B.base_le_down 2])
  · linarith only [hS,B.apex_sum,B.base_le_up 2,B.base_le_down 2]

/-- On small-epsilon sectors the weaker of the two relevant base-edge
tilts still has a uniform quantitative radius. -/
theorem BipyramidBalance.small_epsilon_tilt_ratio
    (B : BipyramidBalance P U D lam α β) (h12 : lam 1≤lam 2) (hε : lam 0≤5/33) :
    23/33≤lam 1/max α β := by
  obtain ⟨hA,_,hl⟩ := B.sorted_weight_bounds h12
  have hpos : 0<max α β := B.up_pos.trans_le (le_max_left _ _)
  have hεp := B.base_pos 0
  have h₁ : 1-2*lam 0≤lam 1/max α β := by
    apply (le_div_iff₀ hpos).2
    have h₁ := mul_le_mul_of_nonneg_left hA (by linarith only [hε] : 0≤1-2*lam 0)
    have h₂ := mul_nonneg hεp.le (show 0≤2*lam 1+2*lam 0-1 by linarith only [hl])
    linarith only [h₁,h₂]
  exact (by linarith only [hε] : (23/33:ℝ)≤1-2*lam 0).trans h₁

/-- With unit normalized median coefficient, the universal lower
envelope is the maximum of a constant and a linear function. -/
theorem EquilateralBipyramid.central_weak_norm_bound
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    (t : Fin 3 → ℝ) (ht : ∑ i,t i=0) (h0 : |t 0|=1) (z : ℝ) :
    max (1/2) (|t 1-t 2|/4+1/4)≤‖z • (U-D)+∑ i,t i • P i‖/r := by
  have hG : triangleGauge t=max 1 ((|t 1-t 2|+1)/2) := by
    rw [← planarHexGauge_eq_triangleGauge t ht]
    change max |t 0| ((|t 1-t 2|+|t 0|)/2)=_
    rw [h0]
  have hG' := M.half_gauge_le_norm B t ht z
  rw [hG] at hG'
  apply max_le
  · apply (le_div_iff₀ M.pos).2
    have h := (mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) ((|t 1-t 2|+1)/2))
      (div_nonneg M.pos.le (by norm_num : (0:ℝ)≤2))).trans hG'
    linarith only [h]
  · apply (le_div_iff₀ M.pos).2
    have h := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) ((|t 1-t 2|+1)/2))
      (div_nonneg M.pos.le (by norm_num : (0:ℝ)≤2))).trans hG'
    linarith only [h]

/-- Local chords have either the stronger growing slope lower
envelope or the constant nineteen-fifths bound. -/
theorem LocalSilhouette.central_strong_norm_bound
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    (h12 : lam 1≤lam 2) (hε : lam 0≤5/33)
    (t : Fin 3 → ℝ) (ht : ∑ i,t i=0) (h0 : |t 0|=1) (z : ℝ)
    (L : LocalSilhouette P U D (z • (U-D)+∑ i,t i • P i))
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤) :
    min (|t 1-t 2|-1) (19/5)≤‖z • (U-D)+∑ i,t i • P i‖/r := by
  let X := z • (U-D)+∑ i,t i • P i
  have ht' := ht
  rw [Fin.sum_univ_three] at ht'
  have H₁ : |t 1-t 2|≤2*|t 1|+1 := by
    rw [show t 1-t 2=2*t 1+t 0 by linarith only [ht']]
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),h0])
  have H₂ : |t 1-t 2|≤2*|t 2|+1 := by
    rw [show t 1-t 2=-(2*t 2+t 0) by linarith only [ht'],abs_neg]
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),h0])
  by_cases hz : z=0
  · have L' : LocalSilhouette P U D (∑ i,t i • P i) := by
      simpa only [hz,zero_smul,zero_add] using L
    obtain ⟨k,hk⟩ := L'.exists_zero_coefficient_of_horizontal M B t ht hU
    have hb : |t 1-t 2|≤1 := by
      fin_cases k
      · have H : t 0=0 := hk
        rw [H,abs_zero] at h0
        norm_num at h0
      · have H : t 1=0 := hk
        simpa only [H] using (by simpa only [H,abs_zero,mul_zero,zero_add] using H₁ : |(0:ℝ)-t 2|≤1)
      · have H : t 2=0 := hk
        simpa only [H] using (by simpa only [H,abs_zero,mul_zero,zero_add] using H₂ : |t 1-(0:ℝ)|≤1)
    exact (min_le_left _ _).trans ((sub_nonpos.mpr hb).trans (div_nonneg (norm_nonneg X) M.pos.le))
  · obtain ⟨k,hk,hk'⟩ := L.nonzero_height_bounds M B t ht hz hU hD
    have hb (j : Fin 3) : |t j|≤min α β*|t j|/lam j := by
      apply (le_div_iff₀ (B.base_pos j)).2
      have h := mul_le_mul_of_nonneg_right (le_min (B.base_le_up j) (B.base_le_down j)) (abs_nonneg (t j))
      simpa only [mul_comm (lam j)] using h
    fin_cases k
    · have hbase := (B.sorted_weight_bounds h12).2.1
      have hL : (14/5:ℝ)≤min α β/lam 0 := (le_div_iff₀ (B.base_pos 0)).2
        (by linarith only [hbase,hε])
      change min α β*|t 0|/lam 0≤|z| at hk'
      have H : (14/5:ℝ)≤|z| := hL.trans (by simpa only [h0,mul_one] using hk')
      have hn : (19/5:ℝ)≤‖X‖/r := by change |z|+|t 0|≤‖X‖/r at hk; rw [h0] at hk; linarith only [H,hk]
      exact (min_le_right _ _).trans hn
    · have hz' : |t 1|≤|z| := (hb 1).trans hk'
      change |z|+|t 1|≤‖X‖/r at hk
      have H : |t 1-t 2|-1≤‖X‖/r := by linarith only [hk,hz',H₁]
      exact (min_le_left _ _).trans H
    · have hz' : |t 2|≤|z| := (hb 2).trans hk'
      change |z|+|t 2|≤‖X‖/r at hk
      have H : |t 1-t 2|-1≤‖X‖/r := by linarith only [hk,hz',H₂]
      exact (min_le_left _ _).trans H

end TruthMines.FewDistances.ThreeDistance64
