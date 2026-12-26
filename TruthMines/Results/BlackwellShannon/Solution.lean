module

public import TruthMines.Results.BlackwellShannon.Statement
import TruthMines.Results.BlackwellShannon.Converse
import TruthMines.Results.BlackwellShannon.Independent

/-!
# Shannon's inner region is not zero-error achievable

An explicit product-input point lies strictly above the weighted
converse. Its exclusion holds even if one asks only for a single
positive block length at each accuracy. Rates in this file are in
nats per use.
-/

noncomputable section

namespace TruthMines.Results.BlackwellShannon

open Finset Filter Real TruthMines.BMC TruthMines.BMC.Asymmetric
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- A supporting half-plane for every adaptive zero-error code. -/
public theorem zeroErrorPair_weighted : Claim.zeroErrorPair_weighted := by
  intro r s h
  by_contra! hlt
  let ε := (3*r + 7*s - 7.073 * log 2)/20
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨n,a,b,hn,ha,hb,h₁,h₂,f,g,ht,he⟩ := h ε hp
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  have hc := weighted_rate ht he
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  have hl : 7.073 * log 2 < 3*(r-ε) + 7*(s-ε) := by unfold ε; linarith
  linarith only [h₁,h₂,hc,mul_lt_mul_of_pos_left hl (Nat.cast_pos.mpr hn)]

private theorem independent_point_excluded : ¬ ZeroErrorPair forward reverseRate := by
  intro h
  linarith only [zeroErrorPair_weighted h, Asymmetric.value, log_pos (show (1:ℝ) < 2 by norm_num)]

/-- At input-one probabilities 31/32 and 1/2, the pair of
independent-input conditional mutual informations is achievable
with vanishing error and excluded even from the closure with
zero error. -/
public theorem shannon_point_separation : Claim.shannon_point_separation := by
  dsimp only [Claim.shannon_point_separation]
  rw [← Asymmetric.independent.1,← Asymmetric.independent.2]
  exact ⟨Asymmetric.achievable,independent_point_excluded⟩

public theorem shannon_inner_fails_zero_error : Claim.shannon_inner_fails_zero_error := by
  intro h
  apply independent_point_excluded
  apply h (a := (forward,reverseRate))
  apply subset_convexHull ℝ _
  refine ⟨31/32,by norm_num,1/2,by norm_num,⟨?_,Asymmetric.independent.1.le⟩,
    ⟨?_,Asymmetric.independent.2.le⟩⟩
  · exact div_nonneg (binEntropy_nonneg (by norm_num) (by norm_num)) (by norm_num)
  · exact mul_nonneg (by norm_num) (log_pos (by norm_num : (1:ℝ) < 2)).le

end TruthMines.Results.BlackwellShannon
