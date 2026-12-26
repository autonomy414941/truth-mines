module

public import TruthMines.Results.AdaptiveOverlap.Statement
import TruthMines.Results.AdaptiveOverlap.Bound
import Mathlib.Tactic.Linarith

namespace TruthMines.Results.AdaptiveOverlap

/-- The success probability itself gives the desired test parameter
in the linear score valid at all branches. -/
public theorem tradeoff : Claim.tradeoff := by
  intro Ω _ F Q v ε M b hs hq hv hε hε' hm hb hf hu T
  have hn := mul_nonneg (sub_nonneg.mpr hε') hm
  have hp := fixed_pos F v
  let l := Real.sqrt ((1 - ε) * M * b / (fixed F v).card)
  have hl : l^2 = (1 - ε) * M * b / (fixed F v).card :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hn hb) hp.le)
  have hg : Guard F Q ((1 - ε) * M) l v := by
    intro U hU
    rw [hl, div_mul_cancel₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_left (hu U hU) hn
  have h := tree_score hs hq hε hε' hm hf T hg (total Q T v)
  rw [hv, hl] at h
  linarith only [h]

end TruthMines.Results.AdaptiveOverlap
