module

public import TruthMines.Results.HybridDensity.Edge
public import TruthMines.Results.HybridDensity.Count

/-! # Joining the near-edge and fixed-margin bounds -/

@[expose] public section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity Finset Filter

theorem combined : Claim.logFreeDensity := by
  intro d hd F hf hprime σ₀ ε h₀ hε
  obtain ⟨A,hA,hF⟩ := hprime
  obtain ⟨k,a,D,ξ,p,hcost⟩ := choose_parameters hd hε
  obtain ⟨K,hK,he⟩ := edge_sample hf hF hA p hcost
  have hx := p.xpos
  have hK' : 0 < K := by linarith
  refine count_by_samples hf h₀ hK' (fun σ => ((d:ℝ)+ε)*(1-σ))
    (D := (d:ℝ)+ε) (fun σ hσ hu => ?_) ?_
  · exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hu),
      mul_le_of_le_one_right (by positivity) (by linarith)⟩
  filter_upwards [he,eventually_density hd hf h₀
    (by positivity : 0 < ε*(ξ/20))] with T hnear hfar
  intro σ hσ hu S h
  rcases le_total (1-ξ/20) σ with hn|hn
  · exact hnear σ hn hu S h
  have hT := h.height
  refine (hfar σ hσ S h).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hK)
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  unfold densityExp
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : ξ/20 ≤ 1-σ) hε.le]

end TruthMines.Results.HybridDensity.LogFree
