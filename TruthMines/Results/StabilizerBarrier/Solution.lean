module

public import TruthMines.Results.StabilizerBarrier.Statement
import TruthMines.Results.StabilizerBarrier.Rank
import TruthMines.Results.StabilizerBarrier.SpectralCut
import TruthMines.Results.StabilizerBarrier.ProtectedPenalty
import TruthMines.Results.StabilizerBarrier.MomentLeak

namespace TruthMines.Results.StabilizerBarrier

/-- Uniform concentration on the completed sign space makes its dimension
a multiple of three, which is impossible for a qubit frame. -/
public theorem obstruction : Claim.obstruction := by
  intro ρ ν _ _ n l m k g M b δ hcard hm hk hg hδ _hu hl hp hcut u hu
  by_contra! he
  obtain ⟨T,v,ht,hn,hv,hd⟩ := M.complete_seed u hu
  have h : M.Outcome T v := ⟨ht,hn,hd⟩
  obtain ⟨C,P,hc,hi⟩ := M.grouped hp h
  have hmem : v ∈ M.frame.fixed v T := fun a ha => M.frame.sign_self (hd a ha)
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  apply M.frame.not_triple hcard T ht.compatible v hne hmem
  refine threefold _ hc.penalty_symmetric hi ?_ (fun _ hx => hc.penalty_gap ht.compatible hx)
  intro x hx hx'
  rcases hcut with ht' | ⟨t,ht',hs⟩
  · exact M.cut_strict hc hx' hx ht' (M.leakage hk hg hδ hl hp h (hv.trans he) hx)
  · have he' : (1 + 2 * (m : ℝ)) * (4 ^ t : ℝ)⁻¹ < 1 := by
      rw [← div_eq_mul_inv,div_lt_one (by positivity)]
      exact hs
    exact M.cut_strict hc hx' hx he' (M.high_leakage hm hδ hl hp h (hv.trans he) hx t ht')

end TruthMines.Results.StabilizerBarrier
