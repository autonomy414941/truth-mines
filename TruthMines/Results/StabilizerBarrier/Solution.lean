module

public import TruthMines.Results.StabilizerBarrier.Statement
import TruthMines.Results.StabilizerBarrier.Rank
import TruthMines.Results.StabilizerBarrier.SpectralCut
import TruthMines.Results.StabilizerBarrier.ProtectedPenalty

namespace TruthMines.Results.StabilizerBarrier

/-- Exponential concentration on the completed sign space makes its dimension
a multiple of three, which is impossible for a qubit frame. -/
public theorem obstruction : Claim.obstruction := by
  intro ρ ν _ _ n l m k g M b δ hcard _hm hk hg hδ _hu hl hp hcut u hu
  by_contra! he
  obtain ⟨T,v,ht,hn,hv,hd⟩ := M.complete_seed u hu
  have h : M.Outcome T v := ⟨ht,hn,hd⟩
  obtain ⟨C,hc,hs,hg'⟩ := M.generate hl h
  have hcom : M.frame.Compatible C := fun a ha p hq => ht.compatible a (hc ha) p (hc hq)
  have hmem : v ∈ M.frame.fixed v C := fun a ha => M.frame.sign_self (hd a (hc ha))
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  apply M.frame.not_triple hcard C hcom v hne hmem
  refine threefold _ (M.frame.penalty_symmetric v C)
    (M.penalty_identical hp v (hc.trans ht.sub)) ?_ (fun _ hx => M.frame.penalty_gap v C hcom hx)
  intro x hx hx'
  apply M.cut_strict hx' hx hs hcut
  rw [hg'] at hx
  exact M.leakage hk hg hδ hl hp h (hv.trans he) hx

end TruthMines.Results.StabilizerBarrier
