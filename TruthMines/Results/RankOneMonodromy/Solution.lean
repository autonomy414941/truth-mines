module

public import TruthMines.Results.RankOneMonodromy.Statement
import TruthMines.Results.RankOneMonodromy.Moving
import TruthMines.Results.RankOneMonodromy.Disjoint
import TruthMines.Results.RankOneMonodromy.Separation
import TruthMines.Results.RankOneMonodromy.Roots

/-! Rank-one monodromy and the criterion for a correspondence image. -/

public section

namespace TruthMines.Results.RankOneMonodromy

open LinearMap

theorem disjoint : Claim.disjoint := by
  intro K V _ _ _ _ _ f g hr h
  exact ⟨h.simple hr, h.full_moving⟩

theorem decomposition : Claim.decomposition := by
  intro K V _ _ _ _ f g hr hs
  obtain ⟨T, ht, hc⟩ := hs _ (moving_stable f g)
  exact ⟨simple_moving hr hs, T, hc, ht, ht.stationary_complement hc.disjoint⟩

theorem cancellation : Claim.cancellation := by
  intro K V _ _ _ _ _ f g hr hs
  exact ⟨moving_stable f g, roots_moving hr hs (moving_stable f g)⟩

theorem size : Claim.size := by
  intro K V _ _ _ _ _ _ f g hr hs
  exact moving_size hr hs

theorem detection : Claim.detection := by
  intro K V _ _ _ _ f g hr hs S hS hn
  exact moving_detection hr hs hS hn

theorem comparison : Claim.comparison := by
  intro K V U _ _ _ _ _ _ f g p q C N hr hf hg hvar hN
  have st : Stable f g (range C) := by
    constructor
    · rintro _ ⟨u, rfl⟩
      exact ⟨p u, (LinearMap.congr_fun hf u).symm⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨q u, (LinearMap.congr_fun hg u).symm⟩
  obtain ⟨u, x, he, hn⟩ := hvar
  have hx : g x - f x ∈ range C := ⟨u, he⟩
  exact (moving_le st (variation_le hr hx (he ▸ hn))).trans hN

end TruthMines.Results.RankOneMonodromy
