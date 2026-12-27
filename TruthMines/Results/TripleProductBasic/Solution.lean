/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement
import TruthMines.Results.TripleProductBasic.Witness
import TruthMines.Results.TripleProductBasic.QuotientSum
import TruthMines.Results.TripleProductBasic.MatrixSupport
import TruthMines.Results.TripleProductBasic.SmoothLift
import TruthMines.Results.TripleProductBasic.PhysicalCharacter
import TruthMines.Results.TripleProductBasic.PhysicalSupport
import TruthMines.Results.TripleProductBasic.PhysicalSmooth
import TruthMines.Results.TripleProductBasic.Standard
import TruthMines.Results.TripleProductBasic.Decay
import TruthMines.Results.TripleProductBasic.Rapid

/-!
# The spherical basic section and its zeta integral
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

/-- Lift the locally finite sum of signed profiles to the matrix quotient. -/
public theorem spherical_triple_product_basic_section :
    Claim.spherical_triple_product_basic_section := by
  obtain ⟨cutoff,hcut⟩ := HC.rapid_bound
  refine ⟨cutoff,?_⟩
  intro K _ _ v a b ha hb A
  have hs := basic_support v A
  have hr := basic_spherical v A
  have hm := basic_smooth v A
  have ht := basic_standard v A
  have hd := basic_decay v A
  refine ⟨scale_exists v,choice_flags v,basic v A,hm,hs,hr,
    ht,hd,hcut K v _ hs ht hd,chart_integrable v A,?_⟩
  intro χ
  obtain ⟨F,h⟩ := extend_section χ _ hs hr
  obtain ⟨b₀,hb₀⟩ := Geometry.extension (h.frame hr)
  refine ⟨b₀,hb₀.smooth (h.smoothness hm),hb₀.compact h.right,hb₀.support (h.integral hs),
    hb₀.character h.left,?_,?_⟩
  · rw [hb₀.physical,h.restrict]
  rw [hb₀.physical]
  intro α
  refine ⟨normalized_inputs v χ α,cone_witness v α,?_⟩
  intro W P hw hD
  refine ⟨h.regularity hw P,h.independent hw P,?_⟩
  intro L hL
  exact ⟨fun hc => ⟨nonzero_product A hc,h.evaluate hw hD hL hc⟩,
    fun hc => ⟨smaller_cone v hc,h.absolute_sum hw hD hL hc⟩⟩

end TruthMines.Results.TripleProductBasic
