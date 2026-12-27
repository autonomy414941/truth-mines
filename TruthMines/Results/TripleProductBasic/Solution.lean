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
import TruthMines.Results.TripleProductBasic.PhysicalSymmetry
import TruthMines.Results.TripleProductBasic.Standard
import TruthMines.Results.TripleProductBasic.Decay
import TruthMines.Results.TripleProductBasic.Rapid
import TruthMines.Results.TripleProductBasic.BasicInvolution
import TruthMines.Results.TripleProductBasic.PeriodFormula

/-!
# The spherical basic section and its zeta integral
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

/-- Lift the locally finite sum of signed profiles to the matrix quotient. -/
public theorem spherical_triple_product_basic_section :
    Claim.spherical_triple_product_basic_section := by
  obtain ⟨cutoff,hcut⟩ := HC.rapid_bound
  refine ⟨fun D => cutoff (5*D),?_⟩
  intro K _ _ v a b ha hb A
  have hs := average_supported A (basic_support v)
  have hr := average_spherical A (basic_spherical v)
  have hm := average_smooth A (basic_smooth v)
  have ht := average_standard A (basic_standard v)
  have hd := average_decay A (basic_decay v)
  refine ⟨scale_exists v,choice_flags v,average (basic v) A,hm,hs,hr,
    ht,hd,fun x => slice_integrable x hs hm,?_⟩
  intro χ
  obtain ⟨F,h⟩ := extend_section (Geometry.opposite v χ) _ hs hr
  obtain ⟨b₀,hb₀⟩ := Geometry.extension (h.frame hr)
  refine ⟨b₀,hb₀.smooth (h.smoothness hm),hb₀.compact h.right,hb₀.support (h.integral hs),
    hb₀.character h.left,hb₀.symmetry h,hb₀.coverage h,
    hb₀.rapid h hs (hcut K v _ hs ht hd),?_,
    Fourier.basic_involution hb₀ h (hb₀.compact h.right) hm hs ht hd,?_⟩
  · rw [hb₀.physical,h.restrict]
  rw [hb₀.physical]
  intro ξ α
  refine ⟨normalized_inputs v ξ α,cone_witness v α,?_⟩
  intro W P hw hD
  refine ⟨Fourier.group_formula hb₀ h hs hm hr hw hD,h.regularity hw P,h.independent hw P,?_⟩
  intro L hL
  exact ⟨fun hc => ⟨nonzero_product A hc,h.evaluate hw hD hL hc⟩,
    fun hc => ⟨smaller_cone v hc,h.absolute_sum hw hD hL hc⟩⟩

end TruthMines.Results.TripleProductBasic
