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
import TruthMines.Results.TripleProductBasic.PhysicalMinimum
import TruthMines.Results.TripleProductBasic.CentralDescent

/-!
# The spherical basic section and its zeta integral
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Results.TripleProductBasic.Fourier
open Geometry

/-- Lift the projected average and compare with all solutions of the period problem. -/
public theorem spherical_triple_product_basic_section :
    Claim.spherical_triple_product_basic_section := by
  obtain ⟨cutoff,hcut⟩ := HC.rapid_bound
  refine ⟨fun D => cutoff (5*D),?_⟩
  intro K _ _ v A
  have hs := average_supported A (balanced_support v)
  have hr := average_spherical A (balanced_spherical v)
  have hm := average_smooth A (balanced_smooth v)
  have ht := average_standard A (balanced_standard v)
  have hd := average_decay A (balanced_decay v)
  refine ⟨scale_exists v,choice_flags v,average (balanced v) A,hm,hs,hr,
    ht,fun x => slice_integrable x hs hm,?_⟩
  intro χ
  obtain ⟨F,h⟩ := extend_section (Geometry.opposite v χ) _ hs hr
  obtain ⟨b₀,hb₀⟩ := Geometry.extension (h.frame hr)
  have hfin := (generator_finite hb₀ h hm hs ht hd).ne
  have hreal : realizes χ A b₀ := by
    intro α W hw h1 P hD hc
    obtain ⟨hi,he⟩ := (group_formula hb₀ h hs hm hr hw hD).2.2 hc
    exact ⟨hi,by simpa only [h1,Finset.prod_const_one,mul_one] using he⟩
  obtain ⟨C,hC⟩ := balanced_range v A
  have hcanon : Lifts (opposite v χ) (Canonical.assemble v C) F := by rwa [← hC]
  refine ⟨b₀,hb₀.smooth (h.smoothness hm),hb₀.compact h.right,hb₀.support (h.integral hs),
    hb₀.character h.left,hb₀.symmetry h rfl,hb₀.coverage h,
    hb₀.rapid h hs (hcut K v _ hs ht hd),?_,
    hfin,hreal,fun c h₁ h₂ h₃ h₄ he =>
      Canonical.physical_minimum C hb₀ hcanon hreal hfin ⟨h₁,h₂,h₃,h₄⟩ he,
    basic_involution hb₀ h (hb₀.compact h.right) hm hs ht hd
      (fun _ => star_one _) (fun _ => star_one _),?_⟩
  · rw [hb₀.physical,h.restrict]
  rw [hb₀.physical]
  intro ξ α
  refine ⟨normalized_inputs v ξ α,cone_witness v α,?_⟩
  intro W P hw hD
  refine ⟨Central.original hw (hb₀.compact h.right) (group_formula hb₀ h hs hm hr hw hD),
    h.regularity hw P,h.independent hw P,?_⟩
  intro L hL
  exact ⟨fun hc => ⟨nonzero_product A hc,h.evaluate hw hD hL hc⟩,
    fun hc => ⟨smaller_cone v hc,h.absolute_sum hw hD hL hc⟩⟩

end TruthMines.Results.TripleProductBasic
