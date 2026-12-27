module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BandTube
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit

/-!
# Transferring a perturbation test to the Wilson spectrum

The terminal law may be asymmetric between the two halves. The
identification of its short and long normalizations uses no
reflection positivity. Only the original Wilson law is used in
the propagation from one finite box to all larger spatial cubes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit

open _root_.MeasureTheory SlabContrast MidbandAffinity WilsonShapeTwo BandPurity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {F G P R : X × Y → ℝ} {Q : Pair}

/-- The normalized joint law of the two separated bands. -/
def joint (Q : Pair) (F G : X × Y → ℝ) (z : X × Y) := short F G z / Q.small

def other (Q : Pair) (F G : X × Y → ℝ) (z : (X × Y) × (X × Y)) := sewn F G z / Q.big

theorem EndLaw.joint_law (h : EndLaw μ ν Q F G) : Law (μ.prod ν) (joint Q F G) := by
  exact ⟨fun z => div_nonneg (mul_nonneg (h.pf z) (h.pg z)) Q.s.le, h.brief.1.div_const _,
    by unfold joint; rw [integral_div, h.brief.2, div_self Q.s.ne']⟩

theorem EndLaw.other_law (h : EndLaw μ ν Q F G) :
    Law ((μ.prod ν).prod (μ.prod ν)) (other Q F G) := by
  refine ⟨?_, h.full.1.div_const _,
    by unfold other; rw [integral_div, h.full.2, div_self Q.b.ne']⟩
  intro z
  exact div_nonneg (mul_nonneg (mul_nonneg (h.pf _) (h.pf _))
    (mul_nonneg (h.pg _) (h.pg _))) Q.b.le

theorem joint_rank (Q : Pair) (F G : X × Y → ℝ) (z : (X × Y) × (X × Y)) :
    (Q.small^2)^2 * (twin (joint Q F G) z * twin (joint Q F G) (swapBand z)) =
      Q.big^2 * (other Q F G z * other Q F G (swapBand z)) := by
  have hs := Q.s
  have hb := Q.b
  simp only [other, sewn, swap_swap, twin, joint, short]
  field_simp

variable [SFinite μ] [SFinite ν]

theorem EndLaw.tube (h : EndLaw μ ν Q F G)
    (ht : Tube μ ν P R (joint Q F G)) : Q.excess ≤ 0.0425 := by
  have hu := h.other_law
  exact ht.exit hu (hu.relabel preserve_swapBand) (pow_pos Q.s 2) Q.b
    (Filter.Eventually.of_forall (joint_rank Q F G))

variable {N t L : ℕ} [NeZero t] [NeZero L] {β e r : ℝ}

theorem tube_exit (hβ : 0 ≤ β) (h : EndLaw μ ν Q F G)
    (ht : Tube μ ν P R (joint Q F G)) (hs : Match (original N β (2*t)) Q e)
    (he : e ≤ 0.002) (hr : 0 ≤ r) (htime : r*↑(2*t) ≤ 0.00212) (hL : 2*(2*t) ≤ L) :
    Anchor N hβ L (Real.exp (-r)) := by
  apply even_large_rate hβ _ hr htime hL
  change (original N β (2*t)).excess ≤ _
  exact hs.transport.trans (by linarith only [h.tube ht, he])

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit
