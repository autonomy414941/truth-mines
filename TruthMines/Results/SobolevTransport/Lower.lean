module

public import TruthMines.Results.SobolevTransport.Choose
public import TruthMines.Results.WeightedFourier.Separated

/-!
# Matching lower bounds for every positive budget and every weight
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness
open TruthMines.WeightedFourier

open Examples TruthMines.Core.Analysis.FourierTransport.Sharp

variable {p h : ℝ}

/-- The measures may be chosen compactly supported. The same positive lower
constant works for all weights and all positive discrepancies. -/
theorem lower (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hh : 0 < h) (hs : p < h + loss d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : WeightedFourier.Profile) {D : ℝ}, 0 < D →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∃ R : ℝ, Inside μ R ∧ Inside ν R) ∧ W.Fits p μ ∧ W.Fits p ν ∧ Energy μ ν h D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        c * modulus W (p-h) ((h+loss d-p)/p) D ≤ ∫ z, dist z.1 z.2 ^ p ∂η := by
  let u := (h+loss d-p)/p
  let b := p-h
  have hp' := zero_lt_one.trans_le hp
  have hu : 0 < u := div_pos (sub_pos.mpr hs) hp'
  have he : loss d+h = p*(1+u) := by unfold u; field_simp; ring
  obtain ⟨L,hL,hL',hc⟩ := attenuation d h
  have hI : L ∈ Icc (0:ℝ) 1 := ⟨hL.le,hL'⟩
  have ha := Sharp.spacing_pos d ⌈h+loss d⌉₊
  have hb := share_pos_of_pos hp'
  refine ⟨(Sharp.spacing d ⌈h+loss d⌉₊ / 6)^p * (share p * L / 2),by positivity,?_⟩
  intro W D hD
  obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup (f := score W b u D)
    (half_lt_self (modulus_pos W b u hD))
  have hs' := score_pos W b u hD n
  obtain ⟨U,H,E⟩ := choose_pair d hp hh hs' hI hc hu (by unfold b; ring) he hD
    (score_cap W b u D n) (score_power W b hu hD n)
  have ht := takePart_mem W b u hI n
  refine ⟨_,_,law_prob _ _ hp' ht,law_prob _ _ hp' ht,
    ⟨_,law_inside H.left,law_inside H.right⟩,takePart_fits W b u hp' hI H.left,
    takePart_fits W b u hp' hI H.right,E,?_⟩
  intro η hη hl hr
  have hw := WeightedFourier.Profile.witness_sum H hp' ht
  rw [W.pitch_sum hp' hs',allocate_total] at hw
  refine Inside.cost_lower (law_inside H.left) (law_inside H.right) hp'.le hl hr
    (witness_cont U _ hp') (le_trans ?_ hw) (against_target U _ hp' _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change share p * L / 2 * modulus W b u D ≤ _
  unfold modulus
  linarith [mul_le_mul_of_nonneg_right hn.le (mul_pos hb hL).le]

end TruthMines.SobolevTransport
