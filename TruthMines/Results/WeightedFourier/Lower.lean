module

public import TruthMines.Results.WeightedFourier.Moments
public import TruthMines.Results.WeightedFourier.Uniform
public import TruthMines.Results.WeightedFourier.Separated

/-!
# Matching lower bounds for every weight and every positive Fourier budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

variable {p : ℝ}

/-- The examples even satisfy the pointwise Fourier constraint. Both laws
are compactly supported, and the bound holds against every coupling. -/
theorem lower (d : ℕ) [NeZero d] (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : Profile) {D : ℝ}, 0 < D →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∃ R : ℝ, Inside μ R ∧ Inside ν R) ∧ W.Fits p μ ∧ W.Fits p ν ∧ Uniform μ ν p D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        c * W.modulus (loss d / p) D ≤ ∫ z, dist z.1 z.2 ^ p ∂η := by
  have hp' := zero_lt_one.trans_le hp
  have hu := div_pos (half_pos d) hp'
  have ha := Sharp.spacing_pos d ⌈p⌉₊
  have hb := share_pos_of_pos hp'
  refine ⟨(Sharp.spacing d ⌈p⌉₊ / 6)^p * (share p / 48),by positivity,?_⟩
  intro W D hD
  obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup (f := W.score (loss d/p) D)
    (half_lt_self (W.modulus_pos (loss d/p) hD))
  have hs := W.score_pos (loss d/p) hD n
  obtain ⟨U,h⟩ := W.select d hp hs (W.score_cap _ _ n)
  have ht := W.portion_mem hu n
  refine ⟨_,_,law_prob _ _ hp' ht,law_prob _ _ hp' ht,
    ⟨_,law_inside h.left,law_inside h.right⟩,W.fits hp' hu h.left,W.fits hp' hu h.right,
    Profile.uniform h hD hs (W.score_power hu hD n),?_⟩
  intro η hη hl hr
  obtain ⟨hi,he⟩ := Profile.separated h hs hu hl hr
  refine ⟨hi,le_trans ?_ he⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold Profile.modulus
  linarith [mul_le_mul_of_nonneg_right hn.le hb.le]

end TruthMines.WeightedFourier
