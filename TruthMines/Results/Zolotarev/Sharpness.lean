module

public import TruthMines.Results.Zolotarev.GridExamples

/-!
# Sharpness of the Zolotarev exponent
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

open Plates

/-- For every sufficiently small positive projected budget there are
unit-ball probabilities forcing the asserted exponent, even with the
stronger operator norm constraint on the full-dimensional test. -/
theorem sharpness {d p : ℕ} (hd : 2 ≤ d) (hp : 0 < p) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ D : ℝ, 0 < D → D ≤ δ →
      ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ Projected μ ν p D ∧
        ∃ f, Smooth f p 1 ∧ Coordinate f p ∧
          c * D^(2*p / (2*p + d : ℝ)) ≤ gap μ ν f := by
  obtain _|n := d
  · omega
  obtain _|k := p
  · omega
  obtain ⟨c,C,κ,hc,hC,hκ,hw⟩ := scales (n := n) (by omega) k
  refine ⟨c/C^exponent (n+1) (k+1),C * κ^(((k+1:ℕ):ℝ) + loss (n+1)),
    by positivity,by positivity,fun D hD hu => ?_⟩
  obtain ⟨h,hh,hl,he,hr⟩ := example_scale hp hC hD hκ hu
  obtain ⟨μ,ν,hμ,hν,hi,hj,hs,f,hf,hg⟩ := hw h hh hl
  rw [he] at hs
  refine ⟨μ,ν,hμ,hν,hi,hj,hs,f,hf,coordinate_of_smooth hf,?_⟩
  rw [← exponent_eq _ hp,← hr] at *
  convert hg using 1
  ring

end TruthMines.Zolotarev
