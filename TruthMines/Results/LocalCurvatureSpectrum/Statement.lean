module

public import TruthMines.Core.RingTheory.LocalHomological.Curvature.Definition

@[expose] public noncomputable section

namespace TruthMines.Results.LocalCurvatureSpectrum

open scoped ENNReal

universe u

/-- The adopted curvature definition is now shared in Core. -/
abbrev curvature (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] : ℝ≥0∞ :=
  TruthMines.Core.RingTheory.LocalHomological.Curvature.curvature R M

/-- The same realized curvature spectrum. -/
abbrev curvatureSpectrum (R : Type u) [CommRing R] [IsLocalRing R] : Set ℝ≥0∞ :=
  TruthMines.Core.RingTheory.LocalHomological.Curvature.curvatureSpectrum R

/-- Avramov's Infinite Free Resolutions, Problem 4.3.8: the curvature
spectrum of a commutative Noetherian local ring is finite. -/
def Claim.finiteCurvatureSpectrum : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    (curvatureSpectrum R).Finite

end TruthMines.Results.LocalCurvatureSpectrum
