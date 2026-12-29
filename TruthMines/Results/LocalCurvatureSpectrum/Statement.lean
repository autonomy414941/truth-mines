module

public import TruthMines.Core.RingTheory.LocalHomological.Betti
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Set.Card

@[expose] public noncomputable section

namespace TruthMines.Results.LocalCurvatureSpectrum

open CategoryTheory Filter
open TruthMines.Core.RingTheory.LocalHomological
open scoped ENNReal

universe u

/-- The classical curvature, the limit superior of the n-th roots of
the finite local Betti numbers. The native Tor lengths are finite for
finite modules by the established minimal-resolution theorem. The
extended nonnegative real codomain makes the definition unconditional. -/
def curvature (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ => (betti R M n : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) atTop

/-- All curvature values of actual finite modules over this ring. -/
def curvatureSpectrum (R : Type u) [CommRing R] [IsLocalRing R] : Set ℝ≥0∞ :=
  {r | ∃ M : ModuleCat.{u} R, Module.Finite R M ∧ curvature R M = r}

/-- Avramov's Infinite Free Resolutions, Problem 4.3.8: the curvature
spectrum of a commutative Noetherian local ring is finite. -/
def Claim.finiteCurvatureSpectrum : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    (curvatureSpectrum R).Finite

end TruthMines.Results.LocalCurvatureSpectrum
