module

public import TruthMines.Core.RingTheory.LocalHomological.Betti
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Order.LiminfLimsup

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological.Curvature

open _root_.CategoryTheory Filter
open TruthMines.Core.RingTheory.LocalHomological
open scoped ENNReal

universe u

abbrev growthRoot (b : ℕ → ℕ) (n : ℕ) : ℝ≥0∞ :=
  (b n : ℝ≥0∞) ^ ((n:ℝ)⁻¹)

abbrev sequenceCurvature (b : ℕ → ℕ) : ℝ≥0∞ :=
  Filter.limsup (growthRoot b) atTop

/-- The limit superior of the n-th roots of the native natural-valued
Betti function. For finite modules over commutative Noetherian local
rings, the established minimal-resolution theorem identifies these
numbers with finite Tor lengths, giving the classical curvature.
For a general local ring this uses the existing naturalized Tor-length
convention of `betti`; no finiteness of Tor length is asserted there.
The extended nonnegative real codomain accommodates the limit superior. -/
def curvature (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] : ℝ≥0∞ :=
  sequenceCurvature (betti R M)

/-- All curvature values of actual finite modules over this ring. -/
def curvatureSpectrum (R : Type u) [CommRing R] [IsLocalRing R] : Set ℝ≥0∞ :=
  {r | ∃ M : ModuleCat.{u} R, Module.Finite R M ∧ curvature R M = r}

end TruthMines.Core.RingTheory.LocalHomological.Curvature
