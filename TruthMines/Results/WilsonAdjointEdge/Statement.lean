module
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.LinearAlgebra.PauliOperators
public import TruthMines.Core.LinearAlgebra.Unitary
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.PNat.Basic

/-!
# The lower edge of the four-dimensional Wilson adjoint Laplacian

The observable counts all real modes, with multiplicity, by the variational
principle. Its normalizing volume is the number of sites. The continuum ball
constant uses the Euclidean Dirichlet energy.
-/

@[expose] public section

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.LinearAlgebra
open Filter MeasureTheory Matrix
open scoped Topology ContDiff

namespace TruthMines.Results.WilsonAdjointEdge

noncomputable section

abbrev Period (L : ℕ+) : Fin 4 → ℕ := fun _ => L.val

abbrev Field (L : ℕ+) := Site4D (Period L) → Fin 3 → ℝ

/-- Color coordinates in the traceless Hermitian basis X,Y,Z. -/
def color (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, (v a : ℂ) • pauliMatrix a.succ

def mass {L : ℕ+} (v : Field L) : ℝ :=
  ∑ x, hsNormSq (color (v x)) / 2

/-- The adjoint action is matrix conjugation. The factor 1/2 normalizes
the three Pauli generators to unit length. Each positive edge occurs once. -/
def energy {L : ℕ+} (U : GaugeConfig 2 (Period L)) (v : Field L) : ℝ :=
  ∑ e : Link4D (Period L),
    hsNormSq (color (v e.1) - (U e).1 * color (v (shiftSite e.1 e.2)) * (U e).1ᴴ) / 2

def count {L : ℕ+} (U : GaugeConfig 2 (Period L)) (E : ℝ) : ℕ :=
  sSup {n : ℕ | ∃ W : Submodule ℝ (Field L), Module.finrank ℝ W = n ∧
    ∀ v ∈ W, energy U v ≤ E * mass v}

def density (L : ℕ+) (β E : ℝ) : ℝ :=
  wilsonExpectation 2 (Period L) β (fun U => (count U E : ℝ)) / (L.val : ℝ)^4

abbrev X := EuclideanSpace ℝ (Fin 4)

/-- The first Dirichlet eigenvalue of the Euclidean open unit ball, defined
by the Rayleigh infimum over smooth compactly supported test functions. -/
def ballEigenvalue : ℝ :=
  sInf {q : ℝ | ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ Metric.ball 0 1 ∧ (∫ x, f x ^ 2) = 1 ∧
    q = ∫ x, ‖fderiv ℝ f x‖ ^ 2}

def ballConstant : ℝ := (volume (Metric.ball (0 : X) 1)).toReal * ballEigenvalue ^ 2

/-- Sharp low-energy count in the joint large-volume, small-energy limit.
The coupling can vary in any bounded nonnegative interval. -/
def Claim.adjointEdge : Prop :=
  0 < ballConstant ∧
  ∀ (B : ℝ) (L : ℕ → ℕ+) (β E : ℕ → ℝ),
    (∀ j, β j ∈ Set.Icc 0 B) → (∀ j, 0 < E j) →
    Tendsto E atTop (𝓝 0) →
    Tendsto (fun j => ((L j).val : ℝ) ^ 2 * E j) atTop atTop →
    (∀ᶠ j in atTop, 0 < density (L j) (β j) (E j)) ∧
    Tendsto (fun j => Real.log (density (L j) (β j) (E j)) * (E j)^2 /
      |Real.log (E j)|) atTop (𝓝 (-3 * ballConstant))

end
end TruthMines.Results.WilsonAdjointEdge
