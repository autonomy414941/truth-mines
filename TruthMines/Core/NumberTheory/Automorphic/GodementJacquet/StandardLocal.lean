/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure
public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar

/-!
# The spherical Godement–Jacquet integral at a finite place

The test function is the actual characteristic function of integral
matrices, on the same general linear group as the existing principal
series. In the usual unitary normalization its determinant exponent is
`s + (n - 1) / 2`, and the spherical coefficient is the normalized
compact average of the actual normalized induced vector.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix NumberField
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet


variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Fv" => Place.Completion (Place.fin v)

/-- The matrix Schwartz cutoff restricted to the actual local group.
Only the entries, not the inverse entries, must be integral. -/
def integralMatrixTest : Set Gv :=
  {g | ∀ i j : Fin n, (g.val i j : Fv) ∈ (Place.subring (Place.fin v) : Set Fv)}

/-- The genuine normalized spherical coefficient of the induced fixed vector,
using Haar probability on the hyperspecial compact. -/
def sphericalCoefficient (α : Fin n → ℂˣ) (κ : Measure Kv) (g : Gv) : ℂ :=
  ∫ k : Kv, (normalizedSphericalVector v α).valueAt v α (k.val * g) ∂κ

/-- The Tate determinant modulus in the Godement–Jacquet normalization.
The absolute value of a uniformizer in this convention is `q⁻¹`. -/
def determinantWeight (s : ℂ) (g : Gv) : ℂ :=
  (v.asIdeal.absNorm : ℂ) ^
    (-(v.ord g.det : ℂ) * (s + ((n : ℂ) - 1) / 2))

/-- Actual integrand for the spherical matrix test vector. -/
def sphericalZetaIntegrand (α : Fin n → ℂˣ) (κ : Measure Kv) (s : ℂ) : Gv → ℂ :=
  (integralMatrixTest (n := n) v).indicator
    (fun g => sphericalCoefficient v α κ g * determinantWeight v s g)

/-- Godement–Jacquet integration makes no use of the claimed Euler value. -/
def sphericalZeta (α : Fin n → ℂˣ) (κ : Measure Kv)
    (μ : Measure Gv) (s : ℂ) : ℂ :=
  ∫ g, sphericalZetaIntegrand v α κ s g ∂μ

/-- The multiset of actual inducing parameter entries in the shared Satake type. -/
def inducingSatakeParameter (α : Fin n → ℂˣ) : SatakeParameter n :=
  ⟨(Finset.univ : Finset (Fin n)).val.map α, by simp⟩

/-- Early target, not a theorem: absolute convergence and the standard
inverse Euler denominator from the genuine local integral. The two
Haar measures have their usual hyperspecial volume-one normalization. -/
def SphericalZetaTarget (α : Fin n → ℂˣ) (κ : Measure Kv) (μ : Measure Gv) : Prop :=
  IsHaarMeasure κ → IsProbabilityMeasure κ → IsHaarMeasure μ →
    μ (Kv : Set Gv) = 1 →
      ∀ s : ℂ, (∀ i, ‖(α i : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1) →
        Integrable (sphericalZetaIntegrand v α κ s) μ ∧
          sphericalZeta v α κ μ s = ((inducingSatakeParameter α).eulerDen v s)⁻¹

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
