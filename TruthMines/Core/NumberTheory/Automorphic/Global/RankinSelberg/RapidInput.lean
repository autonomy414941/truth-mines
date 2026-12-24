/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.QuotientHeight

/-! # Height-moment inputs to the actual Petersson integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory NumberField
open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Square moments of functions on the existing automorphic norm-one quotient with all specified
height-square moments. This is additional analytic data, not a property inferred from L². -/
def HasQuotientHeightMoments (μ : Measure (normOneGL n K))
    (φ : AdelicGL n K → ℂ) : Prop :=
  ∀ N : ℕ, IntegrableOn (fun g : normOneGL n K => ‖φ g.val‖ ^ 2 * (quotientGLHeight g.val)^N)
    (exactDomain (rationalNormOneGL n K).range) μ

/-- The integral argument needs continuity only on norm one and rational left invariance.
Genuine cuspidal inputs can be injected without postulating any pairing identity. -/
structure GlobalRapidInput (μ : Measure (normOneGL n K)) where
  toFun : AdelicGL n K → ℂ
  continuous_on_norm_one : Continuous (fun g : normOneGL n K => toFun g.val)
  automorphic_left : ∀ (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K),
    toFun (rationalGL n K γ * g) = toFun g
  height_moments : HasQuotientHeightMoments μ toFun

/-- Inject a true Petersson cusp form with its height moments into the pairing integral. -/
def GlobalRapidInput.ofCusp (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (φ : squareIntegrableCusp μ)
    (hm : HasQuotientHeightMoments μ φ.val.val) : GlobalRapidInput μ where
  toFun := φ.val.val
  continuous_on_norm_one := φ.val.property.continuous.comp continuous_subtype_val
  automorphic_left := φ.val.property.left_invariant
  height_moments := hm

end TruthMines.Core.NumberTheory.Automorphic.Global
