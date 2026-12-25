module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions and Claim for Planar Positive Sign Uncertainty

Defines the two-dimensional positive sign uncertainty constant `A₊(2)` of Bourgain, Clozel, and
Kahane (*Ann. Inst. Fourier* 60 (2010), 1215–1232) and Cohn and Gonçalves
(*Invent. Math.* 217 (2019), 799–831), together with the upper-bound claim
`A₊(2) ≤ 3021 / 4000 = 0.75525`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PlanarSignUncertainty

open MeasureTheory

/-- The Euclidean plane `ℝ²`, represented as `Fin 2 → ℝ` so that `MeasureTheory.volume` is directly
the two-dimensional Lebesgue product Haar measure. -/
abbrev Plane : Type := Fin 2 → ℝ

/-- Standard Euclidean inner product on `ℝ²`. -/
def planarInner (x y : Plane) : ℝ :=
  x 0 * y 0 + x 1 * y 1

/-- Squared Euclidean norm `‖x‖₂² = x₀² + x₁²` on `ℝ²`. -/
def planarNormSq (x : Plane) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2

/-- Standard Euclidean norm `‖x‖₂ = √(x₀² + x₁²)` on `ℝ²`. -/
noncomputable def planarNorm (x : Plane) : ℝ :=
  Real.sqrt (planarNormSq x)

/-- Unitary two-dimensional Fourier transform `f̂(ξ) = ∫_{ℝ²} e^{-2π i ⟨x, ξ⟩} f(x) dx`
with respect to two-dimensional Lebesgue measure. -/
noncomputable def planarFourier (f : Plane → ℝ) (ξ : Plane) : ℂ :=
  ∫ x : Plane,
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (planarInner x ξ : ℂ))) * (f x : ℂ)

/-- Real part of the unitary two-dimensional Fourier transform. -/
noncomputable def planarFourierRe (f : Plane → ℝ) (ξ : Plane) : ℝ :=
  (planarFourier f ξ).re

/-- A function `g : ℝ² → ℝ` is nonnegative outside the open Euclidean ball of radius `r`. -/
def EventuallyNonnegOutside (g : Plane → ℝ) (r : ℝ) : Prop :=
  ∀ x : Plane, r ≤ planarNorm x → 0 ≤ g x

/-- The last-sign-change radius `r(g) = inf {r ≥ 0 : ∀ x, ‖x‖₂ ≥ r → g(x) ≥ 0}`. -/
noncomputable def lastSignChangeRadius (g : Plane → ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ EventuallyNonnegOutside g r}

/-- The Bourgain–Clozel–Kahane positive-sign admissible class `𝒜₊(2) \ {0}` on `ℝ²`:
nonzero continuous real-valued `L¹(ℝ²)` functions `f` whose Fourier transform `f̂` is integrable
and real-valued, satisfying `f(0) ≤ 0`, `f̂(0) ≤ 0`, and eventual nonnegativity of both `f` and
`f̂` outside some Euclidean ball. -/
structure AdmissiblePlus (f : Plane → ℝ) : Prop where
  continuous_f : Continuous f
  integrable_f : Integrable f
  integrable_fourier : Integrable (planarFourier f)
  fourier_real : ∀ ξ : Plane, (planarFourier f ξ).im = 0
  nonzero : ∃ x : Plane, f x ≠ 0
  origin_nonpos : f 0 ≤ 0
  fourier_origin_nonpos : planarFourierRe f 0 ≤ 0
  eventually_nonneg : ∃ r : ℝ, 0 ≤ r ∧ EventuallyNonnegOutside f r
  fourier_eventually_nonneg : ∃ r : ℝ, 0 ≤ r ∧ EventuallyNonnegOutside (planarFourierRe f) r

/-- The two-dimensional Bourgain–Clozel–Kahane positive sign uncertainty constant
`A₊(2) = inf_{f ∈ 𝒜₊(2) \ {0}} √(r(f) · r(f̂))`. -/
noncomputable def planarSignUncertaintyPlus : ℝ :=
  sInf {v : ℝ | ∃ f : Plane → ℝ, AdmissiblePlus f ∧
    v = Real.sqrt (lastSignChangeRadius f * lastSignChangeRadius (planarFourierRe f))}

/-- The two-dimensional positive sign uncertainty constant is at most `0.75525`. -/
def PlanarSignUncertaintyUpperBound : Prop :=
  planarSignUncertaintyPlus ≤ (3021 / 4000 : ℝ)

/-! ## Claims -/

/-- Upper bound `A₊(2) ≤ 3021 / 4000 = 0.75525`. -/
def Claim.planarSignUncertaintyUpperBound_proved : Prop :=
  PlanarSignUncertaintyUpperBound

end TruthMines.Results.PlanarSignUncertainty
