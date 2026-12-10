module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Bourgain–Clozel–Kahane Positive Sign Uncertainty Principle in Two Dimensions

This module formalizes the two-dimensional positive sign uncertainty constant `A₊(2)` of
Bourgain, Clozel, and Kahane (*Ann. Inst. Fourier* 60 (2010), 1215–1232) and Cohn and Gonçalves
(*Invent. Math.* 217 (2019), 799–831), together with:

1. The genuine planar Lebesgue Fourier integral
   `planarFourier f ξ = ∫ x : Fin 2 → ℝ, exp (-2π i ⟨x, ξ⟩) f(x) dx`.
2. The admissible function class `AdmissiblePlus` of nonzero continuous integrable real-valued
   functions `f : ℝ² → ℝ` with real-valued integrable Fourier transform, `f(0) ≤ 0`,
   `f̂(0) ≤ 0`, and eventual nonnegativity of both `f` and `f̂` outside a compact ball.
   (Continuity prevents null-set point modifications at the origin that would leave `f̂`
   unchanged while collapsing the last-sign-change radius to `0`.)
3. The last-sign-change radius `lastSignChangeRadius` and the infimum definition
   `planarSignUncertaintyPlus = A₊(2)`.
4. The self-Fourier witness transfer theorem `planarSignUncertaintyPlus_le_of_selfFourier`:
   any nonzero continuous integrable self-Fourier function `f` (`f̂ = f`) with `f(0) ≤ 0` and
   `f(x) ≥ 0` for all `‖x‖₂ ≥ R` (`R ≥ 0`) certifies `A₊(2) ≤ R`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.PlanarSignUncertainty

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

theorem planarNormSq_nonneg (x : Plane) : 0 ≤ planarNormSq x := by
  unfold planarNormSq
  positivity

theorem planarNorm_nonneg (x : Plane) : 0 ≤ planarNorm x :=
  Real.sqrt_nonneg _

@[simp]
theorem planarNormSq_zero : planarNormSq (0 : Plane) = 0 := by
  simp [planarNormSq]

@[simp]
theorem planarNorm_zero : planarNorm (0 : Plane) = 0 := by
  simp [planarNorm]

theorem sq_le_planarNormSq_of_le_planarNorm {R : ℝ} {x : Plane}
    (hR : 0 ≤ R) (hx : R ≤ planarNorm x) :
    R ^ 2 ≤ planarNormSq x := by
  have hsq : R ^ 2 ≤ (planarNorm x) ^ 2 := by
    nlinarith [planarNorm_nonneg x]
  simpa [planarNorm, Real.sq_sqrt (planarNormSq_nonneg x)] using hsq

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

theorem lastSignChangeRadius_le {g : Plane → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hg : EventuallyNonnegOutside g R) :
    lastSignChangeRadius g ≤ R := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨hr, -⟩
    exact hr
  · exact ⟨hR, hg⟩

theorem lastSignChangeRadius_nonneg {g : Plane → ℝ} :
    0 ≤ lastSignChangeRadius g := by
  apply Real.sInf_nonneg
  rintro r ⟨hr, -⟩
  exact hr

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

theorem planarSignUncertaintyPlus_nonneg : 0 ≤ planarSignUncertaintyPlus := by
  apply Real.sInf_nonneg
  rintro v ⟨_, _, rfl⟩
  exact Real.sqrt_nonneg _

/-- **Self-Fourier Witness Upper-Bound Transfer Theorem**:
If `f : ℝ² → ℝ` is continuous, integrable, nonzero, satisfies `f̂(ξ) = f(ξ)` for all `ξ ∈ ℝ²`,
`f(0) ≤ 0`, and `f(x) ≥ 0` whenever `‖x‖₂ ≥ R` (with `R ≥ 0`), then `f ∈ AdmissiblePlus` and
`A₊(2) ≤ R`. -/
theorem planarSignUncertaintyPlus_le_of_selfFourier
    {f : Plane → ℝ} {R : ℝ}
    (hR : 0 ≤ R)
    (hcont : Continuous f)
    (hint : Integrable f)
    (hnz : ∃ x : Plane, f x ≠ 0)
    (heig : ∀ ξ : Plane, planarFourier f ξ = (f ξ : ℂ))
    (h0 : f 0 ≤ 0)
    (hpos : EventuallyNonnegOutside f R) :
    planarSignUncertaintyPlus ≤ R := by
  have hre : planarFourierRe f = f := by
    funext ξ
    simp [planarFourierRe, heig ξ]
  have hadm : AdmissiblePlus f := {
    continuous_f := hcont
    integrable_f := hint
    integrable_fourier := by
      have hfeq : planarFourier f = fun ξ => Complex.ofRealCLM (f ξ) := funext heig
      rw [hfeq]
      exact Complex.ofRealCLM.integrable_comp hint
    fourier_real := fun ξ => by simp [heig ξ]
    nonzero := hnz
    origin_nonpos := h0
    fourier_origin_nonpos := by simpa [hre] using h0
    eventually_nonneg := ⟨R, hR, hpos⟩
    fourier_eventually_nonneg := ⟨R, hR, by simpa [hre] using hpos⟩
  }
  have hrad_le : lastSignChangeRadius f ≤ R := lastSignChangeRadius_le hR hpos
  have hrad_nn : 0 ≤ lastSignChangeRadius f := lastSignChangeRadius_nonneg
  have hv_le :
      Real.sqrt (lastSignChangeRadius f * lastSignChangeRadius (planarFourierRe f)) ≤ R := by
    rw [hre, ← sq, Real.sqrt_sq hrad_nn]
    exact hrad_le
  refine le_trans ?_ hv_le
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨_, _, rfl⟩
    exact Real.sqrt_nonneg _
  · exact ⟨f, hadm, rfl⟩

end TruthMines.PlanarSignUncertainty
