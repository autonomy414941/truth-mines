module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Riesz–Thorin and Marcinkiewicz Operator Interpolation

Public definitions and claim statements for the two foundational interpolation theorems on `L^p`
spaces over arbitrary measure spaces:
- **Riesz–Thorin Interpolation Theorem** (complex interpolation for linear operators on `L^p`), and
- **Marcinkiewicz Interpolation Theorem** (real interpolation for quasi-sublinear operators of
  weak type `(p₀, p₀)` and `(p₁, p₁)`, covering both `p₁ < ∞` and `p₁ = ∞`).

## Primary literature

- Marcel Riesz (1926), *Sur les maxima des formes bilinéaires et sur les fonctionnelles linéaires*,
  Acta Mathematica 49 (3–4), 465–497 (`https://doi.org/10.1007/BF02564121`).
- G. O. Thorin (1939), *An extension of a convexity theorem due to M. Riesz*, Kungliga
  Fysiografiska Sällskapets i Lund Förhandlingar 8 (14).
- Józef Marcinkiewicz (1939), *Sur l'interpolation d'opérations*, Comptes Rendus Hebdomadaires des
  Séances de l'Académie des Sciences de Paris 208, 1272–1273.
- Antoni Zygmund (1956), *On a theorem of Marcinkiewicz concerning interpolation of operations*,
  Journal de Mathématiques Pures et Appliquées (9) 35, 223–248.
- Gerald B. Folland (1999), *Real Analysis: Modern Techniques and Their Applications* (2nd ed.,
  Wiley), Section 6.5, Theorems 6.27 and 6.28.

## Mathlib comparison and edge-case conventions

- Mathlib provides Hadamard's three-lines theorem (`Mathlib.Analysis.Complex.Hadamard`), the
  layer-cake formula (`Mathlib.MeasureTheory.Integral.Layercake`), and `L^p` spaces
  (`eLpNorm`, `MemLp`, `Lp`, `SimpleFunc`), but does not contain weak-type operator estimates,
  the Riesz–Thorin interpolation theorem, or the Marcinkiewicz interpolation theorem.
- All measure-theoretic and `L^p` notions (`Measure`, `SimpleFunc`, `eLpNorm`, `MemLp`, `Lp`,
  `ContinuousLinearMap`) are reused directly from Mathlib; only `HasWeakType` (the standard
  Folland/Grafakos weak-type `(p, q)` predicate, including the `q = ∞` endpoint) and the explicit
  layer-cake constant `marcinkiewiczConst` are defined locally.
- Neither theorem requires `[SigmaFinite μ]` or `[SigmaFinite ν]`:
  - In `riesz_thorin_interpolation`, the `q = ∞` endpoint (`q₀ = q₁ = ∞`) is proved pointwise on a
    conull set via a countable dense subset `ℚ ⊂ ℝ` on the strip boundary lines, avoiding any
    `L^1`–`L^∞` duality hypothesis; the `q < ∞` case uses finite-measure truncations inside the
    automatically `σ`-finite support of `T f`.
  - In `riesz_thorin_interpolation`, the simple-function `eLpNorm` bound holds for all
    `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞` (including `p = ∞`), while the unique continuous linear extension
    `Lp ℂ p μ →L[ℂ] Lp ℂ q ν` requires `p ≠ ∞` (where finite-measure-support simple functions are
    dense in `Lp ℂ p μ`).
  - Both theorems handle degenerate constants `M₀ = 0`, `M₁ = 0`, and zero measures `μ = 0` cleanly.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal MeasureTheory

namespace TruthMines.Analysis.OperatorInterpolation

universe u v w₁ w₂

/-- An operator `T : (X → E) → (Y → F)` has **weak type `(p, q)`** with constant `M : ℝ≥0`
(Folland 1999, Section 6.5) if for every `f` with `MemLp f p μ`, `T f` is
`AEStronglyMeasurable` with respect to `ν`, and:
- when `q = ∞`, `eLpNorm (T f) ∞ ν ≤ M * eLpNorm f p μ`;
- when `q ≠ ∞`, for every `t > 0`,
  `ENNReal.ofReal t * (ν {y | ENNReal.ofReal t < ‖T f y‖ₑ}) ^ q.toReal⁻¹ ≤ M * eLpNorm f p μ`. -/
public def HasWeakType {X : Type u} {Y : Type v} {E : Type w₁} {F : Type w₂}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (T : (X → E) → (Y → F)) (p q : ℝ≥0∞) (M : ℝ≥0)
    (μ : Measure X) (ν : Measure Y) : Prop :=
  ∀ f : X → E, MemLp f p μ →
    AEStronglyMeasurable (T f) ν ∧
    if q = ∞ then
      eLpNorm (T f) ∞ ν ≤ M * eLpNorm f p μ
    else
      ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * (ν {y | ENNReal.ofReal t < ‖T f y‖ₑ}) ^ q.toReal⁻¹ ≤
          M * eLpNorm f p μ

/-- Explicit strong-type constant arising from the layer-cake proof of the Marcinkiewicz
interpolation theorem for exponents `1 ≤ p₀ < p < p₁ ≤ ∞` and quasi-sublinearity constant
`K ≥ 1`:
`2 * K * (p / (p - p₀) + p / (p₁ - p)) ^ (1 / p)` when `p₁ < ∞`, and
`2 * K * (p / (p - p₀)) ^ (1 / p)` when `p₁ = ∞`. -/
public noncomputable def marcinkiewiczConst (p₀ p₁ p : ℝ≥0∞) (K : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal
    (2 * (K : ℝ) *
      (p.toReal / (p.toReal - p₀.toReal) +
        if p₁ = ∞ then 0 else p.toReal / (p₁.toReal - p.toReal)) ^ p.toReal⁻¹)

namespace Claim

/-- **Riesz–Thorin Interpolation Theorem** (Riesz 1926; Thorin 1939; Folland 1999, Section 6.5,
Theorem 6.27):
for arbitrary measure spaces `(X, μ)` and `(Y, ν)`, exponents `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`,
`θ ∈ (0, 1)` with `p⁻¹ = (1 - θ) p₀⁻¹ + θ p₁⁻¹` and `q⁻¹ = (1 - θ) q₀⁻¹ + θ q₁⁻¹`, and any
`ℂ`-linear operator `T` on finite-measure-support simple functions `SimpleFunc X ℂ` bounded from
`L^{p₀}(μ)` to `L^{q₀}(ν)` with constant `M₀` and from `L^{p₁}(μ)` to `L^{q₁}(ν)` with constant
`M₁`:
1. `eLpNorm (T f) q ν ≤ M₀^(1 - θ) * M₁^θ * eLpNorm f p μ` for every finite-measure-support simple
   function `f : SimpleFunc X ℂ`, and
2. whenever `p ≠ ∞`, `T` extends uniquely to a bounded `ℂ`-linear operator
   `T_ext : Lp ℂ p μ →L[ℂ] Lp ℂ q ν` with operator norm `‖T_ext‖ ≤ M₀^(1 - θ) * M₁^θ` agreeing
   `ν`-almost everywhere with `T` on simple functions in `Lp ℂ p μ`. -/
public def riesz_thorin_interpolation : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ q₀ q₁ p q : ℝ≥0∞} {θ : ℝ} {M₀ M₁ : ℝ≥0}
    (_hp₀ : 1 ≤ p₀) (_hp₁ : 1 ≤ p₁) (_hq₀ : 1 ≤ q₀) (_hq₁ : 1 ≤ q₁)
    (_hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
    (_hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (_hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (T : (SimpleFunc X ℂ) → (Y → ℂ))
    (_hT_meas : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ → AEStronglyMeasurable (T f) ν)
    (_hT_add : ∀ f g : SimpleFunc X ℂ, μ (Function.support f) < ∞ → μ (Function.support g) < ∞ →
      T (f + g) =ᵐ[ν] T f + T g)
    (_hT_smul : ∀ (c : ℂ) (f : SimpleFunc X ℂ), μ (Function.support f) < ∞ →
      T (c • f) =ᵐ[ν] c • T f)
    (_hT₀ : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (_hT₁ : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ),
    (∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) q ν ≤
        ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) * eLpNorm f p μ) ∧
    (∀ (_hp_top : p ≠ ∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      ∃! T_ext : Lp ℂ p μ →L[ℂ] Lp ℂ q ν,
        ‖T_ext‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ ∧
        ∀ (f : SimpleFunc X ℂ) (hf : MemLp f p μ),
          (T_ext (hf.toLp f) : Y → ℂ) =ᵐ[ν] T f)

/-- **Marcinkiewicz Interpolation Theorem** (Marcinkiewicz 1939; Zygmund 1956; Folland 1999,
Section 6.5, Theorem 6.28):
for arbitrary measure spaces `(X, μ)` and `(Y, ν)`, exponents `1 ≤ p₀ < p₁ ≤ ∞`, `θ ∈ (0, 1)`
with `p⁻¹ = (1 - θ) p₀⁻¹ + θ p₁⁻¹`, and any quasi-sublinear operator `T : (X → E) → (Y → F)`
with constant `K ≥ 1` of weak type `(p₀, p₀)` with constant `M₀` and weak type `(p₁, p₁)` with
constant `M₁`, `T` is of strong type `(p, p)` with explicit bound
`eLpNorm (T f) p ν ≤ marcinkiewiczConst p₀ p₁ p K * M₀^(1 - θ) * M₁^θ * eLpNorm f p μ`
for every `f` with `MemLp f p μ`. -/
public def marcinkiewicz_interpolation : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w₁} {F : Type w₂}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} {K M₀ M₁ : ℝ≥0}
    (_hp₀ : 1 ≤ p₀) (_hp₀₁ : p₀ < p₁)
    (_hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
    (_hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (_hK : 1 ≤ K)
    (T : (X → E) → (Y → F))
    (_hT_meas : ∀ f : X → E, MemLp f p μ → AEStronglyMeasurable (T f) ν)
    (_hT_sub : ∀ f g : X → E, MemLp f p₀ μ → MemLp g p₁ μ →
      ∀ᵐ y ∂ν, ‖T (f + g) y‖ₑ ≤ K * (‖T f y‖ₑ + ‖T g y‖ₑ))
    (_hT₀ : HasWeakType T p₀ p₀ M₀ μ ν)
    (_hT₁ : HasWeakType T p₁ p₁ M₁ μ ν),
    ∀ f : X → E, MemLp f p μ →
      eLpNorm (T f) p ν ≤
        marcinkiewiczConst p₀ p₁ p K *
          ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) * eLpNorm f p μ

end Claim

end TruthMines.Analysis.OperatorInterpolation
