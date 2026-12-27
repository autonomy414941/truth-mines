module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.ConformalRectangleVirasoro
public import TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterErnstReduction
public import TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitterErnst
public import TruthMines.Core.Geometry.Lorentzian.Ernst.PetrovDeSitterMagicSquare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Transparent Geometric, Wirtinger, Frame-Defect, Four-Current, and Area-Metric Definitions

Vocabulary submodule for `TruthMines.Results.KerrDeSitterUniqueness.Statement`.
All declarations are public, transparent (`@[expose]`), non-proxy definitions built
directly over `TruthMines.Core.Geometry.Lorentzian.Ernst` and Mathlib, with zero
`opaque` declarations and zero helper theorems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Matrix Set
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitter
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Orbit Rectangle, Shrunk Boundary Flux, and Routhian First-Variation Definitions -/

/-- Closed orbit rectangle `[a₁, b₁] × [a₂, b₂]` in `OrbitPlane = ℝ × ℝ`. -/
def orbitRect (a₁ b₁ a₂ b₂ : ℝ) : Set OrbitPlane :=
  Icc a₁ b₁ ×ˢ Icc a₂ b₂

/-- Anisotropic flat conformal metric weights `(μ⁻², 1)` on `OrbitPlane`. -/
def conformalWeights (μ : ℝ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun _ => μ⁻¹ ^ 2
  | 1 => fun _ => 1

/-- Boundary normal flux integral of a 2D weighted vector field `(w 0 * F 0, w 1 * F 1)`
around the shrunk compact subrectangle `[a₁ + δ, b₁ - δ] × [a₂ + δ, b₂ - δ]`. -/
def shrunkRectBoundaryFlux
    (a₁ b₁ a₂ b₂ : ℝ) (w F : Fin 2 → OrbitPlane → ℝ) (δ : ℝ) : ℝ :=
  (∫ y in (a₂ + δ)..(b₂ - δ),
    (w 0 (b₁ - δ, y) * F 0 (b₁ - δ, y) - w 0 (a₁ + δ, y) * F 0 (a₁ + δ, y))) +
  (∫ x in (a₁ + δ)..(b₁ - δ),
    (w 1 (x, b₂ - δ) * F 1 (x, b₂ - δ) - w 1 (x, a₂ + δ) * F 1 (x, a₂ + δ)))

/-- Gradient vector field `i ↦ directional (directions i) σ` of the Mazur trace deviation `σ`. -/
def mazurDeviationGrad (X₁ Y₁ X₂ Y₂ : OrbitPlane → ℝ) (i : Fin 2) (p : OrbitPlane) : ℝ :=
  directional (directions i) (deviation X₁ Y₁ X₂ Y₂) p

/-- `log`-free Routhian first-variation flux vector field
`J₁ = 2 (U₁ V₁) ∇(δk) - 2 (δk) ∇(U₁ V₁) + 2 U₁ u̇₀ ∇V₁ + (U₁ / V₁³) Ẏ₀ ∇Y₁`
comparing two stationary axisymmetric solutions on `(D, γ_μ)`. -/
def routhianVariationFlux
    (U₁ V₁ Y₁ dk du₀ dY₀ : OrbitPlane → ℝ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun p =>
      2 * (U₁ p * V₁ p) * dxConformal dk p -
        2 * dk p * dxConformal (fun q => U₁ q * V₁ q) p +
        2 * U₁ p * du₀ p * dxConformal V₁ p +
        (U₁ p / (V₁ p) ^ 3) * dY₀ p * dxConformal Y₁ p
  | 1 => fun p =>
      2 * (U₁ p * V₁ p) * dyConformal dk p -
        2 * dk p * dyConformal (fun q => U₁ q * V₁ q) p +
        2 * U₁ p * du₀ p * dyConformal V₁ p +
        (U₁ p / (V₁ p) ^ 3) * dY₀ p * dyConformal Y₁ p

/-- `log`-free Routhian first-variation residual `F'(0)` (`u₁ = 2 ln V₁`, `k = a + ln V`):
`2 Δ_μ(δk) + 2 Λ e^{2 a₁} (2 δk - u̇₀) + (2 / V₁) ⟨∇V₁, ∇u̇₀⟩_μ - (u̇₀ / V₁⁴) |∇Y₁|_μ² + V₁⁻⁴ ⟨∇Y₁, ∇Ẏ₀⟩_μ`. -/
def routhianFirstVarResidual
    (μ Λ : ℝ) (V₁ a₁ Y₁ dk du₀ dY₀ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  2 * conformalLaplacian μ dk p +
    2 * Λ * Real.exp (2 * a₁ p) * (2 * dk p - du₀ p) +
    (2 / V₁ p) * conformalDot μ V₁ du₀ p -
    (du₀ p / (V₁ p) ^ 4) * conformalDot μ Y₁ Y₁ p +
    (1 / (V₁ p) ^ 4) * conformalDot μ Y₁ dY₀ p

/-! ### 2. Complex Wirtinger Operators, Coulomb-Gauge Frame Defects, and Four-Current Definitions -/

/-- Complex holomorphic Wirtinger operator
`∂_μ F = (1 / 2) (μ⁻¹ ∂_x F - i ∂_y F)` in isothermal coordinates `z = μ x + i y`. -/
def dzConformal (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) : ℂ :=
  (1 / 2 : ℂ) *
    ((μ⁻¹ : ℂ) *
        ((dxConformal (fun q => (F q).re) p : ℂ) +
          Complex.I * (dxConformal (fun q => (F q).im) p : ℂ)) -
      Complex.I *
        ((dyConformal (fun q => (F q).re) p : ℂ) +
          Complex.I * (dyConformal (fun q => (F q).im) p : ℂ)))

/-- Complex antiholomorphic Cauchy–Riemann operator
`∂̄_μ F = (1 / 2) (μ⁻¹ ∂_x F + i ∂_y F)` in isothermal coordinates `z = μ x + i y`. -/
def dbarConformal (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) : ℂ :=
  (1 / 2 : ℂ) *
    ((μ⁻¹ : ℂ) *
        ((dxConformal (fun q => (F q).re) p : ℂ) +
          Complex.I * (dxConformal (fun q => (F q).im) p : ℂ)) +
      Complex.I *
        ((dyConformal (fun q => (F q).re) p : ℂ) +
          Complex.I * (dyConformal (fun q => (F q).im) p : ℂ)))

/-- Weights `((1/2) μ⁻¹, -(1/2))` realizing `(dbarConformal μ F p).re` as a 2D weighted divergence. -/
def dbarRealFluxWeights (μ : ℝ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun _ => (1 / 2 : ℝ) * μ⁻¹
  | 1 => fun _ => -(1 / 2 : ℝ)

/-- Real 2-vector `(Re F, Im F)` associated with a complex field `F` on `OrbitPlane`. -/
def complexReImVec (F : OrbitPlane → ℂ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun p => (F p).re
  | 1 => fun p => (F p).im

/-- Real 2D flux vector realizing `Re(∂̄_μ J₁ + ∂_μ J₂)` as `weightedDivergence directions (dbarRealFluxWeights μ)`:
note `Re(∂_μ J₂) = Re(∂̄_μ (conj J₂))`, so `Re(∂̄_μ J₁ + ∂_μ J₂) = Re(∂̄_μ (J₁ + conj J₂))`. -/
def fourCurrentCombinedVec (J₁ J₂ : OrbitPlane → ℂ) : Fin 2 → OrbitPlane → ℝ :=
  complexReImVec (fun p => J₁ p + starRingEnd ℂ (J₂ p))

/-- `log`-free Wirtinger area-density gradient `L = ∂_μ ln(U V) = ∂_μ U / U + ∂_μ V / V`. -/
def wirtingerAreaGrad (μ : ℝ) (U V : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  dzConformal μ (fun q => (U q : ℂ)) p / (U p : ℂ) +
    dzConformal μ (fun q => (V q : ℂ)) p / (V p : ℂ)

/-- `log`-free Wirtinger ratio gradient `S_z = ∂_μ ln(V / U) = ∂_μ V / V - ∂_μ U / U`. -/
def wirtingerRatioGrad (μ : ℝ) (U V : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  dzConformal μ (fun q => (V q : ℂ)) p / (V p : ℂ) -
    dzConformal μ (fun q => (U q : ℂ)) p / (U p : ℂ)

/-- Wirtinger twist 1-form component `j_z = V⁻² ∂_μ Y`. -/
def wirtingerTwist (μ : ℝ) (V Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  dzConformal μ (fun q => (Y q : ℂ)) p / ((V p : ℂ) ^ 2)

/-- Positive cosmological Wirtinger weight `n² = ‖L‖² + (Λ / 3) e^{2a} = (1 / 3) e^{2a} W_L`. -/
def wirtingerCosmoWeightSq (μ Λ : ℝ) (U V a : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  Complex.normSq (wirtingerAreaGrad μ U V p) + (Λ / 3) * Real.exp (2 * a p)

/-- Coulomb-gauge complex boost connection `β = i j_z + ∂_μ λ`. -/
def coulombBoostDrift (μ : ℝ) (V Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  Complex.I * wirtingerTwist μ V Y p + dzConformal μ (fun q => (lam q : ℂ)) p

/-- Coulomb-boosted chiral shear `A = e^{-λ} (S_z + i j_z)`. -/
def coulombShearA (μ : ℝ) (U V Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  (Real.exp (-lam p) : ℂ) * (wirtingerRatioGrad μ U V p + Complex.I * wirtingerTwist μ V Y p)

/-- Coulomb-boosted chiral shear `C = e^{λ} (conj S_z + i conj j_z)`. -/
def coulombShearC (μ : ℝ) (U V Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  (Real.exp (lam p) : ℂ) *
    (starRingEnd ℂ (wirtingerRatioGrad μ U V p) +
      Complex.I * starRingEnd ℂ (wirtingerTwist μ V Y p))

/-- Self-dual Weyl scalar `E = e^{-2a} (n² - (S_z + i j_z)(conj S_z + i conj j_z))` (`(B5)`). -/
def wirtingerSelfDualWeyl (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  (Real.exp (-(2 * a p)) : ℂ) *
    ((wirtingerCosmoWeightSq μ Λ U V a p : ℂ) -
      (wirtingerRatioGrad μ U V p + Complex.I * wirtingerTwist μ V Y p) *
        (starRingEnd ℂ (wirtingerRatioGrad μ U V p) +
          Complex.I * starRingEnd ℂ (wirtingerTwist μ V Y p)))

/-- `Ω`-shifted complex energy flux
`F_Ω = √ρ (e^λ conj(T₁) ∂_μ T₁ + e^{-λ} T₂ ∂_μ(conj T₂) + Ω conj(T₁) T₂)`. -/
def frameDefectFluxOmega
    (μ : ℝ) (ρ lam : OrbitPlane → ℝ) (T₁ T₂ Ω : OrbitPlane → ℂ) (p : OrbitPlane) : ℂ :=
  (Real.sqrt (ρ p) : ℂ) *
    ((Real.exp (lam p) : ℂ) * starRingEnd ℂ (T₁ p) * dzConformal μ T₁ p +
      (Real.exp (-lam p) : ℂ) * T₂ p * dzConformal μ (fun q => starRingEnd ℂ (T₂ q)) p +
      Ω p * starRingEnd ℂ (T₁ p) * T₂ p)

/-- `(1, 1)` entry of the `λ`-free `Ω`-shifted Hermitian coercivity matrix `K(Ω)`. -/
def frameDefectHermitianK11 (n2 : ℝ) (Sz jz Ω : ℂ) : ℝ :=
  (3 / 2) * n2 - (1 / 4) * Complex.normSq jz -
    (1 / 4) * Complex.normSq ((1 / 2 : ℂ) * (Sz + Complex.I * jz) + Ω)

/-- `(2, 2)` entry of the `λ`-free `Ω`-shifted Hermitian coercivity matrix `K(Ω)`. -/
def frameDefectHermitianK22 (n2 : ℝ) (Sz jz Ω : ℂ) : ℝ :=
  (3 / 2) * n2 - (1 / 4) * Complex.normSq jz -
    (1 / 4) *
      Complex.normSq
        ((1 / 2 : ℂ) * (starRingEnd ℂ Sz + Complex.I * starRingEnd ℂ jz) + starRingEnd ℂ Ω)

/-- `(1, 2)` off-diagonal entry of the `λ`-free `Ω`-shifted Hermitian coercivity matrix `K(Ω)`. -/
def frameDefectHermitianK12 (L Sz jz Ω dbarΩ : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (L * starRingEnd ℂ Sz + dbarΩ + (1 / 2 : ℂ) * starRingEnd ℂ L * Ω) -
    (1 / 4 : ℂ) * (Complex.normSq jz : ℂ)

/-- Theorem 10 Four-Current `∂̄_μ`-branch
`J₁ = √ρ (lam₁ (∂_μ T₁) conj(T₁) - T₂ conj(T₁) (μ_c A + ν_c conj(C)))`. -/
def fourCurrentFluxDbar
    (μ lam₁ μc νc : ℝ) (ρ : OrbitPlane → ℝ) (A C T₁ T₂ : OrbitPlane → ℂ) (p : OrbitPlane) : ℂ :=
  (Real.sqrt (ρ p) : ℂ) *
    ((lam₁ : ℂ) * dzConformal μ T₁ p * starRingEnd ℂ (T₁ p) -
      T₂ p * starRingEnd ℂ (T₁ p) * ((μc : ℂ) * A p + (νc : ℂ) * starRingEnd ℂ (C p)))

/-- Theorem 10 Four-Current `∂_μ`-branch `J₂ = lam₂ √ρ (∂̄_μ T₂) conj(T₂)`. -/
def fourCurrentFluxDz
    (μ lam₂ : ℝ) (ρ : OrbitPlane → ℝ) (T₂ : OrbitPlane → ℂ) (p : OrbitPlane) : ℂ :=
  (lam₂ : ℂ) * (Real.sqrt (ρ p) : ℂ) * dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p)

/-- `(1, 1)` entry `K₁₁` of the Theorem 10 Four-Current Hermitian form `(lam₁, lam₂, μ_c, ν_c)`. -/
def fourCurrentK11 (lam₁ lam₂ μc νc n2 : ℝ) (A C beta : ℂ) : ℝ :=
  (3 / 2) * lam₁ * n2 - (lam₁ / 4) * Complex.normSq beta -
    Complex.normSq (((lam₁ / 2 - μc : ℝ) : ℂ) * A - (νc : ℂ) * starRingEnd ℂ C) / (4 * lam₂)

/-- `(2, 2)` entry `K₂₂` of the Theorem 10 Four-Current Hermitian form `(lam₁, lam₂, μ_c, ν_c)`. -/
def fourCurrentK22 (lam₁ lam₂ μc νc n2 : ℝ) (A C beta : ℂ) : ℝ :=
  (3 / 2) * lam₂ * n2 - (lam₂ / 4) * Complex.normSq beta -
    Complex.normSq (((lam₂ / 2 - νc : ℝ) : ℂ) * C - (μc : ℂ) * starRingEnd ℂ A) / (4 * lam₁)

/-- Off-diagonal coupling `κ` of `Re(κ T₂ conj(T₁))` in Theorem 10 (`|κ|² < 4 K₁₁ K₂₂` criterion). -/
def fourCurrentKappa (lam₁ lam₂ μc νc : ℝ) (L A C beta : ℂ) : ℂ :=
  (1 / 2 : ℂ) * L *
      (((lam₁ + μc : ℝ) : ℂ) * starRingEnd ℂ A + ((lam₂ + νc : ℝ) : ℂ) * C) +
    starRingEnd ℂ beta *
      (((lam₂ / 4 - νc : ℝ) : ℂ) * starRingEnd ℂ C -
        ((lam₁ / 4 - μc : ℝ) : ℂ) * A)

/-- Closed-form trigonometric hyperbolic supersolution density
`Λ_trig(x, y) = 1 / (4 μ² sin² x) + 1 / (4 sin² y)` on `(0, π)²` (Theorem 17). -/
def trigHyperbolicDensity (μ : ℝ) (p : OrbitPlane) : ℝ :=
  1 / (4 * μ ^ 2 * (Real.sin p.1) ^ 2) + 1 / (4 * (Real.sin p.2) ^ 2)

/-- Coulomb boost gauge PDE residual
`Δ_μ λ - 2 μ⁻¹ ((∂_x V / V)(∂_y Y / V²) - (∂_y V / V)(∂_x Y / V²))`. -/
def coulombGaugeEq (μ : ℝ) (V Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ lam p -
    2 * μ⁻¹ *
      ((dxConformal V p / V p) * (dyConformal Y p / (V p) ^ 2) -
        (dyConformal V p / V p) * (dxConformal Y p / (V p) ^ 2))

/-- Concrete Einstein-derived first Coulomb-gauge frame defect
`T₁ = 2 ∂̄_μ a + conj(β) - conj(L) - A`. -/
def coulombFrameDefectT1 (μ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  2 * dbarConformal μ (fun q => (a q : ℂ)) p +
    starRingEnd ℂ (coulombBoostDrift μ V Y lam p) -
    starRingEnd ℂ (wirtingerAreaGrad μ U V p) -
    coulombShearA μ U V Y lam p

/-- Concrete Einstein-derived second Coulomb-gauge frame defect
`T₂ = 2 ∂_μ a - β - L - C`. -/
def coulombFrameDefectT2 (μ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  2 * dzConformal μ (fun q => (a q : ℂ)) p -
    coulombBoostDrift μ V Y lam p -
    wirtingerAreaGrad μ U V p -
    coulombShearC μ U V Y lam p

/-- Concrete Einstein-derived positive-chirality self-dual Weyl off-diagonal scalar
`N₊ = -(2 / 3) e^{-2a} (∂_μ A - (2 ∂_μ a - β - L) A)`. -/
def coulombWeylNp (μ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  -(2 / 3 : ℂ) * (Real.exp (-(2 * a p)) : ℂ) *
    (dzConformal μ (coulombShearA μ U V Y lam) p -
      (2 * dzConformal μ (fun q => (a q : ℂ)) p -
        coulombBoostDrift μ V Y lam p -
        wirtingerAreaGrad μ U V p) * coulombShearA μ U V Y lam p)

/-- Concrete Einstein-derived negative-chirality self-dual Weyl off-diagonal scalar
`N₋ = -(2 / 3) e^{-2a} (∂̄_μ C - (2 ∂̄_μ a + conj(β) - conj(L)) C)`. -/
def coulombWeylNm (μ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  -(2 / 3 : ℂ) * (Real.exp (-(2 * a p)) : ℂ) *
    (dbarConformal μ (coulombShearC μ U V Y lam) p -
      (2 * dbarConformal μ (fun q => (a q : ℂ)) p +
        starRingEnd ℂ (coulombBoostDrift μ V Y lam p) -
        starRingEnd ℂ (wirtingerAreaGrad μ U V p)) * coulombShearC μ U V Y lam p)

/-- Concrete Einstein-derived positive-chirality Petrov Type-D Weyl defect `M₊ = N₊ + E`. -/
def coulombTypeDDefectMp (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  coulombWeylNp μ U V a Y lam p + wirtingerSelfDualWeyl μ Λ U V a Y p

/-- Concrete Einstein-derived negative-chirality Petrov Type-D Weyl defect `M₋ = N₋ + E`. -/
def coulombTypeDDefectMm (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  coulombWeylNm μ U V a Y lam p + wirtingerSelfDualWeyl μ Λ U V a Y p

/-- Real part of the `ρ³`-weighted self-dual Weyl Bochner flux `ρ³ ∇_μ(Re E)`. -/
def weylBochnerGradRe (ρ : OrbitPlane → ℝ) (E : OrbitPlane → ℂ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun p => (ρ p) ^ 3 * dxConformal (fun q => (E q).re) p
  | 1 => fun p => (ρ p) ^ 3 * dyConformal (fun q => (E q).re) p

/-- Imaginary part of the `ρ³`-weighted self-dual Weyl Bochner flux `ρ³ ∇_μ(Im E)`. -/
def weylBochnerGradIm (ρ : OrbitPlane → ℝ) (E : OrbitPlane → ℂ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun p => (ρ p) ^ 3 * dxConformal (fun q => (E q).im) p
  | 1 => fun p => (ρ p) ^ 3 * dyConformal (fun q => (E q).im) p

/-- Smooth `N = 2` two-horizon stationary axisymmetric Einstein–de Sitter exterior on the
conformal orbit rectangle `[0, π]²` (`g = -U² dt² + V² (dφ - ω dt)² + e^{2a}(μ² dx² + dy²)`),
with non-degenerate horizon/axis factorizations `U = sin x · u₀`, `V = sin y · v₀`,
Dirichlet Coulomb boost gauge `λ = sin x sin y · lam₀`, axis-regularized twist 1-form
`(Y_x / V² = sin x sin y · jx₀, Y_y / V² = sin y · jy₀)`, `ℤ₂ × ℤ₂` horizon/axis reflection
symmetry, and the interior conformal Einstein + Virasoro + Coulomb-gauge PDEs.
Crucially, **neither** `(I)–(II)`, `(L1)–(L4)`, `(B1)–(B2)`, **nor** the Horizon Zeroth Law,
constant axis conical ratio, `E ≠ 0` existence, or shrunk-rectangle boundary-flux vanishing
are assumed here: all of them are derived from these geometric data. -/
def SmoothTwoHorizonConformalEinstein
    (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ) : Prop :=
  μ ≠ 0 ∧ 0 < Λ ∧
  ∃ (Ω : Set OrbitPlane) (u₀ v₀ lam₀ jx₀ jy₀ : OrbitPlane → ℝ),
    IsOpen Ω ∧
    orbitRect 0 Real.pi 0 Real.pi ⊆ Ω ∧
    ContDiffOn ℝ 3 u₀ Ω ∧
    ContDiffOn ℝ 3 v₀ Ω ∧
    ContDiffOn ℝ 3 a Ω ∧
    ContDiffOn ℝ 3 lam₀ Ω ∧
    ContDiffOn ℝ 1 jx₀ Ω ∧
    ContDiffOn ℝ 1 jy₀ Ω ∧
    ContDiffOn ℝ 3 Y (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) ∧
    (∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, 0 < u₀ p) ∧
    (∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, 0 < v₀ p) ∧
    (∀ p ∈ Ω, U p = Real.sin p.1 * u₀ p) ∧
    (∀ p ∈ Ω, V p = Real.sin p.2 * v₀ p) ∧
    (∀ p ∈ Ω, lam p = Real.sin p.1 * Real.sin p.2 * lam₀ p) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      dxConformal Y p / (V p) ^ 2 = Real.sin p.1 * Real.sin p.2 * jx₀ p) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      dyConformal Y p / (V p) ^ 2 = Real.sin p.2 * jy₀ p) ∧
    (∀ y ∈ Icc 0 Real.pi, dxConformal a (0, y) = 0 ∧ dxConformal a (Real.pi, y) = 0) ∧
    (∀ x ∈ Icc 0 Real.pi, dyConformal a (x, 0) = 0 ∧ dyConformal a (x, Real.pi) = 0) ∧
    (∀ y ∈ Icc 0 Real.pi, dxConformal v₀ (0, y) = 0 ∧ dxConformal v₀ (Real.pi, y) = 0) ∧
    (∀ x ∈ Icc 0 Real.pi, dyConformal u₀ (x, 0) = 0 ∧ dyConformal u₀ (x, Real.pi) = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalEqV μ Λ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalEqU μ Λ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalEqY μ U V Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalEqA μ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, virasoroSym μ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, virasoroIm μ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, coulombGaugeEq μ V Y lam p = 0) ∧
    (∀ x ∈ Icc 0 Real.pi,
      v₀ (x, 0) = Real.exp (a (x, 0)) ∧ v₀ (x, Real.pi) = Real.exp (a (x, Real.pi)))

/-! ### 3. Area-Metric `G₃ = V² h₂ + ρ² dθ²`, Bakry–Émery `N = 4` Ricci, and Slow-Rotation Definitions -/

/-- Warped 3D area-metric `ρ`-weighted Laplacian
`Δ_ρ f = V⁻² e^{-2a} (U V)⁻¹ div_μ((U V) ∇f)` on `(M₃, G₃ = V² h₂ + ρ² dθ²)`. -/
def areaMetricRhoLaplacian
    (μ : ℝ) (U V a f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalDiv μ (fun q => U q * V q) f p /
    (U p * (V p) ^ 3 * Real.exp (2 * a p))

/-- Normalized twist scalar `η = (Y - c) / V²` on `(M₃, G₃)` (`(R6)`). -/
def areaMetricNormalizedTwistEta (c : ℝ) (V Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (Y p - c) / (V p) ^ 2

/-- Axis-regular twist quotient `q = (Y - c) / V⁴` (`(R7)`, smooth and bi-even up to polar axes and corners). -/
def areaMetricAxisTwistQuotientQ (c : ℝ) (V Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (Y p - c) / (V p) ^ 4

/-- `(x, x)` component of the covariant 2D Levi-Civita Hessian `Hess_{h₂}(f)` in `h₂ = e^{2a}(μ² dx² + dy²)`. -/
def conformalHessianXX (μ : ℝ) (a f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  dxConformal (dxConformal f) p -
    dxConformal a p * dxConformal f p +
    μ ^ 2 * dyConformal a p * dyConformal f p

/-- `(y, y)` component of the covariant 2D Levi-Civita Hessian `Hess_{h₂}(f)` in `h₂ = e^{2a}(μ² dx² + dy²)`. -/
def conformalHessianYY (μ : ℝ) (a f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  dyConformal (dyConformal f) p +
    μ⁻¹ ^ 2 * dxConformal a p * dxConformal f p -
    dyConformal a p * dyConformal f p

/-- `(x, y)` component of the covariant 2D Levi-Civita Hessian `Hess_{h₂}(f)` in `h₂ = e^{2a}(μ² dx² + dy²)`. -/
def conformalHessianXY (a f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  dxConformal (dyConformal f) p -
    dxConformal a p * dyConformal f p -
    dyConformal a p * dxConformal f p

/-- `(x, x)` component of the Bakry–Émery `N = 4` weighted Ricci tensor
`Ric_σ^{N=4}(h₂) = K_{h₂} h₂ + Hess_{h₂}(σ) - (1/2) dσ ⊗ dσ` (`K_{h₂} e^{2a} = -Δ_μ a`). -/
def bakryEmeryFourRicciXX (μ : ℝ) (a σ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  -(μ ^ 2 * conformalLaplacian μ a p) +
    conformalHessianXX μ a σ p -
    (1 / 2) * (dxConformal σ p) ^ 2

/-- `(y, y)` component of the Bakry–Émery `N = 4` weighted Ricci tensor `Ric_σ^{N=4}(h₂)`. -/
def bakryEmeryFourRicciYY (μ : ℝ) (a σ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  -conformalLaplacian μ a p +
    conformalHessianYY μ a σ p -
    (1 / 2) * (dyConformal σ p) ^ 2

/-- `(x, y)` component of the Bakry–Émery `N = 4` weighted Ricci tensor `Ric_σ^{N=4}(h₂)`. -/
def bakryEmeryFourRicciXY (a σ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalHessianXY a σ p -
    (1 / 2) * (dxConformal σ p * dyConformal σ p)

/-- Komar angular momentum `J = (1 / 8) (Y_axis2 - Y_axis1)` determined by the constant polar-axis twist values. -/
def komarAngularMomentumFromAxisTwist (Y_axis1 Y_axis2 : ℝ) : ℝ :=
  (1 / 8) * (Y_axis2 - Y_axis1)

/-- 2D Killing-horizon area `A(x₀) = 2 π ∫_{a₂}^{b₂} V(x₀, y) e^{a(x₀, y)} dy` in conformal coordinates. -/
def horizonAreaFromConformal (a₂ b₂ x₀ : ℝ) (V a : OrbitPlane → ℝ) : ℝ :=
  2 * Real.pi * ∫ y in a₂..b₂, V (x₀, y) * Real.exp (a (x₀, y))

/-- Explicit non-perturbative slow-rotation threshold
`J₀(Λ, A_b, A_c) = 10⁻²³ Λ³ min(A_b, A_c)⁴` of Theorem 16(b). -/
def slowRotationThresholdJ0 (Λ Ab Ac : ℝ) : ℝ :=
  ((10 : ℝ) ^ 23)⁻¹ * Λ ^ 3 * (min Ab Ac) ^ 4

/-! ### 4. Constructive Boyer–Lindquist Kerr–de Sitter Weyl & Drift Definitions -/

/-- Radial derivative `Δ_r'(r)` of `kdsDeltaR Λ M a (r, u) = (r² + a²)(1 - (Λ/3) r²) - 2 M r`. -/
def kdsDeltaRDeriv (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  2 * p.1 * (1 - (Λ / 3) * p.1 ^ 2) - 2 * (Λ / 3) * p.1 * (p.1 ^ 2 + a ^ 2) - 2 * M

/-- Polar derivative `(b Δ_u)'(u) = -2 u (1 - (Λ/3) a² + 2 (Λ/3) a² u²)` of `(1 - u²)(1 + (Λ/3) a² u²)`. -/
def kdsPolarBDeriv (Λ a : ℝ) (p : OrbitPlane) : ℝ :=
  -(2 * p.2 * (1 - (Λ / 3) * a ^ 2 + 2 * (Λ / 3) * a ^ 2 * p.2 ^ 2))

/-- Squared `h₂`-norm `|∇ ln ρ|_{h₂}²` of `L = d ln √(Δ_r (1 - u²) Δ_u)` on Boyer–Lindquist Kerr–de Sitter. -/
def kdsAreaGradNormSq (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (kdsDeltaR Λ M a p / kdsSigma a p) * (kdsDeltaRDeriv Λ M a p / (2 * kdsDeltaR Λ M a p)) ^ 2 +
  (kdsPolarB p * kdsDeltaU Λ a p / kdsSigma a p) *
    (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p)) ^ 2

/-- Positive cosmological area-gradient weight `W_L = Λ + (3 / 4) |∇ ln ρ|_{h₂}²` on Kerr–de Sitter. -/
def kdsWeylWeightWL (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  Λ + (3 / 4) * kdsAreaGradNormSq Λ M a p

/-- Squared `h₂`-norm `|g_p|_{h₂}²` of the real Petrov drift `g_p = d ln ρ - d ln Σ` on Kerr–de Sitter. -/
def kdsPetrovDriftGpNormSq (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (kdsDeltaR Λ M a p / kdsSigma a p) *
    (kdsDeltaRDeriv Λ M a p / (2 * kdsDeltaR Λ M a p) - 2 * p.1 / kdsSigma a p) ^ 2 +
  (kdsPolarB p * kdsDeltaU Λ a p / kdsSigma a p) *
    (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p) -
      2 * a ^ 2 * p.2 / kdsSigma a p) ^ 2

/-! ### 5. All-Spin Dual Routhian Variational Definitions and Static Nariai Witness Fields -/

/-- Half-normalized Routhian constraint `C_{1/2}(k, Ψ) = Δ_μ k + Λ e^{2k - u} + (1/4)(|∇u|_μ² + e^{-2u} |∇Y|_μ²)`
paired with the Lagrange multiplier `ρ = U V` (`k = a + ln V`, `u = 2 ln V`, `Ψ = (u, Y) ∈ ℍ²`). -/
def routhianConstraintC
    (μ Λ : ℝ) (k u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ k p +
    Λ * Real.exp (2 * k p - u p) +
    (1 / 4) * (conformalDot μ u u p + Real.exp (-(2 * u p)) * conformalDot μ Y Y p)

/-- Euler–Lagrange residual `E_k = -Δ_μ ρ - 2 Λ ρ e^{2k - u}` of `𝓛_ℓ(ρ; k, Ψ)` with respect to `k`. -/
def routhianELk
    (μ Λ : ℝ) (ρ k u : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  -conformalLaplacian μ ρ p - 2 * Λ * ρ p * Real.exp (2 * k p - u p)

/-- Euler–Lagrange residual `E_u = (1/2) div_μ(ρ ∇u) + Λ ρ e^{2k - u} + (1/2) ρ e^{-2u} |∇Y|_μ²`
of `𝓛_ℓ(ρ; k, Ψ)` with respect to `u`. -/
def routhianELu
    (μ Λ : ℝ) (ρ k u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (1 / 2) * conformalDiv μ ρ u p +
    Λ * ρ p * Real.exp (2 * k p - u p) +
    (1 / 2) * ρ p * Real.exp (-(2 * u p)) * conformalDot μ Y Y p

/-- Euler–Lagrange residual `E_Y = (1/2) div_μ(ρ e^{-2u} ∇Y)` of `𝓛_ℓ(ρ; k, Ψ)` with respect to `Y`. -/
def routhianELY
    (μ : ℝ) (ρ u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (1 / 2) * conformalDiv μ (fun q => ρ q * Real.exp (-(2 * u q))) Y p

/-- Routhian stress-energy quadratic differential
`𝒬 = ∂_μ(∂_μ ρ) - 2 (∂_μ ρ)(∂_μ k) + (1/2) ρ ((∂_μ u)² + e^{-2u} (∂_μ Y)²)` on `(D_ℓ, γ_μ)`. -/
def routhianQuadraticDiffQ
    (μ : ℝ) (ρ k u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  dzConformal μ (dzConformal μ (fun q => (ρ q : ℂ))) p -
    2 * dzConformal μ (fun q => (ρ q : ℂ)) p * dzConformal μ (fun q => (k q : ℂ)) p +
    (1 / 2 : ℂ) * (ρ p : ℂ) *
      ((dzConformal μ (fun q => (u q : ℂ)) p) ^ 2 +
        (Real.exp (-(2 * u p)) : ℂ) * (dzConformal μ (fun q => (Y q : ℂ)) p) ^ 2)

/-- Static Nariai (`dS₂ × S²`, `Ric(g) = Λ g`) lapse field `U(x, y) = Λ^{-1/2} sin x` on `[0, π]²`. -/
def staticNariaiU (Λ : ℝ) (p : OrbitPlane) : ℝ :=
  (Real.sqrt Λ)⁻¹ * Real.sin p.1

/-- Static Nariai (`dS₂ × S²`, `Ric(g) = Λ g`) axial radius `V(x, y) = Λ^{-1/2} sin y` on `[0, π]²`. -/
def staticNariaiV (Λ : ℝ) (p : OrbitPlane) : ℝ :=
  (Real.sqrt Λ)⁻¹ * Real.sin p.2

/-- Static Nariai (`dS₂ × S²`, `Ric(g) = Λ g`) conformal factor `a(x, y) = -(1/2) ln Λ` (`e^{2a} = Λ⁻¹`). -/
def staticNariaiA (Λ : ℝ) (_p : OrbitPlane) : ℝ :=
  -(1 / 2) * Real.log Λ

/-! ### 6. Closed-Form `X`-Invariant Neck & Ultracold Spin-Ceiling Definitions -/

/-- Dimensionless angular momentum `Λ |J|(u) = 3 √u (1 - u) / (3 - u)²` of the smooth `2π`-axis-regular
`X`-translation-invariant cosmological neck family (`u ∈ [0, 1]`). -/
def neckDimensionlessSpin (u : ℝ) : ℝ :=
  3 * Real.sqrt u * (1 - u) / (3 - u) ^ 2

/-- Normalized dimensionless horizon/throat area `Λ A_neck(u) / (4 π) = 3 (1 - u) / (3 - u)`
of the `X`-translation-invariant cosmological neck family (`u ∈ [0, 1]`). -/
def neckDimensionlessArea (u : ℝ) : ℝ :=
  3 * (1 - u) / (3 - u)

/-- Unique ultracold neck parameter `u_* = 2 √3 - 3 ∈ (0, 1)` separating rotating Kerr–Nariai
(`0 ≤ u < 2 √3 - 3`) from cold extremal `AdS₂` throats (`2 √3 - 3 < u < 1`). -/
def ultracoldNeckParam : ℝ :=
  2 * Real.sqrt 3 - 3

/-- Universal cosmological `N = 2` dimensionless spin ceiling
`Λ J_max = (1 / 4) √(2 √3 - 3)` attained uniquely at `u = ultracoldNeckParam`. -/
def ultracoldMaxSpin : ℝ :=
  (1 / 4) * Real.sqrt (2 * Real.sqrt 3 - 3)

end TruthMines.Results.KerrDeSitterUniqueness
end
