/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.Statement

/-!
# Closed-Form 4D Pure-Vacuum Photon Tori, Off-Shell Optical Gaussian Curvature, and Structural No-Go Theorems for `T`-Invariant `C²` Carleman Ergoregion Sweeps

Formalizes four unconditional, closed-form, proxy-free theorems in smooth (`C^∞`, without real
analyticity) four-dimensional stationary pure-vacuum (`Ric(g) = 0`, `Λ = 0`) general relativity
resolving the local optical-convexity and `T`-invariant Carleman unique-continuation barrier inside
ergoregions `{x | g_x(T, T) > 0}`:

1. **`Claim.closed_form_vacuum_photon_torus_family` — Infinite Closed-Form Rational 4D Pure-Vacuum
   Stably Causal, CTC-Free Photon-Torus Family (`n ≥ 1`, `ρ_W ≡ 1`)**:
   For every integer `n ≥ 1`, the explicit smooth rational 4D metric on `ℝ_t × ℝ_φ × 𝔻_w`
   (`𝔻_w = {(x, y) ∈ ℝ² | x² + y² < 1}`, `w = x + i y`, invariant under both `T = ∂_t` and
   `2π`-azimuthal translations `(t, φ, x, y) ↦ (t, φ + 2π, x, y)` so it descends smoothly to
   `ℝ_t × S¹_φ × 𝔻_w`),
   $$g_n = X_n\,dt^2 + 2(X_n + 1)\,dt\,d\phi + (X_n + 2)\,d\phi^2 + |1 - w^n|^2(dx^2 + dy^2),
     \qquad X_n = \frac{1 - |w|^{2n}}{|1 - w^n|^2} > 0,$$
   is a smooth 4D Lorentzian pure-vacuum solution (`SatisfiesEinsteinVacuum4`) with global temporal
   coordinate `t` (`g_n⁻¹(dt, dt) = -(X_n + 2) < -2`, establishing stable causality and absence of
   closed causal curves on the `2π`-quotient), spacelike stationary Killing field `T = ∂_t`
   (`g_n(T, T) = X_n > 0`), and polynomial zero-energy quotient optical metric
   `q_{opt, n} = (1 - r^{2n})(dx^2 + dy^2)` whose circle `|w|^{2n} = 1 / (n + 1)` is a contractible
   closed optical geodesic enclosing exact integrated Gaussian curvature `2π` and lifting to a
   global future-directed zero-energy 4D null geodesic trapped forever over the compact torus
   `S¹_φ × {|w|^{2n} = 1 / (n + 1)}` (demonstrating that local 4D pure-vacuum Einstein equations
   `Ric(g) = 0` with a global temporal function alone do not exclude positively curved optical
   blisters or closed null geodesics inside `{X > 0}`, so optical non-blistering / convexity
   assertions such as S. Alexakis `arXiv:2612.32747v1` Lemma 3.10, pp. 49–50 cannot hold purely
   from local pure-vacuum `Ric(g) = 0` without global asymptotic and horizon boundary conditions).
2. **`Claim.van_stockum_nonconstant_area_photon_torus` — Non-Constant Weyl Area Element (`∇ρ_W ≠ 0`)
   Pure-Vacuum Harmonic-Polynomial Photon Blister**:
   For every smooth positive cylindrical-harmonic function `Ω(ρ, z)` (`Ω_{ρρ} + ρ⁻¹ Ω_ρ + Ω_{zz} = 0`
   on `W ⊆ {ρ > 0}`), the van Stockum 4D Lorentzian metric
   $$g_{\mathrm{vS}}(\Omega) = \rho\Omega\,dt^2 + 2\rho(\Omega + 1)\,dt\,d\phi
     + \rho(\Omega + 2)\,d\phi^2 + \rho^{-1/2}(d\rho^2 + dz^2)$$
   satisfies `SatisfiesEinsteinVacuum4` with `ρ_W = ρ` (`∇ρ_W = (0, 0, 1, 0) ≠ 0` everywhere),
   global temporal function `t` (`g_{vS}⁻¹(dt, dt) = -(Ω + 2) / ρ < 0`, no quotient closed causal
   curves), and zero-energy optical metric `q_{opt} = ρ^{-3/2} Ω(ρ, z)(dρ^2 + dz^2)`. Moreover, the
   degree-4 harmonic polynomial `Ω_*(ρ, z) = 1/16 - (39/8)(2 z² - ρ²) - (5/16)(8 z⁴ - 24 z² ρ² + 3 ρ⁴)`
   produces a strict interior optical blister centered at `(1, 0)` with positive optical Gaussian
   curvature `K_q(1, 0) = 9 / 32 > 0` and strictly inward-pointing radial optical gradient on an
   explicit closed collar disk `{0 < (ρ - 1)² + z² ≤ r₀²}`, showing that `∇ρ_W ≠ 0` cannot prevent
   positively curved optical blisters in 4D pure vacuum.
3. **`Claim.offshell_and_vacuum_optical_gaussian_curvature_identity` — Exact Off-Shell 4D Ricci and
   On-Shell Pure-Vacuum Optical Gaussian Curvature Formula**:
   For every smooth 4D stationary axisymmetric ergoregion metric
   `g = X dt² + 2 h dt dφ + Y dφ² + e^{2κ}(dx² + dy²)` (`X > 0`, `ρ_W = √(h² - X Y) > 0`), the
   Gaussian curvature `K_q = -(1 / (2 E)) Δ(ln E)` of the zero-energy optical metric
   `q_{opt} = E(dx² + dy²)` (`E = X e^{2κ} / ρ_W²`) obeys an exact off-shell linear identity in
   `Ric(g)`, which in pure vacuum (`SatisfiesEinsteinVacuum4 g`) collapses identically to
   $$K_q = \frac{\rho_W^2}{X e^{2\kappa}}\left(\frac{|\nabla X|^2 + |\nabla\psi|^2}{4 X^2}
     - \frac{|\nabla\rho_W|^2}{\rho_W^2}\right), \qquad
     |\nabla\psi|^2 := \frac{X^4}{\rho_W^2}\left|\nabla\left(\frac{h}{X}\right)\right|^2.$$
4. **`Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus` — Universal Structural No-Go
   Theorem for Smooth and Polygonal V-Valley `T`-Invariant `C²` Carleman Sweeps**:
   Any compact-quotient-periodic zero-energy 4D null geodesic `γ : ℝ → Ω` obstructs **every**
   nonempty finite polygonal V-valley family `{f_k}_{k ∈ ι}` of `T`-invariant (`∂_0 f_k = 0`),
   azimuthally periodic `C²` Carleman weights (with **no** axisymmetry `∂_φ f_k = 0` assumed on
   `f_k`!): at an active face `f_{k_*}(p_*) = max_{k ∈ ι} f_k(p_*)`, the nonzero future-directed
   `T`-orthogonal null tangent `L_* = γ'(s_*)` is simultaneously level-set tangent
   (`dirDeriv4 f_{k_*} p_* L_* = 0`) and violates strict null pseudoconvexity
   (`covHessianQuad4 g f_{k_*} p_* L_* ≤ 0`) while `γ(ℝ)` stays trapped in the unknown sublevel
   region `⋂_{k ∈ ι} {f_k ≤ f_{k_*}(p_*)}`. Instantiating on `photonTorusMetric4 1` (where the
   `r = 1 / √2` null geodesic closes in `S¹_φ × 𝔻_w` with exact rational frequency ratio `-1 / 2`)
   rules out all smooth and finite V-valley `T`-invariant `2π`-periodic `C²` Carleman sweeps across
   both `photonTorusDomain4` and its compact horizon-free ergoregion core `{x₂² + x₃² ≤ 3 / 4}`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset intervalIntegral Matrix MeasureTheory Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff Real

namespace TruthMines.Results.VacuumPhotonTorusCarlemanObstruction

/-! ### 1. Four-Dimensional Stationary Ergoregion, Geodesic, Causality, and Carleman Vocabulary -/

/-- Explicit four-vector constructor `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def mkVec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x₀, x₁, x₂, x₃]

/-- Canonical stationary Killing generator `T = ∂₀ = e₀` on `ℝ⁴`. -/
def stationaryVec4 : VecField4 :=
  fun _ => basisVec4 0

/-- Canonical azimuthal generator `Z = ∂₁ = e₁` on `ℝ⁴`. -/
def axialVec4 : VecField4 :=
  fun _ => basisVec4 1

/-- Canonical time coordinate `t(x) = x₀` on `ℝ⁴`. -/
def temporalCoord4 (x : Vec4) : ℝ :=
  x 0

/-- Azimuthal translation `(t, φ, x, y) ↦ (t, φ + P, x, y)` along coordinate `1`. -/
def azimuthalShift4 (P : ℝ) (x : Vec4) : Vec4 :=
  x + P • basisVec4 1

/-- `f : ℝ⁴ → ℝ` descends to the azimuthal quotient `φ ∼ φ + P` (`f(x + P e₁) = f(x)`). -/
def IsAzimuthallyPeriodicOn4 (P : ℝ) (Ω : Set Vec4) (f : Vec4 → ℝ) : Prop :=
  ∀ x ∈ Ω, f (azimuthalShift4 P x) = f x

/-- Directional derivative `v(f)(x) = ∑_μ v^μ ∂_μ f(x)` of `f : ℝ⁴ → ℝ` along `v ∈ ℝ⁴`. -/
def dirDeriv4 (f : Vec4 → ℝ) (x v : Vec4) : ℝ :=
  ∑ μ : Fin 4, v μ * pderiv4 μ f x

/-- Exact 4D Levi-Civita covariant Hessian quadratic form
`(∇²_g f)_x(v, v) = ∑_{μ, ν} (∂_μ ∂_ν f(x) - ∑_σ Γ^σ_{μν}(g, x) ∂_σ f(x)) v^μ v^ν`. -/
def covHessianQuad4 (g : Sym2Field4) (f : Vec4 → ℝ) (x v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (pderiv4 μ (pderiv4 ν f) x -
      ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ f x) * v μ * v ν

/-- A globally defined smooth (`C^∞`) future-directed zero-energy (`g(T, γ') = 0`) affine null
geodesic `γ : ℝ → Ω` of `(g, T)`. -/
structure IsZeroEnergyNullGeodesic4
    (g : Sym2Field4) (T : VecField4) (Ω : Set Vec4) (γ : ℝ → Vec4) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) γ
  mem_domain : ∀ s : ℝ, γ s ∈ Ω
  deriv_ne_zero : ∀ s : ℝ, deriv γ s ≠ 0
  future_directed : ∀ s : ℝ, 0 < dirDeriv4 temporalCoord4 (γ s) (deriv γ s)
  null_tangent : ∀ s : ℝ, quadForm4 (g (γ s)) (deriv γ s) = 0
  zero_energy : ∀ s : ℝ, bilinForm4 (g (γ s)) (T (γ s)) (deriv γ s) = 0
  geodesic_ode :
    ∀ (s : ℝ) (σ : Fin 4),
      HasDerivAt (fun u => deriv γ u σ)
        (-∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (γ s) σ μ ν * deriv γ s μ * deriv γ s ν) s

/-- Absence of non-trivial `C¹` closed causal curves on the `P`-periodic azimuthal quotient
`Ω / (φ ∼ φ + P)`: no `C¹` curve `c : [a, b] → Ω` (`a < b`) with nowhere-vanishing causal velocity
`g(c'(s), c'(s)) ≤ 0` can return to the same `(t, φ mod P, x, y)` point (`c b = c a + (k · P) e₁`
for some `k ∈ ℤ`). -/
def NoQuotientClosedCausalCurve4 (g : Sym2Field4) (P : ℝ) (Ω : Set Vec4) : Prop :=
  ∀ {a b : ℝ} {c c' : ℝ → Vec4},
    a < b →
    MapsTo c (Icc a b) Ω →
    ContinuousOn c' (Icc a b) →
    (∀ s ∈ Icc a b, HasDerivWithinAt c (c' s) (Icc a b) s) →
    (∀ s ∈ Icc a b, c' s ≠ 0 ∧ quadForm4 (g (c s)) (c' s) ≤ 0) →
    ∀ k : ℤ, c b ≠ azimuthalShift4 ((k : ℝ) * P) (c a)

/-! ### 2. Two-Dimensional Conformal Optical Geometry on `ℝ²` -/

/-- First planar partial derivative `∂₁ F(p)` on `ℝ × ℝ`. -/
def pderiv2_1 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (1, 0)

/-- Second planar partial derivative `∂₂ F(p)` on `ℝ × ℝ`. -/
def pderiv2_2 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (0, 1)

/-- Euclidean squared gradient norm `|∇F|²(p) = (∂₁ F)² + (∂₂ F)²` on `ℝ × ℝ`. -/
def gradSq2 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (pderiv2_1 F p) ^ 2 + (pderiv2_2 F p) ^ 2

/-- Two-dimensional Euclidean Laplacian `ΔF(p) = ∂₁(∂₁ F)(p) + ∂₂(∂₂ F)(p)` on `ℝ × ℝ`. -/
def laplacian2 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pderiv2_1 (pderiv2_1 F) p + pderiv2_2 (pderiv2_2 F) p

/-- Intrinsic Gaussian curvature `K_q(p) = -(1 / (2 E(p))) Δ(ln E)(p)` of a smooth 2D conformal
Riemannian metric `q = E(x, y)(dx² + dy²)` (`E > 0`). -/
def conformalGaussianCurvature2 (E : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / (2 * E p)) * laplacian2 (fun q => Real.log (E q)) p

/-- A smooth `P`-periodic closed affine geodesic `c : ℝ → W` of the 2D conformal Riemannian metric
`q = E(x, y)(dx² + dy²)` (`E > 0` on `W ⊆ ℝ × ℝ`), satisfying the exact 2D Levi-Civita geodesic
equations `E c₁'' + (1/2) E_x (c₁'² - c₂'²) + E_y c₁' c₂' = 0` and
`E c₂'' + (1/2) E_y (c₂'² - c₁'²) + E_x c₁' c₂' = 0`. -/
structure IsClosedConformalGeodesic2
    (E : ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ)) (P : ℝ) (c : ℝ → ℝ × ℝ) : Prop where
  period_pos : 0 < P
  smooth : ContDiff ℝ (⊤ : ℕ∞) c
  mem_domain : ∀ s : ℝ, c s ∈ W
  periodic : ∀ s : ℝ, c (s + P) = c s
  speed_pos : ∀ s : ℝ, 0 < (deriv (Prod.fst ∘ c) s) ^ 2 + (deriv (Prod.snd ∘ c) s) ^ 2
  geodesic_fst :
    ∀ s : ℝ,
      HasDerivAt (deriv (Prod.fst ∘ c))
        (-(E (c s))⁻¹ *
          ((1 / 2 : ℝ) * pderiv2_1 E (c s) *
              ((deriv (Prod.fst ∘ c) s) ^ 2 - (deriv (Prod.snd ∘ c) s) ^ 2) +
            pderiv2_2 E (c s) * deriv (Prod.fst ∘ c) s * deriv (Prod.snd ∘ c) s)) s
  geodesic_snd :
    ∀ s : ℝ,
      HasDerivAt (deriv (Prod.snd ∘ c))
        (-(E (c s))⁻¹ *
          ((1 / 2 : ℝ) * pderiv2_2 E (c s) *
              ((deriv (Prod.snd ∘ c) s) ^ 2 - (deriv (Prod.fst ∘ c) s) ^ 2) +
            pderiv2_1 E (c s) * deriv (Prod.fst ∘ c) s * deriv (Prod.snd ∘ c) s)) s

/-! ### 3. Closed-Form 4D Pure-Vacuum Photon-Torus (`ρ_W ≡ 1`) and van Stockum (`∇ρ_W ≠ 0`) Metrics -/

/-- Open unit disk `𝔻_w = {(x, y) ∈ ℝ² | x² + y² < 1}`. -/
def unitDisk2 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- Four-dimensional cylindrical domain `U_cyl = ℝ_t × ℝ_φ × 𝔻_w = {x ∈ ℝ⁴ | x₂² + x₃² < 1}`. -/
def photonTorusDomain4 : Set Vec4 :=
  {x : Vec4 | (x 2, x 3) ∈ unitDisk2}

/-- Polynomial conformal denominator `|1 - w^n|² = (1 - Re(w^n))² + (Im(w^n))²` for `w = x + i y`. -/
def holoPowDenomSq2 (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (1 - (((⟨p.1, p.2⟩ : ℂ) ^ n)).re) ^ 2 + ((((⟨p.1, p.2⟩ : ℂ) ^ n)).im) ^ 2

/-- Rational stationary Killing norm `X_n(x, y) = (1 - (x² + y²)^n) / |1 - w^n|²`. -/
def photonTorusNorm2 (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (1 - (p.1 ^ 2 + p.2 ^ 2) ^ n) / holoPowDenomSq2 n p

/-- Polynomial zero-energy optical conformal factor `E_n(x, y) = 1 - (x² + y²)^n`. -/
def photonTorusOpticalFactor2 (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  1 - (p.1 ^ 2 + p.2 ^ 2) ^ n

/-- General 4D stationary axisymmetric Weyl–Papapetrou metric matrix built from planar functions
`(X, h, Y, C)` depending on `(x₂, x₃)`: `g = X dt² + 2 h dt dφ + Y dφ² + C (dx₂² + dx₃²)`. -/
def stationaryAxisymMetric4 (X h Y C : ℝ × ℝ → ℝ) : Sym2Field4 :=
  fun x =>
    let p : ℝ × ℝ := (x 2, x 3)
    ![![X p, h p, 0, 0],
      ![h p, Y p, 0, 0],
      ![0, 0, C p, 0],
      ![0, 0, 0, C p]]

/-- Closed-form rational 4D pure-vacuum photon-torus metric
`g_n = X_n dt² + 2(X_n + 1) dt dφ + (X_n + 2) dφ² + |1 - w^n|²(dx² + dy²)`. -/
def photonTorusMetric4 (n : ℕ) : Sym2Field4 :=
  stationaryAxisymMetric4
    (photonTorusNorm2 n)
    (fun p => photonTorusNorm2 n p + 1)
    (fun p => photonTorusNorm2 n p + 2)
    (holoPowDenomSq2 n)

/-- Smooth positive axisymmetric 3D cylindrical-harmonic function `Ω(ρ, z) > 0` on an open half-plane
domain `W ⊆ {(ρ, z) ∈ ℝ² | 0 < ρ}` satisfying `Ω_{ρρ} + ρ⁻¹ Ω_ρ + Ω_{zz} = 0`. -/
structure IsCylindricalHarmonicPosOn2 (Ω : ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ)) : Prop where
  isOpen_W : IsOpen W
  rho_pos : ∀ p ∈ W, 0 < p.1
  omega_pos : ∀ p ∈ W, 0 < Ω p
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ω W
  harmonic_cyl :
    ∀ p ∈ W, pderiv2_1 (pderiv2_1 Ω) p + (p.1)⁻¹ * pderiv2_1 Ω p + pderiv2_2 (pderiv2_2 Ω) p = 0

/-- Four-dimensional cylindrical lift `ℝ_t × ℝ_φ × W = {x ∈ ℝ⁴ | (x₂, x₃) ∈ W}`. -/
def planarCylinder4 (W : Set (ℝ × ℝ)) : Set Vec4 :=
  {x : Vec4 | (x 2, x 3) ∈ W}

/-- Closed-form van Stockum 4D pure-vacuum metric with non-constant Weyl area element `ρ_W = ρ`:
`g_{vS}(Ω) = ρ Ω dt² + 2 ρ (Ω + 1) dt dφ + ρ (Ω + 2) dφ² + ρ^{-1/2}(dρ² + dz²)`. -/
def vanStockumMetric4 (Ω : ℝ × ℝ → ℝ) : Sym2Field4 :=
  stationaryAxisymMetric4
    (fun p => p.1 * Ω p)
    (fun p => p.1 * (Ω p + 1))
    (fun p => p.1 * (Ω p + 2))
    (fun p => p.1 ^ (-(1 / 2 : ℝ)))

/-- Zero-energy optical conformal factor `E_{vS}(ρ, z) = ρ^{-3/2} Ω(ρ, z)` of `vanStockumMetric4 Ω`. -/
def vanStockumOpticalFactor2 (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ (-(3 / 2 : ℝ)) * Ω p

/-- Explicit degree-4 axisymmetric cylindrical-harmonic polynomial
`Ω_*(ρ, z) = 1/16 - (39/8)(2 z² - ρ²) - (5/16)(8 z⁴ - 24 z² ρ² + 3 ρ⁴)` creating a strict interior
positively curved optical blister around `(ρ, z) = (1, 0)` with `∇ρ_W = ∂_ρ ≠ 0`. -/
def vanStockumBlisterPoly2 (p : ℝ × ℝ) : ℝ :=
  (1 / 16 : ℝ) - (39 / 8 : ℝ) * (2 * p.2 ^ 2 - p.1 ^ 2) -
    (5 / 16 : ℝ) * (8 * p.2 ^ 4 - 24 * p.2 ^ 2 * p.1 ^ 2 + 3 * p.1 ^ 4)

/-! ### 4. Headline Claims -/

/-- **Headline Claim 1 — Infinite Closed-Form Rational 4D Pure-Vacuum Photon-Torus Family (`n ≥ 1`)**:
For every integer `n ≥ 1`, `photonTorusMetric4 n` on `photonTorusDomain4` is an exact smooth 4D
Lorentzian pure-vacuum (`Ric = 0`) spacetime with commuting Killing fields `T = ∂_t` (`g(T, T) > 0`)
and `Z = ∂_φ` (`g(Z, Z) > 2`, `ρ_W² ≡ 1`), global temporal coordinate `t` (`g⁻¹(dt, dt) < -2` and
no `2π`-quotient closed causal curves), closed optical geodesic circle `|w|^{2n} = 1 / (n + 1)`
enclosing integrated Gaussian curvature `2π`, and an explicit lifted future-directed zero-energy 4D
null geodesic `γ_n : ℝ → photonTorusDomain4` permanently trapped on `|w|^{2n} = 1 / (n + 1)`
(refuting local pure-vacuum optical convexity, Alexakis `arXiv:2612.32747v1` Lemma 3.10). -/
def Claim.closed_form_vacuum_photon_torus_family : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let g_n := photonTorusMetric4 n
    let E_n := photonTorusOpticalFactor2 n
    let r_n : ℝ := ((n : ℝ) + 1) ^ (-(1 / (2 * (n : ℝ))))
    SatisfiesEinsteinVacuum4 g_n photonTorusDomain4 ∧
    IsKillingField4 stationaryVec4 g_n photonTorusDomain4 ∧
    IsKillingField4 axialVec4 g_n photonTorusDomain4 ∧
    (∀ (P : ℝ) (x : Vec4), x ∈ photonTorusDomain4 →
      azimuthalShift4 P x ∈ photonTorusDomain4 ∧ g_n (azimuthalShift4 P x) = g_n x) ∧
    (∀ x ∈ photonTorusDomain4,
      0 < killingNorm4 stationaryVec4 g_n x ∧
      2 < killingNorm4 axialVec4 g_n x ∧
      (g_n x 0 1) ^ 2 - g_n x 0 0 * g_n x 1 1 = 1 ∧
      gradNormSq4 g_n temporalCoord4 x < -2) ∧
    NoQuotientClosedCausalCurve4 g_n (2 * Real.pi) photonTorusDomain4 ∧
    IsClosedConformalGeodesic2 E_n unitDisk2 (2 * Real.pi)
      (fun θ => (r_n * Real.cos θ, r_n * Real.sin θ)) ∧
    (∀ p ∈ unitDisk2, (p.1 ≠ 0 ∨ p.2 ≠ 0) → 0 < conformalGaussianCurvature2 E_n p) ∧
    (2 * Real.pi *
      ∫ r in (0 : ℝ)..r_n,
        conformalGaussianCurvature2 E_n (r, 0) * E_n (r, 0) * r = 2 * Real.pi) ∧
    (∃ γ_n : ℝ → Vec4,
      IsZeroEnergyNullGeodesic4 g_n stationaryVec4 photonTorusDomain4 γ_n ∧
      ∀ s : ℝ, ((γ_n s 2) ^ 2 + (γ_n s 3) ^ 2) ^ n = 1 / ((n : ℝ) + 1))

/-- **Headline Claim 2 — Non-Constant Weyl Area Element (`∇ρ_W ≠ 0`) van Stockum Pure-Vacuum
Photon-Blister Theorem**:
Every positive cylindrical-harmonic function `Ω(ρ, z)` generates a smooth 4D pure-vacuum spacetime
`vanStockumMetric4 Ω` with `ρ_W = ρ` (`∇ρ_W = ∂_ρ ≠ 0`), global temporal function `t`, no
`2π`-quotient closed causal curves, and zero-energy optical metric `q_{opt} = ρ^{-3/2} Ω(dρ² + dz²)`;
and `vanStockumBlisterPoly2` produces an explicit pure-vacuum domain `W_*` around `(1, 0)` on which
`E_{vS} = ρ^{-3/2} Ω_*` attains a strict interior maximum at `(1, 0)` with positive optical Gaussian
curvature `K_q(1, 0) = 9 / 32 > 0` and strictly inward radial optical gradient on `{0 < |(ρ-1, z)| ≤ r₀}`. -/
def Claim.van_stockum_nonconstant_area_photon_torus : Prop :=
  (∀ (Ω : ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ)),
    IsCylindricalHarmonicPosOn2 Ω W →
    let g_vs := vanStockumMetric4 Ω
    let Ω4 := planarCylinder4 W
    SatisfiesEinsteinVacuum4 g_vs Ω4 ∧
    IsKillingField4 stationaryVec4 g_vs Ω4 ∧
    IsKillingField4 axialVec4 g_vs Ω4 ∧
    (∀ x ∈ Ω4,
      0 < killingNorm4 stationaryVec4 g_vs x ∧
      (g_vs x 0 1) ^ 2 - g_vs x 0 0 * g_vs x 1 1 = (x 2) ^ 2 ∧
      pderiv4 2 (fun z => Real.sqrt ((g_vs z 0 1) ^ 2 - g_vs z 0 0 * g_vs z 1 1)) x = 1 ∧
      gradNormSq4 g_vs temporalCoord4 x < 0) ∧
    NoQuotientClosedCausalCurve4 g_vs (2 * Real.pi) Ω4) ∧
  (∃ (W_star : Set (ℝ × ℝ)) (r₀ : ℝ),
    IsCylindricalHarmonicPosOn2 vanStockumBlisterPoly2 W_star ∧
    0 < r₀ ∧
    (∀ p : ℝ × ℝ, (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r₀ ^ 2 → p ∈ W_star) ∧
    conformalGaussianCurvature2 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) (1, 0) =
      (9 / 32 : ℝ) ∧
    (∀ p : ℝ × ℝ,
      0 < (p.1 - 1) ^ 2 + p.2 ^ 2 → (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r₀ ^ 2 →
        vanStockumOpticalFactor2 vanStockumBlisterPoly2 p <
          vanStockumOpticalFactor2 vanStockumBlisterPoly2 (1, 0) ∧
        pderiv2_1 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p * (p.1 - 1) +
          pderiv2_2 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p * p.2 < 0))

/-- **Headline Claim 3 — Exact Off-Shell 4D Ricci and Pure-Vacuum Optical Gaussian Curvature Law**:
For any smooth 4D stationary axisymmetric ergoregion metric
`g = X dt² + 2 h dt dφ + Y dφ² + e^{2κ}(dx² + dy²)` on `planarCylinder4 W` (`W ⊆ ℝ²` open) with
`X > 0` and `ρ_W = √(h² - X Y) > 0`, the Gaussian curvature `K_q` of the zero-energy quotient optical
metric `q_{opt} = (X e^{2κ} / ρ_W²)(dx² + dy²)` satisfies the exact off-shell 4D Ricci decomposition
below, and whenever `SatisfiesEinsteinVacuum4 g (planarCylinder4 W)` holds,
`K_q = (ρ_W² / (X e^{2κ})) ((|∇X|² + |∇ψ|²) / (4 X²) - |∇ρ_W|² / ρ_W²)`. -/
def Claim.offshell_and_vacuum_optical_gaussian_curvature_identity : Prop :=
  ∀ (X h ρW κ : ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ)),
    IsOpen W →
    ContDiffOn ℝ (⊤ : ℕ∞) X W →
    ContDiffOn ℝ (⊤ : ℕ∞) h W →
    ContDiffOn ℝ (⊤ : ℕ∞) ρW W →
    ContDiffOn ℝ (⊤ : ℕ∞) κ W →
    (∀ p ∈ W, 0 < X p ∧ 0 < ρW p) →
    let Y : ℝ × ℝ → ℝ := fun p => ((h p) ^ 2 - (ρW p) ^ 2) / X p
    let C : ℝ × ℝ → ℝ := fun p => Real.exp (2 * κ p)
    let g : Sym2Field4 := stationaryAxisymMetric4 X h Y C
    let E : ℝ × ℝ → ℝ := fun p => X p * C p / (ρW p) ^ 2
    let gradPsiSq : ℝ × ℝ → ℝ :=
      fun p => ((X p) ^ 4 / (ρW p) ^ 2) * gradSq2 (fun q => h q / X q) p
    (∀ p ∈ W,
      let x : Vec4 := mkVec4 0 0 p.1 p.2
      conformalGaussianCurvature2 E p =
        ((ρW p) ^ 2 / (X p * C p)) *
          ((gradSq2 X p + gradPsiSq p) / (4 * (X p) ^ 2) -
            gradSq2 ρW p / (ρW p) ^ 2 +
            (1 / 2 : ℝ) * (ricci4 g x 2 2 + ricci4 g x 3 3) +
            (C p / X p) * ricci4 g x 0 0 -
            (3 / 2 : ℝ) * C p *
              ((g x)⁻¹ 0 0 * ricci4 g x 0 0 +
                2 * (g x)⁻¹ 0 1 * ricci4 g x 0 1 +
                (g x)⁻¹ 1 1 * ricci4 g x 1 1))) ∧
    (SatisfiesEinsteinVacuum4 g (planarCylinder4 W) →
      ∀ p ∈ W,
        conformalGaussianCurvature2 E p =
          ((ρW p) ^ 2 / (X p * C p)) *
            ((gradSq2 X p + gradPsiSq p) / (4 * (X p) ^ 2) -
              gradSq2 ρW p / (ρW p) ^ 2))

/-- **Headline Claim 4 — Universal Structural No-Go Theorem for Smooth and Polygonal V-Valley
`T`-Invariant `C²` Carleman Ergoregion Sweeps**:
1. (*General Stationary 4D Contact-Extremum Obstruction*): On any open stationary azimuthal-quotient
   domain `Ω ⊆ ℝ⁴`, if `γ : ℝ → Ω` is a zero-energy null geodesic of `(g, T = ∂₀)` whose spatial
   projection closes in the `P`-azimuthal quotient after some affine step `S_per > 0`
   (`∃ Δt : ℝ, ∃ k : ℤ, ∀ s, γ (s + S_per) = γ s + Δt e₀ + (k · P) e₁`), then for **every** finite
   nonempty polygonal V-valley family `{f_i}_{i ∈ ι}` of `T`-invariant (`∂₀ f_i = 0`),
   `P`-azimuthally periodic `C²` functions on `Ω` (with **no** axisymmetry `∂_φ f_i = 0` assumed!),
   there exist an active face `i_star ∈ ι` and a parameter `s_star ∈ [0, S_per]` (`p_star = γ s_star`,
   `L_star = deriv γ s_star ≠ 0`) such that `f_{i_star}(p_star) = sup_{i ∈ ι} f_i(p_star)`,
   `dirDeriv4 f_{i_star} p_star L_star = 0`, `covHessianQuad4 g f_{i_star} p_star L_star ≤ 0`
   (violating strict null pseudoconvexity `(∇²_g f_{i_star})(L_star, L_star) > 0`), and `γ(ℝ)` stays
   trapped forever in the unknown sublevel complement `∀ s : ℝ, ∀ i ∈ ι, f_i(γ s) ≤ f_{i_star}(p_star)`.
2. (*Unconditional 4D Pure-Vacuum Realization on `photonTorusMetric4 1`*): On the smooth, stably
   causal, CTC-free 4D pure-vacuum spacetime `(photonTorusDomain4, photonTorusMetric4 1)`, every
   finite nonempty family `{f_i}_{i ∈ ι}` of `T`-invariant, `2π`-azimuthally periodic `C²` Carleman
   weights fails strict `T`-orthogonal null pseudoconvexity inside the compact horizon-free
   ergoregion collar `{x ∈ photonTorusDomain4 | (x 2)² + (x 3)² ≤ 3 / 4}`. -/
def Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus : Prop :=
  (∀ (g : Sym2Field4) (Ω : Set Vec4) (P S_per : ℝ) (γ : ℝ → Vec4),
    IsOpen Ω →
    0 < S_per →
    IsZeroEnergyNullGeodesic4 g stationaryVec4 Ω γ →
    (∃ (Δt : ℝ) (k : ℤ), ∀ s : ℝ,
      γ (s + S_per) = γ s + Δt • basisVec4 0 + ((k : ℝ) * P) • basisVec4 1) →
    ∀ {ι : Type} (s_idx : Finset ι), s_idx.Nonempty →
      ∀ f : ι → Vec4 → ℝ,
        (∀ i ∈ s_idx, ContDiffOn ℝ 2 (f i) Ω) →
        (∀ i ∈ s_idx, ∀ x ∈ Ω, pderiv4 0 (f i) x = 0) →
        (∀ i ∈ s_idx, ∀ x ∈ Ω, ∀ m : ℤ,
          azimuthalShift4 ((m : ℝ) * P) x ∈ Ω ∧
          f i (azimuthalShift4 ((m : ℝ) * P) x) = f i x) →
        (∀ i ∈ s_idx, ∀ x ∈ Ω, ∀ t : ℝ,
          x + t • basisVec4 0 ∈ Ω ∧ f i (x + t • basisVec4 0) = f i x) →
        ∃ i_star ∈ s_idx, ∃ s_star ∈ Icc (0 : ℝ) S_per,
          let p_star := γ s_star
          let L_star := deriv γ s_star
          p_star ∈ Ω ∧
          L_star ≠ 0 ∧
          0 < dirDeriv4 temporalCoord4 p_star L_star ∧
          quadForm4 (g p_star) L_star = 0 ∧
          bilinForm4 (g p_star) (stationaryVec4 p_star) L_star = 0 ∧
          (∀ i ∈ s_idx, f i p_star ≤ f i_star p_star) ∧
          (∀ s : ℝ, ∀ i ∈ s_idx, f i (γ s) ≤ f i_star p_star) ∧
          dirDeriv4 (f i_star) p_star L_star = 0 ∧
          covHessianQuad4 g (f i_star) p_star L_star ≤ 0) ∧
  (∀ {ι : Type} (s_idx : Finset ι), s_idx.Nonempty →
    ∀ f : ι → Vec4 → ℝ,
      (∀ i ∈ s_idx, ContDiffOn ℝ 2 (f i) photonTorusDomain4) →
      (∀ i ∈ s_idx, ∀ x ∈ photonTorusDomain4, pderiv4 0 (f i) x = 0) →
      (∀ i ∈ s_idx, IsAzimuthallyPeriodicOn4 (2 * Real.pi) photonTorusDomain4 (f i)) →
      ∃ i_star ∈ s_idx, ∃ p_star ∈ photonTorusDomain4, ∃ L_star : Vec4,
        (p_star 2) ^ 2 + (p_star 3) ^ 2 = (1 / 2 : ℝ) ∧
        (p_star 2) ^ 2 + (p_star 3) ^ 2 ≤ (3 / 4 : ℝ) ∧
        L_star ≠ 0 ∧
        0 < dirDeriv4 temporalCoord4 p_star L_star ∧
        quadForm4 (photonTorusMetric4 1 p_star) L_star = 0 ∧
        bilinForm4 (photonTorusMetric4 1 p_star) (stationaryVec4 p_star) L_star = 0 ∧
        (∀ i ∈ s_idx, f i p_star ≤ f i_star p_star) ∧
        dirDeriv4 (f i_star) p_star L_star = 0 ∧
        covHessianQuad4 (photonTorusMetric4 1) (f i_star) p_star L_star ≤ 0)

end TruthMines.Results.VacuumPhotonTorusCarlemanObstruction
