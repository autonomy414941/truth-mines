/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Completeness
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Raychaudhuri
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Riccati
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Perturbation-Stable Orthogonal Jacobi Boundedness, Universal Conformal Tipler Crushing, and Low-Regularity Horizon Transfer on Fine-Tuned Twisted Self-Similar Vacuum Horizons

This module specifies two coupled geometric claims on the past self-similar horizon `H₀ = {v̂ = 0}`
of four-dimensional twisted self-similar Einstein vacuum naked-singularity spacetimes, working at
finite `C³` angular regularity on `(S², e^{2φ} γ_{S²})` and `C¹_{v̂} C³_{u, x}` regularity across
`{v̂ = 0}` as well as in local 4D pure-vacuum (`LorentzianMetric.IsVacuum`) generator collars:

1. `Claim.conformal_horizon_tipler_and_low_reg_transfer`:
   - For **every** `C³` conformally round cross-sectional metric `e^{2φ} γ_{S²}` on `S²` and
     **every** `C³` non-degenerate twisted horizon seed `(B, W₀)` solving the tangential vacuum
     Raychaudhuri constraint (`arXiv:2204.09891` eq. `(625)`, `arXiv:2205.11715` Definition 5.1
     eq. `(111)` with `B = -b` and `W₀ = 2 Ω ω̲ > 0`), with no symmetry assumption or constant-`W₀`
     restriction, **at least one** horizon generator `θ_star` on `S²` exhibits both divergent affine
     shear and Tipler-strong two-dimensional screen volume crushing (`screenAreaDet2 → 0`, and
     `jacobiAreaSq → 0` across every smooth local 4D pure-vacuum collar realization).
   - Furthermore, stereographic pullback onto isothermal charts `(U_ang, e^{2Φ} δ)` embeds every
     `C³` seed `(φ, B, W₀)` into the non-empty class `IsLowRegSRHorizonChart4` of **low-regularity
     `C¹_{v̂} C³_{u, x}` lapse-renormalized horizon metrics** satisfying `arXiv:2204.09891`
     Lemma 18.6 eq. `(679)`, the lapse-acceleration relation of eqs. `(682)–(683)`, and the
     tangential null vacuum constraint `tr(srHorizonTidalMatrix2) = 0` without requiring `∂_{v̂}² G`.
     Along `{v̂ = 0}`, the tangential Levi-Civita connection determines generator acceleration,
     conformal-invariant Fermi–Walker screen rotation, conformal optical second fundamental form,
     and tangential Riemann tidal matrix independently of all free transverse `v̂`-derivatives,
     equating the `{v̂ = 0}` tangential Riemann screen Jacobi operator pointwise with the intrinsic
     conformal screen tidal matrix `coneTidalSym2`.

2. `Claim.fine_tuned_sr_horizon_orthogonal_jacobi_boundedness`:
   - For **finite-regularity (`C³`) fine-tuned Shlapentokh-Rothman horizon tuples** `(φ, B, κ)`
     (`IsFineTunedSRHorizonTuple`, faithfully encoding `arXiv:2204.09891` Definition 18.4,
     Propositions 18.1–18.2 eqs. `(638)–(640)`, and Lemma 18.3 eqs. `(644)–(647)`: **constant**
     normalized lapse rate `W₀ ≡ κ > 0`, conformal factor `‖φ‖_{C²(S²)} ≤ C_φ ε` with azimuthal
     suppression `‖L_{∂_φ} φ‖_{C¹(S²)} ≤ C_φ ε⁴`, polar rotation parameter `|r_rot| ≤ C_r` with
     `γ_cut ≤ (1/2) exp(-(C_r + 1))`, and nearly axisymmetric shift remainder
     `‖e_rem‖_{C¹(S²)} ≤ C_e ε^{5/2}`, `‖L_{∂_φ} e_rem‖_{C¹(S²)} ≤ C_e ε⁴`), the class is
     non-empty (admitting smooth `C^∞` witnesses) and **every horizon generator on `S²` has
     uniformly bounded orthogonal screen Jacobi norm** (`‖X(t)‖² ≤ M` on `[c, L_aff)` for the
     `C³` / `C¹_{v̂}`-transferred screen Jacobi equation, and `g(V, V) ≤ M` for every orthogonal
     4D Jacobi field `IsOrthogonalJacobiOn` on every smooth local 4D pure-vacuum collar).

### Primary-Source Attribution and Geometric Scope

* In `arXiv:1912.08478` (§1.2 item 2, p. 10), Rodnianski and Shlapentokh-Rothman state without
  proof that along `{v̂ = 0}` there exists a future-oriented null generator `γ(s)` with
  `∫_γ ‖χ̂‖ ds = ∞` and *"the existence of a Jacobi field `J` which blows-up along `γ`"* (without
  specifying orthogonality `g(J, γ') = 0` or distinguishing screen Lorentzian norm `g(J, J)` from
  transverse or `γ'`-parallel components). Likewise, in *Ann. of Math.* **201** (2025)
  (`arXiv:2204.09891`, Remark 1.3 & Footnote 4, p. 7) and *C. R. Mécanique* **353** (2025)
  (`10.5802/crmeca.284`, §4.1, p. 398), Shlapentokh-Rothman remarks without proof that for certain
  Theorem 1.3 solutions there exists a future-inextendible null geodesic `ϕ(s)` converging to the
  singularity with `|J| → ∞`, Tipler 2-volume crushing, and non-integrable shear.
* `Claim.fine_tuned_sr_horizon_orthogonal_jacobi_boundedness` proves that on the past horizon
  `H₀ = {v̂ = 0}` of **every** fine-tuned Definition 18.4 / Lemma 18.3 horizon tuple, rapid polar
  Coriolis rotation (`|Ω_lead(±1)| ≥ ε`) and Lemma 18.3(3) azimuthal suppression prevent orthogonal
  screen Jacobi blow-up (`g(J, J) ≤ M`) along **every** generator of `H₀` (including the infinite-
  shear Tipler-crushing equatorial generators), so any Jacobi blow-up along `γ ⊂ H₀` must arise
  from a non-orthogonal transverse variation (`g(J, γ') ≠ 0`) or a `γ'`-parallel null component.
* Note that `ConeGeneratorVacuumCollar4` models a **local single-generator 4D pure-vacuum collar**
  realizing the generator's optical second fundamental form along `γ`, while
  `IsLowRegSRHorizonChart4` transfers the tangential Riemann screen Jacobi operator directly to
  `C¹_{v̂} C³_{u, x}` lapse-renormalized horizon charts across `{v̂ = 0}`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators

namespace TruthMines.Results.TwistedSelfSimilarSingularity

open TruthMines.Core.Geometry.Lorentzian

/-- Four-dimensional Euclidean model space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional Euclidean ambient space `ℝ³` for `S²`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional isothermal chart / screen space `ℝ²`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Unit two-sphere `S² = {x ∈ ℝ³ : ‖x‖ = 1}`. -/
def UnitSphere2 : Set Vec3 := Metric.sphere (0 : Vec3) 1

/-- Standard orthonormal basis vector `e_i ∈ ℝ⁴`. -/
def stdBasisVec4 (i : Fin 4) : Vec4 := EuclideanSpace.single i (1 : ℝ)

/-- Standard orthonormal basis vector `e_i ∈ ℝ³`. -/
def stdBasisVec3 (i : Fin 3) : Vec3 := EuclideanSpace.single i (1 : ℝ)

/-- Standard orthonormal basis vector `e_a ∈ ℝ²`. -/
def stdBasisVec2 (a : Fin 2) : Vec2 := EuclideanSpace.single a (1 : ℝ)

/-! ### 1. Finite-Regularity (`C³`) Conformal `S²` Horizon Seeds and Fine-Tuned SR Tuples -/

/-- Orthogonal projection `v ↦ v - ⟪x, v⟫ x` onto `T_x S²` at `x ∈ S²`. -/
def sphereProj3 (x : Vec3) : Vec3 →L[ℝ] Vec3 :=
  ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ x).smulRight x

/-- Intrinsic round-`S²` covariant derivative endomorphism `P_x ∘ dB_x ∘ P_x` of `B` at `x ∈ S²`. -/
def sphereCovEndo3 (B : Vec3 → Vec3) (x : Vec3) : Vec3 →L[ℝ] Vec3 :=
  (sphereProj3 x).comp ((fderiv ℝ B x).comp (sphereProj3 x))

/-- Intrinsic round-`S²` divergence `div_{γ_{S²}} B(x) = tr(P_x ∘ dB_x ∘ P_x)`. -/
def sphereDiv3 (B : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, inner ℝ (stdBasisVec3 i) (sphereCovEndo3 B x (stdBasisVec3 i))

/-- Intrinsic divergence `div_{e^{2φ} γ_{S²}} B(x) = div_{γ_{S²}} B(x) + 2 dφ_x(B(x))` of a tangent
vector field `B` with respect to the conformally round metric `e^{2φ} γ_{S²}` on `S²`. -/
def sphereConfDiv3 (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (x : Vec3) : ℝ :=
  sphereDiv3 B x + 2 * fderiv ℝ φ x (B x)

/-- Conformal-invariant squared Hilbert–Schmidt norm `|(ℒ_B (e^{2φ} γ_{S²}))^tf|_{e^{2φ} γ_{S²}}²(x)`
of the trace-free symmetric deformation tensor of `B` in two dimensions (`e^{-4φ} · e^{4φ} = 1`). -/
def sphereShearSq3 (B : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (inner ℝ (stdBasisVec3 i) (sphereCovEndo3 B x (stdBasisVec3 j)) +
      inner ℝ (stdBasisVec3 j) (sphereCovEndo3 B x (stdBasisVec3 i)) -
      sphereDiv3 B x * inner ℝ (stdBasisVec3 i) (sphereProj3 x (stdBasisVec3 j))) ^ 2

/-- Azimuthal Killing generator `∂_φ = e₃ × x = -x₂ e₁ + x₁ e₂` on `ℝ³` (tangent to `S²`). -/
def sphereAzimuthVec3 (x : Vec3) : Vec3 :=
  -(x 1) • stdBasisVec3 0 + (x 0) • stdBasisVec3 1

/-- Azimuthal Lie derivative `(ℒ_{∂_φ} ψ)(x) = dψ_x(∂_φ(x))` of a scalar field `ψ` on `S²`. -/
def sphereAzimuthLieScalar3 (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ ψ x (sphereAzimuthVec3 x)

/-- Intrinsic azimuthal Lie derivative `(ℒ_{∂_φ} e)(x) = [∂_φ, e](x) = de_x(∂_φ(x)) - ∂_φ(e(x))`
of a vector field `e` tangent to `S²`. -/
def sphereAzimuthLieVec3 (e : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  fderiv ℝ e x (sphereAzimuthVec3 x) - sphereAzimuthVec3 (e x)

/-- Finite-regularity (`C³`) twisted self-similar horizon seed `(φ, B, W₀)` on `(S², e^{2φ} γ_{S²})`
solving Shlapentokh-Rothman's tangential vacuum Raychaudhuri constraint (`arXiv:2204.09891`
eq. `(625)`, `arXiv:2205.11715` Definition 5.1 eq. `(111)` with `B = -b`, `W₀ = 2 Ω ω̲ > 0`, and
`D_{φ, B} = div_{e^{2φ} γ_{S²}} B`), with strictly contracting principal cone rates
`|S_B|² < 2 (2 + D_{φ, B})²` and `2 + D_{φ, B} > 0` across `S²`. -/
def IsConformalTwistedSphereSeed (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) : Prop :=
  ContDiff ℝ 3 φ ∧ ContDiff ℝ 3 B ∧ ContDiff ℝ 3 W₀ ∧
    (∀ x ∈ UnitSphere2, inner ℝ x (B x) = 0) ∧
    (∀ x ∈ UnitSphere2, 0 < 2 + sphereConfDiv3 φ B x) ∧
    (∀ x ∈ UnitSphere2, 0 < W₀ x) ∧
    (∀ x ∈ UnitSphere2, sphereShearSq3 B x < 2 * (2 + sphereConfDiv3 φ B x) ^ 2) ∧
    (∀ x ∈ UnitSphere2,
      fderiv ℝ (sphereConfDiv3 φ B) x (B x) + sphereConfDiv3 φ B x +
        (1 / 2 : ℝ) * (sphereConfDiv3 φ B x) ^ 2 -
        2 * W₀ x * (2 + sphereConfDiv3 φ B x) +
        (1 / 4 : ℝ) * sphereShearSq3 B x = 0)

/-- `C³` cone-generator angular trajectory `θ : ℝ → S²` approaching the cone vertex as
`τ = -log(-u) → +∞` along `θ'(τ) = -B(θ(τ))` (`= +b|_{S²_{-1, 0}}(θ(τ))`). -/
def IsSphereConeGenerator (B : Vec3 → Vec3) (θ : ℝ → Vec3) : Prop :=
  ContDiff ℝ 3 θ ∧ (∀ τ : ℝ, θ τ ∈ UnitSphere2) ∧
    ∀ τ : ℝ, HasDerivAt θ (-B (θ τ)) τ

/-- Axisymmetric ambient vector field `B(x) = f(x₃) (x₃ x - ‖x‖² e₃) + Ω₀(x₃) (e₃ × x)` on `ℝ³`. -/
def axisymmetricSphereField3 (f Ω₀ : ℝ → ℝ) (x : Vec3) : Vec3 :=
  f (x 2) • (x 2 • x - ‖x‖ ^ 2 • stdBasisVec3 2) +
    Ω₀ (x 2) • sphereAzimuthVec3 x

/-- Shlapentokh-Rothman active-band cutoff `a_band : ℝ → [0, 1]` in `z = cos ϑ` (`arXiv:2204.09891`
Definition 18.4, p. 153): `0 < γ_cut ≤ 1/4`, vanishing on the polar caps `|z| ≥ cos γ_cut`, and
identically `1` on the active equatorial belt `|z| ≤ cos (2 γ_cut)`. -/
def IsSRActiveBandCutoff (γ_cut : ℝ) (a_band : ℝ → ℝ) : Prop :=
  0 < γ_cut ∧ γ_cut ≤ 1 / 4 ∧ ContDiff ℝ ∞ a_band ∧
    (∀ z : ℝ, 0 ≤ a_band z ∧ a_band z ≤ 1) ∧
    (∀ z : ℝ, Real.cos γ_cut ≤ |z| → a_band z = 0) ∧
    (∀ z : ℝ, |z| ≤ Real.cos (2 * γ_cut) → a_band z = 1)

/-- Finite-regularity (`C³`) nearly axisymmetric fine-tuned horizon tuple `(φ, B, κ)` faithfully
encoding `arXiv:2204.09891` Definition 18.4 (p. 153), Propositions 18.1–18.2 eqs. `(638)–(640)`
(pp. 151–153), and Lemma 18.3 eqs. `(644)–(647)` (p. 154):
- `W₀ ≡ κ > 0` is a **constant** normalized horizon lapse rate satisfying
  `|κ - (1/16) ε² Λ| ≤ C_e ε^{5/2}` (`Λ = ∫_{-1}^1 a_band(u)² du`);
- `(S², e^{2φ} γ_{S²})` satisfies `‖φ‖_{C²(S²)} ≤ C_φ ε` (Proposition 18.1 eq. `(640)`) and
  near-axisymmetry `‖ℒ_{∂_φ} φ‖_{C¹(S²)} ≤ C_φ ε⁴` (Proposition 18.2 & Definition 18.4);
- `B` decomposes into the leading active-band field `axisymmetricSphereField3 f_lead Ω_lead`
  (with rotation offset `|r_rot| ≤ C_r` at `z = 0`, `Ω_lead'(z) = ε a_band(z) / (1 - z²)`, and
  `((1 - z²) f_lead(z))' = ε² ((1/2) a_band(z)² - (1/4) Λ)`) plus a `C³` nearly axisymmetric
  tangent remainder `e_rem` satisfying `‖e_rem‖_{C¹(S²)} ≤ C_e ε^{5/2}` (`H³(S²) ↪ C¹(S²)` in
  Lemma 18.3(3) eq. `(646)`) and `‖ℒ_{∂_φ} e_rem‖_{C¹(S²)} ≤ C_e ε⁴` (`‖ℒ_φ e‖_{H^{N₀}} ≲ ε^{M₁}`
  in Lemma 18.3(3));
- `(φ, B, fun _ => κ)` solves the exact conformal vacuum constraint `IsConformalTwistedSphereSeed`. -/
def IsFineTunedSRHorizonTuple
    (a_band : ℝ → ℝ) (C_r C_φ C_e ε : ℝ)
    (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (κ : ℝ) : Prop :=
  let Λ := ∫ u in (-1 : ℝ)..1, (a_band u) ^ 2
  0 < κ ∧
    |κ - (1 / 16 : ℝ) * ε ^ 2 * Λ| ≤ C_e * ε ^ (5 / 2 : ℝ) ∧
    IsConformalTwistedSphereSeed φ B (fun _ => κ) ∧
    (∀ x ∈ UnitSphere2,
      |φ x| ≤ C_φ * ε ∧
      ‖fderiv ℝ φ x‖ ≤ C_φ * ε ∧
      ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C_φ * ε ∧
      |sphereAzimuthLieScalar3 φ x| ≤ C_φ * ε ^ 4 ∧
      ‖fderiv ℝ (sphereAzimuthLieScalar3 φ) x‖ ≤ C_φ * ε ^ 4) ∧
    ∃ (r_rot : ℝ) (f_lead Ω_lead : ℝ → ℝ) (e_rem : Vec3 → Vec3),
      |r_rot| ≤ C_r ∧
      ContDiff ℝ 3 f_lead ∧ ContDiff ℝ 3 Ω_lead ∧ ContDiff ℝ 3 e_rem ∧
      Ω_lead 0 = ε * r_rot ∧
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, deriv Ω_lead z = ε * a_band z / (1 - z ^ 2)) ∧
      f_lead 1 = (1 / 8 : ℝ) * ε ^ 2 * Λ ∧
      f_lead (-1) = -(1 / 8 : ℝ) * ε ^ 2 * Λ ∧
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        deriv (fun u => (1 - u ^ 2) * f_lead u) z =
          ε ^ 2 * ((1 / 2 : ℝ) * (a_band z) ^ 2 - (1 / 4 : ℝ) * Λ)) ∧
      (∀ x ∈ UnitSphere2,
        inner ℝ x (e_rem x) = 0 ∧
        B x = axisymmetricSphereField3 f_lead Ω_lead x + e_rem x ∧
        ‖e_rem x‖ ≤ C_e * ε ^ (5 / 2 : ℝ) ∧
        ‖fderiv ℝ e_rem x‖ ≤ C_e * ε ^ (5 / 2 : ℝ) ∧
        ‖sphereAzimuthLieVec3 e_rem x‖ ≤ C_e * ε ^ 4 ∧
        ‖fderiv ℝ (sphereAzimuthLieVec3 e_rem) x‖ ≤ C_e * ε ^ 4)

/-! ### 2. Intrinsic `C³` Screen Jacobi System, `C¹_{v̂}` Horizon Transfer, and 4D Vacuum Collars -/

/-- Intrinsic `C²` Fermi–Walker screen frame `u_sph` and affine clock `s : ℝ → (-∞, L_aff)` along a
`C³` cone generator `θ` of `(φ, B, W₀)`. -/
structure ConeScreenFrame4
    (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) (θ : ℝ → Vec3) where
  L_aff : ℝ
  hL_aff_pos : 0 < L_aff
  s : ℝ → ℝ
  hs_zero : s 0 = 0
  hs_deriv : ∀ τ : ℝ, HasDerivAt s (Real.exp (-τ - 2 * ∫ u in (0 : ℝ)..τ, W₀ (θ u))) τ
  hs_lim : Filter.Tendsto s Filter.atTop (𝓝 L_aff)
  u_sph : Fin 2 → ℝ → Vec3
  hu_c2 : ∀ a : Fin 2, ContDiff ℝ 2 (u_sph a)
  hu_tan : ∀ (a : Fin 2) (τ : ℝ), inner ℝ (θ τ) (u_sph a τ) = 0
  hu_ortho : ∀ (a b : Fin 2) (τ : ℝ), inner ℝ (u_sph a τ) (u_sph b τ) = if a = b then 1 else 0
  hu_coriolis :
    ∀ (a : Fin 2) (τ : ℝ),
      ∃ v' : Vec3,
        HasDerivAt (u_sph a) v' τ ∧
        ∀ b : Fin 2,
          inner ℝ (u_sph b τ) v' =
            (1 / 2 : ℝ) *
              (inner ℝ (u_sph a τ) (sphereCovEndo3 B (θ τ) (u_sph b τ)) -
                inner ℝ (u_sph b τ) (sphereCovEndo3 B (θ τ) (u_sph a τ)))

/-- Dimensionless conformal optical distortion matrix `M_conf(τ)` of `(φ, B)` in `u_sph`, so the
affine optical second fundamental form is `B_opt(s(τ)) = -M_conf(τ) / s'(τ)`. -/
def coneOpticalSym2
    (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (u_sph : Fin 2 → ℝ → Vec3) (θ : ℝ → Vec3)
    (τ : ℝ) (c d : Fin 2) : ℝ :=
  (if c = d then 1 + fderiv ℝ φ (θ τ) (B (θ τ)) else 0) +
    (1 / 2 : ℝ) *
      (inner ℝ (u_sph c τ) (sphereCovEndo3 B (θ τ) (u_sph d τ)) +
        inner ℝ (u_sph d τ) (sphereCovEndo3 B (θ τ) (u_sph c τ)))

/-- Rescaled parallel-screen tidal matrix `s'(τ)² (B_opt'(s(τ)) + B_opt(s(τ))²)` along `θ`, well-
defined for `C³` seeds `(φ, B, W₀)`. -/
def coneTidalSym2
    (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ)
    (u_sph : Fin 2 → ℝ → Vec3) (θ : ℝ → Vec3)
    (τ : ℝ) (c d : Fin 2) : ℝ :=
  -deriv (fun r => coneOpticalSym2 φ B u_sph θ r c d) τ -
    (1 + 2 * W₀ (θ τ)) * coneOpticalSym2 φ B u_sph θ τ c d +
    ∑ k : Fin 2, coneOpticalSym2 φ B u_sph θ τ c k * coneOpticalSym2 φ B u_sph θ τ k d

/-- Intrinsic 2D parallel-screen Jacobi ODE `X''(t) = R_tidal(t) X(t)` on `(-∞, F.L_aff)` expressed
along `t = F.s τ` without requiring `C^∞` regularity. -/
def IsAffineScreenJacobi2
    (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) (θ : ℝ → Vec3)
    (F : ConeScreenFrame4 B W₀ θ) (X : ℝ → Vec2) : Prop :=
  ContDiffOn ℝ 2 X (Set.Iio F.L_aff) ∧
    ∀ (τ : ℝ) (c : Fin 2),
      let s_dot := Real.exp (-τ - 2 * ∫ r in (0 : ℝ)..τ, W₀ (θ r))
      s_dot ^ 2 * deriv (deriv (fun t => X t c)) (F.s τ) =
        ∑ d : Fin 2, coneTidalSym2 φ B W₀ F.u_sph θ τ c d * X (F.s τ) d

/-- Signed 2D screen area determinant `det [X₁(t), X₂(t)]` of two screen Jacobi solutions. -/
def screenAreaDet2 (X₁ X₂ : ℝ → Vec2) (t : ℝ) : ℝ :=
  X₁ t 0 * X₂ t 1 - X₁ t 1 * X₂ t 0

/-- Right-handed orthonormal triad `(q 0, q 1, q 2)` in `ℝ³` (`q 0 × q 1 = q 2`). -/
def IsOrientedOrthonormalTriad3 (q : Fin 3 → Vec3) : Prop :=
  (∀ i j : Fin 3, inner ℝ (q i) (q j) = if i = j then 1 else 0) ∧
    q 2 0 = q 0 1 * q 1 2 - q 0 2 * q 1 1 ∧
    q 2 1 = q 0 2 * q 1 0 - q 0 0 * q 1 2 ∧
    q 2 2 = q 0 0 * q 1 1 - q 0 1 * q 1 0

/-- Conformal stereographic parameterization `ℝ² → S² \ {-q 2}` centered at pole `q 2 ∈ S²`,
pulling back `e^{2φ} γ_{S²}` to `e^{2Φ} δ` with `Φ(x) = φ(σ_q(x)) + log(2 / (1 + ‖x‖²))`. -/
def stereoFromTriad3 (q : Fin 3 → Vec3) (x : Vec2) : Vec3 :=
  ((2 * x 0) / (1 + ‖x‖ ^ 2)) • q 0 +
    ((2 * x 1) / (1 + ‖x‖ ^ 2)) • q 1 +
    ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) • q 2

/-- Stereographic conformal exponent `Φ(x) = φ(σ_q(x)) + log(2 / (1 + ‖x‖²))` on `ℝ²`. -/
def stereoPullbackConf2 (q : Fin 3 → Vec3) (φ : Vec3 → ℝ) (x : Vec2) : ℝ :=
  φ (stereoFromTriad3 q x) + Real.log (2 / (1 + ‖x‖ ^ 2))

/-- Stereographic pullback vector field `(σ_q^* B)(x) ∈ ℝ²` of a tangent vector field `B` on `S²`:
since `dσ_q(x)(e_a)` are orthogonal of squared norm `4 / (1 + ‖x‖²)²`,
`(σ_q^* B)^a(x) = ((1 + ‖x‖²)² / 4) ⟪dσ_q(x)(e_a), B(σ_q(x))⟫`. -/
def stereoPullbackVec2 (q : Fin 3 → Vec3) (B : Vec3 → Vec3) (x : Vec2) : Vec2 :=
  let scale := (1 + ‖x‖ ^ 2) ^ 2 / 4
  (scale * inner ℝ (fderiv ℝ (stereoFromTriad3 q) x (stdBasisVec2 0))
      (B (stereoFromTriad3 q x))) • stdBasisVec2 0 +
    (scale * inner ℝ (fderiv ℝ (stereoFromTriad3 q) x (stdBasisVec2 1))
      (B (stereoFromTriad3 q x))) • stdBasisVec2 1

/-- Coordinate embedding `(u, v̂, x₁, x₂) ↦ Vec4` for lapse-renormalized horizon charts
(`arXiv:2204.09891` Definition 18.5 & Lemma 18.6 eq. `(679)`, p. 159). -/
def srChartPt4 (u vh : ℝ) (x : Vec2) : Vec4 :=
  u • stdBasisVec4 0 + vh • stdBasisVec4 1 + (x 0) • stdBasisVec4 2 + (x 1) • stdBasisVec4 3

/-- Open lapse-renormalized horizon neighborhood `{u < 0, |v̂| < δ_v, (x₁, x₂) ∈ U_ang}`. -/
def srChartDomain4 (δ_v : ℝ) (U_ang : Set Vec2) : Set Vec4 :=
  {p : Vec4 | p 0 < 0 ∧ |p 1| < δ_v ∧ (p 2 • stdBasisVec2 0 + p 3 • stdBasisVec2 1) ∈ U_ang}

/-- Exact horizon trace `g|_{v̂ = 0}` in isothermal coordinates `(x₁, x₂)` of `(S², e^{2Φ} δ)`
from `arXiv:2204.09891` Lemma 18.6 eq. `(679)` (`b^a = -(-u)⁻¹ B_chart^a`). -/
def srHorizonMetric4 (Φ : Vec2 → ℝ) (B_chart : Vec2 → Vec2) (u : ℝ) (x : Vec2) :
    Fin 4 → Fin 4 → ℝ
  | 0, 0 => Real.exp (2 * Φ x) * ((B_chart x 0) ^ 2 + (B_chart x 1) ^ 2)
  | 0, 1 => -2
  | 0, 2 => (-u) * Real.exp (2 * Φ x) * B_chart x 0
  | 0, 3 => (-u) * Real.exp (2 * Φ x) * B_chart x 1
  | 1, 0 => -2
  | 2, 0 => (-u) * Real.exp (2 * Φ x) * B_chart x 0
  | 2, 2 => (-u) ^ 2 * Real.exp (2 * Φ x)
  | 3, 0 => (-u) * Real.exp (2 * Φ x) * B_chart x 1
  | 3, 3 => (-u) ^ 2 * Real.exp (2 * Φ x)
  | _, _ => 0

/-- Exact inverse matrix `(g|_{v̂ = 0})⁻¹` along `{v̂ = 0}`. -/
def srHorizonInvMetric4 (Φ : Vec2 → ℝ) (B_chart : Vec2 → Vec2) (u : ℝ) (x : Vec2) :
    Fin 4 → Fin 4 → ℝ
  | 0, 1 => -(1 / 2 : ℝ)
  | 1, 0 => -(1 / 2 : ℝ)
  | 1, 2 => B_chart x 0 / (2 * (-u))
  | 1, 3 => B_chart x 1 / (2 * (-u))
  | 2, 1 => B_chart x 0 / (2 * (-u))
  | 2, 2 => 1 / ((-u) ^ 2 * Real.exp (2 * Φ x))
  | 3, 1 => B_chart x 1 / (2 * (-u))
  | 3, 3 => 1 / ((-u) ^ 2 * Real.exp (2 * Φ x))
  | _, _ => 0

/-- Classical Levi-Civita Christoffel symbols `Γ^σ_{μ ν}|_{v̂ = 0}` of a `C¹` lapse-renormalized
metric `G` along `{v̂ = 0}`, computed solely from first partial derivatives at `v̂ = 0`. -/
def srHorizonChristoffel4
    (G : Vec4 → Fin 4 → Fin 4 → ℝ) (Φ : Vec2 → ℝ) (B_chart : Vec2 → Vec2)
    (u : ℝ) (x : Vec2) (σ μ ν : Fin 4) : ℝ :=
  let p₀ := srChartPt4 u 0 x
  let dG : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α β γ =>
    fderiv ℝ (fun p => G p β γ) p₀ (stdBasisVec4 α)
  ∑ ρ : Fin 4,
    srHorizonInvMetric4 Φ B_chart u x σ ρ *
      ((1 / 2 : ℝ) * (dG μ ρ ν + dG ν ρ μ - dG ρ μ ν))

/-- Tangential covariant derivative `(D_X Y)^σ|_{v̂ = 0}` along `{v̂ = 0}` for vector fields `X, Y`
defined on `{v̂ = 0}` with `X` tangent to `{v̂ = 0}` (`X u x 1 = 0`, requiring zero `∂_{v̂} Y`). -/
def srHorizonCovDeriv4
    (G : Vec4 → Fin 4 → Fin 4 → ℝ) (Φ : Vec2 → ℝ) (B_chart : Vec2 → Vec2)
    (X Y : ℝ → Vec2 → Fin 4 → ℝ) (u : ℝ) (x : Vec2) (σ : Fin 4) : ℝ :=
  X u x 0 * deriv (fun u' => Y u' x σ) u +
    X u x 2 * fderiv ℝ (fun x' => Y u x' σ) x (stdBasisVec2 0) +
    X u x 3 * fderiv ℝ (fun x' => Y u x' σ) x (stdBasisVec2 1) +
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      srHorizonChristoffel4 G Φ B_chart u x σ μ ν * X u x μ * Y u x ν

/-- Tangential Lie bracket `[X, Y]^σ` of vector fields tangent to `{v̂ = 0}`. -/
def srHorizonLieBracket4 (X Y : ℝ → Vec2 → Fin 4 → ℝ) (u : ℝ) (x : Vec2) (σ : Fin 4) : ℝ :=
  (X u x 0 * deriv (fun u' => Y u' x σ) u +
    X u x 2 * fderiv ℝ (fun x' => Y u x' σ) x (stdBasisVec2 0) +
    X u x 3 * fderiv ℝ (fun x' => Y u x' σ) x (stdBasisVec2 1)) -
  (Y u x 0 * deriv (fun u' => X u' x σ) u +
    Y u x 2 * fderiv ℝ (fun x' => X u x' σ) x (stdBasisVec2 0) +
    Y u x 3 * fderiv ℝ (fun x' => X u x' σ) x (stdBasisVec2 1))

/-- Horizon null generator `L₃ = ∂_u - (-u)⁻¹ B_chart^a ∂_{x_a}` on `{v̂ = 0}`. -/
def srHorizonGenVec4 (B_chart : Vec2 → Vec2) (u : ℝ) (x : Vec2) : Fin 4 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => -(B_chart x 0) / (-u)
  | 3 => -(B_chart x 1) / (-u)

/-- Conformal-orthonormal screen basis `e_a = ((-u) e^{Φ(x)})⁻¹ ∂_{x_a}` (`a = 0, 1`) on `{v̂ = 0}`. -/
def srHorizonScreenVec4 (Φ : Vec2 → ℝ) (a : Fin 2) (u : ℝ) (x : Vec2) : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => (if a = 0 then (1 : ℝ) else 0) / ((-u) * Real.exp (Φ x))
  | 3 => (if a = 1 then (1 : ℝ) else 0) / ((-u) * Real.exp (Φ x))

/-- Tangential Riemann tidal pairing `-g|_{v̂ = 0}(e_b, (D_{e_a} D_{L₃} - D_{L₃} D_{e_a} - D_{[e_a, L₃]}) L₃)`
along `{v̂ = 0}`, defined strictly from first transverse derivatives and tangential derivatives along
`{v̂ = 0}` without `∂_{v̂}² G`. -/
def srHorizonTidalMatrix2
    (G : Vec4 → Fin 4 → Fin 4 → ℝ) (Φ : Vec2 → ℝ) (B_chart : Vec2 → Vec2)
    (u : ℝ) (x : Vec2) (a b : Fin 2) : ℝ :=
  let L₃ := srHorizonGenVec4 B_chart
  let ea := srHorizonScreenVec4 Φ a
  let eb := srHorizonScreenVec4 Φ b
  let DL₃_L₃ := srHorizonCovDeriv4 G Φ B_chart L₃ L₃
  let Dea_L₃ := srHorizonCovDeriv4 G Φ B_chart ea L₃
  let br := srHorizonLieBracket4 ea L₃
  let R_vec : Fin 4 → ℝ := fun σ =>
    (srHorizonCovDeriv4 G Φ B_chart ea DL₃_L₃ u x σ -
      srHorizonCovDeriv4 G Φ B_chart L₃ Dea_L₃ u x σ -
      srHorizonCovDeriv4 G Φ B_chart br L₃ u x σ);
  -(∑ μ : Fin 4, ∑ ν : Fin 4,
    srHorizonMetric4 Φ B_chart u x μ ν * eb u x μ * R_vec ν)

/-- Low-regularity (`ContDiffOn ℝ 1`, matching `C^{1, s}_{v̂} C^N_{u, S²}` of `arXiv:2204.09891`
Theorem 1.3(1) & Lemma 18.6 eq. `(679)`) lapse-renormalized horizon metric chart `G` on
`srChartDomain4 δ_v U_ang` satisfying:
1. exact horizon trace `G|_{v̂ = 0} = srHorizonMetric4 Φ B_chart`;
2. tangential `C¹` regularity of `K_vh μ ν := ∂_{v̂} G_{μ ν}|_{v̂ = 0}`;
3. the lapse-acceleration identity `L₃^μ L₃^ν ∂_{v̂} G_{μ ν}|_{v̂ = 0} = 8 W_chart(x) / u`, i.e.,
   `u² K_vh 0 0 + 2 u B^a K_vh 0 a + B^a B^b K_vh a b = 8 u W_chart(x)` (derivable directly from
   `D_{L₃} L₃ = (1/4) (L₃^μ L₃^ν ∂_{v̂} G_{μ ν}) L₃ = -(2 W_chart / (-u)) L₃` for double-null metric
   `G = -4 Ω² du dv̂ + g_slash_{ab} (dx^a - b^a du)(dx^b - b^b du)` with `Ω|_{v̂ = 0} = 1`,
   `2 Ω ω̲|_{v̂ = 0} = (-u)⁻¹ W_chart`; note that line 2 of printed eq. `(682)` in `arXiv:2204.09891`
   p. 160 drops a factor of `4` relative to line 1 on the `b^B ∂_v g_slash_{AB}` cross-term); and
4. the tangential null Einstein vacuum constraint `tr(srHorizonTidalMatrix2) = 0`
   (`Ric(L₃, L₃)|_{v̂ = 0} = 0`) along `{v̂ = 0}`. -/
def IsLowRegSRHorizonChart4
    (δ_v : ℝ) (U_ang : Set Vec2)
    (Φ : Vec2 → ℝ) (B_chart : Vec2 → Vec2) (W_chart : Vec2 → ℝ)
    (G : Vec4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  0 < δ_v ∧ IsOpen U_ang ∧
    ContDiffOn ℝ 3 Φ U_ang ∧ ContDiffOn ℝ 3 B_chart U_ang ∧ ContDiffOn ℝ 2 W_chart U_ang ∧
    (∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun p => G p μ ν) (srChartDomain4 δ_v U_ang)) ∧
    (∀ p ∈ srChartDomain4 δ_v U_ang, ∀ μ ν : Fin 4, G p μ ν = G p ν μ) ∧
    (∀ u < (0 : ℝ), ∀ x ∈ U_ang, ∀ μ ν : Fin 4,
      G (srChartPt4 u 0 x) μ ν = srHorizonMetric4 Φ B_chart u x μ ν) ∧
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ 1
        (fun q : ℝ × Vec2 =>
          fderiv ℝ (fun p => G p μ ν) (srChartPt4 q.1 0 q.2) (stdBasisVec4 1))
        (Set.Iio (0 : ℝ) ×ˢ U_ang)) ∧
    (∀ u < (0 : ℝ), ∀ x ∈ U_ang,
      let K_vh : Fin 4 → Fin 4 → ℝ := fun μ ν =>
        fderiv ℝ (fun p => G p μ ν) (srChartPt4 u 0 x) (stdBasisVec4 1)
      u ^ 2 * K_vh 0 0 + 2 * u * (B_chart x 0 * K_vh 0 2 + B_chart x 1 * K_vh 0 3) +
        (B_chart x 0) ^ 2 * K_vh 2 2 + 2 * B_chart x 0 * B_chart x 1 * K_vh 2 3 +
        (B_chart x 1) ^ 2 * K_vh 3 3 = 8 * u * W_chart x) ∧
    (∀ u < (0 : ℝ), ∀ x ∈ U_ang,
      srHorizonTidalMatrix2 G Φ B_chart u x 0 0 +
        srHorizonTidalMatrix2 G Φ B_chart u x 1 1 = 0)

/-- Native 4D Jacobi field along `γ` on `I_dom` everywhere `g`-orthogonal to `γ'`. -/
def IsOrthogonalJacobiOn
    (g : LorentzianMetric 𝓘(ℝ, Vec4) Vec4)
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : Vec4 → Type _))
    (hreg : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (htor : D.torsion = 0)
    (γ : ℝ → Vec4) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t)) (I_dom : Set ℝ) : Prop :=
  Jacobi.IsJacobiOn D hreg htor γ V I_dom ∧
    ∀ t ∈ I_dom, g.form (γ t) (V t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0

/-- Intrinsic Tipler two-dimensional screen Gram area-squared
`|V₁♭ ∧ V₂♭|² = g(V₁, V₁) g(V₂, V₂) - g(V₁, V₂)²` along `γ`. -/
def jacobiAreaSq
    (g : LorentzianMetric 𝓘(ℝ, Vec4) Vec4) (γ : ℝ → Vec4)
    (V₁ V₂ : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t)) (t : ℝ) : ℝ :=
  g.form (γ t) (V₁ t) (V₁ t) * g.form (γ t) (V₂ t) (V₂ t) -
    (g.form (γ t) (V₁ t) (V₂ t)) ^ 2

/-- Smooth Levi-Civita parallel orthonormal spacelike screen frame `(E 0, E 1)` orthogonal to `γ'`
along `γ` on `I_dom`. -/
def IsParallelOrthonormalScreen2
    (g : LorentzianMetric 𝓘(ℝ, Vec4) Vec4)
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : Vec4 → Type _))
    (γ : ℝ → Vec4) (E : Fin 2 → (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t)) (I_dom : Set ℝ) : Prop :=
  (∀ a : Fin 2, Jacobi.SmoothOn γ (E a) I_dom) ∧
  (∀ a : Fin 2, ∀ t ∈ I_dom, Jacobi.alongRate D γ (E a) t = 0) ∧
  (∀ a : Fin 2, ∀ t ∈ I_dom,
    g.form (γ t) (E a t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0) ∧
  (∀ a b : Fin 2, ∀ t ∈ I_dom,
    g.form (γ t) (E a t) (E b t) = if a = b then 1 else 0)

/-- Local single-generator four-dimensional pure Einstein vacuum (`g.IsVacuum`) spacetime collar on
`Vec4` realizing the optical second fundamental form of a smooth generator `(φ, B, W₀, θ)`. -/
structure ConeGeneratorVacuumCollar4
    (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) (θ : ℝ → Vec3) where
  g : LorentzianMetric 𝓘(ℝ, Vec4) Vec4
  hvac : g.IsVacuum
  T : TimeOrientation g
  D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : Vec4 → Type _)
  hmet : g.toPseudoRiemannianMetric.Compatible D
  htor : D.torsion = 0
  hreg : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U
  Φ : Vec4 → ℝ
  hΦ_smooth : ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ Φ
  hΦ_reg : ∀ p : Vec4, mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) Φ p ≠ 0
  L : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) Vec4
  hL_smooth :
    ContMDiff 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4)).tangent ∞ (fun p => TotalSpace.mk' Vec4 p (L p))
  hL_future : ∀ p : Vec4, g.FutureCausalAt (T.field p) (L p)
  hL_null : ∀ p : Vec4, g.form p (L p) (L p) = 0
  hL_geo : ∀ p : Vec4, D L p (L p) = 0
  hL_eikonal :
    ∀ (p : Vec4) (v : TangentSpace 𝓘(ℝ, Vec4) p),
      g.form p (L p) v = -mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) Φ p v
  hL_contract : ∀ p : Vec4, NullOptics.expansion D L p < 0
  L_aff : ℝ
  hL_aff_pos : 0 < L_aff
  s : ℝ → ℝ
  hs_zero : s 0 = 0
  hs_deriv : ∀ τ : ℝ, HasDerivAt s (Real.exp (-τ - 2 * ∫ u in (0 : ℝ)..τ, W₀ (θ u))) τ
  hs_lim : Filter.Tendsto s Filter.atTop (𝓝 L_aff)
  u₀ : TangentBundle 𝓘(ℝ, Vec4) Vec4
  hu₀_H₀ : Φ u₀.1 = 0
  hu₀_L : u₀.2 = L u₀.1
  hdom : GeodesicFlow.geodesicTimeDomain D hreg u₀ = Set.Iio L_aff
  hγ_L : ∀ t < L_aff,
    curveVelocity (I := 𝓘(ℝ, Vec4))
      (GeodesicFlow.maximalGeodesic D hreg u₀) t =
      L (GeodesicFlow.maximalGeodesic D hreg u₀ t)
  E_scr : Fin 2 → (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (GeodesicFlow.maximalGeodesic D hreg u₀ t)
  hE_scr : IsParallelOrthonormalScreen2 g D (GeodesicFlow.maximalGeodesic D hreg u₀) E_scr
    (Set.Iio L_aff)
  u_sph : Fin 2 → ℝ → Vec3
  hu_smooth : ∀ a : Fin 2, ContDiff ℝ 2 (u_sph a)
  hu_tan : ∀ (a : Fin 2) (τ : ℝ), inner ℝ (θ τ) (u_sph a τ) = 0
  hu_ortho : ∀ (a b : Fin 2) (τ : ℝ), inner ℝ (u_sph a τ) (u_sph b τ) = if a = b then 1 else 0
  hu_coriolis :
    ∀ (a : Fin 2) (τ : ℝ),
      ∃ v' : Vec3,
        HasDerivAt (u_sph a) v' τ ∧
        ∀ b : Fin 2,
          inner ℝ (u_sph b τ) v' =
            (1 / 2 : ℝ) *
              (inner ℝ (u_sph a τ) (sphereCovEndo3 B (θ τ) (u_sph b τ)) -
                inner ℝ (u_sph b τ) (sphereCovEndo3 B (θ τ) (u_sph a τ)))
  hB_optical :
    ∀ (c d : Fin 2) (τ : ℝ),
      let γ := GeodesicFlow.maximalGeodesic D hreg u₀
      let s_dot := Real.exp (-τ - 2 * ∫ u in (0 : ℝ)..τ, W₀ (θ u))
      g.form (γ (s τ)) (E_scr c (s τ)) (D L (γ (s τ)) (E_scr d (s τ))) =
        -(coneOpticalSym2 φ B u_sph θ τ c d) / s_dot

/-- Divergent affine shear and universal Tipler 2-volume crushing (`jacobiAreaSq → 0`) along `γ`. -/
def IsInfiniteShearTiplerStrongCollar4
    {φ : Vec3 → ℝ} {B : Vec3 → Vec3} {W₀ : Vec3 → ℝ} {θ : ℝ → Vec3}
    (S : ConeGeneratorVacuumCollar4 φ B W₀ θ) : Prop :=
  let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
  Filter.Tendsto
      (fun T_end : ℝ =>
        ∫ t in (0 : ℝ)..T_end, Real.sqrt (NullOptics.shearSquared S.D S.L (γ t)))
      (𝓝[<] S.L_aff) Filter.atTop ∧
    ∀ c < S.L_aff,
      ∀ V₁ V₂ : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
        IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V₁ (Set.Iio S.L_aff) →
        IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V₂ (Set.Iio S.L_aff) →
        V₁ c = 0 → V₂ c = 0 →
        Filter.Tendsto (jacobiAreaSq S.g γ V₁ V₂) (𝓝[<] S.L_aff) (𝓝 0)

/-! ### 3. Main Claims -/

/-- **Claim 1 (Universal Finite-Regularity Conformal Horizon Tipler Crushing & `C¹_{v̂}` Horizon-to-
Screen-Jacobi Transfer):**
1. For every `C³` conformal metric `e^{2φ} γ_{S²}` on `S²` and every `C³` non-degenerate twisted
   horizon seed `(B, W₀)` (`IsConformalTwistedSphereSeed φ B W₀`):
   - every `C³` cone generator `θ` admits a `ConeScreenFrame4` (and whenever `(φ, B, W₀)` are
     `C^∞`, a local 4D pure-vacuum `ConeGeneratorVacuumCollar4` on which every orthogonal 4D Jacobi
     field `IsOrthogonalJacobiOn` projects in `E_scr` to a solution of `IsAffineScreenJacobi2` with
     `g(V, V) = ‖X‖²` and `jacobiAreaSq = (screenAreaDet2)²`), and
   - **at least one** generator `θ_star` on `S²` exhibits both divergent affine shear
     (`∫₀^T √(sphereShearSq3 B (θ_star τ)) dτ → +∞`) and Tipler-strong 2-volume screen crushing
     (`screenAreaDet2 X₁ X₂ → 0` for all `X₁ c = X₂ c = 0`, and `IsInfiniteShearTiplerStrongCollar4`
     across every smooth local 4D pure-vacuum collar).
2. For every `C³` conformal seed `(φ, B, W₀)` and every right-handed orthonormal triad `q`, the
   stereographic pullback `(Φ, B_chart, W_chart)` on `ℝ²` embeds into a non-empty class of
   `C¹_{v̂} C³_{u, x}` lapse-renormalized horizon charts `IsLowRegSRHorizonChart4` (`δ_v > 0`). On
   **every** `G` satisfying `IsLowRegSRHorizonChart4`, the tangential generator acceleration,
   Fermi–Walker screen rotation, and optical second fundamental form along `{v̂ = 0}` are
   independent of all free transverse `v̂`-derivatives, and along every generator segment
   `θ(τ) = stereoFromTriad3 q (x_gen τ)` (`τ ∈ I_τ`), `G`'s `{v̂ = 0}` tangential Riemann tidal
   matrix `e^{-2τ} srHorizonTidalMatrix2 G` in `F.u_sph` coincides pointwise with `coneTidalSym2`
   (transferring `IsAffineScreenJacobi2` directly to `C¹_{v̂} C³_{u, x}` horizon charts). -/
def Claim.conformal_horizon_tipler_and_low_reg_transfer : Prop :=
  (∀ (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ),
    IsConformalTwistedSphereSeed φ B W₀ →
      (∀ θ : ℝ → Vec3, IsSphereConeGenerator B θ →
        Nonempty (ConeScreenFrame4 B W₀ θ) ∧
        (ContDiff ℝ ∞ φ → ContDiff ℝ ∞ B → ContDiff ℝ ∞ W₀ →
          Nonempty (ConeGeneratorVacuumCollar4 φ B W₀ θ)) ∧
        (∀ S : ConeGeneratorVacuumCollar4 φ B W₀ θ,
          let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
          let F_S : ConeScreenFrame4 B W₀ θ :=
            { L_aff := S.L_aff, hL_aff_pos := S.hL_aff_pos, s := S.s, hs_zero := S.hs_zero,
              hs_deriv := S.hs_deriv, hs_lim := S.hs_lim, u_sph := S.u_sph,
              hu_c2 := S.hu_smooth, hu_tan := S.hu_tan, hu_ortho := S.hu_ortho,
              hu_coriolis := S.hu_coriolis }
          ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
            IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) →
            let X : ℝ → Vec2 := fun t =>
              (S.g.form (γ t) (V t) (S.E_scr 0 t)) • stdBasisVec2 0 +
                (S.g.form (γ t) (V t) (S.E_scr 1 t)) • stdBasisVec2 1
            IsAffineScreenJacobi2 φ B W₀ θ F_S X ∧
              ∀ t < S.L_aff, S.g.form (γ t) (V t) (V t) = ‖X t‖ ^ 2)) ∧
      (∃ θ_star : ℝ → Vec3,
        IsSphereConeGenerator B θ_star ∧
        Filter.Tendsto
          (fun T_end : ℝ => ∫ τ in (0 : ℝ)..T_end, Real.sqrt (sphereShearSq3 B (θ_star τ)))
          Filter.atTop Filter.atTop ∧
        (∀ (F : ConeScreenFrame4 B W₀ θ_star) (c : ℝ), c < F.L_aff →
          ∀ X₁ X₂ : ℝ → Vec2,
            IsAffineScreenJacobi2 φ B W₀ θ_star F X₁ →
            IsAffineScreenJacobi2 φ B W₀ θ_star F X₂ →
            X₁ c = 0 → X₂ c = 0 →
            Filter.Tendsto (fun t => (screenAreaDet2 X₁ X₂ t) ^ 2) (𝓝[<] F.L_aff) (𝓝 0)) ∧
        (∀ S : ConeGeneratorVacuumCollar4 φ B W₀ θ_star,
          IsInfiniteShearTiplerStrongCollar4 S))) ∧
  (∀ (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) (q : Fin 3 → Vec3)
      (δ_v : ℝ) (U_ang : Set Vec2),
    IsConformalTwistedSphereSeed φ B W₀ →
    IsOrientedOrthonormalTriad3 q →
    0 < δ_v → IsOpen U_ang →
      let Φ := stereoPullbackConf2 q φ
      let B_chart := stereoPullbackVec2 q B
      let W_chart : Vec2 → ℝ := fun x => W₀ (stereoFromTriad3 q x)
      (∃ G₀ : Vec4 → Fin 4 → Fin 4 → ℝ,
        IsLowRegSRHorizonChart4 δ_v U_ang Φ B_chart W_chart G₀) ∧
      (∀ G : Vec4 → Fin 4 → Fin 4 → ℝ,
        IsLowRegSRHorizonChart4 δ_v U_ang Φ B_chart W_chart G →
        (∀ u < (0 : ℝ), ∀ x ∈ U_ang,
          let L₃ := srHorizonGenVec4 B_chart
          (∀ σ : Fin 4,
            srHorizonCovDeriv4 G Φ B_chart L₃ L₃ u x σ =
              -(2 * W_chart x / (-u)) * L₃ u x σ) ∧
          (∀ a : Fin 2,
            srHorizonCovDeriv4 G Φ B_chart (srHorizonScreenVec4 Φ a) L₃ u x 1 = 0) ∧
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            srHorizonMetric4 Φ B_chart u x μ ν *
              srHorizonScreenVec4 Φ 1 u x μ *
              srHorizonCovDeriv4 G Φ B_chart L₃ (srHorizonScreenVec4 Φ 0) u x ν =
            (fderiv ℝ (fun x' => B_chart x' 0) x (stdBasisVec2 1) -
              fderiv ℝ (fun x' => B_chart x' 1) x (stdBasisVec2 0)) / (2 * u)) ∧
          (∀ a b : Fin 2,
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              srHorizonMetric4 Φ B_chart u x μ ν *
                srHorizonScreenVec4 Φ a u x μ *
                srHorizonCovDeriv4 G Φ B_chart (srHorizonScreenVec4 Φ b) L₃ u x ν =
              -((if a = b then 1 + fderiv ℝ Φ x (B_chart x) else 0) +
                (1 / 2 : ℝ) *
                  (fderiv ℝ (fun x' => B_chart x' a) x (stdBasisVec2 b) +
                    fderiv ℝ (fun x' => B_chart x' b) x (stdBasisVec2 a))) / (-u))) ∧
        (∀ (θ : ℝ → Vec3) (F : ConeScreenFrame4 B W₀ θ) (x : Vec2) (τ : ℝ),
          IsSphereConeGenerator B θ →
          x ∈ U_ang →
          θ τ = stereoFromTriad3 q x →
          let e_sph : Fin 2 → Vec3 := fun i =>
            ((1 + ‖x‖ ^ 2) / 2) •
              fderiv ℝ (stereoFromTriad3 q) x (stdBasisVec2 i)
          let U_rot : Fin 2 → Fin 2 → ℝ := fun c i => inner ℝ (F.u_sph c τ) (e_sph i)
          ∀ c d : Fin 2,
            Real.exp (-2 * τ) *
              (∑ i : Fin 2, ∑ j : Fin 2,
                U_rot c i *
                  srHorizonTidalMatrix2 G Φ B_chart (-Real.exp (-τ)) x i j *
                  U_rot d j) =
              coneTidalSym2 φ B W₀ F.u_sph θ τ c d)))

/-- **Claim 2 (Perturbation-Stable Universal Boundedness of Orthogonal Horizon Jacobi Fields on
Fine-Tuned Shlapentokh-Rothman Horizon Tuples):**
For every rotation bound `C_r > 0` and every active-band cutoff `a_band` (`arXiv:2204.09891`
Definition 18.4) with `0 < γ_cut ≤ min (1/4) ((1/2) exp (-(C_r + 1)))` (so polar rotation rates
`|r_±| > 1` are non-vanishing at both poles):
1. (**Smooth & `C³` Non-Emptiness**) There exist `C_φ_wit, C_e_wit, ε₁ > 0` such that for every
   `0 < ε ≤ ε₁`, there exists a smooth (`ContDiff ℝ ∞`) tuple `(φ, B, κ)` satisfying
   `IsFineTunedSRHorizonTuple a_band C_r C_φ_wit C_e_wit ε φ B κ` with constant normalized lapse
   rate `W₀ ≡ κ > 0`; and
2. (**Universal Orthogonal Jacobi Boundedness Across `S²`**) For **arbitrary** constants
   `C_φ, C_e > 0`, there exists `ε₀ > 0` such that for **every** `0 < ε ≤ ε₀`, **every** finite-
   regularity `C³` tuple `(φ, B, κ)` satisfying
   `IsFineTunedSRHorizonTuple a_band C_r C_φ C_e ε φ B κ`, and **every** horizon generator `θ` on
   `S²`:
   - every `C³` / `C¹_{v̂}`-transferred parallel-screen Jacobi solution `X`
     (`IsAffineScreenJacobi2 φ B (fun _ => κ) θ F X`) has uniformly bounded screen norm
     `‖X t‖² ≤ M` on `[c, F.L_aff)`, and
   - across every smooth local 4D pure-vacuum collar realization
     `S : ConeGeneratorVacuumCollar4 φ B (fun _ => κ) θ`, every 4D Jacobi field `V` orthogonal to
     `γ'` (`IsOrthogonalJacobiOn`) has uniformly bounded Lorentzian norm
     `S.g.form (γ t) (V t) (V t) ≤ M` on `[c, S.L_aff)`. -/
def Claim.fine_tuned_sr_horizon_orthogonal_jacobi_boundedness : Prop :=
  ∀ (C_r γ_cut : ℝ) (a_band : ℝ → ℝ),
    0 < C_r →
    IsSRActiveBandCutoff γ_cut a_band →
    γ_cut ≤ (1 / 2 : ℝ) * Real.exp (-(C_r + 1)) →
      (∃ (C_φ_wit C_e_wit ε₁ : ℝ),
        0 < C_φ_wit ∧ 0 < C_e_wit ∧ 0 < ε₁ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
          ∃ (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (κ : ℝ),
            ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ B ∧
            IsFineTunedSRHorizonTuple a_band C_r C_φ_wit C_e_wit ε φ B κ) ∧
      (∀ C_φ C_e : ℝ, 0 < C_φ → 0 < C_e →
        ∃ ε₀ > (0 : ℝ),
          ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            ∀ (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (κ : ℝ),
              IsFineTunedSRHorizonTuple a_band C_r C_φ C_e ε φ B κ →
              ∀ θ : ℝ → Vec3, IsSphereConeGenerator B θ →
                (∀ (F : ConeScreenFrame4 B (fun _ => κ) θ) (c : ℝ), c < F.L_aff →
                  ∀ X : ℝ → Vec2,
                    IsAffineScreenJacobi2 φ B (fun _ => κ) θ F X →
                    ∃ M : ℝ, ∀ t ∈ Set.Ico c F.L_aff, ‖X t‖ ^ 2 ≤ M) ∧
                (∀ S : ConeGeneratorVacuumCollar4 φ B (fun _ => κ) θ,
                  let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
                  ∀ c < S.L_aff,
                    ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                      IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) →
                      ∃ M : ℝ, ∀ t ∈ Set.Ico c S.L_aff, S.g.form (γ t) (V t) (V t) ≤ M))

end TruthMines.Results.TwistedSelfSimilarSingularity
