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
# Universal Conformal Tipler Crushing, Low-Regularity Horizon Transfer, and Perturbation-Stable Orthogonal Jacobi Boundedness on Fine-Tuned Twisted Self-Similar Four-Dimensional Vacuum Cones

This module specifies two unbundled native four-dimensional Lorentzian claims addressing the
horizon-generator geometry of twisted self-similar Einstein vacuum naked singularities:

1. `Claim.universal_conformal_tipler_crushing`:
   - For **every** smooth conformal metric `e^{2φ} γ_{S²}` on `S²` and **every** smooth
     non-degenerate twisted horizon seed `(B, W₀)` solving the tangential vacuum Raychaudhuri
     constraint (`arXiv:2204.09891` eq. `(625)`, `arXiv:2205.11715` Definition 5.1 eq. `(111)` with
     `B = -b` and `W₀ = 2 Ω ω̲ > 0`), without any symmetry assumption or round-metric restriction,
     every generator trajectory admits a native 4D pure-vacuum (`LorentzianMetric.IsVacuum`)
     spacetime collar realization, and **at least one** horizon generator exhibits both
     non-integrable affine shear (`∫ |χ̂| ds = ∞`) and Tipler-strong two-dimensional screen volume
     crushing (`jacobiAreaSq → 0`).
   - Furthermore, on **low-regularity `C¹_{v̂} C³_{u, x}` lapse-renormalized horizon charts** of the
     exact form of `arXiv:2204.09891` Lemma 18.6 eq. `(679)` and eqs. `(682)–(683)` (covering the
     `C^{1, s}_{v̂} C^N_{u, S²}` regularity of Theorem 1.3 across `{v̂ = 0}` without requiring
     `∂_{v̂}² g`), the tangential Levi-Civita connection along `{v̂ = 0}` induces generator
     acceleration, Fermi–Walker screen rotation, optical second fundamental form, and tangential
     Riemann tidal endomorphism that are **pointwise independent** of all free transverse
     `v̂`-derivatives `(∂_{v̂} g_{ab}, ∂_{v̂} g_{ua})|_{v̂ = 0}`.

2. `Claim.fine_tuned_sr_horizon_coriolis_stability_and_threshold`:
   - For **actual fine-tuned Shlapentokh-Rothman horizon tuples** (`arXiv:2204.09891`
     Definition 18.4 & Lemma 18.3, retaining the conformally round metric `e^{2φ} γ_{S²}`,
     **constant** normalized lapse rate `W₀ ≡ κ > 0`, polar rotation parameter `|r| ≤ C_r`, and
     arbitrary smooth **non-axisymmetric shift remainder `e`** with `‖e‖_{C²(S²)} ≤ C_e ε^{5/2}`
     solving the exact conformal constraint), the class is non-empty and **no horizon generator
     anywhere on `S²` carries an unbounded orthogonal 4D Jacobi field** across any 4D realization.
   - Conversely, relaxing the single-belt active-band profile to a three-circle constant-`κ`
     profile (`degreeFiveMeridionalProfile κ (-13/2)` for `0 < κ ≤ 1/200`) produces a constant-`κ`
     4D vacuum horizon generator simultaneously exhibiting infinite affine shear, Tipler 2-volume
     crushing, and orthogonal 4D Jacobi norm blow-up.

### Exact Primary-Source Attribution

* In *Ann. of Math.* **201** (2025) (`https://arxiv.org/abs/2204.09891`, Remark 1.3 & Footnote 4,
  p. 7) and *C. R. Mécanique* **353** (2025) (`https://doi.org/10.5802/crmeca.284`, §4.1, p. 398),
  Shlapentokh-Rothman remarks (stating *"we will not give the proofs here"*) that *"for certain of
  the solutions produced by Theorem 1.3, there exists future inextendible null geodesic `ϕ(s)`"*
  converging to the singularity along which (1) a Jacobi field blows up (`|J| → ∞`), (2) Tipler
  2-volume crushing holds, and (3) shear is non-integrable. Remark 1.3 does **not** restrict `ϕ`
  to be a generator of the past horizon `H₀ = {v̂ = 0}` or restrict `J` in (1) to be orthogonal to
  `ϕ'`. The claims below specifically analyze **generators of `H₀` and orthogonal 4D Jacobi
  fields**, proving that on `H₀` every fine-tuned Definition 18.4 / Lemma 18.3 tuple has at least
  one infinite-shear Tipler-strong generator while rapid polar Coriolis rotation (`|r_±| ≳ |log γ|`)
  and single-equator active-belt repulsion prevent orthogonal Jacobi blow-up on all generators of
  `H₀` (whereas three-circle horizon seeds with `D₀ > 2 κ` realize orthogonal Jacobi blow-up on
  `H₀` itself).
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

/-- Two-dimensional isothermal chart space `ℝ²` for `S²`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Unit two-sphere `S² = {x ∈ ℝ³ : ‖x‖ = 1}`. -/
def UnitSphere2 : Set Vec3 := Metric.sphere (0 : Vec3) 1

/-- Standard orthonormal basis vector `e_i ∈ ℝ⁴`. -/
def stdBasisVec4 (i : Fin 4) : Vec4 := EuclideanSpace.single i (1 : ℝ)

/-- Standard orthonormal basis vector `e_i ∈ ℝ³`. -/
def stdBasisVec3 (i : Fin 3) : Vec3 := EuclideanSpace.single i (1 : ℝ)

/-- Standard orthonormal basis vector `e_a ∈ ℝ²`. -/
def stdBasisVec2 (a : Fin 2) : Vec2 := EuclideanSpace.single a (1 : ℝ)

/-! ### 1. Conformally Round `S²` Twisted Horizon Seeds and Fine-Tuned SR Tuples -/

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

/-- Smooth twisted self-similar horizon seed `(φ, B, W₀)` on `(S², e^{2φ} γ_{S²})` solving
Shlapentokh-Rothman's tangential vacuum Raychaudhuri constraint (`arXiv:2204.09891` eq. `(625)`,
`arXiv:2205.11715` Definition 5.1 eq. `(111)` with `B = -b`, `W₀ = 2 Ω ω̲ > 0`, and
`D_{φ, B} = div_{e^{2φ} γ_{S²}} B`), with strictly contracting principal cone rates
`|S_B|² < 2 (2 + D_{φ, B})²` and `2 + D_{φ, B} > 0` across `S²`. -/
def IsConformalTwistedSphereSeed (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ W₀ ∧
    (∀ x ∈ UnitSphere2, inner ℝ x (B x) = 0) ∧
    (∀ x ∈ UnitSphere2, 0 < 2 + sphereConfDiv3 φ B x) ∧
    (∀ x ∈ UnitSphere2, 0 < W₀ x) ∧
    (∀ x ∈ UnitSphere2, sphereShearSq3 B x < 2 * (2 + sphereConfDiv3 φ B x) ^ 2) ∧
    (∀ x ∈ UnitSphere2,
      fderiv ℝ (sphereConfDiv3 φ B) x (B x) + sphereConfDiv3 φ B x +
        (1 / 2 : ℝ) * (sphereConfDiv3 φ B x) ^ 2 -
        2 * W₀ x * (2 + sphereConfDiv3 φ B x) +
        (1 / 4 : ℝ) * sphereShearSq3 B x = 0)

/-- Smooth cone-generator angular trajectory `θ : ℝ → S²` approaching the cone vertex as
`τ = -log(-u) → +∞` along `θ'(τ) = -B(θ(τ))` (`= +b|_{S²_{-1, 0}}(θ(τ))`). -/
def IsSphereConeGenerator (B : Vec3 → Vec3) (θ : ℝ → Vec3) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∀ τ : ℝ, θ τ ∈ UnitSphere2) ∧
    ∀ τ : ℝ, HasDerivAt θ (-B (θ τ)) τ

/-- Axisymmetric ambient vector field `B(x) = f(x₃) (x₃ x - ‖x‖² e₃) + Ω₀(x₃) (e₃ × x)` on `ℝ³`. -/
def axisymmetricSphereField3 (f Ω₀ : ℝ → ℝ) (x : Vec3) : Vec3 :=
  f (x 2) • (x 2 • x - ‖x‖ ^ 2 • stdBasisVec3 2) +
    Ω₀ (x 2) • (-(x 1) • stdBasisVec3 0 + (x 0) • stdBasisVec3 1)

/-- Shlapentokh-Rothman active-band cutoff `a_band : ℝ → [0, 1]` in `z = cos ϑ` (`arXiv:2204.09891`
Definition 18.4, p. 153): `0 < γ_cut ≤ 1/4`, vanishing on the polar caps `|z| ≥ cos γ_cut`, and
identically `1` on the active equatorial belt `|z| ≤ cos (2 γ_cut)`. -/
def IsSRActiveBandCutoff (γ_cut : ℝ) (a_band : ℝ → ℝ) : Prop :=
  0 < γ_cut ∧ γ_cut ≤ 1 / 4 ∧ ContDiff ℝ ∞ a_band ∧
    (∀ z : ℝ, 0 ≤ a_band z ∧ a_band z ≤ 1) ∧
    (∀ z : ℝ, Real.cos γ_cut ≤ |z| → a_band z = 0) ∧
    (∀ z : ℝ, |z| ≤ Real.cos (2 * γ_cut) → a_band z = 1)

/-- Perturbed conformal non-axisymmetric fine-tuned horizon tuple `(φ, B, κ)` faithfully modeling
`arXiv:2204.09891` Definition 18.4 (p. 153), Lemma 18.3 eqs. `(644)–(647)` (p. 154), and
Theorem 18.1 (p. 161):
- `W₀ ≡ κ > 0` is a **constant** normalized horizon lapse rate satisfying
  `|κ - (1/16) ε² Λ| ≤ C_e ε^{5/2}` (`Λ = ∫_{-1}^1 a_band(u)² du`);
- `(S², e^{2φ} γ_{S²})` is conformally round with `‖φ‖_{C²(S²)} ≤ C_φ ε²`;
- `B` decomposes into the leading active-band field `axisymmetricSphereField3 f_lead Ω_lead`
  (with rotation offset `|r_rot| ≤ C_r` at `z = 0`, `Ω_lead'(z) = ε a_band(z) / (1 - z²)`, and
  `((1 - z²) f_lead(z))' = ε² ((1/2) a_band(z)² - (1/4) Λ)`) plus an **arbitrary smooth
  non-axisymmetric tangent remainder `e_rem`** with `‖e_rem‖_{C²(S²)} ≤ C_e ε^{5/2}`;
- `(φ, B, fun _ => κ)` solves the exact conformal vacuum constraint `IsConformalTwistedSphereSeed`. -/
def IsFineTunedSRHorizonTuple
    (a_band : ℝ → ℝ) (C_r C_φ C_e ε : ℝ)
    (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (κ : ℝ) : Prop :=
  let Λ := ∫ u in (-1 : ℝ)..1, (a_band u) ^ 2
  0 < κ ∧
    |κ - (1 / 16 : ℝ) * ε ^ 2 * Λ| ≤ C_e * ε ^ (5 / 2 : ℝ) ∧
    IsConformalTwistedSphereSeed φ B (fun _ => κ) ∧
    (∀ x ∈ UnitSphere2,
      |φ x| ≤ C_φ * ε ^ 2 ∧
      ‖fderiv ℝ φ x‖ ≤ C_φ * ε ^ 2 ∧
      ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C_φ * ε ^ 2) ∧
    ∃ (r_rot : ℝ) (f_lead Ω_lead : ℝ → ℝ) (e_rem : Vec3 → Vec3),
      |r_rot| ≤ C_r ∧
      ContDiff ℝ ∞ f_lead ∧ ContDiff ℝ ∞ Ω_lead ∧ ContDiff ℝ ∞ e_rem ∧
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
        ‖fderiv ℝ (fderiv ℝ e_rem) x‖ ≤ C_e * ε ^ (5 / 2 : ℝ))

/-- Explicit degree-5 meridional polynomial family
`f_{κ, a}(z) = κ z (2 + (3/2)(1 - z²) + a (1 - z²)²)`. -/
def degreeFiveMeridionalProfile (κ a z : ℝ) : ℝ :=
  κ * z * (2 + (3 / 2 : ℝ) * (1 - z ^ 2) + a * (1 - z ^ 2) ^ 2)

/-! ### 2. Trimmed Conformal 4D Pure-Vacuum Collar and `C¹_{v̂}` Horizon Transfer Vocabulary -/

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

/-- Trimmed native four-dimensional pure Einstein vacuum (`g.IsVacuum`) spacetime collar on `Vec4`
geometrically realizing a conformal sphere-cone generator `(φ, B, W₀, θ)`:
- `L` is a global smooth future-directed affine eikonal (`g(L, ·) = -dΦ`) contracting null geodesic
  congruence tangent to `{Φ = 0}`;
- the central maximal null generator `γ` has future domain `(-∞, L_aff)` parameterized by the seed's
  affine clock `s'(τ) = exp (-τ - 2 ∫₀^τ W₀(θ u) du)` (`s(0) = 0`, `s(τ) → L_aff`);
- `u_sph` is a round-orthonormal tangent frame along `θ` on `S²` (so `e^{-φ(θ(τ))} u_sph` is
  `e^{2φ} γ_{S²}`-orthonormal) evolving by the conformal-invariant half-curl 4D Fermi–Walker
  transport law of `B`, and `hB_optical` pins all four entries of `L`'s 4D parallel-screen optical
  second fundamental form along `γ` to the conformal cone's symmetric second fundamental form on
  `(S², e^{2φ} γ_{S²})`. -/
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
  hu_smooth : ∀ a : Fin 2, ContDiff ℝ ∞ (u_sph a)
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
        -((if c = d then 1 + fderiv ℝ φ (θ τ) (B (θ τ)) else 0) +
          (1 / 2 : ℝ) *
            (inner ℝ (u_sph c τ) (sphereCovEndo3 B (θ τ) (u_sph d τ)) +
              inner ℝ (u_sph d τ) (sphereCovEndo3 B (θ τ) (u_sph c τ)))) / s_dot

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

/-- Low-regularity (`ContDiffOn ℝ 1`, covering `C^{1, s}_{v̂} C^N_{u, S²}` of `arXiv:2204.09891`
Theorem 1.3(1) & Lemma 18.6 eq. `(679)`) lapse-renormalized horizon metric chart `G` whose
boundary trace at `{v̂ = 0}` is `srHorizonMetric4 Φ B_chart` and whose boundary transverse
`v̂`-derivatives `K_vh μ ν = ∂_{v̂} G_{μ ν}|_{v̂ = 0}` are `C¹` tangentially in `(u, x)` and satisfy
the lapse-acceleration relation of eqs. `(682)–(683)` (`W_chart = 2 Ω ω̲|_{v̂ = 0}`). -/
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
        (B_chart x 1) ^ 2 * K_vh 3 3 = 8 * u * W_chart x)

/-! ### 3. Unbundled Main Claims -/

/-- **Claim 1 (Universal Conformal Non-Axisymmetric Tipler Crushing & `C¹_{v̂}` Horizon Transfer):**
1. For every smooth conformal metric `e^{2φ} γ_{S²}` on `S²` and every smooth non-degenerate
   twisted horizon seed `(B, W₀)` solving the tangential vacuum Raychaudhuri constraint (with no
   symmetry assumption or constant-`W₀` restriction), every cone generator `θ` admits a native 4D
   pure-vacuum (`LorentzianMetric.IsVacuum`) collar realization, and **at least one** generator
   `θ_star` on `S²` exhibits both non-integrable affine shear and Tipler-strong 2-volume crushing
   across every 4D realization.
2. On every `C¹_{v̂} C³_{u, x}` lapse-renormalized horizon chart `G` of the form of
   `arXiv:2204.09891` Lemma 18.6 eq. `(679)` and eqs. `(682)–(683)` (covering `C^{1, s}_{v̂}`
   glued spacetimes of Theorem 1.3 without `∂_{v̂}² G`), the class is non-empty and the tangential
   Levi-Civita connection along `{v̂ = 0}` produces generator acceleration, conformal-invariant
   Fermi–Walker screen rotation, conformal optical second fundamental form, and tangential Riemann
   tidal matrix that are **pointwise independent** of all free transverse `v̂`-derivatives. -/
def Claim.universal_conformal_tipler_crushing : Prop :=
  (∀ (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ),
    IsConformalTwistedSphereSeed φ B W₀ →
      (∀ θ : ℝ → Vec3, IsSphereConeGenerator B θ →
        Nonempty (ConeGeneratorVacuumCollar4 φ B W₀ θ)) ∧
      (∃ θ_star : ℝ → Vec3,
        IsSphereConeGenerator B θ_star ∧
        ∀ S : ConeGeneratorVacuumCollar4 φ B W₀ θ_star,
          IsInfiniteShearTiplerStrongCollar4 S)) ∧
  (∀ (δ_v : ℝ) (U_ang : Set Vec2) (Φ : Vec2 → ℝ) (B_chart : Vec2 → Vec2) (W_chart : Vec2 → ℝ),
    0 < δ_v → IsOpen U_ang →
    ContDiffOn ℝ 3 Φ U_ang → ContDiffOn ℝ 3 B_chart U_ang → ContDiffOn ℝ 2 W_chart U_ang →
      (∃ G₀ : Vec4 → Fin 4 → Fin 4 → ℝ,
        IsLowRegSRHorizonChart4 δ_v U_ang Φ B_chart W_chart G₀) ∧
      (∀ G : Vec4 → Fin 4 → Fin 4 → ℝ,
        IsLowRegSRHorizonChart4 δ_v U_ang Φ B_chart W_chart G →
        ∀ u < (0 : ℝ), ∀ x ∈ U_ang,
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
      (∀ G₁ G₂ : Vec4 → Fin 4 → Fin 4 → ℝ,
        IsLowRegSRHorizonChart4 δ_v U_ang Φ B_chart W_chart G₁ →
        IsLowRegSRHorizonChart4 δ_v U_ang Φ B_chart W_chart G₂ →
        ∀ u < (0 : ℝ), ∀ x ∈ U_ang, ∀ a b : Fin 2,
          srHorizonTidalMatrix2 G₁ Φ B_chart u x a b =
            srHorizonTidalMatrix2 G₂ Φ B_chart u x a b))

/-- **Claim 2 (Perturbation-Stable Absence of Unbounded Orthogonal Horizon Jacobi Fields on
Fine-Tuned Shlapentokh-Rothman Tuples & Three-Circle Blow-Up Threshold):**
1. For every rotation bound `C_r > 0` and every active-band cutoff `a_band` (`arXiv:2204.09891`
   Definition 18.4) with `0 < γ_cut ≤ min (1/8) ((1/2) exp (-(C_r + 1)))` (so polar rotation rates
   `|r_±| > 1` are non-vanishing at both poles):
   - there exist `C_φ_wit, C_e_wit, ε₁ > 0` such that `IsFineTunedSRHorizonTuple` is **non-empty**
     for every `0 < ε ≤ ε₁` (with constant normalized lapse rate `W₀ ≡ κ > 0`); and
   - for **arbitrary** perturbation constants `C_φ, C_e > 0`, there exists `ε₀ > 0` such that for
     **every** `0 < ε ≤ ε₀` and **every** perturbed conformal non-axisymmetric tuple `(φ, B, κ)`
     satisfying `IsFineTunedSRHorizonTuple a_band C_r C_φ C_e ε φ B κ`, **no horizon generator
     anywhere on `S²` carries an unbounded orthogonal 4D Jacobi field** across any 4D realization.
2. Conversely, for every constant `0 < κ ≤ 1/200`, relaxing the single-belt active-band profile to
   the smooth three-circle profile `degreeFiveMeridionalProfile κ (-13/2)` (`D₀ = 3 κ > 2 κ` at the
   equator) yields a constant-`κ` horizon seed (`φ ≡ 0`) admitting an equatorial generator that
   simultaneously exhibits infinite affine shear, Tipler 2-volume crushing, and orthogonal 4D
   Jacobi norm blow-up. -/
def Claim.fine_tuned_sr_horizon_coriolis_stability_and_threshold : Prop :=
  (∀ (C_r γ_cut : ℝ) (a_band : ℝ → ℝ),
    0 < C_r →
    IsSRActiveBandCutoff γ_cut a_band →
    γ_cut ≤ (1 / 2 : ℝ) * Real.exp (-(C_r + 1)) →
      (∃ (C_φ_wit C_e_wit ε₁ : ℝ),
        0 < C_φ_wit ∧ 0 < C_e_wit ∧ 0 < ε₁ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
          ∃ (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (κ : ℝ),
            IsFineTunedSRHorizonTuple a_band C_r C_φ_wit C_e_wit ε φ B κ) ∧
      (∀ C_φ C_e : ℝ, 0 < C_φ → 0 < C_e →
        ∃ ε₀ > (0 : ℝ),
          ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            ∀ (φ : Vec3 → ℝ) (B : Vec3 → Vec3) (κ : ℝ),
              IsFineTunedSRHorizonTuple a_band C_r C_φ C_e ε φ B κ →
              ∀ θ : ℝ → Vec3, IsSphereConeGenerator B θ →
                ∀ S : ConeGeneratorVacuumCollar4 φ B (fun _ => κ) θ,
                  let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
                  ∀ c < S.L_aff,
                    ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                      IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) →
                      ∃ M : ℝ, ∀ t ∈ Set.Ico c S.L_aff, S.g.form (γ t) (V t) (V t) ≤ M)) ∧
  (∀ κ : ℝ, 0 < κ → κ ≤ 1 / 200 →
    ∃ (z_sub : ℝ) (Ω_sub : ℝ → ℝ),
      0 < z_sub ∧ z_sub < 1 ∧ ContDiff ℝ ∞ Ω_sub ∧
      let f_sub := degreeFiveMeridionalProfile κ (-13 / 2 : ℝ)
      let B_sub := axisymmetricSphereField3 f_sub Ω_sub
      let φ_zero : Vec3 → ℝ := fun _ => 0
      let W_kap : Vec3 → ℝ := fun _ => κ
      IsConformalTwistedSphereSeed φ_zero B_sub W_kap ∧
      {z ∈ Set.Ioo (-1 : ℝ) 1 | f_sub z = 0} = {-z_sub, (0 : ℝ), z_sub} ∧
      ∀ x₀ ∈ UnitSphere2, x₀ 2 = 0 →
        ∃ θ : ℝ → Vec3, IsSphereConeGenerator B_sub θ ∧ θ 0 = x₀ ∧
          ∀ S : ConeGeneratorVacuumCollar4 φ_zero B_sub W_kap θ,
            let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
            IsInfiniteShearTiplerStrongCollar4 S ∧
            ∀ c < S.L_aff,
              ∃ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) ∧
                V c = 0 ∧
                Filter.Tendsto (fun t => S.g.form (γ t) (V t) (V t))
                  (𝓝[<] S.L_aff) Filter.atTop)

end TruthMines.Results.TwistedSelfSimilarSingularity
