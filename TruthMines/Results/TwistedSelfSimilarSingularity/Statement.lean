/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Completeness
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Raychaudhuri
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Riccati
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Horizon-Generator Jacobi Classification, Universal Tipler Crushing, and Coriolis Collapse for Twisted Self-Similar Four-Dimensional Einstein Vacuum Cones

This module specifies `Claim.twisted_self_similar_singularity_classification`, connecting global
twisted self-similar horizon seeds `(B, W₀)` on the two-sphere `S²` directly to native
four-dimensional pure Einstein vacuum (`LorentzianMetric.IsVacuum`, `Ric(g) ≡ 0`) geometry,
intrinsic null optics (`NullOptics.expansion`, `NullOptics.shearSquared`), and native 4D
Lorentzian Jacobi fields (`Jacobi.IsJacobiOn`).

### External Background and Exact Attribution

* **Existential Singularity-Strength Remark (`arXiv:2204.09891`, `arXiv:2205.11715`, `C. R. Mécanique` 353):**
  Yakov Shlapentokh-Rothman, *Naked Singularities for the Einstein Vacuum Equations: The Interior
  Solution* (*Ann. of Math.* **201** (2025), `https://arxiv.org/abs/2204.09891`, Remark 1.3 &
  Footnote 4, p. 7; Section 18, pp. 149–163), *Twisted Self-Similarity and the Einstein Vacuum
  Equations* (*Commun. Math. Phys.* **401**(2) (2023), 2269–2325, `https://arxiv.org/abs/2205.11715`,
  Definition 5.1 eq. `(111)`, p. 2299), and *Weak cosmic censorship, trapped surfaces, and naked
  singularities for the Einstein vacuum equations* (*C. R. Mécanique* **353** (2025), 379–410,
  `https://doi.org/10.5802/crmeca.284`, §4.1, p. 398) remarked existentially (stating in the body
  of Remark 1.3 that *"we will not give the proofs here"*, while Footnote 4 recalls the physical
  volume-crushing interpretation of strong singularities) that *"for certain of the solutions
  produced by Theorem 1.3, there exists"* at least one future-incomplete null geodesic generator on
  the past self-similar horizon `H₀` exhibiting:
  1. divergent affine trace-free shear `∫ |χ̂| ds = ∞`,
  2. orthogonal Jacobi-field norm blow-up `sup |J| = ∞`, and
  3. Tipler two-dimensional screen volume crushing `|J₁♭ ∧ J₂♭|(s) → 0` for independent screen
     Jacobi fields vanishing at an initial parameter.
  (In `arXiv:2205.11715` Definition 5.1 eq. `(111)` with `B = -b` and `W₀ = 2 Ω ω̲`, the tangential
  constraint retains `-2 W₀ (2 + D_B) = -4 W₀ - 2 W₀ D_B` from affine generator reparameterization,
  giving `D_B(±e₃) = 4 W₀(±e₃)` at shear-free poles; the survey's printed eq. `(4.3)` omits the
  `-2 κ D_B` term.)
* **Homogeneous Plane-Wave / Lukash Literature (`hep-th/0212135`, `arXiv:2008.07801`, `arXiv:2108.00838`):**
  Along an invariant latitude circle with constant `W₀ ≡ κ`, the Penrose–Fermi limit belongs to
  the singular homogeneous Lukash plane-wave family studied by Siklos (1985), Blau & O'Loughlin
  (*Nucl. Phys. B* **654** (2003), 135–176, `https://arxiv.org/abs/hep-th/0212135`),
  Elbistan, Zhang, Gibbons & Horvathy (`https://arxiv.org/abs/2008.07801`), and Zhang, Elbistan &
  Horvathy (`https://arxiv.org/abs/2108.00838`), under the parameter dictionary
  `κ_L = |Ω_eff| / (2 (1 + σ_eff²))` and `C = |σ_eff| √((1 - σ_eff²)² + Ω_eff²) / (1 + σ_eff²)²`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators

namespace TruthMines.Results.TwistedSelfSimilarSingularity

open TruthMines.Core.Geometry.Lorentzian

/-- Four-dimensional Euclidean model space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional Euclidean ambient space `ℝ³` for the round unit two-sphere `S²`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Unit round two-sphere `S² = {x ∈ ℝ³ : ‖x‖ = 1}`. -/
def UnitSphere2 : Set Vec3 := Metric.sphere (0 : Vec3) 1

/-- Standard orthonormal basis vector `e_i ∈ ℝ³`. -/
def stdBasisVec3 (i : Fin 3) : Vec3 := EuclideanSpace.single i (1 : ℝ)

/-! ### 1. Round-`S²` Twisted Self-Similar Seed and Active-Band Vocabulary -/

/-- Orthogonal projection `v ↦ v - ⟪x, v⟫ x` onto `T_x S²` at `x ∈ S²`. -/
def sphereProj3 (x : Vec3) : Vec3 →L[ℝ] Vec3 :=
  ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ x).smulRight x

/-- Intrinsic round-`S²` covariant derivative endomorphism `P_x ∘ dB_x ∘ P_x` of a tangent vector
field `B` at `x ∈ S²`. -/
def sphereCovEndo3 (B : Vec3 → Vec3) (x : Vec3) : Vec3 →L[ℝ] Vec3 :=
  (sphereProj3 x).comp ((fderiv ℝ B x).comp (sphereProj3 x))

/-- Intrinsic round-`S²` divergence `div_{S²} B(x) = tr(P_x ∘ dB_x ∘ P_x)`. -/
def sphereDiv3 (B : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, inner ℝ (stdBasisVec3 i) (sphereCovEndo3 B x (stdBasisVec3 i))

/-- Intrinsic squared Hilbert–Schmidt norm `|(ℒ_B γ_{S²})^tf|_{S²}²(x)` of the trace-free symmetric
deformation tensor of `B` on `(S², γ_{S²})`. -/
def sphereShearSq3 (B : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (inner ℝ (stdBasisVec3 i) (sphereCovEndo3 B x (stdBasisVec3 j)) +
      inner ℝ (stdBasisVec3 j) (sphereCovEndo3 B x (stdBasisVec3 i)) -
      sphereDiv3 B x * inner ℝ (stdBasisVec3 i) (sphereProj3 x (stdBasisVec3 j))) ^ 2

/-- Smooth twisted self-similar horizon seed `(B, W₀)` on the round unit two-sphere `S²` solving
Shlapentokh-Rothman's tangential vacuum constraint (`arXiv:2205.11715`, Definition 5.1 eq. `(111)`
with `B = -b` and `W₀ = 2 Ω ω̲ > 0`) together with strictly negative principal cone expansions
`|S_B|² < 2 (2 + D_B)²` and `2 + D_B > 0` across `S²`. -/
def IsNonDegenerateTwistedSphereSeed (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) : Prop :=
  ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ W₀ ∧
    (∀ x ∈ UnitSphere2, inner ℝ x (B x) = 0) ∧
    (∀ x ∈ UnitSphere2, 0 < 2 + sphereDiv3 B x) ∧
    (∀ x ∈ UnitSphere2, 0 < W₀ x) ∧
    (∀ x ∈ UnitSphere2, sphereShearSq3 B x < 2 * (2 + sphereDiv3 B x) ^ 2) ∧
    (∀ x ∈ UnitSphere2,
      fderiv ℝ (sphereDiv3 B) x (B x) + sphereDiv3 B x +
        (1 / 2 : ℝ) * (sphereDiv3 B x) ^ 2 -
        2 * W₀ x * (2 + sphereDiv3 B x) +
        (1 / 4 : ℝ) * sphereShearSq3 B x = 0)

/-- Smooth cone-generator angular trajectory `θ : ℝ → S²` approaching the cone vertex as
`τ = -log(-u) → +∞` along `θ'(τ) = -B(θ(τ))`. -/
def IsSphereConeGenerator (B : Vec3 → Vec3) (θ : ℝ → Vec3) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∀ τ : ℝ, θ τ ∈ UnitSphere2) ∧
    ∀ τ : ℝ, HasDerivAt θ (-B (θ τ)) τ

/-- Axisymmetric ambient vector field `B(x) = f(x₃) (x₃ x - ‖x‖² e₃) + Ω₀(x₃) (e₃ × x)` on `ℝ³`,
restricting on `S²` in spherical coordinates `(sin ϑ cos φ, sin ϑ sin φ, cos ϑ)` to
`sin ϑ f(cos ϑ) ∂_ϑ + Ω₀(cos ϑ) ∂_φ`. -/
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

/-- Explicit degree-5 meridional polynomial family
`f_{κ, a}(z) = κ z (2 + (3/2)(1 - z²) + a (1 - z²)²)` satisfying `f_{κ, a}(±1) = ±2 κ`, automatic
polar divisibility `(1 - z²)² ∣ rhs_{eq.(111)}`, and `D_B(0) = -((7 + 2 a) / 2) κ`. -/
def degreeFiveMeridionalProfile (κ a z : ℝ) : ℝ :=
  κ * z * (2 + (3 / 2 : ℝ) * (1 - z ^ 2) + a * (1 - z ^ 2) ^ 2)

/-! ### 2. Native 4D Pure-Vacuum Penrose–Fermi Horizon-Generator Collar and Jacobi Vocabulary -/

/-- Native 4D Jacobi field along `γ` on `I_dom` that is everywhere `g`-orthogonal to `γ'`. -/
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

/-- Parallel-screen Frobenius norm squared `∑_{a,b} R(E_a, γ', γ', E_b)²` of the 4D Riemann tidal
endomorphism along `γ`. -/
def tidalFrobeniusSq
    (g : LorentzianMetric 𝓘(ℝ, Vec4) Vec4)
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : Vec4 → Type _))
    (hreg : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (htor : D.torsion = 0)
    (γ : ℝ → Vec4) (E : Fin 2 → (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t)) (t : ℝ) : ℝ :=
  let v := curveVelocity (I := 𝓘(ℝ, Vec4)) γ t
  ∑ a : Fin 2, ∑ b : Fin 2,
    (CurvatureOperator.loweredRiemann g.toPseudoRiemannianMetric D hreg htor (γ t)
      (fun | 0 => E a t | 1 => v | 2 => v | 3 => E b t)) ^ 2

/-- Native four-dimensional pure Einstein vacuum (`g.IsVacuum`, `Ric(g) ≡ 0`) spacetime collar on
`Vec4` geometrically realizing a specific sphere-cone generator `(B, W₀, θ)`:
- `L` is a global smooth future-directed affine eikonal (`g(L, ·) = -dΦ`) irrotational contracting
  null geodesic congruence tangent to `{Φ = 0}`;
- the central maximal null generator `γ` has future domain `(-∞, L_aff)` parameterized by the seed's
  exact affine clock `s'(τ) = exp (-τ - 2 ∫₀^τ W₀(θ u) du)` (`s(0) = 0`, `s(τ) → L_aff`);
- `u_sph` is an orthonormal screen frame along `θ` on `S²` evolving by the exact half-curl
  4D Fermi–Walker Coriolis transport law of `B`, and `hB_optical` pins all four entries of `L`'s 4D
  parallel-screen optical second fundamental form `g(E_scr c, D L (E_scr d))` along `γ` to the
  cone's symmetric second fundamental form on `S²` (uniquely determining the 4D tidal tensor
  `R(E_a, γ', γ', E_b)` via `NullOptics.covariant_optical_riccati`). -/
structure ConeGeneratorVacuumCollar4 (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) (θ : ℝ → Vec3) where
  g : LorentzianMetric 𝓘(ℝ, Vec4) Vec4
  hvac : g.IsVacuum
  T : TimeOrientation g
  D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : Vec4 → Type _)
  hmet : g.toPseudoRiemannianMetric.Compatible D
  htor : D.torsion = 0
  hreg : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U
  hric : ∀ p : Vec4, CurvatureOperator.ricciTensor D hreg htor p = 0
  Φ : Vec4 → ℝ
  hΦ_smooth : ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ Φ
  hΦ_reg : ∀ p : Vec4, mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) Φ p ≠ 0
  L : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) Vec4
  hL_smooth :
    ContMDiff 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4)).tangent ∞ (fun p => TotalSpace.mk' Vec4 p (L p))
  hL_ne : ∀ p : Vec4, L p ≠ 0
  hL_future : ∀ p : Vec4, g.FutureCausalAt (T.field p) (L p)
  hL_null : ∀ p : Vec4, g.form p (L p) (L p) = 0
  hL_geo : ∀ p : Vec4, D L p (L p) = 0
  hL_eikonal :
    ∀ (p : Vec4) (v : TangentSpace 𝓘(ℝ, Vec4) p),
      g.form p (L p) v = -mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) Φ p v
  hL_irrot : NullOptics.IsIrrotationalOn g D L Set.univ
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
  hincomplete : ¬ GeodesicFlow.FutureNullGeodesicallyComplete D hreg T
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
        -((if c = d then (1 : ℝ) else 0) +
          (1 / 2 : ℝ) *
            (inner ℝ (u_sph c τ) (sphereCovEndo3 B (θ τ) (u_sph d τ)) +
              inner ℝ (u_sph d τ) (sphereCovEndo3 B (θ τ) (u_sph c τ)))) / s_dot

/-- Intrinsic homothetic self-similarity (`ℒ_K g = 2 g`) and parallel-screen tidal blow-up on a 4D
vacuum generator collar `S`, with `K` tangent to `{Φ = 0}` and strictly spacelike off `γ` on
`{Φ = 0}` whenever the meridional divergence `D₀` is nonzero. -/
def HasTwistedHomothetyOnCollar4
    {B : Vec3 → Vec3} {W₀ : Vec3 → ℝ} {θ : ℝ → Vec3}
    (S : ConeGeneratorVacuumCollar4 B W₀ θ) (D₀ : ℝ) : Prop :=
  let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
  Filter.Tendsto (tidalFrobeniusSq S.g S.D S.hreg S.htor γ S.E_scr)
      (𝓝[<] S.L_aff) Filter.atTop ∧
    ∃ K : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) Vec4,
      ContMDiff 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4)).tangent ∞ (fun p => TotalSpace.mk' Vec4 p (K p)) ∧
      (∀ (p : Vec4) (X Y : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) Vec4),
        MDifferentiableAt 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4)).tangent
          (fun q => TotalSpace.mk' Vec4 q (X q)) p →
        MDifferentiableAt 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4)).tangent
          (fun q => TotalSpace.mk' Vec4 q (Y q)) p →
        S.g.toPseudoRiemannianMetric.lieMetric K X Y p = 2 * S.g.form p (X p) (Y p)) ∧
      (∀ p : Vec4, S.Φ p = 0 → mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) S.Φ p (K p) = 0) ∧
      (∀ p : Vec4, S.Φ p = 0 → 0 ≤ S.g.form p (K p) (K p)) ∧
      (D₀ ≠ 0 →
        ∀ p : Vec4, S.Φ p = 0 → p ∉ γ '' Set.Iio S.L_aff → 0 < S.g.form p (K p) (K p))

/-- Divergent affine shear and universal Tipler 2-volume crushing (`jacobiAreaSq → 0`) along the
central null generator `γ` of `S`. -/
def IsInfiniteShearTiplerStrongCollar4
    {B : Vec3 → Vec3} {W₀ : Vec3 → ℝ} {θ : ℝ → Vec3}
    (S : ConeGeneratorVacuumCollar4 B W₀ θ) : Prop :=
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

/-- Convergent affine shear, uniform boundedness of all orthogonal 4D Jacobi fields, and a strictly
positive Tipler-weak screen area limit (`jacobiAreaSq → A_lim > 0`) along `γ`. -/
def IsFiniteShearTiplerWeakCollar4
    {B : Vec3 → Vec3} {W₀ : Vec3 → ℝ} {θ : ℝ → Vec3}
    (S : ConeGeneratorVacuumCollar4 B W₀ θ) : Prop :=
  let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
  (∃ I_fin : ℝ,
      Filter.Tendsto
        (fun T_end : ℝ =>
          ∫ t in (0 : ℝ)..T_end, Real.sqrt (NullOptics.shearSquared S.D S.L (γ t)))
        (𝓝[<] S.L_aff) (𝓝 I_fin)) ∧
    (∀ c < S.L_aff,
      ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
        IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) →
        ∃ M : ℝ, ∀ t ∈ Set.Ico c S.L_aff, S.g.form (γ t) (V t) (V t) ≤ M) ∧
    (∀ c < S.L_aff,
      ∃ V₁ V₂ : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
      ∃ A_lim > (0 : ℝ),
        IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V₁ (Set.Iio S.L_aff) ∧
        IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V₂ (Set.Iio S.L_aff) ∧
        V₁ c = 0 ∧ V₂ c = 0 ∧
        Filter.Tendsto (jacobiAreaSq S.g γ V₁ V₂) (𝓝[<] S.L_aff) (𝓝 A_lim))

/-! ### 3. Main Horizon-Generator Jacobi & Tipler Classification Claim -/

/-- Complete four-dimensional Lorentzian classification of singularity strength, universal
non-axisymmetric Tipler crushing, Coriolis Jacobi collapse on Shlapentokh-Rothman active-band seeds,
and all-small-`κ` degree-5 realizations across all three Jacobi regimes. -/
def Claim.twisted_self_similar_singularity_classification : Prop :=
  /- Part I: Universal 4D `IsVacuum` Penrose–Fermi realization for every seed generator and
     universal existence (without any symmetry assumption) of an infinite-shear, Tipler-strong
     generator on `S²`. -/
  (∀ (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ),
    IsNonDegenerateTwistedSphereSeed B W₀ →
      (∀ θ : ℝ → Vec3, IsSphereConeGenerator B θ →
        Nonempty (ConeGeneratorVacuumCollar4 B W₀ θ)) ∧
      (∃ θ_star : ℝ → Vec3,
        IsSphereConeGenerator B θ_star ∧
        ∀ S : ConeGeneratorVacuumCollar4 B W₀ θ_star,
          IsInfiniteShearTiplerStrongCollar4 S)) ∧
  /- Part II: Axisymmetric polar Tipler-weakness, all-order invariant-circle 4D Jacobi trichotomy
     at `D₀ ≶ 2 w₀`, and three-circle topological obstruction to Jacobi blow-up. -/
  (∀ (f Ω₀ w_ax : ℝ → ℝ),
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ Ω₀ → ContDiff ℝ ∞ w_ax →
      let B := axisymmetricSphereField3 f Ω₀
      let W₀ : Vec3 → ℝ := fun x => w_ax (x 2)
      IsNonDegenerateTwistedSphereSeed B W₀ →
      /- (IIa) Polar attractors and global Tipler-weakness on every polar-convergent generator. -/
      (sphereDiv3 B (stdBasisVec3 2) = 4 * w_ax 1 ∧
        sphereDiv3 B (-stdBasisVec3 2) = 4 * w_ax (-1) ∧
        f 1 = 2 * w_ax 1 ∧
        f (-1) = -2 * w_ax (-1) ∧
        ∀ θ : ℝ → Vec3, IsSphereConeGenerator B θ →
          (Filter.Tendsto θ Filter.atTop (𝓝 (stdBasisVec3 2)) ∨
            Filter.Tendsto θ Filter.atTop (𝓝 (-stdBasisVec3 2))) →
          ∀ S : ConeGeneratorVacuumCollar4 B W₀ θ,
            IsFiniteShearTiplerWeakCollar4 S) ∧
      /- (IIb) Exact all-order 4D Jacobi trichotomy at `D₀ ≶ 2 w_ax(z₀)` & homothetic realization
         on every invariant latitude circle `z₀ ∈ (-1, 1)` (`f z₀ = 0`). -/
      (∀ z₀ ∈ Set.Ioo (-1 : ℝ) 1, f z₀ = 0 →
        let D₀ := -(1 - z₀ ^ 2) * deriv f z₀
        let w₀ := w_ax z₀
        ∀ x₀ ∈ UnitSphere2, x₀ 2 = z₀ →
          ∃ θ : ℝ → Vec3,
            IsSphereConeGenerator B θ ∧ θ 0 = x₀ ∧ (∀ τ : ℝ, (θ τ) 2 = z₀) ∧
            (∃ S_hom : ConeGeneratorVacuumCollar4 B W₀ θ,
              HasTwistedHomothetyOnCollar4 S_hom D₀) ∧
            ∀ S : ConeGeneratorVacuumCollar4 B W₀ θ,
              let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
              IsInfiniteShearTiplerStrongCollar4 S ∧
              (D₀ < 2 * w₀ →
                ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                  IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) →
                  Filter.Tendsto (fun t => S.g.form (γ t) (V t) (V t)) (𝓝[<] S.L_aff) (𝓝 0)) ∧
              (D₀ = 2 * w₀ →
                (∀ c < S.L_aff,
                  ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                    IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) →
                    ∃ M : ℝ, ∀ t ∈ Set.Ico c S.L_aff, S.g.form (γ t) (V t) (V t) ≤ M) ∧
                (∀ c < S.L_aff,
                  ∃ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                  ∃ L_lim > (0 : ℝ),
                    IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) ∧
                    V c = 0 ∧
                    Filter.Tendsto (fun t => S.g.form (γ t) (V t) (V t))
                      (𝓝[<] S.L_aff) (𝓝 L_lim))) ∧
              (2 * w₀ < D₀ →
                ∀ c < S.L_aff,
                  ∃ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                    IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) ∧
                    V c = 0 ∧
                    Filter.Tendsto (fun t => S.g.form (γ t) (V t) (V t))
                      (𝓝[<] S.L_aff) Filter.atTop)) ∧
      /- (IIc) At-most-two-zeros topological obstruction: zero generators anywhere on `S²` have
         unbounded orthogonal 4D Jacobi fields. -/
      ((∃ z₁ z₂ : ℝ, ∀ z ∈ Set.Ioo (-1 : ℝ) 1, f z = 0 → z = z₁ ∨ z = z₂) →
        ∀ θ : ℝ → Vec3, IsSphereConeGenerator B θ →
          ∀ S : ConeGeneratorVacuumCollar4 B W₀ θ,
            let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
            ∀ c < S.L_aff,
              ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) →
                ∃ M : ℝ, ∀ t ∈ Set.Ico c S.L_aff, S.g.form (γ t) (V t) (V t) ≤ M)) ∧
  /- Part III: Universal Coriolis Jacobi collapse and global absence of unbounded 4D Jacobi fields
     across all generators of Shlapentokh-Rothman active-band cutoff seeds (`0 < γ_cut ≤ 1/4`). -/
  (∀ (γ_cut : ℝ) (a_band : ℝ → ℝ),
    IsSRActiveBandCutoff γ_cut a_band →
      ∃ ε₀ > (0 : ℝ),
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          ∃ f Ω₀ w_ax : ℝ → ℝ,
            ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ Ω₀ ∧ ContDiff ℝ ∞ w_ax ∧
            (∀ z ∈ Set.Ioo (-1 : ℝ) 1, deriv Ω₀ z = ε * a_band z / (1 - z ^ 2)) ∧
            (∀ z ∈ Set.Ioo (-1 : ℝ) 1,
              deriv (fun u => (1 - u ^ 2) * f u) z =
                ε ^ 2 * ((1 / 2 : ℝ) * (a_band z) ^ 2 -
                  (1 / 4 : ℝ) * ∫ u in (-1 : ℝ)..1, (a_band u) ^ 2)) ∧
            let B := axisymmetricSphereField3 f Ω₀
            let W₀ : Vec3 → ℝ := fun x => w_ax (x 2)
            IsNonDegenerateTwistedSphereSeed B W₀ ∧
            (∃ z₀ ∈ Set.Ioo (-Real.cos (2 * γ_cut)) (Real.cos (2 * γ_cut)),
              {z ∈ Set.Ioo (-1 : ℝ) 1 | f z = 0} = {z₀} ∧
              -(1 - z₀ ^ 2) * deriv f z₀ < 0) ∧
            (∀ θ : ℝ → Vec3, IsSphereConeGenerator B θ →
              ∀ S : ConeGeneratorVacuumCollar4 B W₀ θ,
                let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
                ∀ c < S.L_aff,
                  ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                    IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) →
                    ∃ M : ℝ, ∀ t ∈ Set.Ico c S.L_aff, S.g.form (γ t) (V t) (V t) ≤ M)) ∧
  /- Part IV: Closed-form strictly `κ`-self-similar (`W₀ ≡ κ`) degree-5 realizations across all
     three regimes for EVERY `0 < κ ≤ 1/200`. -/
  (∀ κ : ℝ, 0 < κ → κ ≤ 1 / 200 →
    /- (IVa) `a = 0`: single-equator Coriolis Jacobi collapse & global Jacobi boundedness on `S²`. -/
    (∃ Ω_sup : ℝ → ℝ,
      ContDiff ℝ ∞ Ω_sup ∧
      let f_sup := degreeFiveMeridionalProfile κ 0
      let B_sup := axisymmetricSphereField3 f_sup Ω_sup
      let W_kap : Vec3 → ℝ := fun _ => κ
      IsNonDegenerateTwistedSphereSeed B_sup W_kap ∧
      {z ∈ Set.Ioo (-1 : ℝ) 1 | f_sup z = 0} = {(0 : ℝ)} ∧
      (∀ θ : ℝ → Vec3, IsSphereConeGenerator B_sup θ →
        ∀ S : ConeGeneratorVacuumCollar4 B_sup W_kap θ,
          let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
          ((θ 0) 2 = 0 →
            IsInfiniteShearTiplerStrongCollar4 S ∧
            ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
              IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) →
              Filter.Tendsto (fun t => S.g.form (γ t) (V t) (V t)) (𝓝[<] S.L_aff) (𝓝 0)) ∧
          ((θ 0) 2 ≠ 0 → IsFiniteShearTiplerWeakCollar4 S))) ∧
    /- (IVb) `a = -11/2`: exactly three invariant circles hitting critical Jacobi balance at `0`. -/
    (∃ (z_crit : ℝ) (Ω_crit : ℝ → ℝ),
      0 < z_crit ∧ z_crit < 1 ∧ ContDiff ℝ ∞ Ω_crit ∧
      let f_crit := degreeFiveMeridionalProfile κ (-11 / 2 : ℝ)
      let B_crit := axisymmetricSphereField3 f_crit Ω_crit
      let W_kap : Vec3 → ℝ := fun _ => κ
      IsNonDegenerateTwistedSphereSeed B_crit W_kap ∧
      {z ∈ Set.Ioo (-1 : ℝ) 1 | f_crit z = 0} = {-z_crit, (0 : ℝ), z_crit} ∧
      -(1 - (0 : ℝ) ^ 2) * deriv f_crit 0 = 2 * κ) ∧
    /- (IVc) `a = -13/2`: exactly three invariant circles realizing all three Remark 1.3 properties
       (infinite affine shear, Tipler crushing `jacobiAreaSq → 0`, and `g(V, V) → +∞`) at `0`. -/
    (∃ (z_sub : ℝ) (Ω_sub : ℝ → ℝ),
      0 < z_sub ∧ z_sub < 1 ∧ ContDiff ℝ ∞ Ω_sub ∧
      let f_sub := degreeFiveMeridionalProfile κ (-13 / 2 : ℝ)
      let B_sub := axisymmetricSphereField3 f_sub Ω_sub
      let W_kap : Vec3 → ℝ := fun _ => κ
      IsNonDegenerateTwistedSphereSeed B_sub W_kap ∧
      {z ∈ Set.Ioo (-1 : ℝ) 1 | f_sub z = 0} = {-z_sub, (0 : ℝ), z_sub} ∧
      ∀ x₀ ∈ UnitSphere2, x₀ 2 = 0 →
        ∃ θ : ℝ → Vec3, IsSphereConeGenerator B_sub θ ∧ θ 0 = x₀ ∧
          ∀ S : ConeGeneratorVacuumCollar4 B_sub W_kap θ,
            let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
            IsInfiniteShearTiplerStrongCollar4 S ∧
            ∀ c < S.L_aff,
              ∃ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
                IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio S.L_aff) ∧
                V c = 0 ∧
                Filter.Tendsto (fun t => S.g.form (γ t) (V t) (V t))
                  (𝓝[<] S.L_aff) Filter.atTop))

end TruthMines.Results.TwistedSelfSimilarSingularity
