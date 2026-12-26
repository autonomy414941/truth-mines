/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Completeness
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Raychaudhuri
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Singularity Strength, Coriolis Cancellation, and Critical Precession Threshold for Twisted Self-Similar Four-Dimensional Einstein Vacuum Horizons

This module specifies `Claim.twisted_self_similar_singularity_classification`, resolving and
sharpening the unproved singularity-strength assertions of **Yakov Shlapentokh-Rothman** along the
past light cone / Cauchy-horizon generators of four-dimensional pure Einstein vacuum
(`Ric(g) = 0`) twisted self-similar naked-singularity interiors:

* **Shlapentokh-Rothman**, *Naked Singularities for the Einstein Vacuum Equations: The Interior
  Solution* (`arXiv:2204.09891`, Remark 1.3 & Footnote 4, p. 7), *Twisted Self-Similarity and the
  Einstein Vacuum Equations* (*Commun. Math. Phys.* **401**(2) (2023), 2269–2325,
  `arXiv:2205.11715`, §1.2 & Definition 5.1 eq. `(111)`, p. 2299), and *Weak cosmic censorship,
  trapped surfaces, and naked singularities for the Einstein vacuum equations* (*C. R. Mécanique*
  **353** (2025), 379–410, `10.5802/crmeca.284`, §4.1 p. 398 & eq. `(4.3)` p. 400) stated
  heuristically (noting in Footnote 4 of `arXiv:2204.09891` that no proof was given there) that
  future-incomplete null geodesic generators approaching the twisted self-similar vertex along the
  null boundary `H₀` satisfy:
  1. infinite `L¹` affine trace-free shear `∫ |χ̂| ds = ∞`,
  2. Jacobi-field norm blow-up `sup |J| = ∞`, and
  3. Tipler volume crushing `|J₁♭ ∧ J₂♭|(s) → 0` for independent screen Jacobi fields vanishing at
     an initial parameter.

We establish both the native four-dimensional pure Einstein vacuum (`LorentzianMetric.IsVacuum`)
Penrose-limit spacetime classification with its sharp precession threshold and the global
topological-dynamical generator dichotomy on the round two-sphere `(S², γ_{S²})`:

1. **Native 4D Pure-Vacuum Twisted Self-Similar Spacetime Family and Sharp Precession Trichotomy
   at `|Ω| = 2 |σ| √(1 - σ²)`:**
   For every normalized shear amplitude `σ ∈ (-1, 1) \ {0}` and twist precession rate `Ω ∈ ℝ`,
   there exists a smooth time-oriented four-dimensional pure Einstein vacuum spacetime `(Vec4, g, T)`
   (`g.IsVacuum`, `Ric(g) ≡ 0`) carrying an intrinsic homothetic vector field `K` (`ℒ_K g = 2 g`
   via `PseudoRiemannianMetric.lieMetric`), a smooth level-set null hypersurface `H₀ = {Φ = 0}` to
   which `K` is tangent and strictly spacelike off the central generator whenever `|Ω| ≠ 2 |σ|`,
   and a global future-directed affine irrotational null geodesic congruence `L` whose maximal
   future-incomplete central null generator `γ` (`geodesicTimeDomain = (-∞, 1)`) always exhibits
   parallel-frame tidal Riemann blow-up, divergent affine shear `∫₀¹ √shearSquared dt = ∞`, and
   Tipler-strong intrinsic Jacobi area crushing `jacobiAreaSq → 0`, while its orthogonal native 4D
   `Jacobi.IsJacobiOn` fields obey a sharp three-way split at `|Ω| = 2 |σ| √(1 - σ²)`:
   - **Subcritical (`|Ω| < 2 |σ| √(1 - σ²)`)**: for every `c < 1`, there exists an orthogonal
     Jacobi field vanishing at `c` with `g(J(t), J(t)) → +∞` as `t → 1⁻`;
   - **Critical (`|Ω| = 2 |σ| √(1 - σ²)`)**: every orthogonal Jacobi field is uniformly bounded on
     `[c, 1)`, and for every `c < 1` some orthogonal Jacobi field vanishing at `c` converges to a
     strictly positive finite limit `L_lim > 0`;
   - **Supercritical (`|Ω| > 2 |σ| √(1 - σ²)`)**: **every** orthogonal native 4D Jacobi field
     (whether vanishing at `c` or not) collapses in Lorentzian norm to `0` as `t → 1⁻`—including in
     the strictly spacelike-twist window `2 |σ| √(1 - σ²) < |Ω| < 2 |σ|`.
2. **Global Round-`S²` Twisted Self-Similar Seed Dichotomy, Three-Circle Obstruction, and
   Closed-Form Strictly `κ`-Self-Similar Realizations Across All Three Regimes:**
   For smooth twisted self-similar 4D vacuum past-cone seeds `(B, W₀)` on `S² ⊂ ℝ³` solving
   Shlapentokh-Rothman's tangential vacuum constraint `eq. (111)` with `2 + div_{S²} B > 0` and
   `W₀ > 0`:
   - **Pure-azimuthal global `C^∞(S²)` no-go**: no smooth pure-azimuthal vector field
     `B(x) = Ω₀(x₃) (e₃ × x)` satisfies `eq. (111)` on `S²` with `W₀ > 0`;
   - **Universal tangential Raychaudhuri law & Liouville–Pliss infinite-shear generator**: every
     smooth solution `(B, W₀)` on `S²` (without any symmetry assumption) has uniformly bounded
     generator affine duration and admits at least one generator `θ̇_* = -B(θ_*)` with divergent
     affine shear integral `(1/2) ∫₀^∞ |S_B(θ_*(τ))|_{S²} dτ = +∞`;
   - **Axisymmetric polar sink basins, Penrose-limit bijection, & three-circle topological
     obstruction**: at both poles `±e₃` of any smooth axisymmetric seed with strictly negative
     principal cone expansions (`|S_B|² < 2 (2 + D_B)²`), `D_B(±e₃) = 4 W₀(±e₃) > 0` creates open
     polar sink basins on which the affine shear integral converges; every invariant latitude circle
     `z₀ ∈ (-1, 1)` (`f(z₀) = 0`) maps onto Part I's parameters `(σ_eff, Ω_eff)` with
     `Ω_eff² - 4 σ_eff² (1 - σ_eff²) = 32 W₀ (2 W₀ - D₀) / (2 + D₀)²` (`D₀ = -(1 - z₀²) f'(z₀)`),
     and whenever `f` has at most two zeros in `(-1, 1)`, **every** invariant latitude circle lies
     strictly in the supercritical Coriolis Jacobi-collapse regime `|Ω_eff| > 2 |σ_eff| √(1 - σ_eff²)`;
   - **Closed-form strictly `κ`-self-similar (`W₀ ≡ κ`) witnesses on `S²`**: explicit smooth
     single-equator (`0 < κ ≤ 1/100`, where every point off the equator converges into a pole with
     finite shear and the equator undergoes supercritical Coriolis Jacobi collapse, so **no**
     generator on `S²` has blowing-up screen Jacobi fields), three-circle critical, and
     three-circle subcritical tidal-blow-up seeds on `S²`.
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
/-! ### 1. Native Four-Dimensional Lorentzian Jacobi, Parallel-Screen, and Twisted Vacuum Vocabulary -/

/-- Native 4D Jacobi field along `γ` on `I_dom` that is everywhere `g`-orthogonal to the velocity
`γ'`. Along a null geodesic, this represents the 6-dimensional transverse Jacobi space (descending
canonically to the 4-dimensional physical screen space modulo `γ'`). -/
def IsOrthogonalJacobiOn
    (g : LorentzianMetric 𝓘(ℝ, Vec4) Vec4)
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : Vec4 → Type _))
    (hreg : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (htor : D.torsion = 0)
    (γ : ℝ → Vec4) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t)) (I_dom : Set ℝ) : Prop :=
  Jacobi.IsJacobiOn D hreg htor γ V I_dom ∧
    ∀ t ∈ I_dom, g.form (γ t) (V t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0

/-- Intrinsic Gram area-squared `|V₁♭ ∧ V₂♭|² = g(V₁, V₁) g(V₂, V₂) - g(V₁, V₂)²` of two tangent
fields along `γ`. For fields orthogonal to a null velocity `γ'`, this is strictly invariant under
adding arbitrary multiples of `γ'` to `V₁` or `V₂`, measuring the Tipler two-dimensional screen
area element without choosing a transverse null vector. -/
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

/-- Parallel-screen Frobenius norm squared `∑_{a,b} R(E_a, γ', γ', E_b)²` of the intrinsic tidal
Riemann endomorphism along `γ`. -/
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

/-- Native four-dimensional pure Einstein vacuum (`g.IsVacuum`) twisted self-similar spacetime
package on `Vec4` at normalized shear amplitude `σ` and twist precession rate `Ω`:
- `g` satisfies the exact four-dimensional vacuum Einstein equations `Ric(g) ≡ 0`;
- `K` is a smooth intrinsic homothetic vector field (`ℒ_K g = 2 g`);
- `H₀ = {Φ = 0}` is a smooth level-set null hypersurface ruled by a global smooth future-directed
  affine irrotational contracting null geodesic congruence `L`, to which `K` is tangent and
  strictly spacelike off the central maximal generator whenever `|Ω| ≠ 2 |σ|`;
- `u₀` launches a future-incomplete maximal central null generator `γ` on `(-∞, 1)` along which
  the parallel-screen tidal Riemann curvature blows up as `(1 - t)⁻⁴ → ∞`, the affine shear
  integral diverges, and every pair of orthogonal native 4D Jacobi fields vanishing at an initial
  parameter `c < 1` undergoes Tipler-strong screen area crushing `jacobiAreaSq → 0`. -/
structure TwistedSelfSimilarVacuumSpacetime4 (σ Ω : ℝ) where
  g : LorentzianMetric 𝓘(ℝ, Vec4) Vec4
  hvac : g.IsVacuum
  T : TimeOrientation g
  D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : Vec4 → Type _)
  hmet : g.toPseudoRiemannianMetric.Compatible D
  htor : D.torsion = 0
  hreg : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U
  hric : ∀ p : Vec4, CurvatureOperator.ricciTensor D hreg htor p = 0
  K : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) Vec4
  hK_smooth :
    ContMDiff 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4)).tangent ∞ (fun p => TotalSpace.mk' Vec4 p (K p))
  hK_homothety :
    ∀ (p : Vec4) (X Y : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) Vec4),
      MDifferentiableAt 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4)).tangent
        (fun q => TotalSpace.mk' Vec4 q (X q)) p →
      MDifferentiableAt 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4)).tangent
        (fun q => TotalSpace.mk' Vec4 q (Y q)) p →
      g.toPseudoRiemannianMetric.lieMetric K X Y p = 2 * g.form p (X p) (Y p)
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
  hL_irrot : NullOptics.IsIrrotationalOn g D L Set.univ
  hL_contract : ∀ p : Vec4, NullOptics.expansion D L p < 0
  hL_tan : ∀ p : Vec4, mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) Φ p (L p) = 0
  hK_tan : ∀ p : Vec4, Φ p = 0 → mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) Φ p (K p) = 0
  hK_nonneg : ∀ p : Vec4, Φ p = 0 → 0 ≤ g.form p (K p) (K p)
  u₀ : TangentBundle 𝓘(ℝ, Vec4) Vec4
  hu₀_H₀ : Φ u₀.1 = 0
  hu₀_L : u₀.2 = L u₀.1
  hdom : GeodesicFlow.geodesicTimeDomain D hreg u₀ = Set.Iio 1
  hincomplete : ¬ GeodesicFlow.FutureNullGeodesicallyComplete D hreg T
  hγ_L : ∀ t < (1 : ℝ),
    curveVelocity (I := 𝓘(ℝ, Vec4))
      (GeodesicFlow.maximalGeodesic D hreg u₀) t =
      L (GeodesicFlow.maximalGeodesic D hreg u₀ t)
  hK_spacelike :
    |Ω| ≠ 2 * |σ| →
      ∀ p : Vec4, Φ p = 0 →
        p ∉ (GeodesicFlow.maximalGeodesic D hreg u₀) '' Set.Iio 1 →
        0 < g.form p (K p) (K p)
  E_scr : Fin 2 → (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (GeodesicFlow.maximalGeodesic D hreg u₀ t)
  hE_scr : IsParallelOrthonormalScreen2 g D (GeodesicFlow.maximalGeodesic D hreg u₀) E_scr
    (Set.Iio 1)
  htidal_blowup :
    Filter.Tendsto
      (tidalFrobeniusSq g D hreg htor (GeodesicFlow.maximalGeodesic D hreg u₀) E_scr)
      (𝓝[<] 1) Filter.atTop
  hshear_blowup :
    Filter.Tendsto
      (fun T_end : ℝ =>
        ∫ t in (0 : ℝ)..T_end,
          Real.sqrt (NullOptics.shearSquared D L (GeodesicFlow.maximalGeodesic D hreg u₀ t)))
      (𝓝[<] 1) Filter.atTop
  htipler_crushing :
    ∀ c < (1 : ℝ),
      ∀ V₁ V₂ : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (GeodesicFlow.maximalGeodesic D hreg u₀ t),
        IsOrthogonalJacobiOn g D hreg htor (GeodesicFlow.maximalGeodesic D hreg u₀) V₁
          (Set.Iio 1) →
        IsOrthogonalJacobiOn g D hreg htor (GeodesicFlow.maximalGeodesic D hreg u₀) V₂
          (Set.Iio 1) →
        V₁ c = 0 → V₂ c = 0 →
        Filter.Tendsto
          (jacobiAreaSq g (GeodesicFlow.maximalGeodesic D hreg u₀) V₁ V₂)
          (𝓝[<] 1) (𝓝 0)
/-! ### 2. Global Round-`S²` Twisted Self-Similar Seed Vocabulary and Main Classification Claim -/

/-- Orthogonal projection `v ↦ v - ⟪x, v⟫ x` onto `T_x S²` at `x ∈ S²`. -/
def sphereProj3 (x : Vec3) : Vec3 →L[ℝ] Vec3 :=
  ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ x).smulRight x

/-- Intrinsic round-`S²` covariant derivative endomorphism `P_x ∘ dB_x ∘ P_x` of a tangent vector
field `B` at `x ∈ S²` (extended by `0` on `ℝ ∙ x`). -/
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

/-- Smooth twisted self-similar four-dimensional Einstein vacuum past-cone seed `(B, W₀)` on the
round unit sphere `S²` solving Shlapentokh-Rothman's tangential vacuum constraint
(`Commun. Math. Phys.` **401** (2023), Definition 5.1 eq. `(111)`; `C. R. Mécanique` **353**
(2025), eq. `(4.3)`):
`(B · ∇_{S²} D_B) + D_B + (1/2) D_B² - 2 W₀ (2 + D_B) + (1/4) |S_B|_{S²}² = 0`
with strictly positive area contraction rate `2 + D_B > 0` and twist scale `W₀ > 0` on `S²`. -/
def IsTwistedSelfSimilarSphereSeed (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) : Prop :=
  ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ W₀ ∧
    (∀ x ∈ UnitSphere2, inner ℝ x (B x) = 0) ∧
    (∀ x ∈ UnitSphere2, 0 < 2 + sphereDiv3 B x) ∧
    (∀ x ∈ UnitSphere2, 0 < W₀ x) ∧
    (∀ x ∈ UnitSphere2,
      fderiv ℝ (sphereDiv3 B) x (B x) + sphereDiv3 B x +
        (1 / 2 : ℝ) * (sphereDiv3 B x) ^ 2 -
        2 * W₀ x * (2 + sphereDiv3 B x) +
        (1 / 4 : ℝ) * sphereShearSq3 B x = 0)

/-- Smooth cone-generator angular trajectory `θ : ℝ → S²` approaching the past-cone vertex as
`τ = -log(-t) → +∞` along `θ'(τ) = -B(θ(τ))`. -/
def IsSphereConeGenerator (B : Vec3 → Vec3) (θ : ℝ → Vec3) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∀ τ : ℝ, θ τ ∈ UnitSphere2) ∧
    ∀ τ : ℝ, HasDerivAt θ (-B (θ τ)) τ

/-- Axisymmetric ambient vector field `B(x) = f(x₃) (x₃ x - ‖x‖² e₃) + Ω₀(x₃) (e₃ × x)` on `ℝ³`,
whose restriction to `S²` corresponds in spherical coordinates `(x₁, x₂, x₃) = (sin ϑ cos φ,
sin ϑ sin φ, cos ϑ)` to `sin ϑ f(cos ϑ) ∂_ϑ + Ω₀(cos ϑ) ∂_φ`. -/
def axisymmetricSphereField3 (f Ω₀ : ℝ → ℝ) (x : Vec3) : Vec3 :=
  f (x 2) • (x 2 • x - ‖x‖ ^ 2 • stdBasisVec3 2) +
    Ω₀ (x 2) • (-(x 1) • stdBasisVec3 0 + (x 0) • stdBasisVec3 1)

/-- Effective normalized shear amplitude `σ_eff ∈ [0, ∞)` of the 4D vacuum Penrose limit along an
invariant axisymmetric latitude circle `x₃ = z₀` (`f(z₀) = 0`). -/
def latitudeEffectiveShear (f Ω₀ : ℝ → ℝ) (z₀ : ℝ) : ℝ :=
  let D₀ := -(1 - z₀ ^ 2) * deriv f z₀
  let σ₂ := (1 / 2 : ℝ) * (1 - z₀ ^ 2) * deriv Ω₀ z₀
  Real.sqrt (D₀ ^ 2 / 4 + σ₂ ^ 2) / (1 + D₀ / 2)

/-- Effective normalized Coriolis precession rate `Ω_eff ∈ ℝ` of the 4D vacuum Penrose limit along
an invariant axisymmetric latitude circle `x₃ = z₀` (`f(z₀) = 0`). -/
def latitudeEffectivePrecession (f Ω₀ : ℝ → ℝ) (z₀ : ℝ) : ℝ :=
  let D₀ := -(1 - z₀ ^ 2) * deriv f z₀
  let σ₂ := (1 / 2 : ℝ) * (1 - z₀ ^ 2) * deriv Ω₀ z₀
  (-2 * σ₂) / (1 + D₀ / 2)

/-- Complete formal classification of singularity strength, Coriolis Jacobi cancellation, and
global `S²` generator dynamics for four-dimensional pure Einstein vacuum twisted self-similar
horizons:
1. **Part I (Native 4D `IsVacuum` Twisted Self-Similar Spacetimes & Sharp Precession Trichotomy)**:
   For every `σ ∈ (-1, 1) \ {0}` and `Ω ∈ ℝ`, there exists `S : TwistedSelfSimilarVacuumSpacetime4
   σ Ω` whose maximal future-incomplete central null generator `γ` obeys the sharp critical
   precession trichotomy at `|Ω| = 2 |σ| √(1 - σ²)` separating subcritical native 4D
   `IsOrthogonalJacobiOn` norm blow-up (`g(V, V) → +∞`), critical uniform boundedness with a
   strictly positive finite limit (`g(V, V) → L_lim > 0`), and supercritical universal collapse
   (`g(V, V) → 0` for all orthogonal Jacobi fields).
2. **Part II (Global Round-`S²` Seed Dichotomy, Three-Circle Obstruction, & Strictly
   `κ`-Self-Similar Realizations)**:
   - Pure-azimuthal smooth seeds on `S²` never satisfy `eq. (111)` with `W₀ > 0`;
   - Every smooth seed `(B, W₀)` on `S²` satisfies the exact tangential Raychaudhuri law along all
     generators, has uniformly finite generator affine length, and by Liouville–Pliss compactness
     admits at least one generator with divergent affine shear integral
     `(1/2) ∫₀^∞ √(sphereShearSq3 B (θ_* τ)) dτ = +∞`;
   - Every smooth axisymmetric seed with strictly negative principal cone expansions
     (`|S_B|² < 2 (2 + D_B)²`) has polar attractors `D_B(±e₃) = 4 W₀(±e₃) > 0` with open polar
     basins of convergent affine shear, maps every invariant latitude circle `z₀ ∈ (-1, 1)`
     (`f(z₀) = 0`) onto Part I parameters `(σ_eff, Ω_eff)` satisfying
     `Ω_eff² - 4 σ_eff² (1 - σ_eff²) = 32 W₀ (2 W₀ - D₀) / (2 + D₀)²`, and whenever `f` has at
     most two zeros in `(-1, 1)`, forces **every** invariant latitude circle into the supercritical
     Coriolis Jacobi-collapse regime `|Ω_eff| > 2 |σ_eff| √(1 - σ_eff²)`;
   - Explicit strictly `κ`-self-similar (`W₀ ≡ κ`) smooth solutions on `S²` realize all three
     regimes: single-equator seeds (`0 < κ ≤ 1/100`) where every point off `{x₃ = 0}` flows into a
     pole with finite shear while `{x₃ = 0}` undergoes supercritical Coriolis Jacobi collapse, a
     three-circle seed hitting the exact critical threshold `|Ω_eff| = 2 |σ_eff| √(1 - σ_eff²)` at
     `z₀ = 0`, and a three-circle seed realizing subcritical tidal Jacobi blow-up
     `|Ω_eff| < 2 |σ_eff| √(1 - σ_eff²)` at `z₀ = 0`. -/
def Claim.twisted_self_similar_singularity_classification : Prop :=
  /- Part I: Native 4D pure Einstein vacuum twisted self-similar spacetime family and sharp
     critical precession trichotomy at `|Ω| = 2 |σ| √(1 - σ²)`. -/
  (∀ σ Ω : ℝ, σ ≠ 0 → |σ| < 1 →
    ∃ S : TwistedSelfSimilarVacuumSpacetime4 σ Ω,
      let γ := GeodesicFlow.maximalGeodesic S.D S.hreg S.u₀
      (|Ω| < 2 * |σ| * Real.sqrt (1 - σ ^ 2) →
        ∀ c < (1 : ℝ),
          ∃ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
            IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio 1) ∧
            V c = 0 ∧
            Filter.Tendsto (fun t => S.g.form (γ t) (V t) (V t)) (𝓝[<] 1) Filter.atTop) ∧
      (|Ω| = 2 * |σ| * Real.sqrt (1 - σ ^ 2) →
        (∀ c < (1 : ℝ),
          ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
            IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio 1) →
            ∃ M : ℝ, ∀ t ∈ Set.Ico c 1, S.g.form (γ t) (V t) (V t) ≤ M) ∧
        (∀ c < (1 : ℝ),
          ∃ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
          ∃ L_lim > (0 : ℝ),
            IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio 1) ∧
            V c = 0 ∧
            Filter.Tendsto (fun t => S.g.form (γ t) (V t) (V t)) (𝓝[<] 1) (𝓝 L_lim))) ∧
      (2 * |σ| * Real.sqrt (1 - σ ^ 2) < |Ω| →
        ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, Vec4) (γ t),
          IsOrthogonalJacobiOn S.g S.D S.hreg S.htor γ V (Set.Iio 1) →
          Filter.Tendsto (fun t => S.g.form (γ t) (V t) (V t)) (𝓝[<] 1) (𝓝 0))) ∧
  /- Part II(a): Pure-azimuthal global `C^∞(S²)` no-go. -/
  (∀ (Ω₀ : ℝ → ℝ) (W₀ : Vec3 → ℝ),
    ¬ IsTwistedSelfSimilarSphereSeed (axisymmetricSphereField3 (fun _ => 0) Ω₀) W₀) ∧
  /- Part II(b): Universal tangential Raychaudhuri law, finite affine duration, and
     Liouville–Pliss infinite-shear generator existence for arbitrary smooth seeds on `S²`. -/
  (∀ (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ),
    IsTwistedSelfSimilarSphereSeed B W₀ →
      (∀ θ : ℝ → Vec3, IsSphereConeGenerator B θ →
        (∃ L_aff > (0 : ℝ),
          Filter.Tendsto
            (fun T_end : ℝ =>
              ∫ τ in (0 : ℝ)..T_end,
                Real.exp (-τ - 2 * ∫ u in (0 : ℝ)..τ, W₀ (θ u)))
            Filter.atTop (𝓝 L_aff)) ∧
        (∀ T_end : ℝ,
          (1 / 4 : ℝ) *
              (∫ τ in (0 : ℝ)..T_end,
                sphereShearSq3 B (θ τ) / (2 + sphereDiv3 B (θ τ))) =
            2 * (∫ τ in (0 : ℝ)..T_end, W₀ (θ τ)) -
              (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..T_end, sphereDiv3 B (θ τ)) +
              Real.log ((2 + sphereDiv3 B (θ T_end)) / (2 + sphereDiv3 B (θ 0))))) ∧
      (∃ θ_star : ℝ → Vec3,
        IsSphereConeGenerator B θ_star ∧
        Filter.Tendsto
          (fun T_end : ℝ =>
            (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..T_end, Real.sqrt (sphereShearSq3 B (θ_star τ)))
          Filter.atTop Filter.atTop)) ∧
  /- Part II(c): Axisymmetric polar sink basins, Penrose-limit threshold identity, and
     three-circle topological obstruction. -/
  (∀ (f Ω₀ : ℝ → ℝ) (W₀ : Vec3 → ℝ),
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ Ω₀ →
      let B := axisymmetricSphereField3 f Ω₀
      IsTwistedSelfSimilarSphereSeed B W₀ →
      (∀ x ∈ UnitSphere2, sphereShearSq3 B x < 2 * (2 + sphereDiv3 B x) ^ 2) →
      (sphereDiv3 B (stdBasisVec3 2) = 4 * W₀ (stdBasisVec3 2) ∧
        sphereDiv3 B (-stdBasisVec3 2) = 4 * W₀ (-stdBasisVec3 2) ∧
        f 1 = 2 * W₀ (stdBasisVec3 2) ∧
        f (-1) = -2 * W₀ (-stdBasisVec3 2) ∧
        ∃ U_north U_south : Set Vec3,
          IsOpen U_north ∧ stdBasisVec3 2 ∈ U_north ∧
          IsOpen U_south ∧ -stdBasisVec3 2 ∈ U_south ∧
          ∀ x₀ ∈ (U_north ∪ U_south) ∩ UnitSphere2,
            ∃ θ : ℝ → Vec3, IsSphereConeGenerator B θ ∧ θ 0 = x₀ ∧
              ∃ I_fin : ℝ,
                Filter.Tendsto
                  (fun T_end : ℝ =>
                    (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..T_end, Real.sqrt (sphereShearSq3 B (θ τ)))
                  Filter.atTop (𝓝 I_fin)) ∧
      (∀ x ∈ UnitSphere2,
        let z₀ := x 2
        z₀ ∈ Set.Ioo (-1 : ℝ) 1 → f z₀ = 0 →
          let D₀ := -(1 - z₀ ^ 2) * deriv f z₀
          let σ_eff := latitudeEffectiveShear f Ω₀ z₀
          let Ω_eff := latitudeEffectivePrecession f Ω₀ z₀
          0 ≤ σ_eff ∧ σ_eff < 1 ∧
          (1 + D₀ / 2) * (1 + σ_eff ^ 2) = 1 + 2 * W₀ x ∧
          Ω_eff ^ 2 - 4 * σ_eff ^ 2 * (1 - σ_eff ^ 2) =
            32 * W₀ x * (2 * W₀ x - D₀) / (2 + D₀) ^ 2) ∧
      ((∃ z₁ z₂ : ℝ, ∀ z ∈ Set.Ioo (-1 : ℝ) 1, f z = 0 → z = z₁ ∨ z = z₂) →
        ∀ z₀ ∈ Set.Ioo (-1 : ℝ) 1, f z₀ = 0 →
          let σ_eff := latitudeEffectiveShear f Ω₀ z₀
          let Ω_eff := latitudeEffectivePrecession f Ω₀ z₀
          0 < σ_eff ∧ σ_eff < 1 ∧
          2 * |σ_eff| * Real.sqrt (1 - σ_eff ^ 2) < |Ω_eff|)) ∧
  /- Part II(d): Explicit closed-form strictly `κ`-self-similar (`W₀ ≡ κ`) smooth solutions on
     `S²` realizing single-equator supercritical Coriolis collapse (`0 < κ ≤ 1/100`), exact
     three-circle critical balance, and three-circle subcritical tidal blow-up. -/
  ((∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 →
      ∃ f Ω₀ : ℝ → ℝ,
        ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ Ω₀ ∧
        let B := axisymmetricSphereField3 f Ω₀
        IsTwistedSelfSimilarSphereSeed B (fun _ => κ) ∧
        (∀ x ∈ UnitSphere2, sphereShearSq3 B x < 2 * (2 + sphereDiv3 B x) ^ 2) ∧
        {z ∈ Set.Ioo (-1 : ℝ) 1 | f z = 0} = {(0 : ℝ)} ∧
        2 * |latitudeEffectiveShear f Ω₀ 0| *
            Real.sqrt (1 - (latitudeEffectiveShear f Ω₀ 0) ^ 2) <
          |latitudeEffectivePrecession f Ω₀ 0| ∧
        (∀ x₀ ∈ UnitSphere2, x₀ 2 ≠ 0 →
          ∃ θ : ℝ → Vec3, IsSphereConeGenerator B θ ∧ θ 0 = x₀ ∧
            (Filter.Tendsto θ Filter.atTop (𝓝 (stdBasisVec3 2)) ∨
              Filter.Tendsto θ Filter.atTop (𝓝 (-stdBasisVec3 2))) ∧
            ∃ I_fin : ℝ,
              Filter.Tendsto
                (fun T_end : ℝ =>
                  (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..T_end, Real.sqrt (sphereShearSq3 B (θ τ)))
                Filter.atTop (𝓝 I_fin)) ∧
        (∀ x₀ ∈ UnitSphere2, x₀ 2 = 0 →
          ∃ θ : ℝ → Vec3, IsSphereConeGenerator B θ ∧ θ 0 = x₀ ∧
            (∀ τ : ℝ, (θ τ) 2 = 0) ∧
            Filter.Tendsto
              (fun T_end : ℝ =>
                (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..T_end, Real.sqrt (sphereShearSq3 B (θ τ)))
              Filter.atTop Filter.atTop)) ∧
    (∃ (κ_crit : ℝ) (f_crit Ω_crit : ℝ → ℝ),
      0 < κ_crit ∧ ContDiff ℝ ∞ f_crit ∧ ContDiff ℝ ∞ Ω_crit ∧
      IsTwistedSelfSimilarSphereSeed (axisymmetricSphereField3 f_crit Ω_crit)
        (fun _ => κ_crit) ∧
      (∀ x ∈ UnitSphere2,
        sphereShearSq3 (axisymmetricSphereField3 f_crit Ω_crit) x <
          2 * (2 + sphereDiv3 (axisymmetricSphereField3 f_crit Ω_crit) x) ^ 2) ∧
      f_crit 0 = 0 ∧
      0 < latitudeEffectiveShear f_crit Ω_crit 0 ∧
      |latitudeEffectivePrecession f_crit Ω_crit 0| =
        2 * |latitudeEffectiveShear f_crit Ω_crit 0| *
          Real.sqrt (1 - (latitudeEffectiveShear f_crit Ω_crit 0) ^ 2)) ∧
    (∃ (κ_sub : ℝ) (f_sub Ω_sub : ℝ → ℝ),
      0 < κ_sub ∧ ContDiff ℝ ∞ f_sub ∧ ContDiff ℝ ∞ Ω_sub ∧
      IsTwistedSelfSimilarSphereSeed (axisymmetricSphereField3 f_sub Ω_sub)
        (fun _ => κ_sub) ∧
      (∀ x ∈ UnitSphere2,
        sphereShearSq3 (axisymmetricSphereField3 f_sub Ω_sub) x <
          2 * (2 + sphereDiv3 (axisymmetricSphereField3 f_sub Ω_sub) x) ^ 2) ∧
      f_sub 0 = 0 ∧
      0 < latitudeEffectiveShear f_sub Ω_sub 0 ∧
      |latitudeEffectivePrecession f_sub Ω_sub 0| <
        2 * |latitudeEffectiveShear f_sub Ω_sub 0| *
          Real.sqrt (1 - (latitudeEffectiveShear f_sub Ω_sub 0) ^ 2)))

end TruthMines.Results.TwistedSelfSimilarSingularity
