module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.CurveConnection
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# Horizon Connectedness and Multi-Black-Hole Non-Existence for Smooth 4D Stationary Vacuum Black Holes

Formal specification (`Statement.lean`) for `TruthMines.Results.SmoothMultiBlackHoleNonexistence`.

## External Problem and Mathematical Context

In four-dimensional pure-vacuum (`Ric(g) = 0`, `Λ = 0`) general relativity without real
analyticity and without assuming global axisymmetry a priori, can an asymptotically flat,
globally regular, orthogonally non-trapped (`NT`) stationary black hole exterior domain of outer
communications bound `N ≥ 2` pairwise ergoregion-separated rotating (`Ω_i ≠ 0`) `S²` Killing
horizon components `ℋ₁, …, ℋ_N` when degenerate (`κ_i = 0`) and/or mixed (`κ_i = 0`, `κ_j ≠ 0`)
horizon components are permitted?

- **Q. Han, M. Khuri, G. Weinstein, and J. Xiong** ([`arXiv:2608.23325v2`](https://arxiv.org/abs/2608.23325),
  Sep 2026, Theorem 1.1) proved non-existence of multi-horizon (`N ≥ 2`) 4D stationary vacuum
  black holes **only under a priori global axisymmetry `(T, Z)` across the entire exterior**
  (noting on p. 3 that removing global axisymmetry previously required real analyticity or smallness).
- **S. Alexakis** ([`arXiv:2612.32747v1`](https://arxiv.org/abs/2612.32747), Dec 2026, Theorems
  1.1–1.2 and Corollary 1.2) restricted every horizon component to be **non-degenerate (`κ_i ≠ 0`)
  and bifurcate**, leaving degenerate (`κ_i = 0`) and mixed `(κ_i ≠ 0, κ_j = 0)` multi-black-hole
  exteriors completely open (a critical physical regime because Majumdar–Papapetrou multi-black-hole
  equilibria in 4D Einstein–Maxwell theory exist specifically at `κ_i = 0`).
- **Y. Huang, J. Li, J. Li, and X.-P. Zhu** ([`arXiv:2611.16853v1`](https://arxiv.org/abs/2611.16853),
  Nov 2026) and **A. F. Radu** ([`arXiv:2609.23872v3`](https://arxiv.org/abs/2609.23872), Dec 2026)
  restrict to a single connected (`N = 1`) non-degenerate (`κ > 0`) bifurcate horizon.

`Claim.smooth_multi_black_hole_nonexistence` states that every smooth (`C^∞`) 4D pure-vacuum
(`g.IsVacuum`), asymptotically flat (`O₂(r⁻¹)` metric decay and `O₂(r⁻²)` mixed stationary-shift
decay), globally regular (`temporal_function`), orthogonally non-trapped (`NT`) stationary
black hole exterior with `N` pairwise ergoregion-separated rotating (`Ω_i ≠ 0`) `S²` Killing
horizon collars (uniformly encompassing any combination of degenerate `κ_i = 0` and non-degenerate
`κ_i ≠ 0` rotating horizons, without assuming bifurcation `2`-spheres, real analyticity, or global
axisymmetry) satisfies `N ≤ 1`.
-/

@[expose] public noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.SmoothMultiBlackHoleNonexistence

/-- Standard 4D Euclidean model space `ℝ⁴` for 4-manifolds. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Standard 3D Euclidean model space `ℝ³` for stationary spatial quotients. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Spacetime point `(t, y₁, y₂, y₃) ∈ ℝ⁴` from time `t ∈ ℝ` and spatial point `y ∈ ℝ³`. -/
def spacetimePoint4 (t : ℝ) (y : Vec3) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cases t (fun i : Fin 3 => y i))

/-- Spatial projection `(t, y₁, y₂, y₃) ↦ (y₁, y₂, y₃) ∈ ℝ³`. -/
def spatialProj4 (x : Vec4) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i : Fin 3 => x i.succ)

/-- Standard coordinate basis vector `e_μ ∈ ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Directional coordinate partial derivative `∂_μ f(x)` on `ℝ⁴`. -/
def pderiv4 (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  fderiv ℝ f x (basisVec4 μ)

/-- Standard Minkowski matrix `η = diag(-1, 1, 1, 1)` in signature `(-, +, +, +)`. -/
def minkowskiMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Stationary cylinder `ℝ × S ⊆ ℝ⁴` over a 3D spatial set `S ⊆ ℝ³`. -/
def stationaryCylinder4 (S : Set Vec3) : Set Vec4 :=
  {x : Vec4 | spatialProj4 x ∈ S}

/-- Outer asymptotically flat coordinate cylinder `ℝ × {y ∈ ℝ³ | R < ‖y‖} ⊆ ℝ⁴`. -/
def outerEndCylinder4 (R : ℝ) : Set Vec4 :=
  {x : Vec4 | R < ‖spatialProj4 x‖}

/-- Model 3D exterior `ℝ³ \ ⋃_{i < N} closedBall(c_i, r_i)` of `N` disjoint spherical black holes. -/
def multiExteriorModel3 (N : ℕ) (center : Fin N → Vec3) (radius : Fin N → ℝ) : Set Vec3 :=
  (⋃ i : Fin N, Metric.closedBall (center i) (radius i))ᶜ

/-- Model `2`-sphere cross-section `S_i = sphere(c_i, r_i) ⊂ ℝ³` of the `i`-th horizon component. -/
def horizonSphereModel3 {N : ℕ} (center : Fin N → Vec3) (radius : Fin N → ℝ) (i : Fin N) :
    Set Vec3 :=
  Metric.sphere (center i) (radius i)

/-- Nonconstant smooth affinely parametrized geodesic `γ : J → U` on a nonempty connected open
interval `J ⊆ ℝ` with respect to an intrinsic connection `D` on `M`. -/
def IsIntrinsicAffineGeodesicOn
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
    (U : Set M) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  IsOpen J ∧
  OrdConnected J ∧
  J.Nonempty ∧
  MapsTo γ J U ∧
  (∃ t₀ ∈ J, curveVelocity (I := 𝓘(ℝ, Vec4)) γ t₀ ≠ 0) ∧
  GeodesicExponential.IsGeodesicOn D γ J

/-- Maximally extended smooth affine geodesic `γ : J → U` in `U ⊆ M`. -/
def IsMaximalIntrinsicAffineGeodesicOn
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
    (U : Set M) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  IsIntrinsicAffineGeodesicOn D U J γ ∧
  ∀ (J' : Set ℝ) (γ' : ℝ → M),
    IsIntrinsicAffineGeodesicOn D U J' γ' →
    J ⊆ J' →
    (∀ t ∈ J, γ' t = γ t) →
    J' = J

/-- Maximally extended `T`-orthogonal null affine geodesic in `U ⊆ M` (`g(γ̇, γ̇) = 0`, `g(T, γ̇) = 0`). -/
def IsMaximalTOrthogonalNullGeodesicOn
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
    (U : Set M) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  IsMaximalIntrinsicAffineGeodesicOn D U J γ ∧
  (∀ t ∈ J,
    g.form (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)
      (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0) ∧
  (∀ t ∈ J,
    g.form (γ t) (T (γ t)) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0)

/-- Coordinate-free orthogonal non-trapping (`NT`) on `E ⊆ M` along the stationary flow `Φ_T`:
for the Levi-Civita connection `D` of `g`, no maximally extended `T`-orthogonal null affine
geodesic `γ : J → E` has all of its `Φ_T`-orbits trapped inside the `Φ_T`-saturation of a compact
subset `K ⊆ E`. -/
def SatisfiesIntrinsicOrthogonalNontrapping
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) (E : Set M) : Prop :=
  ∀ (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _)),
    g.toPseudoRiemannianMetric.Compatible D →
    D.torsion = 0 →
    ∀ (J : Set ℝ) (γ : ℝ → M),
      IsMaximalTOrthogonalNullGeodesicOn g T D E J γ →
      ¬ ∃ K : Set M, IsCompact K ∧ K ⊆ E ∧ ∀ t ∈ J, ∃ s : ℝ, Φ_T s (γ t) ∈ K

/-- Smooth (`C^∞`, without real analyticity or a priori global axisymmetry) 4D pure-vacuum
(`Ric(g) = 0`, `Λ = 0`) stationary asymptotically flat black hole exterior domain of outer
communications `E ⊆ M` with `N` pairwise ergoregion-separated rotating (`Ω_rot i ≠ 0`) `S²`
Killing horizon components `ℋ_i` (`i : Fin N`), allowing any combination of degenerate (`κ_i = 0`)
and non-degenerate (`κ_i ≠ 0`) rotating horizons without requiring bifurcation `2`-spheres. -/
structure SmoothStationaryMultiBlackHoleExterior4
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) (N : ℕ) where
  /-- Pure-vacuum Einstein equation `Ric(g) = 0` (`Λ = 0`) on `(M, g)`. -/
  vacuum : g.IsVacuum
  /-- Smoothness and intrinsic Killing equation `ℒ_T g = 0` of the stationary vector field `T`. -/
  smooth_T :
    ContMDiff 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4).prod 𝓘(ℝ, Vec4)) ∞
      (fun p : M => Bundle.TotalSpace.mk' Vec4 p (T p))
  killing_T : g.toPseudoRiemannianMetric.IsIntrinsicKillingOn T Set.univ
  /-- Complete smooth 1-parameter stationary isometry flow `Φ_T` generated by `T`. -/
  smooth_flow_T : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec4)) 𝓘(ℝ, Vec4) ∞ (Function.uncurry Φ_T)
  flow_T_zero : ∀ p : M, Φ_T 0 p = p
  flow_T_add : ∀ s₁ s₂ : ℝ, ∀ p : M, Φ_T (s₁ + s₂) p = Φ_T s₁ (Φ_T s₂ p)
  flow_T_velocity : ∀ p : M, curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ_T s p) 0 = T p
  flow_T_isometry :
    ∀ (s : ℝ) (p : M) (u v : TangentSpace 𝓘(ℝ, Vec4) p),
      g.form (Φ_T s p)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p u)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p v) = g.form p u v
  /-- `N` pairwise disjoint spherical excised regions in the 3D stationary quotient model `ℝ³`. -/
  center : Fin N → Vec3
  radius : Fin N → ℝ
  radius_pos : ∀ i : Fin N, 0 < radius i
  balls_disjoint :
    Pairwise fun i j : Fin N =>
      Disjoint (Metric.closedBall (center i) (radius i))
        (Metric.closedBall (center j) (radius j))
  /-- Two-sided open 3D model domain `Ω_3 ⊆ ℝ³` containing the exterior and all `N` horizon `2`-spheres. -/
  Ω_3 : Set Vec3
  Ω_3_open : IsOpen Ω_3
  exterior_and_horizons_sub_Ω_3 :
    multiExteriorModel3 N center radius ∪
      (⋃ i : Fin N, horizonSphereModel3 center radius i) ⊆ Ω_3
  /-- Smooth `Φ_T`-equivariant stationary product chart `(Ψ, Ψ_inv)` onto an open neighborhood `U_ext ⊆ M`
  of the exterior domain of outer communications and its `N` horizon boundary components. -/
  U_ext : Set M
  U_ext_open : IsOpen U_ext
  Ψ : Vec4 → M
  Ψ_inv : M → Vec4
  Ψ_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ Ψ (stationaryCylinder4 Ω_3)
  Ψ_inv_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ Ψ_inv U_ext
  Ψ_maps : MapsTo Ψ (stationaryCylinder4 Ω_3) U_ext
  Ψ_inv_maps : MapsTo Ψ_inv U_ext (stationaryCylinder4 Ω_3)
  Ψ_left_inv : ∀ x ∈ stationaryCylinder4 Ω_3, Ψ_inv (Ψ x) = x
  Ψ_right_inv : ∀ p ∈ U_ext, Ψ (Ψ_inv p) = p
  Ψ_equivariant_T :
    ∀ (s : ℝ), ∀ x ∈ stationaryCylinder4 Ω_3,
      Ψ (spacetimePoint4 (x 0 + s) (spatialProj4 x)) = Φ_T s (Ψ x)
  /-- Global smooth temporal function `ϑ` on the exterior domain of outer communications
  `E = Ψ '' (ℝ × multiExteriorModel3 N center radius)` satisfying `T(ϑ) = 1` and spacelike level
  kernels (`g⁻¹(dϑ, dϑ) < 0`). -/
  ϑ : M → ℝ
  ϑ_smooth :
    ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ ϑ
      (Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius))
  ϑ_rate_T :
    ∀ p ∈ Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius),
      mvfderiv 𝓘(ℝ, Vec4) ϑ p (T p) = 1
  ϑ_ker_spacelike :
    ∀ p ∈ Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius),
      ∀ u : TangentSpace 𝓘(ℝ, Vec4) p,
        mvfderiv 𝓘(ℝ, Vec4) ϑ p u = 0 → u ≠ 0 → 0 < g.form p u u
  /-- Intrinsic orthogonal non-trapping (`NT`) on the exterior domain of outer communications `E`. -/
  orthogonal_nontrapping :
    SatisfiesIntrinsicOrthogonalNontrapping g T Φ_T
      (Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius))
  /-- Pairwise separation of the `N` horizon components across the closed ergoregion
  `{p ∈ E ∪ ⋃_i ℋ_i | 0 ≤ g(T, T)}` (cf. Alexakis `arXiv:2612.32747v1`, Definition 1.2 &
  Observation 1). -/
  ergoregions_separated :
    let E_bar : Set M :=
      (Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius)) ∪
        (⋃ k : Fin N, Ψ '' stationaryCylinder4 (horizonSphereModel3 center radius k))
    let C_ergo : Set M := {p ∈ E_bar | 0 ≤ g.form p (T p) (T p)}
    ∀ i j : Fin N, i ≠ j →
      ∀ p ∈ Ψ '' stationaryCylinder4 (horizonSphereModel3 center radius i),
      ∀ q ∈ Ψ '' stationaryCylinder4 (horizonSphereModel3 center radius j),
        connectedComponentIn C_ergo p ≠ connectedComponentIn C_ergo q
  /-- Rotating Killing horizon collar package `(U_col i, Z_col i, Φ_col i, Ω_rot i ≠ 0)` around
  each horizon component `ℋ_i`, uniformly encompassing both degenerate (`κ_i = 0`) and
  non-degenerate (`κ_i ≠ 0`) rotating Killing horizons. -/
  U_col : Fin N → Set M
  Z_col : Fin N → PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M
  Φ_col : Fin N → ℝ → M → M
  Ω_rot : Fin N → ℝ
  U_col_open : ∀ i : Fin N, IsOpen (U_col i)
  U_col_connected : ∀ i : Fin N, IsConnected (U_col i)
  U_col_sub : ∀ i : Fin N, U_col i ⊆ U_ext
  horizon_sub_U_col :
    ∀ i : Fin N,
      Ψ '' stationaryCylinder4 (horizonSphereModel3 center radius i) ⊆ U_col i
  U_col_invariant_T : ∀ (i : Fin N) (s : ℝ), MapsTo (Φ_T s) (U_col i) (U_col i)
  Z_col_smooth :
    ∀ i : Fin N,
      ContMDiffOn 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4).prod 𝓘(ℝ, Vec4)) ∞
        (fun p : M => Bundle.TotalSpace.mk' Vec4 p (Z_col i p)) (U_col i)
  Z_col_killing :
    ∀ i : Fin N, g.toPseudoRiemannianMetric.IsIntrinsicKillingOn (Z_col i) (U_col i)
  Φ_col_smooth :
    ∀ i : Fin N,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec4)) 𝓘(ℝ, Vec4) ∞
        (Function.uncurry (Φ_col i)) (Set.univ ×ˢ U_col i)
  Φ_col_maps : ∀ (i : Fin N) (θ : ℝ), MapsTo (Φ_col i θ) (U_col i) (U_col i)
  Φ_col_preserves_exterior :
    ∀ (i : Fin N) (θ : ℝ),
      MapsTo (Φ_col i θ)
        (U_col i ∩ (Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius)))
        (U_col i ∩ (Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius)))
  Φ_col_preserves_horizon :
    ∀ (i : Fin N) (θ : ℝ),
      MapsTo (Φ_col i θ)
        (Ψ '' stationaryCylinder4 (horizonSphereModel3 center radius i))
        (Ψ '' stationaryCylinder4 (horizonSphereModel3 center radius i))
  Φ_col_zero : ∀ (i : Fin N), ∀ p ∈ U_col i, Φ_col i 0 p = p
  Φ_col_add :
    ∀ (i : Fin N) (θ₁ θ₂ : ℝ), ∀ p ∈ U_col i,
      Φ_col i (θ₁ + θ₂) p = Φ_col i θ₁ (Φ_col i θ₂ p)
  Φ_col_commutes_T :
    ∀ (i : Fin N) (θ s : ℝ), ∀ p ∈ U_col i,
      Φ_col i θ (Φ_T s p) = Φ_T s (Φ_col i θ p)
  Φ_col_velocity :
    ∀ (i : Fin N), ∀ p ∈ U_col i,
      curveVelocity (I := 𝓘(ℝ, Vec4)) (fun θ => Φ_col i θ p) 0 = Z_col i p
  Φ_col_isometry :
    ∀ (i : Fin N) (θ : ℝ), ∀ p ∈ U_col i, ∀ u v : TangentSpace 𝓘(ℝ, Vec4) p,
      g.form (Φ_col i θ p)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_col i θ) p u)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_col i θ) p v) = g.form p u v
  Φ_col_period : ∀ (i : Fin N), ∀ p ∈ U_col i, Φ_col i (2 * Real.pi) p = p
  Φ_col_effective :
    ∀ (i : Fin N) (θ : ℝ), 0 < θ → θ < 2 * Real.pi →
      ∃ p ∈ U_col i, Φ_col i θ p ≠ p
  Ω_rot_ne_zero : ∀ i : Fin N, Ω_rot i ≠ 0
  generator_nonvanishing :
    ∀ (i : Fin N),
      ∀ p ∈ Ψ '' stationaryCylinder4 (horizonSphereModel3 center radius i),
        T p - Ω_rot i • Z_col i p ≠ 0
  generator_null_on_horizon :
    ∀ (i : Fin N),
      ∀ p ∈ Ψ '' stationaryCylinder4 (horizonSphereModel3 center radius i),
        g.form p (T p - Ω_rot i • Z_col i p) (T p - Ω_rot i • Z_col i p) = 0
  generator_normal_to_horizon :
    ∀ (i : Fin N),
      ∀ x ∈ stationaryCylinder4 (horizonSphereModel3 center radius i),
        ∀ w : Vec4,
          @inner ℝ Vec3 _ (spatialProj4 x - center i) (spatialProj4 w) = 0 →
            g.form (Ψ x) (T (Ψ x) - Ω_rot i • Z_col i (Ψ x))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) Ψ x w) = 0
  collar_exterior_orbit_area_pos :
    ∀ (i : Fin N),
      ∀ p ∈ U_col i ∩ (Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius)),
        Z_col i p ≠ 0 →
          0 < (g.form p (T p) (Z_col i p)) ^ 2 -
            g.form p (T p) (T p) * g.form p (Z_col i p) (Z_col i p)
  /-- Single stationary asymptotically flat outer end `(Φ_end, Φ_end_inv)` with `O₂(r⁻¹)` metric
  decay and `O₂(r⁻²)` ADM rest-frame / zero-NUT-charge stationary shift decay. -/
  R_end : ℝ
  R_end_pos : 0 < R_end
  U_end : Set M
  U_end_open : IsOpen U_end
  U_end_sub_exterior :
    U_end ⊆ Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius)
  Φ_end : Vec4 → M
  Φ_end_inv : M → Vec4
  Φ_end_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ Φ_end (outerEndCylinder4 R_end)
  Φ_end_inv_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ Φ_end_inv U_end
  Φ_end_maps : MapsTo Φ_end (outerEndCylinder4 R_end) U_end
  Φ_end_inv_maps : MapsTo Φ_end_inv U_end (outerEndCylinder4 R_end)
  Φ_end_left_inv : ∀ x ∈ outerEndCylinder4 R_end, Φ_end_inv (Φ_end x) = x
  Φ_end_right_inv : ∀ p ∈ U_end, Φ_end (Φ_end_inv p) = p
  Φ_end_equivariant_T :
    ∀ (s : ℝ), ∀ x ∈ outerEndCylinder4 R_end,
      Φ_end (spacetimePoint4 (x 0 + s) (spatialProj4 x)) = Φ_T s (Φ_end x)
  end_covers_outer :
    ∃ R_cov > (0 : ℝ),
      ∀ p ∈ Ψ '' stationaryCylinder4 (multiExteriorModel3 N center radius),
        R_cov < ‖spatialProj4 (Ψ_inv p)‖ → p ∈ U_end
  end_proper_at_infinity :
    ∀ B > R_end, ∃ R_B > (0 : ℝ),
      ∀ p ∈ U_end, ‖spatialProj4 (Φ_end_inv p)‖ ≤ B →
        ‖spatialProj4 (Ψ_inv p)‖ ≤ R_B
  C_af : ℝ
  C_af_pos : 0 < C_af
  asymptotic_flatness_decay :
    let g_end : Vec4 → Fin 4 → Fin 4 → ℝ := fun z μ ν =>
      g.form (Φ_end z)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) Φ_end z (basisVec4 μ))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) Φ_end z (basisVec4 ν))
    ∀ x ∈ outerEndCylinder4 R_end,
      let r : ℝ := ‖spatialProj4 x‖
      (∀ μ ν : Fin 4, |g_end x μ ν - minkowskiMat4 μ ν| ≤ C_af / r) ∧
      (∀ i : Fin 3, |g_end x 0 i.succ| ≤ C_af / r ^ 2) ∧
      (∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => g_end z μ ν) x| ≤ C_af / r ^ 2) ∧
      (∀ (k i : Fin 3),
        |pderiv4 k.succ (fun z => g_end z 0 i.succ) x| ≤ C_af / r ^ 3) ∧
      (∀ (j k : Fin 3) (μ ν : Fin 4),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) x| ≤ C_af / r ^ 3) ∧
      (∀ (j k i : Fin 3),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z 0 i.succ)) x| ≤ C_af / r ^ 4)

/-- **Headline Claim — Event-Horizon Connectedness and Multi-Black-Hole Non-Existence for Smooth
(`C^∞`, Non-Analytic) 4D Stationary Pure-Vacuum Rotating Black Holes**:
Without assuming real analyticity, a priori global axisymmetry, or bifurcation `2`-spheres, every
smooth 4D asymptotically flat, globally regular, orthogonally non-trapped (`NT`) stationary
pure-vacuum (`Ric(g) = 0`) black hole exterior with `N` pairwise ergoregion-separated rotating
(`Ω_rot i ≠ 0`) `S²` Killing horizon components—allowing arbitrary combinations of degenerate
(`κ_i = 0`) and non-degenerate (`κ_i ≠ 0`) rotating horizons—has at most one horizon component
(`N ≤ 1`). -/
def Claim.smooth_multi_black_hole_nonexistence : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M]
    [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) (N : ℕ),
    Nonempty (SmoothStationaryMultiBlackHoleExterior4 M g T Φ_T N) → N ≤ 1

end TruthMines.Results.SmoothMultiBlackHoleNonexistence
