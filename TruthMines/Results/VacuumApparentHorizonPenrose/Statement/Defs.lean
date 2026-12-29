module

public import TruthMines.Results.VacuumTrappedSurfaces.Statement.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared vocabulary for `TruthMines.Results.VacuumApparentHorizonPenrose`

Verbatim definitions extracted from `Defs`, `MaximumPrinciple`, `AxisymmetricLift`,
`TrappedRegion`, `AxisymmetricVacuumODE`, `IntervalComparison`, `PolynomialEnclosure`,
`GraphBounds`, `IntervalQueries`, `SelectedEnd`, and `Main`.
-/

@[expose] public noncomputable section

open Finset Filter MeasureTheory Measure Matrix Metric Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

-- From Defs
/-- The punctured Euclidean 3-space `ℝ³ \ {0} ≅ ℝ × S²`, serving as the underlying smooth
3-manifold for two-ended asymptotically flat initial data (Schwarzschild, Kruskal, Bowen–York). -/
def puncturedSpace3 : Set Vec3 :=
  {x : Vec3 | x ≠ 0}


/-- Kelvin inversion `x ↦ (c² / ‖x‖²) • x` of scale `c > 0`, mapping the inner end `‖x‖ → 0`
of `ℝ³ \ {0}` diffeomorphically to the asymptotically Euclidean exterior `‖y‖ → ∞`. -/
def kelvinInversion3 (c : ℝ) (x : Vec3) : Vec3 :=
  (c ^ 2 / ‖x‖ ^ 2) • x


/-- Pullback `(Φ_c^* T)(y)_{ij} = ∑_{a,b} ∂_i (Φ_c)_a(y) ∂_j (Φ_c)_b(y) T(Φ_c(y))_{ab}` of a
covariant 2-tensor field under `kelvinInversion3 c`. -/
def kelvinPullbackSym2_3 (c : ℝ) (T : Sym2Field3) : Sym2Field3 :=
  fun y => Matrix.of fun i j =>
    ∑ a : Fin 3, ∑ b : Fin 3,
      pderiv3 i (fun z => kelvinInversion3 c z a) y *
      pderiv3 j (fun z => kelvinInversion3 c z b) y *
      T (kelvinInversion3 c y) a b


/-- Admissible `C¹` paths `γ : [0, 1] → ℝ³ \ {0}` joining `x` to `y`. -/
def IsAdmissiblePathP3 (x y : Vec3) (γ : ℝ → Vec3) : Prop :=
  ContDiff ℝ 1 γ ∧
  γ 0 = x ∧
  γ 1 = y ∧
  ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ puncturedSpace3


/-- Intrinsic Riemannian speed `√(g_{ij}(γ(t)) γ̇^i(t) γ̇^j(t))` of a path `γ` at parameter `t`. -/
def riemannianSpeed3 (g : Sym2Field3) (γ : ℝ → Vec3) (t : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3,
    g (γ t) i j * deriv (fun s => γ s i) t * deriv (fun s => γ s j) t)


/-- Intrinsic Riemannian length `∫_0^1 √(g(γ̇, γ̇)) dt` of a path `γ : [0, 1] → ℝ³ \ {0}`. -/
def riemannianPathLength3 (g : Sym2Field3) (γ : ℝ → Vec3) : ℝ :=
  ∫ t in (0 : ℝ)..1, riemannianSpeed3 g γ t


/-- Intrinsic Riemannian path distance `d_g(x, y)` on `ℝ³ \ {0}` defined as the infimum of
`riemannianPathLength3 g γ` over all admissible `C¹` paths joining `x` to `y`. -/
def riemannianDistP3 (g : Sym2Field3) (x y : Vec3) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → Vec3, IsAdmissiblePathP3 x y γ ∧ L = riemannianPathLength3 g γ}


/-- Metric (Cauchy / Hopf–Rinow) completeness of `(ℝ³ \ {0}, d_g)`: every `d_g`-Cauchy sequence
in `ℝ³ \ {0}` converges with respect to `d_g` to a point in `ℝ³ \ {0}`. -/
def IsGeodesicallyCompleteP3 (g : Sym2Field3) : Prop :=
  ∀ u : ℕ → Vec3,
    (∀ n : ℕ, u n ∈ puncturedSpace3) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, N ≤ n →
      riemannianDistP3 g (u m) (u n) < ε) →
    ∃ x ∈ puncturedSpace3, Tendsto (fun n : ℕ => riemannianDistP3 g (u n) x) atTop (𝓝 0)


/-- Classical `C²` / `C¹` asymptotically Euclidean end decay (`τ = 1`, Mars 2009 §2.5 eq. (19),
Cabrera Pacheco–Wolff 2024 Definition 2.1, Da Xu 2025 Definition 2.6) on `{‖x‖ ≥ R₀}`:
`g_{ij}(x) - δ_{ij} = O(‖x‖⁻¹)`, `∂_a g_{ij}(x) = O(‖x‖⁻²)`, `∂_a ∂_b g_{ij}(x) = O(‖x‖⁻³)`,
`k_{ij}(x) = O(‖x‖⁻²)`, and `∂_a k_{ij}(x) = O(‖x‖⁻³)`. -/
def HasStandardAFEndDecay3 (g k : Sym2Field3) : Prop :=
  ∃ (R₀ C : ℝ), 0 < R₀ ∧ 0 < C ∧
    ∀ x : Vec3, R₀ ≤ ‖x‖ →
      (∀ i j : Fin 3,
        |g x i j - euclidMetric3 x i j| ≤ C * ‖x‖⁻¹ ∧
        (∀ a : Fin 3, |pderiv3 a (fun z => g z i j) x| ≤ C * (‖x‖ ^ 2)⁻¹) ∧
        (∀ a b : Fin 3, |pderiv3 a (pderiv3 b (fun z => g z i j)) x| ≤ C * (‖x‖ ^ 3)⁻¹) ∧
        |k x i j| ≤ C * (‖x‖ ^ 2)⁻¹ ∧
        (∀ a : Fin 3, |pderiv3 a (fun z => k z i j) x| ≤ C * (‖x‖ ^ 3)⁻¹))


/-- ADM energy integrand `∑_{i,j} (∂_j g_{ij}(x) - ∂_i g_{jj}(x)) (x_i / ‖x‖)` on `{‖x‖ = R}`. -/
def admEnergyFluxDensity3 (g : Sym2Field3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (pderiv3 j (fun z => g z i j) x - pderiv3 i (fun z => g z j j) x) * (x i / ‖x‖)


/-- ADM energy sphere flux `(1 / (16π)) ∫_{‖x‖ = R} (∂_j g_{ij} - ∂_i g_{jj}) (x_i / ‖x‖) dμHE[2]`
evaluated with respect to 2D Euclidean Hausdorff measure `μHE[2]`. -/
def admEnergySphere3 (g : Sym2Field3) (R : ℝ) : ℝ :=
  (1 / (16 * Real.pi)) *
    ∫ x in Metric.sphere (0 : Vec3) R, admEnergyFluxDensity3 g x ∂(μHE[2] : Measure Vec3)


/-- ADM linear momentum integrand `∑_j (k_{ij}(x) - (tr_g k)(x) g_{ij}(x)) (x_j / ‖x‖)`. -/
def admMomentumFluxDensity3 (g k : Sym2Field3) (i : Fin 3) (x : Vec3) : ℝ :=
  ∑ j : Fin 3, (k x i j - covTrace3 g k x * g x i j) * (x j / ‖x‖)


/-- ADM linear momentum sphere flux `(1 / (8π)) ∫_{‖x‖ = R} (k_{ij} - (tr_g k) g_{ij}) ν^j dμHE[2]`. -/
def admMomentumSphere3 (g k : Sym2Field3) (i : Fin 3) (R : ℝ) : ℝ :=
  (1 / (8 * Real.pi)) *
    ∫ x in Metric.sphere (0 : Vec3) R, admMomentumFluxDensity3 g k i x ∂(μHE[2] : Measure Vec3)


/-- Complete, smooth (`C^∞`), two-ended asymptotically flat 3D Einstein vacuum initial data set
`(ℝ³ \ {0}, g, k)` with ADM energy `E_ADM`, ADM linear momentum `P_ADM`, and invariant ADM mass
`m_ADM = √(E_ADM² - ‖P_ADM‖²)` in the chosen exterior end `‖x‖ → ∞`. -/
structure IsCompleteTwoEndedAFVacuumData3
    (g k : Sym2Field3) (E_ADM : ℝ) (P_ADM : Vec3) (m_ADM : ℝ) : Prop where
  smooth_g : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) puncturedSpace3
  smooth_k : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => k x i j) puncturedSpace3
  vacuum : SatisfiesVacuumConstraints3 g k puncturedSpace3
  complete : IsGeodesicallyCompleteP3 g
  outer_af : HasStandardAFEndDecay3 g k
  inner_af : ∃ c : ℝ, 0 < c ∧
    HasStandardAFEndDecay3 (kelvinPullbackSym2_3 c g) (kelvinPullbackSym2_3 c k)
  tendsto_energy : Tendsto (admEnergySphere3 g) atTop (𝓝 E_ADM)
  tendsto_momentum : ∀ i : Fin 3, Tendsto (admMomentumSphere3 g k i) atTop (𝓝 (P_ADM i))
  causal_energy_momentum : ‖P_ADM‖ ≤ E_ADM
  mass_eq : m_ADM = Real.sqrt (E_ADM ^ 2 - ‖P_ADM‖ ^ 2)


/-- General compact embedded `C²` closed `2`-surface `S = {x ∈ ℝ³ \ {0} | definingFn x = 0}` that
separates the inner end `0` (`definingFn x < 0` for `0 < ‖x‖ ≤ r_in`) from the chosen exterior
asymptotically flat end `∞` (`0 < definingFn x` for `r_out ≤ ‖x‖`), oriented by its outward
`g`-unit normal pointing into the exterior domain `{0 < definingFn x}`. No symmetry, convexity,
connectedness, or graphicality restriction is imposed on `S`. For the broader Mars chosen-end
convention without the two-end separation requirement, see `SelectedEndRegion` in
`SelectedEnd.lean` and `WeakOuterDomain` in `TrappedRegion.lean`. -/
structure BoundingSurfaceP3 where
  definingFn : Vec3 → ℝ
  contDiffOn_definingFn : ContDiffOn ℝ 2 definingFn puncturedSpace3
  subset_punctured : {x : Vec3 | definingFn x = 0} ⊆ puncturedSpace3
  compact_carrier : IsCompact {x : Vec3 | definingFn x = 0}
  nonempty_carrier : {x : Vec3 | definingFn x = 0}.Nonempty
  regular_carrier : ∀ x : Vec3, definingFn x = 0 →
    ∑ i : Fin 3, (pderiv3 i definingFn x) ^ 2 ≠ 0
  inner_end_neg : ∃ r_in : ℝ, 0 < r_in ∧
    ∀ x : Vec3, x ∈ puncturedSpace3 → ‖x‖ ≤ r_in → definingFn x < 0
  outer_end_pos : ∃ r_out : ℝ, 0 < r_out ∧
    ∀ x : Vec3, r_out ≤ ‖x‖ → 0 < definingFn x


/-- Carrier `{x ∈ ℝ³ \ {0} | S.definingFn x = 0}` of a `BoundingSurfaceP3`. -/
def BoundingSurfaceP3.carrier (S : BoundingSurfaceP3) : Set Vec3 :=
  {x : Vec3 | S.definingFn x = 0}


/-- Interior region `D⁻(S) = {x ∈ ℝ³ \ {0} | S.definingFn x < 0}` of a `BoundingSurfaceP3`. -/
def BoundingSurfaceP3.interiorRegion (S : BoundingSurfaceP3) : Set Vec3 :=
  {x : Vec3 | x ∈ puncturedSpace3 ∧ S.definingFn x < 0}


/-- Exterior region `D⁺(S) = {x ∈ ℝ³ \ {0} | 0 < S.definingFn x}` containing the chosen
asymptotically flat end `‖x‖ → ∞`. -/
def BoundingSurfaceP3.exteriorRegion (S : BoundingSurfaceP3) : Set Vec3 :=
  {x : Vec3 | x ∈ puncturedSpace3 ∧ 0 < S.definingFn x}


/-- Euclidean gradient norm `|∇F(x)|_e = √(∑_i (∂_i F(x))²)`. -/
def euclidGradNorm3 (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (pderiv3 i F x) ^ 2)


/-- Exact Riemannian-to-Euclidean 2-surface area Jacobian
`√(det g(x)) · |dF(x)|_g / |∇F(x)|_e`, invariant under positive rescalings of `F`. -/
def riemannianAreaJacobian3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  Real.sqrt (g x).det * gradNorm3 g F x / euclidGradNorm3 F x


/-- Intrinsic Riemannian `2`-surface area `|S|_g` of a `BoundingSurfaceP3` in `(ℝ³ \ {0}, g)`,
integrated with respect to 2D Euclidean Hausdorff measure `μHE[2]`. -/
def riemannianSurfaceAreaP3 (g : Sym2Field3) (S : BoundingSurfaceP3) : ℝ :=
  ∫ x in S.carrier, riemannianAreaJacobian3 g S.definingFn x ∂(μHE[2] : Measure Vec3)


/-- Future outer null expansion `θ_+(x) = H_g(x) + tr_{S,g} k(x)` with respect to the outward
`g`-unit normal pointing toward the chosen asymptotically flat end (Mars 2009 §3, `θ_+ = p + q`;
Cabrera Pacheco–Wolff 2024 §2, `θ_+ = H + P`). -/
def futureOuterExpansion3 (g k : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  meanCurvature3 g F x + surfaceTrace3 g k F x


/-- A `BoundingSurfaceP3` is a **weakly future outer trapped boundary** if `θ_+ ≤ 0` everywhere
on `S` (Mars 2009 §3, p. 12–14). -/
def IsWeaklyFutureOuterTrappedP3 (g k : Sym2Field3) (S : BoundingSurfaceP3) : Prop :=
  ∀ x ∈ S.carrier, futureOuterExpansion3 g k S.definingFn x ≤ 0


/-- A `BoundingSurfaceP3` is a **future marginally outer trapped surface (MOTS)** if `θ_+ = 0`
everywhere on `S`. -/
def IsFutureMOTSP3 (g k : Sym2Field3) (S : BoundingSurfaceP3) : Prop :=
  ∀ x ∈ S.carrier, futureOuterExpansion3 g k S.definingFn x = 0


/-- The **future outer trapped region** `T_Σ⁺(g, k) ⊆ ℝ³ \ {0}`, defined as the union of the
interior regions `D⁻(S)` over *all* weakly future outer trapped boundaries `S : BoundingSurfaceP3`
(Mars 2009 §3, p. 13; Carrasco–Mars 2010 §1, p. 2). -/
def futureOuterTrappedRegionP3 (g k : Sym2Field3) : Set Vec3 :=
  ⋃ (S : BoundingSurfaceP3) (_ : IsWeaklyFutureOuterTrappedP3 g k S), S.interiorRegion


/-- A `BoundingSurfaceP3` `Σ_H` is the **outermost future MOTS (apparent horizon)** of
`(ℝ³ \ {0}, g, k)` if `Σ_H` is a future MOTS (`θ_+ = 0` everywhere on `Σ_H`), every weakly future
outer trapped boundary `S` is enclosed by `Σ_H` (`S.carrier ∩ Σ_H.exteriorRegion = ∅` and
`S.interiorRegion ⊆ Σ_H.interiorRegion ∪ Σ_H.carrier`), and `Σ_H.carrier` coincides with the
relative topological boundary `puncturedSpace3 ∩ frontier (futureOuterTrappedRegionP3 g k)` of
`T_Σ⁺(g, k)` in `ℝ³ \ {0}`. -/
structure IsOutermostFutureMOTSP3
    (g k : Sym2Field3) (S_H : BoundingSurfaceP3) : Prop where
  is_mots : IsFutureMOTSP3 g k S_H
  encloses_all_weakly_trapped :
    ∀ S : BoundingSurfaceP3, IsWeaklyFutureOuterTrappedP3 g k S →
      Disjoint S.carrier S_H.exteriorRegion ∧
      S.interiorRegion ⊆ S_H.interiorRegion ∪ S_H.carrier
  trapped_region_eq_interior :
    futureOuterTrappedRegionP3 g k = S_H.interiorRegion
  carrier_eq_frontier :
    S_H.carrier = puncturedSpace3 ∩ frontier (futureOuterTrappedRegionP3 g k)


-- From MaximumPrinciple
/-- The closed side away from the chosen outer end. This formulation needs only
    *local* inward supports at boundary points. In particular it includes any
    relatively closed bounded domain with regular C² boundary and nonpositive
    future outer expansion, even if it does not wrap around the puncture. -/
structure WeakOuterDomain (g k : Sym2Field3) (D : Set Vec3) : Prop where
  subset : D ⊆ puncturedSpace3
  closed_away : ∀ A : Set Vec3, IsClosed A → A ⊆ puncturedSpace3 → IsClosed (A ∩ D)
  bounded : ∃ r : ℝ, ∀ x ∈ D, ‖x‖ < r
  local_support : ∀ x ∈ D, D ∈ 𝓝 x ∨
    ∃ F : Vec3 → ℝ, ContDiffAt ℝ 2 F x ∧
      (∑ i : Fin 3, (pderiv3 i F x) ^ 2) ≠ 0 ∧
      futureOuterExpansion3 g k F x ≤ 0 ∧
      (∀ᶠ z in 𝓝 x, F z ≤ F x → z ∈ D)


def closedSide (S : BoundingSurfaceP3) : Set Vec3 :=
  puncturedSpace3 ∩ S.definingFn ⁻¹' Iic 0


-- From AxisymmetricLift
/-- Quadratic anisotropy ratio `A₂(B, S) = (S² - 4 B² - 1) / 4`. -/
def axA2 (B S : ℝ) : ℝ :=
  (S ^ 2 - 4 * B ^ 2 - 1) / 4


/-- Normal radial extrinsic curvature baseline `a₀(d, q₀, B, S)`. -/
def axA0 (d q0 B S : ℝ) : ℝ :=
  (-axA2 B S - 1 / 2) * q0 + (B ^ 2 - S ^ 2 / 2) * d


/-- Latitude-independent scalar invariant `J₀(d, q₀, B, S) = (tr_g k)² - |k|_g²`. -/
def axJ0 (d q0 B S : ℝ) : ℝ :=
  2 * B ^ 2 * q0 * (q0 + d) - S ^ 2 * (q0 + d) ^ 2 / 2


/-- Modified mass using the square of the averaged tangential trace.
`M(ρ) = (r / 2) * (1 - (r')² + (r² / 4) * (q₀ + d / 3)²)`. -/
def axHawkingMass (r rp d q0 : ℝ) : ℝ :=
  (r / 2) * (1 - rp ^ 2 + (r ^ 2 / 4) * (q0 + d / 3) ^ 2)


-- From TrappedRegion
def localTrappedRegion (g k : Sym2Field3) : Set Vec3 :=
  ⋃ (D : Set Vec3) (_ : WeakOuterDomain g k D), D


-- From AxisymmetricVacuumODE
/-- Smooth `C^∞` control profile `S(ρ, B)` with four smooth cutoff arguments. -/
def axSCtrl (ρ B : ℝ) : ℝ :=
  let g_neg := Real.smoothTransition ((-20 * B - 22) / 7)
  let w_out := Real.smoothTransition ((-20 * B - 35) / 9)
  let s_out := g_neg * (-9 / 5 * B + w_out * (36 / 25 + 23 / 5 * B))
  let t_in := Real.smoothTransition ((-25 * ρ - 7 / 2) / 2)
  let w_in := Real.smoothTransition ((20 * B - 30) / 9)
  let s_in := t_in * (13 / 10 + w_in * (7 / 50 - 14 / 5 * B))
  s_out + s_in


/-- 5-component real state vector `(r, r', d, q₀, B)`. -/
abbrev AxVec5 := Fin 5 → ℝ


/-- Explicit constructor for `AxVec5`. -/
def axVec5Mk (y0 y1 y2 y3 y4 : ℝ) : AxVec5 :=
  ![y0, y1, y2, y3, y4]


/-- Exact unclamped 5-state pure-vacuum ODE right-hand side at `(ρ, r, rp, d, q0, B)`. -/
def axRawRHS (ρ r rp d q0 B : ℝ) : AxVec5 :=
  let S := axSCtrl ρ B
  axVec5Mk
    rp
    ((1 - rp ^ 2) / (2 * r) + (r / 4) * axJ0 d q0 B S)
    ((d / r) * ((-2 * B ^ 2 + S ^ 2 / 2 - 3 / 2) * rp + 3 * B))
    (((2 * axA0 d q0 B S - q0) * rp - B * d) / r)
    (((2 * B ^ 3 - B * S ^ 2 / 2 - 3 * B / 2) * rp -
      B ^ 2 - S ^ 2 / 2 - 2 * S - 1 / 2) / r)


/-- Initial state `Y(0) = (3/20, 0, 5, 15, -1/2)` at `ρ = 0`. -/
def axInitVec5 : AxVec5 :=
  axVec5Mk (3 / 20) 0 5 15 (-1 / 2)


-- From GraphBounds
def seedF (u : ℝ) : ℝ :=
  (-408252279 + u ^ 2 * (-1342443 + u ^ 2 * (20443 - 369 * u ^ 2))) / 1000000000


def seedV (u : ℝ) : ℝ :=
  u * (-2684886 + u ^ 2 * (81772 - 2214 * u ^ 2)) / 1000000000


def seedA (u : ℝ) : ℝ :=
  (-2684886 + u ^ 2 * (245316 - 11070 * u ^ 2)) / 1000000000


def seedL (u : ℝ) : ℝ := (1 - u ^ 2) * seedA u - 2 * u * seedV u


def graphBand : Set ℝ := Icc (-411 / 1000) (-407 / 1000)


def graphCollar : Set ℝ := Icc (-411 / 1000) (-2 / 5)


def slopeBand : Set ℝ := Icc (-1 / 250) (1 / 250)


-- From SelectedEnd
/-- Closed side of a compact, locally defined C² weak outer boundary.
    Connected open sets in Euclidean space are path connected. -/
structure SelectedEndRegion (g k : Sym2Field3) (D : Set Vec3) : Prop where
  subset : D ⊆ puncturedSpace3
  exterior_open : IsOpen (puncturedSpace3 \ D)
  exterior_connected : IsConnected (puncturedSpace3 \ D)
  outer_end : ∃ r : ℝ, 0 < r ∧ ∀ x : Vec3, r ≤ ‖x‖ → x ∈ puncturedSpace3 \ D
  compact : IsCompact (puncturedSpace3 ∩ frontier D)
  nonempty : (puncturedSpace3 ∩ frontier D).Nonempty
  boundary : ∀ x ∈ puncturedSpace3 ∩ frontier D,
    ∃ F : Vec3 → ℝ, ContDiffAt ℝ 2 F x ∧ F x = 0 ∧
      (∑ i : Fin 3, (pderiv3 i F x) ^ 2) ≠ 0 ∧
      (∀ᶠ z in 𝓝 x, z ∈ D ↔ F z ≤ 0) ∧ futureOuterExpansion3 g k F x ≤ 0


def selectedTrappedRegion (g k : Sym2Field3) : Set Vec3 :=
  ⋃ (D : Set Vec3) (_ : SelectedEndRegion g k D), D


-- From Main
/-- Future-only apparent-horizon inequality with nonnegative surface trace
    in the complete two-ended vacuum class. -/
def PureVacuumOutermostMOTSPenroseInequality : Prop :=
  ∀ (g k : Sym2Field3) (E_ADM : ℝ) (P_ADM : Vec3) (m_ADM : ℝ) (S_H : BoundingSurfaceP3),
    IsCompleteTwoEndedAFVacuumData3 g k E_ADM P_ADM m_ADM →
    IsOutermostFutureMOTSP3 g k S_H →
    (∀ x ∈ S_H.carrier, 0 ≤ surfaceTrace3 g k S_H.definingFn x) →
    Real.sqrt (riemannianSurfaceAreaP3 g S_H / (16 * Real.pi)) ≤ m_ADM


namespace Enclosure

-- From IntervalComparison
def inBox (p w y : AxVec5) : Prop := ∀ j, |y j - p j| ≤ w j


def basis (i : Fin 5) : AxVec5 := Pi.single i 1


def offSum (i : Fin 5) (L w : AxVec5) :=
  ∑ j ∈ Finset.univ.erase i, L j * w j


/-- The checker bounds each column of the derivative on the whole row box. -/
def rowBounds (F : AxVec5 → ℝ) (p w : AxVec5) (i : Fin 5) (D : ℝ) (L : AxVec5) : Prop :=
  ∀ z, inBox p w z → ∃ J : AxVec5 →L[ℝ] ℝ, HasFDerivAt F J z ∧
    J (basis i) ≤ D ∧ ∀ j ≠ i, |J (basis j)| ≤ L j


-- From PolynomialEnclosure
def rhs (ρ : ℝ) (y : AxVec5) : AxVec5 :=
  axRawRHS ρ (y 0) (y 1) (y 2) (y 3) (y 4)


def coreBox (y : AxVec5) : Prop :=
  7 / 50 ≤ y 0 ∧ |y 1| ≤ 4 ∧ |y 2| ≤ 15 ∧ |y 3| ≤ 30 ∧ |y 4| ≤ 10


/-- The center, two error radii, larger box radii, defects and signed row bounds. -/
structure Segment (a b : ℝ) where
  P : Fin 5 → Polynomial ℝ
  A : AxVec5
  B : AxVec5
  W : AxVec5
  R : AxVec5
  D : AxVec5
  L : Fin 5 → AxVec5


def time (a b s : ℝ) := a + (b - a) * s




namespace Segment
variable {a b : ℝ} (T : Segment a b)

def center (s : ℝ) : AxVec5 := fun i => (T.P i).eval s


def radius (s : ℝ) : AxVec5 := fun i => T.A i + (T.B i - T.A i) * s


def field (a b s : ℝ) (i : Fin 5) (y : AxVec5) := (b-a) * rhs (time a b s) y i


def budget (i : Fin 5) := T.R i + offSum i (T.L i) T.W


def interiorAt (s : ℝ) (y : AxVec5) : Prop := ∀ i, |y i - T.center s i| < T.radius s i


def atEnd : Set AxVec5 := {y | inBox (T.center 1) (T.radius 1) y}



/-- Every condition tests a scalar inequality or a local box, independently
    of the solution. `Q` describes the queries to be proved along the trajectory. -/
structure Valid (Q : ℝ → AxVec5 → Prop) : Prop where
  start : ∀ i, T.A i ≤ T.W i
  stop : ∀ i, T.B i ≤ T.W i
  defect : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
    |field a b s i (T.center s) - (T.P i).derivative.eval s| ≤ T.R i
  jac : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, rowBounds (field a b s i) (T.center s) T.W i (T.D i) (T.L i)
  left : ∀ i, T.D i * T.A i + T.budget i < T.B i - T.A i
  right : ∀ i, T.D i * T.B i + T.budget i < T.B i - T.A i
  query : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, inBox (T.center s) (T.radius s) y →
    coreBox y ∧ Q (time a b s) y

end Segment

/-- A finite chain, starting at the exact initial value. Consecutive
    polynomial centers may differ. The entire previous terminal box must
    fit strictly between the new error faces. -/
inductive Reaches (Q : ℝ → AxVec5 → Prop) : ℝ → Set AxVec5 → Prop
  | first {b : ℝ} (T : Segment 0 b) (hv : T.Valid Q)
      (hin : T.interiorAt 0 axInitVec5) : Reaches Q b T.atEnd
  | next {a b : ℝ} {A : Set AxVec5} (prev : Reaches Q a A)
      (T : Segment a b) (hv : T.Valid Q)
      (link : ∀ y ∈ A, T.interiorAt 0 y) : Reaches Q b T.atEnd


def Covered (Q : ℝ → AxVec5 → Prop) : Prop :=
  (∃ A, Reaches Q (-3) A) ∧ (∃ B, Reaches Q (7 / 2) B)


-- From IntervalQueries (Enclosure)
structure CoreQueries (ρ : ℝ) (y : AxVec5) : Prop where
  outer_r : ρ = (7 / 2) → 9 / 2 < y 0
  outer_v : ρ = (7 / 2) → 9 / 10 < y 1 ∧ y 1 < 1
  outer_b : ρ = (7 / 2) → -59 / 20 < y 4 ∧ y 4 < -9 / 4
  outer_d : ρ = (7 / 2) → ((y 0) ^ 4 * y 2) ^ 2 < (1 / 1000 : ℝ) ^ 2
  outer_q : ρ = (7 / 2) → ((y 0) ^ 3 * y 3) ^ 2 < (11 : ℝ) ^ 2
  outer_M : ρ = (7 / 2) → 2 * axHawkingMass (y 0) (y 1) (y 2) (y 3) +
    (1 / 10000) / y 0 < 38551 / 100000
  inner_r : ρ = (-3) → 23 / 10 < y 0
  inner_v : ρ = (-3) → 9 / 10 < -y 1 ∧ -y 1 < 1
  inner_b : ρ = (-3) → -59 / 20 < -y 4 ∧ -y 4 < -9 / 4
  inner_d : ρ = (-3) → ((y 0) ^ 4 * y 2) ^ 2 < (1 / 1000 : ℝ) ^ 2
  inner_q : ρ = (-3) → ((y 0) ^ 3 * y 3) ^ 2 < (1 : ℝ) ^ 2
  inner_M : ρ = (-3) → 2 * axHawkingMass (y 0) (y 1) (y 2) (y 3) +
    (1 / 10000) / y 0 < 2 / 5
  round_sphere_core : ρ ∈ Icc (-2 / 5 : ℝ) (7 / 2) →
    1 / 50 ≤ 2 * y 1 / y 0 + y 3 + min 0 (y 2)
  horizon_band_r : ρ ∈ Icc (-40962 / 100000 : ℝ) (-4082 / 10000) → 39655 / 100000 ≤ y 0


def localS (y : AxVec5) : ℝ := 36 / 25 - 14 / 5 * y 4


def localTilt (y : AxVec5) (u v : ℝ) := (1 - u ^ 2) * v ^ 2 / (y 0) ^ 2


def localTrace (y : AxVec5) (u v : ℝ) : ℝ :=
  let z := localTilt y u v
  let a := axA0 (y 2) (y 3) (y 4) (localS y) + axA2 (y 4) (localS y) * y 2 * u ^ 2
  let c := (y 3 + localS y * y 2 + (y 2 - localS y * y 2) * u ^ 2) / 2
  y 3 + y 2 * u ^ 2 + (z * (a - c) - 2 * (1 - u ^ 2) * u * v * y 4 * y 2 / y 0) / (1 + z)


def localRhs (y : AxVec5) (u v : ℝ) : ℝ :=
  let z := localTilt y u v
  (2 + 3 * z) * y 1 * y 0 + u * v * z +
    (y 0) ^ 2 * Real.sqrt (1 + z) ^ 3 * localTrace y u v


structure GraphQueries (ρ : ℝ) (y : AxVec5) : Prop where
  control : 39 / 20 < y 4
  slope : ∀ u ∈ Icc (-9 / 8 : ℝ) (9 / 8), ∀ v ∈ slopeBand,
    0 < localTrace y u v ∧
    ∃ J : AxVec5 →L[ℝ] ℝ, HasFDerivAt (fun Z => localRhs Z u v) J y ∧
      0 < J (rhs ρ y) ∧ (ρ ∈ graphBand → |J (rhs ρ y) - 1| ≤ 3 / 20)
  tilt : ρ ∈ graphBand → ∀ u ∈ Icc (0 : ℝ) (9 / 8), ∀ v ∈ slopeBand,
    ∃ D : ℝ, HasDerivAt (localRhs y u) D v ∧ |D| ≤ 17 / 100
  residual : ∀ u ∈ Icc (0 : ℝ) (9 / 8), seedF u = ρ →
    |localRhs y u (seedV u) - seedL u| ≤ 1 / 1500000


def queries (ρ : ℝ) (y : AxVec5) : Prop :=
  CoreQueries ρ y ∧ (ρ ∈ graphCollar → GraphQueries ρ y)


end Enclosure

-- From IntervalQueries
/-- Two finite chains of polynomial segments passing the local tests. -/
def VacuumIntervalCertificate : Prop := Enclosure.Covered Enclosure.queries


end TruthMines.VacuumApparentHorizonPenrose
