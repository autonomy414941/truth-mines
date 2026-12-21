module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.VacuumTrappedSurfaces.Defs

/-!
# Two-ended asymptotically flat vacuum data, future outer boundaries and ADM mass

The coordinate formulas are on the punctured space `ℝ³ ∖ {0}`. We select the
end at infinity, using a Kelvin chart for the second end. The global surfaces
here separate the two ends. `SelectedEnd` also treats domains with only local
defining functions and without any condition at the other end.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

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

/-! ### 1. Intrinsic Riemannian curve length, path distance, and metric completeness on `ℝ³ \ {0}` -/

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

/-! ### 2. Asymptotic flatness, ADM energy-momentum flux integrals, and ADM mass -/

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

/-! ### 3. General `C²` bounding closed `2`-surfaces, null expansions, `T_Σ⁺`, and Riemannian area -/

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

end TruthMines.VacuumApparentHorizonPenrose
