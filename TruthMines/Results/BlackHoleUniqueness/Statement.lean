/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.CausalCone
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Boundary
public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.CurveConnection
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# Result Statement: Unconditional Uniqueness of Smooth (`C^∞`) 4D Stationary Vacuum Black Holes

Formalizes the **Smooth (`C^∞`) Four-Dimensional Stationary Asymptotically Flat Pure-Vacuum Black
Hole Uniqueness Conjecture** (the pure-vacuum Kerr uniqueness / no-hair conjecture without real
analyticity; P. T. Chruściel, J. Lopes Costa, and M. Heusler, *Stationary Black Holes: Uniqueness
and Beyond*, *Living Rev. Relativ.* **15**:7 (2012), Definition 2.1 (`I⁺`-regularity) and
Conjecture 3.4; P. T. Chruściel and J. Lopes Costa, *Astérisque* **321** (2008), 195–265,
`arXiv:0806.0016`, §2–4; S. Alexakis, A. D. Ionescu, and S. Klainerman, *Ann. of Math.* **171**
(2010), 2089–2153 & *Duke Math. J.* **163** (2014), 2603–2661) directly atop `TruthMines.Core`:

> Every smooth (`C^∞`) four-dimensional, `I⁺`-regular, stationary, asymptotically flat pure-vacuum
> (`Ric(g) = 0`, `Λ = 0`) black hole spacetime with a single asymptotically flat end and non-empty
> future event horizon has domain of outer communications `⟨⟨M_ext⟩⟩ = I⁺(M_ext) ∩ I⁻(M_ext)`
> globally `C^∞`-isometric (equivariantly with respect to the stationary Killing flow and future
> time orientation) to the domain of outer communications `{r_KS > M + √(M² - a²)}` of a single 4D
> Kerr black hole spacetime with mass `M > 0` and specific angular momentum `|a| ≤ M` (uniformly
> encompassing Schwarzschild `a = 0`, subextremal Kerr `0 < |a| < M`, and extremal Kerr
> `|a| = M`).

## Absent Auxiliary Hypotheses (Full Unconditional Scope)
In contrast to conditional uniqueness and rigidity results in the literature, the specification
`SmoothStationaryVacuumBlackHole4` assumes **none** of the following:
1. **No real analyticity (`C^ω`)**: the spacetime manifold `M`, Lorentzian metric `g`, and
   stationary Killing vector field `T` are only `C^∞`-smooth.
2. **No global or local axial symmetry**: neither a global rotational Killing field nor a local
   axisymmetric horizon collar is assumed at entry.
3. **No orthogonal non-trapping (`NT`) or ergoregion condition `(E)`**: no dynamical hypothesis is
   imposed on `T`-orthogonal null geodesics or ergoregion islands (contrast A. F. Radu,
   `arXiv:2609.23872v3`, and S. Alexakis, `arXiv:2612.32747v1`).
4. **No horizon connectedness (`N = 1`) or spherical topology (`S²`)**: the compact future-horizon
   cross-section `∂𝒮 = closure 𝒮 \ 𝒮 ⊂ ℰ⁺` is not assumed connected, smooth, or spherical at entry.
5. **No non-degeneracy (`κ > 0`) or bifurcation `2`-sphere**: arbitrary degenerate (`κ = 0`),
   non-degenerate (`κ > 0`), or mixed event-horizon components without bifurcation surfaces are
   admitted (contrast Y. Huang, J. Li, J. Li, and X.-P. Zhu, `arXiv:2611.16853v1`).
6. **No smallness or near-Kerr closeness**: no small spin `|a|/M ≪ 1` or Mars–Simon tensor
   smallness is assumed.

## Anchor Branch Note
Recorded on the specification anchor branch `black-hole-uniqueness-target` (`0 sorry`, accompanied
by Kerr-family non-vacuity/model-fidelity witnesses in `Witness.lean` and reduction bridges in
`Bridges.lean`; not submitted as a definition-only PR to `upstream`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Bundle Filter Function Set
open TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Manifold Topology

namespace TruthMines.Results.BlackHoleUniqueness

/-! ## 1. Ambient 4D/3D Coordinate Spaces and Reference Kerr–Schild Family (`M > 0, |a| ≤ M`) -/

/-- Four-dimensional model spacetime coordinate space `ℝ⁴` (`(t, x₁, x₂, x₃)`). -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional spatial coordinate space `ℝ³` (`(x₁, x₂, x₃)`). -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Spatial projection `(t, x₁, x₂, x₃) ↦ (x₁, x₂, x₃)` from `ℝ⁴` to `ℝ³`. -/
def spatialProj4 (x : Vec4) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => x i.succ

/-- Spacetime point constructor `(t, u) ↦ (t, u₀, u₁, u₂)` from `ℝ × ℝ³` to `ℝ⁴`. -/
def spacetimePoint4 (t : ℝ) (u : Vec3) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cases t fun i => u i)

/-- `μ`-th coordinate partial derivative `∂_μ f (x)` on `ℝ⁴`. -/
def pderiv4 (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  fderiv ℝ f x (basisVec4 μ)

/-- Stationary outer asymptotic end cylinder `{x ∈ ℝ⁴ | R < ‖spatialProj4 x‖}` (`ℝ × (ℝ³ \ B̄_R)`). -/
def outerEndCylinder4 (R : ℝ) : Set Vec4 :=
  {x : Vec4 | R < ‖spatialProj4 x‖}

/-- Standard 4D Minkowski metric matrix `η = diag(-1, +1, +1, +1)`. -/
def minkowskiMat4 (μ ν : Fin 4) : ℝ :=
  if μ = ν then (if μ = 0 then (-1 : ℝ) else 1) else 0
/-- Squared oblate-spheroidal Kerr–Schild radius
`r_KS(a, x)² = ((R² - a²) + √((R² - a²)² + 4 a² x₃²)) / 2` on `ℝ⁴`, reducing to Euclidean `R²`
when `a = 0` (Schwarzschild). -/
def kerrSchildRadiusSq (a_spin : ℝ) (x : Vec4) : ℝ :=
  let R_sq : ℝ := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2
  ((R_sq - a_spin ^ 2) +
    Real.sqrt ((R_sq - a_spin ^ 2) ^ 2 + 4 * a_spin ^ 2 * (x 3) ^ 2)) / 2

/-- Pole-free Cartesian Kerr–Schild radial coordinate `r_KS(a, x) ≥ 0` on `ℝ⁴`. -/
def kerrSchildRadius (a_spin : ℝ) (x : Vec4) : ℝ :=
  Real.sqrt (kerrSchildRadiusSq a_spin x)

/-- Outer Kerr event-horizon radius `r_+(M, a) = M + √(M² - a²)` (`2 M` for Schwarzschild `a = 0`,
`M` for extremal Kerr `|a| = M`). -/
def kerrHorizonRadius (M_mass a_spin : ℝ) : ℝ :=
  M_mass + Real.sqrt (M_mass ^ 2 - a_spin ^ 2)

/-- Canonical pole-free 4D Kerr exterior domain of outer communications
`{x ∈ ℝ⁴ | r_+(M, a) < r_KS(a, x)}` in Cartesian Kerr–Schild coordinates (`M > 0, |a| ≤ M`). -/
def kerrExteriorDomain4 (M_mass a_spin : ℝ) : Set Vec4 :=
  {x : Vec4 | kerrHorizonRadius M_mass a_spin < kerrSchildRadius a_spin x}

/-- Kerr–Schild scalar potential `H(M, a, x) = 2 M r³ / (r⁴ + a² x₃²)`. -/
def kerrSchildProfileH (M_mass a_spin : ℝ) (x : Vec4) : ℝ :=
  let r : ℝ := kerrSchildRadius a_spin x
  2 * M_mass * r ^ 3 / (r ^ 4 + a_spin ^ 2 * (x 3) ^ 2)

/-- Ingoing Kerr–Schild null covector `l_μ(a, x) = (1, (r x₁ + a x₂)/(r² + a²),
(r x₂ - a x₁)/(r² + a²), x₃ / r)` on `ℝ⁴`. -/
def kerrSchildNullCovec4 (a_spin : ℝ) (x : Vec4) (μ : Fin 4) : ℝ :=
  let r : ℝ := kerrSchildRadius a_spin x
  match μ with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (r * x 1 + a_spin * x 2) / (r ^ 2 + a_spin ^ 2)
  | ⟨2, _⟩ => (r * x 2 - a_spin * x 1) / (r ^ 2 + a_spin ^ 2)
  | ⟨3, _⟩ => x 3 / r

/-- Exact 4D Cartesian Kerr–Schild metric matrix `g_KS(M, a)_{μν} = η_{μν} + H l_μ l_ν`, smooth
and pole-free across `{r_KS(a, x) > 0}` (including both rotation axes `x₁ = x₂ = 0` and the event
horizon `r_KS = r_+`) for all `M > 0` and `|a| ≤ M` (`a = 0` Schwarzschild, `0 < |a| < M`
subextremal Kerr, and `|a| = M` extremal Kerr). -/
def kerrSchildMetricMat4 (M_mass a_spin : ℝ) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  minkowskiMat4 μ ν +
    kerrSchildProfileH M_mass a_spin x *
      kerrSchildNullCovec4 a_spin x μ *
      kerrSchildNullCovec4 a_spin x ν

/-- Bilinear form `u^μ g_KS(M, a)_{μν}(x) v^ν` of the 4D Kerr–Schild metric at `x ∈ ℝ⁴`. -/
def kerrSchildBilin4 (M_mass a_spin : ℝ) (x u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, kerrSchildMetricMat4 M_mass a_spin x μ ν * u μ * v ν

/-- Global everywhere-timelike future reference vector field
`V_fut(M, a, x) = (1 + (1 + H)⁻¹, -l₁, -l₂, -l₃)` on `{r_KS(a, x) > 0}`, satisfying
`g_KS(V_fut, V_fut) = -(H + 3) / (H + 1)² < 0`. -/
def kerrFutureObserver4 (M_mass a_spin : ℝ) (x : Vec4) : Vec4 :=
  let H : ℝ := kerrSchildProfileH M_mass a_spin x
  let l : Fin 4 → ℝ := kerrSchildNullCovec4 a_spin x
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1 + 1 / (1 + H), -l 1, -l 2, -l 3]

/-! ## 2. Intrinsic Causality, Domain of Outer Communications, and `I⁺`-Regularity -/

/-- Single smooth future-directed causal curve piece from `p` to `q` wholly contained in a domain
`Ω ⊆ M`, built directly over `TruthMines.Core`'s `SmoothCurvePiece` and `IsFutureCausal`. -/
def CausalPieceIn
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} (T_orient : TimeOrientation g)
    (Ω : Set M) (p q : M) : Prop :=
  ∃ c : SmoothCurvePiece 𝓘(ℝ, Vec4) p q,
    c.IsFutureCausal T_orient ∧ MapsTo c.curve (Icc c.start c.finish) Ω

/-- Smooth future-directed causal curve `γ : J → M` on an open parameter set `J ⊆ ℝ`. -/
def IsFutureCausalCurveOn
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (J : Set ℝ) (γ : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ J ∧
  ∀ t ∈ J,
    curveVelocity (I := 𝓘(ℝ, Vec4)) γ t ≠ 0 ∧
    g.FutureCausalAt (T_orient.field (γ t)) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)

/-- Domain of outer communications `⟨⟨M_ext⟩⟩ = I⁺(M_ext) ∩ I⁻(M_ext)` of an asymptotic end
`M_ext ⊆ M` (Chruściel–Lopes Costa–Heusler *Living Rev. Relativ.* **15**:7 (2012), §2.4,
eq. `(2.11)`), reusing `TruthMines.Core`'s piecewise-smooth `TimeOrientation.chronologicalFuture`
and `TimeOrientation.chronologicalPast`. -/
def domainOfOuterCommunications
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (M_ext : Set M) : Set M :=
  T_orient.chronologicalFuture M_ext ∩ T_orient.chronologicalPast M_ext

/-- Future event horizon `ℰ⁺ = ∂I⁻(M_ext) ∩ I⁺(M_ext)` bounding the domain of outer communications
to the future (Chruściel–Lopes Costa–Heusler *Living Rev. Relativ.* **15**:7 (2012), §2.4,
eqs. `(2.11)`–`(2.12)`), reusing `TruthMines.Core`'s `TimeOrientation.chronologicalPast` and
`TimeOrientation.chronologicalFuture`. -/
def futureEventHorizon
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (M_ext : Set M) : Set M :=
  frontier (T_orient.chronologicalPast M_ext) ∩ T_orient.chronologicalFuture M_ext

/-- Global hyperbolicity of an open domain `D ⊆ M`, formulated via Bernal–Sánchez's characterization
(*Commun. Math. Phys.* **257** (2005), 43–50, Theorem 1.1): `D` admits a smooth Cauchy temporal
function `τ_cauchy` whose differential is strictly positive on every nonzero future causal vector in
`D` and whose values along every inextendible smooth future causal curve in `D` cover all of `ℝ`
(so every level set `{p ∈ D | τ_cauchy p = c}` is an acausal smooth spacelike Cauchy hypersurface of
`D`). -/
def IsGloballyHyperbolicDomain
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (D : Set M) : Prop :=
  ∃ τ_cauchy : M → ℝ,
    ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ τ_cauchy D ∧
    (∀ p ∈ D, ∀ v : TangentSpace 𝓘(ℝ, Vec4) p,
      v ≠ 0 → g.FutureCausalAt (T_orient.field p) v →
        0 < mvfderiv 𝓘(ℝ, Vec4) τ_cauchy p v) ∧
    (∀ (J : Set ℝ), J.Nonempty → IsOpen J → OrdConnected J →
      ∀ γ : ℝ → M,
        IsFutureCausalCurveOn g T_orient J γ →
        MapsTo γ J D →
        EndpointFreeOn γ J D →
        τ_cauchy '' (γ '' J) = Set.univ)

/-- Maximal affinely parametrized future-directed null geodesic generator `γ : J → ℰ⁺` of the
future event horizon `ℰ⁺ = ∂I⁻(M_ext) ∩ I⁺(M_ext)` (future-inextendible in `I⁺(M_ext)` and maximal
among open parameter intervals mapped into `ℰ⁺`). -/
def IsFutureHorizonNullGenerator
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (M_ext : Set M) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  let E_plus : Set M := futureEventHorizon g T_orient M_ext
  ∃ D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _),
    g.toPseudoRiemannianMetric.Compatible D ∧
    D.torsion = 0 ∧
    J.Nonempty ∧ IsOpen J ∧ OrdConnected J ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ J ∧
    GeodesicExponential.IsGeodesicOn D γ J ∧
    MapsTo γ J E_plus ∧
    (∀ t ∈ J,
      g.form (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0 ∧
      g.form (γ t) (T_orient.field (γ t))
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) < 0) ∧
    (∀ y ∈ T_orient.chronologicalFuture M_ext,
      ¬ Tendsto (fun t : J => γ t.1) atTop (𝓝 y)) ∧
    (∀ (J' : Set ℝ) (γ' : ℝ → M),
      IsOpen J' → OrdConnected J' → J ⊆ J' →
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ' J' →
      GeodesicExponential.IsGeodesicOn D γ' J' →
      MapsTo γ' J' E_plus →
      (∀ t ∈ J, γ' t = γ t) →
      J' = J)
/-! ## 3. Chruściel–Costa `I⁺`-Regularity, Unconditional Black Hole Data, and Headline Claim -/

/-- Partial Cauchy slice `𝒮 ⊆ ⟨⟨M_ext⟩⟩` witnessing Chruściel–Costa `I⁺`-regularity (Chruściel–Lopes
Costa–Heusler *Living Rev. Relativ.* **15**:7 (2012), Definition 2.1, eq. `(2.23)`, specialized to a
single asymptotically flat end `M_ext` with non-empty black hole event horizon):
* `𝒮` is a connected, acausal, smooth spacelike hypersurface in `D = ⟨⟨M_ext⟩⟩`;
* `closure 𝒮` in `M` is a `3`-dimensional topological manifold-with-boundary with interior `𝒮` and
  non-empty compact boundary `∂𝒮 = closure 𝒮 \ 𝒮 ⊆ ℰ⁺ = ∂I⁻(M_ext) ∩ I⁺(M_ext)`;
* `closure 𝒮` consists of a compact interior region together with the single outer spatial end
  `{Φ_end(0, u) | ‖u‖ > R_slice}`; and
* `ℰ⁺` is ruled by its future-inextendible null geodesic generators, each of which intersects
  `∂𝒮 = closure 𝒮 \ 𝒮` at a unique parameter. -/
structure IsIPlusRegularSlice
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (R_end : ℝ) (M_ext : Set M) (Φ_end : Vec4 → M) (𝒮 : Set M) : Prop where
  slice_sub_doc : 𝒮 ⊆ domainOfOuterCommunications g T_orient M_ext
  slice_connected : IsConnected 𝒮
  slice_spacelike_hypersurface :
    ∀ p ∈ 𝒮,
      ∃ (U_p : Set M) (τ_p : M → ℝ),
        IsOpen U_p ∧
        U_p ⊆ domainOfOuterCommunications g T_orient M_ext ∧
        p ∈ U_p ∧
        ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ τ_p U_p ∧
        𝒮 ∩ U_p = {q ∈ U_p | τ_p q = 0} ∧
        ∀ q ∈ U_p, ∀ v : TangentSpace 𝓘(ℝ, Vec4) q,
          v ≠ 0 → g.FutureCausalAt (T_orient.field q) v →
            0 < mvfderiv 𝓘(ℝ, Vec4) τ_p q v
  slice_acausal :
    ∀ p ∈ 𝒮, ∀ q ∈ 𝒮,
      ¬ Relation.TransGen
          (CausalPieceIn T_orient (domainOfOuterCommunications g T_orient M_ext)) p q
  closure_manifold_with_boundary :
    ∀ p ∈ closure 𝒮,
      ∃ (V : Set M) (W : Set Vec3) (φ : M → Vec3) (ψ : Vec3 → M),
        IsOpen V ∧ p ∈ V ∧ IsOpen W ∧
        ContinuousOn φ (closure 𝒮 ∩ V) ∧
        ContinuousOn ψ (W ∩ {u : Vec3 | 0 ≤ u 0}) ∧
        MapsTo φ (closure 𝒮 ∩ V) (W ∩ {u : Vec3 | 0 ≤ u 0}) ∧
        MapsTo ψ (W ∩ {u : Vec3 | 0 ≤ u 0}) (closure 𝒮 ∩ V) ∧
        (∀ q ∈ closure 𝒮 ∩ V, ψ (φ q) = q) ∧
        (∀ u ∈ W ∩ {u : Vec3 | 0 ≤ u 0}, φ (ψ u) = u) ∧
        (∀ q ∈ closure 𝒮 ∩ V, q ∈ 𝒮 ↔ 0 < (φ q) 0)
  end_containment_and_compact_interior :
    ∃ R_slice ≥ R_end,
      ({p : M | ∃ u : Vec3, R_slice < ‖u‖ ∧ p = Φ_end (spacetimePoint4 0 u)} ⊆ 𝒮) ∧
      IsCompact (closure 𝒮 \
        {p : M | ∃ u : Vec3, R_slice < ‖u‖ ∧ p = Φ_end (spacetimePoint4 0 u)})
  boundary_nonempty : (closure 𝒮 \ 𝒮).Nonempty
  boundary_sub_future_horizon :
    closure 𝒮 \ 𝒮 ⊆ futureEventHorizon g T_orient M_ext
  future_horizon_covered_by_generators :
    ∀ p ∈ futureEventHorizon g T_orient M_ext,
      ∃ (J : Set ℝ) (γ : ℝ → M),
        IsFutureHorizonNullGenerator g T_orient M_ext J γ ∧ p ∈ γ '' J
  boundary_meets_each_generator_once :
    ∀ (J : Set ℝ) (γ : ℝ → M),
      IsFutureHorizonNullGenerator g T_orient M_ext J γ →
        ∃! t, t ∈ J ∧ γ t ∈ closure 𝒮 \ 𝒮

/-- **Unconditional Smooth (`C^∞`) 4D `I⁺`-Regular Stationary Asymptotically Flat Pure-Vacuum
Black Hole Spacetime** (`Ric(g) = 0`, `Λ = 0`; Chruściel–Lopes Costa–Heusler *Living Rev. Relativ.*
**15**:7 (2012), Definition 2.1 & Conjecture 3.4):
imposes **no** real analyticity, **no** global or local axial symmetry, **no** orthogonal
non-trapping (`NT`), **no** horizon connectedness (`N = 1`) or `S²` cross-section assumption,
**no** non-degeneracy (`κ > 0`) or bifurcation `2`-sphere, and **no** small-spin or near-Kerr
closeness. -/
structure SmoothStationaryVacuumBlackHole4
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) where
  connected_spacetime : ConnectedSpace M
  vacuum : g.IsVacuum
  T_smooth :
    ContMDiff 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4).prod 𝓘(ℝ, Vec4)) ∞
      (fun p : M => Bundle.TotalSpace.mk' Vec4 p (T p))
  T_killing : g.toPseudoRiemannianMetric.IsIntrinsicKillingOn T Set.univ
  Φ_T_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec4)) 𝓘(ℝ, Vec4) ∞ (Function.uncurry Φ_T)
  Φ_T_zero : ∀ p : M, Φ_T 0 p = p
  Φ_T_add : ∀ (s₁ s₂ : ℝ) (p : M), Φ_T (s₁ + s₂) p = Φ_T s₁ (Φ_T s₂ p)
  Φ_T_velocity :
    ∀ p : M, curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ_T s p) 0 = T p
  Φ_T_isometry :
    ∀ (s : ℝ) (p : M) (u v : TangentSpace 𝓘(ℝ, Vec4) p),
      g.form (Φ_T s p)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p u)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p v) = g.form p u v
  /-- Single stationary `C³_{-1}` asymptotically flat outer end `(R_end, M_ext, Φ_end, Φ_end_inv)`
  where `T = dΦ_end(∂_0)` is future-directed timelike and unit-normalized at infinity. -/
  R_end : ℝ
  R_end_pos : 0 < R_end
  M_ext : Set M
  M_ext_open : IsOpen M_ext
  Φ_end : Vec4 → M
  Φ_end_inv : M → Vec4
  Φ_end_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ Φ_end (outerEndCylinder4 R_end)
  Φ_end_inv_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ Φ_end_inv M_ext
  Φ_end_maps : MapsTo Φ_end (outerEndCylinder4 R_end) M_ext
  Φ_end_inv_maps : MapsTo Φ_end_inv M_ext (outerEndCylinder4 R_end)
  Φ_end_left_inv : ∀ x ∈ outerEndCylinder4 R_end, Φ_end_inv (Φ_end x) = x
  Φ_end_right_inv : ∀ p ∈ M_ext, Φ_end (Φ_end_inv p) = p
  Φ_end_equivariant_T :
    ∀ (s : ℝ), ∀ x ∈ outerEndCylinder4 R_end,
      Φ_end (spacetimePoint4 (x 0 + s) (spatialProj4 x)) = Φ_T s (Φ_end x)
  T_future_at_infinity :
    ∃ R_fut ≥ R_end, ∀ x ∈ outerEndCylinder4 R_fut,
      g.form (Φ_end x) (T_orient.field (Φ_end x)) (T (Φ_end x)) < 0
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
      (∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => g_end z μ ν) x| ≤ C_af / r ^ 2) ∧
      (∀ (j k : Fin 3) (μ ν : Fin 4),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) x| ≤ C_af / r ^ 3) ∧
      (∀ (i j k : Fin 3) (μ ν : Fin 4),
        |pderiv4 i.succ (pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν))) x| ≤
          C_af / r ^ 4)
  /-- Global hyperbolicity of `⟨⟨M_ext⟩⟩ = I⁺(M_ext) ∩ I⁻(M_ext)` and existence of an `I⁺`-regular
  partial Cauchy slice `𝒮 ⊆ ⟨⟨M_ext⟩⟩` with non-empty compact future-horizon boundary
  `∂𝒮 ⊆ ℰ⁺` (Definition 2.1). -/
  doc_globally_hyperbolic :
    IsGloballyHyperbolicDomain g T_orient
      (domainOfOuterCommunications g T_orient M_ext)
  iplus_regular_slice :
    ∃ 𝒮 : Set M, IsIPlusRegularSlice g T_orient R_end M_ext Φ_end 𝒮

/-- Global `C^∞` stationary and time-orientation-preserving Lorentzian isometry between the domain
of outer communications `D = ⟨⟨M_ext⟩⟩` of `(M, g, T_orient, Φ_T)` and the canonical pole-free
4D Kerr exterior `(kerrExteriorDomain4 M_mass a_spin, kerrSchildMetricMat4 M_mass a_spin)` with
parameters `(M_mass, a_spin)`. -/
structure IsStationaryKerrExteriorIsometry4
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T_orient : TimeOrientation g)
    (Φ_T : ℝ → M → M)
    (D : Set M)
    (M_mass a_spin : ℝ) where
  mass_pos : 0 < M_mass
  spin_le_mass : |a_spin| ≤ M_mass
  F : M → Vec4
  F_inv : Vec4 → M
  F_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ F D
  F_inv_smooth :
    ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ F_inv (kerrExteriorDomain4 M_mass a_spin)
  F_maps : MapsTo F D (kerrExteriorDomain4 M_mass a_spin)
  F_inv_maps : MapsTo F_inv (kerrExteriorDomain4 M_mass a_spin) D
  F_left_inv : ∀ p ∈ D, F_inv (F p) = p
  F_right_inv : ∀ x ∈ kerrExteriorDomain4 M_mass a_spin, F (F_inv x) = x
  F_equivariant_T :
    ∀ (s : ℝ), ∀ p ∈ D, F (Φ_T s p) = F p + s • basisVec4 0
  F_preserves_time_orientation :
    ∀ p ∈ D,
      kerrSchildBilin4 M_mass a_spin (F p)
        (kerrFutureObserver4 M_mass a_spin (F p))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) F p (T_orient.field p)) < 0
  F_isometry :
    ∀ p ∈ D, ∀ u v : TangentSpace 𝓘(ℝ, Vec4) p,
      kerrSchildBilin4 M_mass a_spin (F p)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) F p u)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) F p v) = g.form p u v

/-- **Headline Conjecture — Unconditional Uniqueness of Smooth (`C^∞`) 4D Stationary Asymptotically
Flat Pure-Vacuum Black Holes** (Chruściel–Lopes Costa–Heusler *Living Rev. Relativ.* **15**:7
(2012), Conjecture 3.4 in pure vacuum `Ric(g) = 0`):
Every smooth (`C^∞`) four-dimensional, `I⁺`-regular, stationary, asymptotically flat pure-vacuum
black hole spacetime `(M, g, T_orient, T, Φ_T)` with a single asymptotically flat end and non-empty
future event horizon—assuming neither real analyticity, nor global or local axial symmetry, nor
orthogonal non-trapping (`NT`), nor horizon connectedness (`N = 1`), nor non-degeneracy (`κ > 0`) or
a bifurcation `2`-sphere—has domain of outer communications `⟨⟨M_ext⟩⟩ = I⁺(M_ext) ∩ I⁻(M_ext)`
globally `C^∞`-isometric (equivariantly with respect to `Φ_T` and future time orientation) to a
single 4D Kerr black hole exterior with mass `M_mass > 0` and specific angular momentum
`|a_spin| ≤ M_mass`. -/
def Claim.smooth_stationary_vacuum_black_hole_uniqueness : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M)
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T),
    ∃ M_mass a_spin : ℝ,
      Nonempty (IsStationaryKerrExteriorIsometry4 g T_orient Φ_T
        (domainOfOuterCommunications g T_orient hBH.M_ext) M_mass a_spin)

end TruthMines.Results.BlackHoleUniqueness
