/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Geometry.Lorentzian.CauchyChart
public import TruthMines.Results.BlackHoleUniqueness.Witness

/-!
# Structural Bridges and Partial `NT`-Elimination Theorems for `BlackHoleUniqueness`

Connects the flagship specification `TruthMines.Results.BlackHoleUniqueness.Statement` directly to
`TruthMines.Core.Geometry.Lorentzian` (`CausalRelations`, `CauchySurface`, `CauchyChart`,
`CausalCone`), formalizes the intrinsic **Orthogonal Non-Trapping (`NT`)** condition on the domain
of outer communications `D = ⟨⟨M_ext⟩⟩` modulo the stationary Killing flow `Φ_T`, and establishes
machine-checked (`0 sorry`) reduction, refutation, and partial `NT`-elimination theorems:

1. **Native `TruthMines.Core` Causality & Bernal–Sánchez Cauchy Bridges**:
   * `isOpen_domainOfOuterCommunications`, `disjoint_futureEventHorizon_doc`, and
     `futureEventHorizon_achronal` directly from `TruthMines.Core.Geometry.Lorentzian.CausalRelations`.
   * `bernal_sanchez_level_set_isCauchyOn`: every level set `{p ∈ D | τ_cauchy p = c}` of a
     Bernal–Sánchez Cauchy temporal function on an open domain `D` satisfies `TruthMines.Core`'s
     `TimeOrientation.IsCauchyOn`.
   * `not_mapsTo_compact_of_inextendible_future_causal`: no inextendible future causal curve in a
     globally hyperbolic open domain `D` is ever contained in a spacetime-compact subset `K ⊆ D`
     (demonstrating why genuine `NT` must be formulated on `Φ_T`-invariant stationary cylinders
     `stationaryCylinder Φ_T K` over compact `K ⊆ D`, rather than spacetime-compact `K ⊆ D`).
   * `SmoothStationaryVacuumBlackHole4.canonicalNonnegSpin`: every `IsStationaryKerrExteriorIsometry4`
     on `⟨⟨M_ext⟩⟩` canonically normalizes `|a_spin| ≤ M_mass` to `0 ≤ a_spin ≤ M_mass`.

2. **Unconditional Ergoregion Confinement & Partial Elimination of `NT` (`0 sorry`)**:
   * `ergoregion_nonneg_of_orthogonal_null_vector`: at any point `p`, every nonzero `T`-orthogonal
     null vector forces `0 ≤ g(T p, T p)` via `ObserverFrame.positive_perpendicular`.
   * `mapsTo_closedErgoregion_of_orthogonal_null_geodesic`: every `T`-orthogonal null geodesic in
     `D` is globally confined at all affine parameters to `closedErgoregion g T D = {p ∈ D | 0 ≤ g(T, T)}`.
   * `satisfiesHalfRayOrthogonalNontrapping_of_timelike_killing` &
     `satisfiesOrthogonalNontrapping_of_timelike_killing`: **unconditional `NT` elimination** on
     every ergoregion-free / strictly stationary exterior (`∀ p ∈ D, g(T p, T p) < 0`).
   * `SmoothStationaryVacuumBlackHole4.pushforward_end_basisVec0_eq_T`,
     `SmoothStationaryVacuumBlackHole4.killing_timelike_on_outer_end`, and
     `SmoothStationaryVacuumBlackHole4.orthogonal_null_disjoint_outer_end`: derives
     `dΦ_end(e_0) = T ∘ Φ_end` and `g(T, T) < 0` on `{‖spatialProj4 x‖ > max R_end C_af}` directly
     from `SmoothStationaryVacuumBlackHole4`, proving unconditionally that no `T`-orthogonal null
     geodesic can enter the outer asymptotic region.

3. **Flagship Reduction & Contrapositive Refutation Bridges (`0 sorry`)**:
   * `claim_of_nt_conditional_uniqueness_and_nt_elimination`: reduces
     `Claim.smooth_stationary_vacuum_black_hole_uniqueness` cleanly to
     (`NT`-conditional smooth Kerr uniqueness) + (`NT` elimination from stationary pure vacuum).
   * `exists_ergoregion_trapped_orthogonal_null_geodesic_of_not_claim`: under `NT`-conditional
     uniqueness, any counterexample to `Claim.smooth_stationary_vacuum_black_hole_uniqueness` must
     exhibit an inextendible `T`-orthogonal null geodesic in `⟨⟨M_ext⟩⟩` trapped inside a stationary
     cylinder `stationaryCylinder Φ_T K` over a compact subset `K ⊆ ⟨⟨M_ext⟩⟩`, everywhere confined
     to `closedErgoregion g T ⟨⟨M_ext⟩⟩` and disjoint from the outer asymptotic end.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Bundle Filter Function Set
open TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Manifold Topology

namespace TruthMines.Results.BlackHoleUniqueness

/-! ## 1. Topology, Achronality, Spin Normalization, and Bernal–Sánchez Cauchy Bridges -/

/-- Openness of the domain of outer communications `⟨⟨M_ext⟩⟩ = I⁺(M_ext) ∩ I⁻(M_ext)`. -/
theorem isOpen_domainOfOuterCommunications
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g) (M_ext : Set M) :
    IsOpen (domainOfOuterCommunications g T_orient M_ext) :=
  (T_orient.isOpen_chronologicalFuture M_ext).inter (T_orient.isOpen_chronologicalPast M_ext)

/-- Disjointness of the future event horizon `ℰ⁺ = ∂I⁻(M_ext) ∩ I⁺(M_ext)` and `⟨⟨M_ext⟩⟩`. -/
theorem disjoint_futureEventHorizon_doc
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g) (M_ext : Set M) :
    Disjoint (futureEventHorizon g T_orient M_ext)
      (domainOfOuterCommunications g T_orient M_ext) := by
  rw [Set.disjoint_left]
  intro p hp hdoc
  have hint : interior (T_orient.chronologicalPast M_ext) = T_orient.chronologicalPast M_ext :=
    (T_orient.isOpen_chronologicalPast M_ext).interior_eq
  have hnot : p ∉ interior (T_orient.chronologicalPast M_ext) := hp.1.2
  rw [hint] at hnot
  exact hnot hdoc.2

/-- Achronality of the future event horizon `ℰ⁺ = ∂I⁻(M_ext) ∩ I⁺(M_ext)`. -/
theorem futureEventHorizon_achronal
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g) (M_ext : Set M)
    {p q : M} (hp : p ∈ futureEventHorizon g T_orient M_ext)
    (hq : q ∈ futureEventHorizon g T_orient M_ext) :
    ¬ T_orient.Chronological p q :=
  T_orient.frontier_chronologicalPast_achronal M_ext hp.1 hq.1

/-- Canonical spin-sign normalization `0 ≤ a_spin ≤ M_mass` for any global stationary Kerr exterior
isometry on `⟨⟨M_ext⟩⟩`, obtained via `IsStationaryKerrExteriorIsometry4.negSpin`. -/
theorem canonical_nonneg_spin_isometry_on_doc
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (Φ_T : ℝ → M → M) (M_ext : Set M) {M_mass a_spin : ℝ}
    (iso : IsStationaryKerrExteriorIsometry4 g T_orient Φ_T
      (domainOfOuterCommunications g T_orient M_ext) M_mass a_spin) :
    ∃ a_nonneg : ℝ,
      0 ≤ a_nonneg ∧ a_nonneg ≤ M_mass ∧
      Nonempty (IsStationaryKerrExteriorIsometry4 g T_orient Φ_T
        (domainOfOuterCommunications g T_orient M_ext) M_mass a_nonneg) := by
  by_cases ha : 0 ≤ a_spin
  · exact ⟨a_spin, ha, by simpa [abs_of_nonneg ha] using iso.spin_le_mass, ⟨iso⟩⟩
  · have ha' : a_spin < 0 := lt_of_not_ge ha
    have ha_pos : 0 ≤ -a_spin := by linarith
    refine ⟨-a_spin, ha_pos, by simpa [abs_of_neg ha'] using iso.spin_le_mass,
      ⟨iso.negSpin (isOpen_domainOfOuterCommunications g T_orient M_ext)⟩⟩

/-- Every `TruthMines.Core` smooth future-timelike curve on `J` is an `IsFutureCausalCurveOn`. -/
theorem isFutureCausalCurveOn_of_isFutureTimelikeCurveOn
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    {J : Set ℝ} {γ : ℝ → M} (h : T_orient.IsFutureTimelikeCurveOn J γ) :
    IsFutureCausalCurveOn g T_orient J γ := by
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨htime, horient⟩ := h.2 t ht
  refine ⟨?_, ⟨htime.le, horient.le⟩⟩
  intro hzero
  simp [hzero] at htime

/-- Every level set `{p ∈ D | τ_cauchy p = c}` of a Bernal–Sánchez Cauchy temporal function on an
open domain `D ⊆ M` satisfies `TruthMines.Core`'s `TimeOrientation.IsCauchyOn`. -/
theorem bernal_sanchez_level_set_isCauchyOn
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    {D : Set M} (hD_open : IsOpen D)
    {τ_cauchy : M → ℝ}
    (hτ_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ τ_cauchy D)
    (hτ_pos : ∀ p ∈ D, ∀ v : TangentSpace 𝓘(ℝ, Vec4) p,
      v ≠ 0 → g.FutureCausalAt (T_orient.field p) v →
        0 < mvfderiv 𝓘(ℝ, Vec4) τ_cauchy p v)
    (hτ_surj : ∀ (J : Set ℝ), J.Nonempty → IsOpen J → OrdConnected J →
      ∀ γ : ℝ → M,
        IsFutureCausalCurveOn g T_orient J γ →
        MapsTo γ J D →
        EndpointFreeOn γ J D →
        τ_cauchy '' (γ '' J) = Set.univ)
    (c : ℝ) :
    T_orient.IsCauchyOn {p ∈ D | τ_cauchy p = c} D := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro J nj oj ord γ fut into free
  have hcausal : IsFutureCausalCurveOn g T_orient J γ :=
    isFutureCausalCurveOn_of_isFutureTimelikeCurveOn g T_orient fut
  have hsurj := hτ_surj J nj oj ord γ hcausal into free
  have hc_mem : c ∈ τ_cauchy '' (γ '' J) := by
    rw [hsurj]
    exact Set.mem_univ c
  rcases hc_mem with ⟨_, ⟨r, hrJ, rfl⟩, hrc⟩
  have hderiv : ∀ s ∈ J,
      HasDerivAt (τ_cauchy ∘ γ)
        (mvfderiv 𝓘(ℝ, Vec4) τ_cauchy (γ s) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s)) s := by
    intro s hs
    exact chart_curve_hasDerivAt
      (hτ_smooth.contMDiffAt (hD_open.mem_nhds (into hs)))
      (fut.1.contMDiffAt (oj.mem_nhds hs))
  have hmono : StrictMonoOn (τ_cauchy ∘ γ) J := by
    apply strictMonoOn_of_deriv_pos (convex_iff_ordConnected.mpr ord)
    · intro s hs
      exact (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      have hsJ : s ∈ J := interior_subset hs
      rw [(hderiv s hsJ).deriv]
      exact hτ_pos (γ s) (into hsJ) _ (hcausal.2 s hsJ).1 (hcausal.2 s hsJ).2
  refine ⟨r, ⟨hrJ, into hrJ, hrc⟩, ?_⟩
  rintro s ⟨hsJ, _, hsc⟩
  exact hmono.injOn hsJ hrJ (hsc.trans hrc.symm)

/-- No inextendible future causal curve in a globally hyperbolic open domain `D` can remain inside a
spacetime-compact subset `K ⊆ D`. Consequently, genuine Orthogonal Non-Trapping (`NT`) is a
property of the stationary orbit quotient `D / Φ_T` (formulated on `Φ_T`-invariant cylinders over
compact `K ⊆ D`), not of spacetime-compact subsets of `D`. -/
theorem not_mapsTo_compact_of_inextendible_future_causal
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    {D : Set M} (hgh : IsGloballyHyperbolicDomain g T_orient D)
    {J : Set ℝ} (nj : J.Nonempty) (oj : IsOpen J) (ord : OrdConnected J)
    {γ : ℝ → M} (hcausal : IsFutureCausalCurveOn g T_orient J γ)
    (into : MapsTo γ J D) (free : EndpointFreeOn γ J D)
    {K : Set M} (hK_compact : IsCompact K) (hKD : K ⊆ D) :
    ¬ MapsTo γ J K := by
  intro hγK
  rcases hgh with ⟨τ_cauchy, hτ_smooth, _, hτ_surj⟩
  have hsurj := hτ_surj J nj oj ord γ hcausal into free
  have hτK_compact : IsCompact (τ_cauchy '' K) :=
    hK_compact.image_of_continuousOn (hτ_smooth.continuousOn.mono hKD)
  rcases nj with ⟨t₀, ht₀⟩
  have hBdd : BddAbove (τ_cauchy '' K) := hτK_compact.bddAbove
  rcases hBdd with ⟨B, hB⟩
  have hmem : B + 1 ∈ τ_cauchy '' (γ '' J) := by
    rw [hsurj]
    exact Set.mem_univ (B + 1)
  rcases hmem with ⟨_, ⟨t, htJ, rfl⟩, hBt⟩
  have hle : τ_cauchy (γ t) ≤ B := hB ⟨γ t, hγK htJ, rfl⟩
  linarith
/-! ## 2. Intrinsic Orthogonal Non-Trapping (`NT`), Ergoregion Confinement & Partial `NT` Elimination -/

/-- Stationary flow cylinder `Φ_T(ℝ × K) = {Φ_T s k | s ∈ ℝ, k ∈ K}` over a subset `K ⊆ M`. -/
def stationaryCylinder {M : Type} (Φ_T : ℝ → M → M) (K : Set M) : Set M :=
  {q : M | ∃ s : ℝ, ∃ k ∈ K, Φ_T s k = q}

/-- Closed ergoregion `{p ∈ D | 0 ≤ g(T p, T p)}` inside a domain `D ⊆ M`. -/
def closedErgoregion
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (D : Set M) : Set M :=
  {p ∈ D | 0 ≤ g.form p (T p) (T p)}

/-- Inextendible affinely parametrized future-directed `T`-orthogonal null geodesic `γ : J → D`
(zero Killing energy `E = -g(T, γ') = 0`). -/
def IsInextendibleOrthogonalNullGeodesic
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (D : Set M) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  ∃ D_cov : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _),
    g.toPseudoRiemannianMetric.Compatible D_cov ∧
    D_cov.torsion = 0 ∧
    J.Nonempty ∧ IsOpen J ∧ OrdConnected J ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ J ∧
    GeodesicExponential.IsGeodesicOn D_cov γ J ∧
    MapsTo γ J D ∧
    EndpointFreeOn γ J D ∧
    ∀ t ∈ J,
      curveVelocity (I := 𝓘(ℝ, Vec4)) γ t ≠ 0 ∧
      g.form (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0 ∧
      g.form (γ t) (T_orient.field (γ t))
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) < 0 ∧
      g.form (γ t) (T (γ t))
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0

/-- **Intrinsic Orthogonal Non-Trapping (`NT`)** on `D` modulo the stationary flow `Φ_T`
(Alexakis–Ionescu–Klainerman *Ann. of Math.* **171** (2010), Hypothesis `(H3)` & *Duke Math. J.*
**163** (2014); Radu `arXiv:2609.23872v3`, Definition 1.1; Alexakis `arXiv:2612.32747v1`,
Condition `(NT)`): no inextendible future-directed `T`-orthogonal null geodesic in `D` has its
entire orbit trapped inside `stationaryCylinder Φ_T K` for a compact subset `K ⊆ D`. -/
def SatisfiesOrthogonalNontrapping
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) (D : Set M) : Prop :=
  ∀ (J : Set ℝ) (γ : ℝ → M),
    IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ →
      ∀ K : Set M, IsCompact K → K ⊆ D →
        ¬ MapsTo γ J (stationaryCylinder Φ_T K)

/-- Stronger one-sided (future/past half-ray) **Orthogonal Non-Trapping** on `D` modulo `Φ_T`:
no inextendible `T`-orthogonal null geodesic in `D` remains inside `stationaryCylinder Φ_T K`
(`K ⊆ D` compact) on any future half-ray `{t ∈ J | t₀ ≤ t}` or past half-ray `{t ∈ J | t ≤ t₀}`. -/
def SatisfiesHalfRayOrthogonalNontrapping
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) (D : Set M) : Prop :=
  ∀ (J : Set ℝ) (γ : ℝ → M),
    IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ →
      ∀ K : Set M, IsCompact K → K ⊆ D →
        ∀ t₀ ∈ J,
          ¬ MapsTo γ {t ∈ J | t₀ ≤ t} (stationaryCylinder Φ_T K) ∧
          ¬ MapsTo γ {t ∈ J | t ≤ t₀} (stationaryCylinder Φ_T K)

theorem satisfiesOrthogonalNontrapping_of_halfRay
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M}
    {Φ_T : ℝ → M → M} {D : Set M}
    (h : SatisfiesHalfRayOrthogonalNontrapping g T_orient T Φ_T D) :
    SatisfiesOrthogonalNontrapping g T_orient T Φ_T D := by
  intro J γ hγ K hKc hKD hmaps
  have hhr := h J γ hγ K hKc hKD
  obtain ⟨_, _, _, ⟨t₀, ht₀⟩, _⟩ := hγ
  exact (hhr t₀ ht₀).1 (hmaps.mono_left fun _ ht => ht.1)

/-- **Pointwise Ergoregion Confinement of `T`-Orthogonal Null Vectors**:
Every nonzero null vector `v ∈ T_p M` orthogonal to `T p` forces `0 ≤ g(T p, T p)` (because where
`T p` is timelike, `T(p)^⊥` is strictly spacelike by `ObserverFrame.positive_perpendicular`). -/
theorem ergoregion_nonneg_of_orthogonal_null_vector
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    {p : M} {v : TangentSpace 𝓘(ℝ, Vec4) p}
    (hv_ne : v ≠ 0) (hv_null : g.form p v v = 0) (hv_orth : g.form p (T p) v = 0) :
    0 ≤ g.form p (T p) (T p) := by
  by_contra! htimelike
  have hpos : 0 < g.form p v v :=
    ObserverFrame.positive_perpendicular g htimelike hv_ne hv_orth
  linarith

/-- **Global Ergoregion Confinement of `T`-Orthogonal Null Geodesics**:
Every `T`-orthogonal null geodesic in `D` is confined at all affine parameters to the closed
ergoregion `closedErgoregion g T D = {p ∈ D | 0 ≤ g(T p, T p)}`. -/
theorem mapsTo_closedErgoregion_of_orthogonal_null_geodesic
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    {D : Set M} {J : Set ℝ} {γ : ℝ → M}
    (hγ : IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ) :
    MapsTo γ J (closedErgoregion g T D) := by
  obtain ⟨_, _, _, _, _, _, _, _, hmapsD, _, horth⟩ := hγ
  intro t ht
  obtain ⟨hne, hnull, _, hT⟩ := horth t ht
  exact ⟨hmapsD ht, ergoregion_nonneg_of_orthogonal_null_vector g T hne hnull hT⟩

/-- **Unconditional `NT` Elimination on Ergoregion-Free Exteriors**:
If `T` is everywhere timelike on `D` (`∀ p ∈ D, g(T p, T p) < 0`, i.e. empty ergoregion), there
exist no `T`-orthogonal null geodesics in `D`, so both half-ray `NT` and full-orbit `NT` hold
unconditionally. -/
theorem satisfiesHalfRayOrthogonalNontrapping_of_timelike_killing
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) {D : Set M}
    (htimelike : ∀ p ∈ D, g.form p (T p) (T p) < 0) :
    SatisfiesHalfRayOrthogonalNontrapping g T_orient T Φ_T D := by
  intro J γ hγ
  have hergo := mapsTo_closedErgoregion_of_orthogonal_null_geodesic g T_orient T hγ
  obtain ⟨_, _, _, ⟨t₀, ht₀⟩, _⟩ := hγ
  obtain ⟨hD₀, hnonneg⟩ := hergo ht₀
  exact False.elim ((not_le_of_gt (htimelike (γ t₀) hD₀)) hnonneg)

theorem satisfiesOrthogonalNontrapping_of_timelike_killing
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) {D : Set M}
    (htimelike : ∀ p ∈ D, g.form p (T p) (T p) < 0) :
    SatisfiesOrthogonalNontrapping g T_orient T Φ_T D :=
  satisfiesOrthogonalNontrapping_of_halfRay
    (satisfiesHalfRayOrthogonalNontrapping_of_timelike_killing g T_orient T Φ_T htimelike)

theorem isOpen_outerEndCylinder4 (R : ℝ) :
    IsOpen (outerEndCylinder4 R) := by
  let L : Vec4 →ₗ[ℝ] Vec3 :=
    { toFun := spatialProj4
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  have hproj : Continuous spatialProj4 := L.continuous_of_finiteDimensional
  exact isOpen_lt continuous_const hproj.norm

theorem spacetimePoint4_time_shift_eq (s : ℝ) (x : Vec4) :
    spacetimePoint4 (x 0 + s) (spatialProj4 x) = x + s • basisVec4 0 := by
  ext i
  fin_cases i
  · simp [spacetimePoint4_zero, basisVec4_apply]
  · change x 1 = (x + s • basisVec4 0) 1
    simp [basisVec4_apply]
  · change x 2 = (x + s • basisVec4 0) 2
    simp [basisVec4_apply]
  · change x 3 = (x + s • basisVec4 0) 3
    simp [basisVec4_apply]

/-- On `outerEndCylinder4 hBH.R_end`, `dΦ_end(e_0)` coincides identically with `T ∘ Φ_end`. -/
theorem SmoothStationaryVacuumBlackHole4.pushforward_end_basisVec0_eq_T
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {x : Vec4} (hx : x ∈ outerEndCylinder4 hBH.R_end) :
    mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) hBH.Φ_end x (basisVec4 0) = T (hBH.Φ_end x) := by
  let σ : ℝ → Vec4 := fun s => x + s • basisVec4 0
  have hσ0 : σ 0 = x := by simp [σ]
  have hσ_diff : HasFDerivAt σ ((ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec4 0)) 0 := by
    simpa [σ] using (hasFDerivAt_id (0 : ℝ)).smul_const (basisVec4 0) |>.const_add x
  have hσ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) σ 0 :=
    hσ_diff.differentiableAt.mdifferentiableAt
  have hΦ_mdiff : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) hBH.Φ_end (σ 0) := by
    rw [hσ0]
    exact (hBH.Φ_end_smooth.contMDiffAt
      ((isOpen_outerEndCylinder4 hBH.R_end).mem_nhds hx)).mdifferentiableAt (by simp)
  have hfun : hBH.Φ_end ∘ σ = fun s => Φ_T s (hBH.Φ_end x) := by
    funext s
    change hBH.Φ_end (x + s • basisVec4 0) = Φ_T s (hBH.Φ_end x)
    rw [← spacetimePoint4_time_shift_eq s x]
    exact hBH.Φ_end_equivariant_T s x hx
  have hvel : curveVelocity (I := 𝓘(ℝ, Vec4)) (hBH.Φ_end ∘ σ) 0 = T (hBH.Φ_end x) := by
    rw [hfun]
    exact hBH.Φ_T_velocity (hBH.Φ_end x)
  have hchain : curveVelocity (I := 𝓘(ℝ, Vec4)) (hBH.Φ_end ∘ σ) 0 =
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) hBH.Φ_end (σ 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) σ 0 (1 : ℝ)) :=
    mfderiv_comp_apply 0 hΦ_mdiff hσ_mdiff (1 : ℝ)
  have hσ_vel : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) σ 0 (1 : ℝ) : Vec4) = basisVec4 0 := by
    rw [mfderiv_eq_fderiv, hσ_diff.fderiv]
    exact one_smul ℝ (basisVec4 0)
  rw [← hvel, hchain, hσ0]
  exact congrArg (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) hBH.Φ_end x) hσ_vel.symm

/-- Asymptotic flatness forces `T` to be strictly timelike (`g(T, T) < 0`) throughout the outer
asymptotic region `{Φ_end x | max R_end C_af < ‖spatialProj4 x‖}`. -/
theorem SmoothStationaryVacuumBlackHole4.killing_timelike_on_outer_end
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {x : Vec4} (hx : x ∈ outerEndCylinder4 (max hBH.R_end hBH.C_af)) :
    g.form (hBH.Φ_end x) (T (hBH.Φ_end x)) (T (hBH.Φ_end x)) < 0 := by
  have hr_gt_end : hBH.R_end < ‖spatialProj4 x‖ := lt_of_le_of_lt (le_max_left _ _) hx
  have hr_gt_C : hBH.C_af < ‖spatialProj4 x‖ := lt_of_le_of_lt (le_max_right _ _) hx
  have hr_pos : 0 < ‖spatialProj4 x‖ := lt_trans hBH.R_end_pos hr_gt_end
  have hx_end : x ∈ outerEndCylinder4 hBH.R_end := hr_gt_end
  have hdecay := (hBH.asymptotic_flatness_decay x hx_end).1 0 0
  have hpush := hBH.pushforward_end_basisVec0_eq_T hx_end
  have hmink : minkowskiMat4 0 0 = -1 := rfl
  dsimp only at hdecay
  rw [hpush, hmink] at hdecay
  have hdiv_lt : hBH.C_af / ‖spatialProj4 x‖ < 1 := (div_lt_one hr_pos).mpr hr_gt_C
  have habs := (abs_le.mp hdecay).2
  linarith

/-- No `T`-orthogonal null geodesic can ever enter the outer asymptotic region
`hBH.Φ_end '' outerEndCylinder4 (max hBH.R_end hBH.C_af)`. -/
theorem SmoothStationaryVacuumBlackHole4.orthogonal_null_disjoint_outer_end
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {D : Set M} {J : Set ℝ} {γ : ℝ → M}
    (hγ : IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ) :
    Disjoint (γ '' J) (hBH.Φ_end '' outerEndCylinder4 (max hBH.R_end hBH.C_af)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, htJ, rfl⟩ ⟨x, hx, hEq⟩
  have hergo := mapsTo_closedErgoregion_of_orthogonal_null_geodesic g T_orient T hγ htJ
  have htime := hBH.killing_timelike_on_outer_end hx
  rw [hEq] at htime
  exact (not_le_of_gt htime) hergo.2

/-! ## 3. Exact Reduction and Contrapositive Refutation Bridges to `Claim` -/

/-- Conditional uniqueness milestone: smooth (`C^∞`) 4D `I⁺`-regular stationary pure-vacuum black
hole global uniqueness assuming Orthogonal Non-Trapping (`NT`) on `⟨⟨M_ext⟩⟩`. -/
def NTConditionalBlackHoleUniqueness : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M)
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T),
    SatisfiesOrthogonalNontrapping g T_orient T Φ_T
      (domainOfOuterCommunications g T_orient hBH.M_ext) →
    ∃ M_mass a_spin : ℝ,
      Nonempty (IsStationaryKerrExteriorIsometry4 g T_orient Φ_T
        (domainOfOuterCommunications g T_orient hBH.M_ext) M_mass a_spin)

/-- Frontal `NT`-elimination target: every smooth (`C^∞`) 4D `I⁺`-regular stationary pure-vacuum
black hole exterior satisfies Orthogonal Non-Trapping (`NT`) automatically from `Ric(g) = 0` and
`I⁺`-regularity. -/
def StationaryVacuumOrthogonalNontrapping : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M)
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T),
    SatisfiesOrthogonalNontrapping g T_orient T Φ_T
      (domainOfOuterCommunications g T_orient hBH.M_ext)

/-- **Reduction Bridge**: `NT`-conditional black hole uniqueness together with `NT` elimination
from the stationary pure-vacuum equations directly implies the unconditional flagship conjecture
`Claim.smooth_stationary_vacuum_black_hole_uniqueness`. -/
theorem claim_of_nt_conditional_uniqueness_and_nt_elimination
    (hCond : NTConditionalBlackHoleUniqueness)
    (hNT : StationaryVacuumOrthogonalNontrapping) :
    Claim.smooth_stationary_vacuum_black_hole_uniqueness := by
  intro M _ _ _ _ _ g T_orient T Φ_T hBH
  exact hCond M g T_orient T Φ_T hBH (hNT M g T_orient T Φ_T hBH)

/-- **Contrapositive Refutation / Obstruction Localization Bridge**:
Assuming `NT`-conditional uniqueness, any counterexample to
`Claim.smooth_stationary_vacuum_black_hole_uniqueness` must possess an inextendible `T`-orthogonal
null geodesic `γ : J → ⟨⟨M_ext⟩⟩` whose entire trajectory is:
1. trapped in a `Φ_T`-invariant cylinder `stationaryCylinder Φ_T K` over a compact subset
   `K ⊆ ⟨⟨M_ext⟩⟩`,
2. pointwise confined to the closed ergoregion `closedErgoregion g T ⟨⟨M_ext⟩⟩`, and
3. strictly disjoint from the outer asymptotic region
   `Φ_end '' outerEndCylinder4 (max R_end C_af)`. -/
theorem exists_ergoregion_trapped_orthogonal_null_geodesic_of_not_claim
    (hCond : NTConditionalBlackHoleUniqueness)
    (hNotClaim : ¬ Claim.smooth_stationary_vacuum_black_hole_uniqueness) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace Vec4 M) (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
      (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
      (T_orient : TimeOrientation g)
      (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
      (Φ_T : ℝ → M → M)
      (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T),
      let D : Set M := domainOfOuterCommunications g T_orient hBH.M_ext
      ∃ (J : Set ℝ) (γ : ℝ → M) (K : Set M),
        IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ ∧
        IsCompact K ∧
        K ⊆ D ∧
        MapsTo γ J (stationaryCylinder Φ_T K) ∧
        MapsTo γ J (closedErgoregion g T D) ∧
        Disjoint (γ '' J) (hBH.Φ_end '' outerEndCylinder4 (max hBH.R_end hBH.C_af)) := by
  by_contra hNo
  apply hNotClaim
  intro M instTop instT2 instSC instChart instMan g T_orient T Φ_T hBH
  apply hCond M g T_orient T Φ_T hBH
  intro J γ hγ K hKc hKD hmaps
  exact hNo ⟨M, instTop, instT2, instSC, instChart, instMan, g, T_orient, T, Φ_T, hBH,
    J, γ, K, hγ, hKc, hKD, hmaps,
    mapsTo_closedErgoregion_of_orthogonal_null_geodesic g T_orient T hγ,
    hBH.orthogonal_null_disjoint_outer_end hγ⟩

end TruthMines.Results.BlackHoleUniqueness
