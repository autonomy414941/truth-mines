module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.Statement
import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffineEnergy
import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Completeness
import TruthMines.StrongCosmicCensorship.BoostBivectorAlgebra
import TruthMines.StrongCosmicCensorship.BoundaryChart
import Mathlib.Topology.Compactness.Compact

/-!
# Exterior and Global Future-Timelike-Completeness `C⁰` / `C⁰ ∩ W^{1,2}_loc` Boundary Trapping

Establishes the exterior and global future-timelike-completeness boundary-trapping and
inextendibility theorems on the frozen specification `TruthMines.Results.CompactPastVacuumCauchyHorizon.Statement`,
adapting **Galloway, Ling & Sbierski** (*Commun. Math. Phys.* **359** (2018), 937–949 /
`arXiv:1704.00353`, Theorems 1, 3.3 & 3.6), **Sbierski** (`arXiv:2007.12049`, Proposition 2.11),
and **Y. Li** (`hexagon:2612.01235v1`, Proposition 5.3 & §6):

1. **Exterior Timelike-Completeness Under-Graph Localization
   (`exists_trappedUnderGraphBoundaryChart4_of_exteriorTimelikeComplete`)**:
   For every globally hyperbolic 4D spacetime `(M, g, T)`, every open future set `B_int ⊆ M`
   (`IsOpenFutureSet4 T B_int`, modeling a black-hole interior behind an event horizon) whose
   exterior is future timelike geodesically complete for trajectories not entering `B_int`
   (`IsExteriorTimelikeCompleteOutside4 g T B_int`), and every proper `C⁰` Lorentzian extension
   `(M_ext, g_ext, ι)` with `(futureBoundary4 g T g_ext ι).Nonempty`, there exists an adapted
   `2`-Lipschitz `UnderGraphBoundaryChart4 g T g_ext ι` whose entire open under-graph collar maps
   into `ι '' B_int`.
2. **Global Future-Timelike-Completeness `C⁰` and `C⁰ ∩ W^{1,2}_loc` Inextendibility
   (`futureBoundary4_eq_empty_of_futureTimelikeComplete`,
   `not_isFutureC0W12LocExtendible4_of_futureTimelikeComplete`)**:
   Specializing to `B_int = ∅`, every globally hyperbolic future-timelike-geodesically-complete
   4D Lorentzian spacetime has `futureBoundary4 g T g_ext ι = ∅` for every proper `C⁰` extension,
   and in particular satisfies `¬ IsFutureC0W12LocExtendible4 g T`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 0. Coordinate Split Helpers and `C⁰` / Exterior-Completeness Predicates -/

/-- Spatial projection `(y₀, y₁, y₂, y₃) ↦ (y₁, y₂, y₃)` from `Vec4` to `Vec3`. -/
def spatialProj4 (y : Vec4) : Vec3 :=
  WithLp.toLp 2 (fun i : Fin 3 => y i.succ)

/-- Insertion `(t, x) ↦ (t, x₀, x₁, x₂) ∈ Vec4` of a time coordinate and spatial vector. -/
def joinTimeSpatial4 (t : ℝ) (x : Vec3) : Vec4 :=
  WithLp.toLp 2 (Fin.cases t (fun i : Fin 3 => x i))

@[simp]
lemma basisVec4_apply (μ ν : Fin 4) :
    basisVec4 μ ν = if ν = μ then (1 : ℝ) else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [basisVec4]

@[simp]
lemma joinTimeSpatial4_zero (t : ℝ) (x : Vec3) :
    joinTimeSpatial4 t x 0 = t := rfl

@[simp]
lemma spatialProj4_joinTimeSpatial4 (t : ℝ) (x : Vec3) :
    spatialProj4 (joinTimeSpatial4 t x) = x := by
  ext i; fin_cases i <;> rfl

lemma norm_joinTimeSpatial4_le_add_ms (t : ℝ) (x : Vec3) :
    ‖joinTimeSpatial4 t x‖ ≤ |t| + ‖x‖ := by
  have hnn : 0 ≤ |t| + ‖x‖ := add_nonneg (abs_nonneg t) (norm_nonneg x)
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (norm_nonneg (joinTimeSpatial4 t x))]
  apply Real.sqrt_le_sqrt
  have h4 : ‖joinTimeSpatial4 t x‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change t ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = t ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)
    ring
  have h2 : 0 ≤ 2 * |t| * ‖x‖ := by positivity
  have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith

lemma timelike_causal_same_cone_neg
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {x : M}
    {t v₁ v₂ : TangentSpace I₄ x}
    (ht : g.form x t t < 0) (hv₁ : g.form x v₁ v₁ < 0) (hv₂ : g.form x v₂ v₂ ≤ 0)
    (htv₁ : g.form x t v₁ < 0) (htv₂ : g.form x t v₂ < 0) :
    g.form x v₁ v₂ < 0 := by
  have hperp_pos : ∀ w : TangentSpace I₄ x, w ≠ 0 → g.form x t w = 0 → 0 < g.form x w w := by
    intro w hw htw
    obtain ⟨t₀, _, ht₀⟩ := g.index_one x
    have ht0 : t ≠ 0 := fun hz => by simp [hz] at ht
    have htt₀ : g.form x t₀ t ≠ 0 := fun hz => (not_lt_of_gt ht) (ht₀ t hz ht0)
    let κ := g.form x t₀ w / g.form x t₀ t
    let z := w - κ • t
    have htz : g.form x t₀ z = 0 := by simp [z, κ, smul_eq_mul, div_mul_cancel₀ _ htt₀]
    have htz' : g.form x t z = -(κ * g.form x t t) := by simp [z, htw, smul_eq_mul]
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, map_zero, eq_comm, neg_eq_zero] at htz'
      have hκ0 := (mul_eq_zero.mp htz').resolve_right ht.ne
      exact hw (by simpa [z, hκ0] using h0)
    have hzz : g.form x z z = g.form x w w + κ ^ 2 * g.form x t t := by
      simp [z, smul_eq_mul, htw, g.symmetric x w t]; ring
    have hp := ht₀ z htz hz0
    nlinarith [sq_nonneg κ]
  let α : ℝ := g.form x t v₁ / g.form x t t
  let β : ℝ := g.form x t v₂ / g.form x t t
  have hα_pos : 0 < α := div_pos_of_neg_of_neg htv₁ ht
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg htv₂ ht
  let w₁ : TangentSpace I₄ x := v₁ - α • t
  let w₂ : TangentSpace I₄ x := v₂ - β • t
  have horth₁ : g.form x t w₁ = 0 := by simp [w₁, α, smul_eq_mul, div_mul_cancel₀ _ ht.ne]
  have horth₂ : g.form x t w₂ = 0 := by simp [w₂, β, smul_eq_mul, div_mul_cancel₀ _ ht.ne]
  have hperp_nn : ∀ w : TangentSpace I₄ x, g.form x t w = 0 → 0 ≤ g.form x w w := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (hperp_pos w hw0 hw).le
  have hw₁_lt : g.form x w₁ w₁ < α ^ 2 * (-g.form x t t) := by
    have : g.form x v₁ v₁ = g.form x w₁ w₁ + α ^ 2 * g.form x t t := by
      have hv : v₁ = w₁ + α • t := by simp [w₁]
      conv_lhs => rw [hv]
      simp [horth₁, g.symmetric x w₁ t, smul_eq_mul]; ring
    linarith
  have hw₂_le : g.form x w₂ w₂ ≤ β ^ 2 * (-g.form x t t) := by
    have : g.form x v₂ v₂ = g.form x w₂ w₂ + β ^ 2 * g.form x t t := by
      have hv : v₂ = w₂ + β • t := by simp [w₂]
      conv_lhs => rw [hv]
      simp [horth₂, g.symmetric x w₂ t, smul_eq_mul]; ring
    linarith
  have horth_comb : g.form x t (β • w₁ - α • w₂) = 0 := by simp [horth₁, horth₂, smul_eq_mul]
  have hcomb_nn : 0 ≤ g.form x (β • w₁ - α • w₂) (β • w₁ - α • w₂) := hperp_nn _ horth_comb
  have hcomb_eq : g.form x (β • w₁ - α • w₂) (β • w₁ - α • w₂) =
      β ^ 2 * g.form x w₁ w₁ - (2 * α * β * g.form x w₁ w₂) + α ^ 2 * g.form x w₂ w₂ := by
    simp [g.symmetric x w₂ w₁, smul_eq_mul]; ring
  have hprod_eq : g.form x v₁ v₂ = g.form x w₁ w₂ + α * β * g.form x t t := by
    have hv1 : v₁ = w₁ + α • t := by simp [w₁]
    have hv2 : v₂ = w₂ + β • t := by simp [w₂]
    conv_lhs => rw [hv1, hv2]
    simp [horth₁, horth₂, g.symmetric x w₁ t, smul_eq_mul]; ring
  have h1 : β ^ 2 * g.form x w₁ w₁ < α ^ 2 * β ^ 2 * (-g.form x t t) := by
    calc β ^ 2 * g.form x w₁ w₁
        < β ^ 2 * (α ^ 2 * (-g.form x t t)) := mul_lt_mul_of_pos_left hw₁_lt (sq_pos_of_pos hβ_pos)
      _ = α ^ 2 * β ^ 2 * (-g.form x t t) := by ring
  have h2 : α ^ 2 * g.form x w₂ w₂ ≤ α ^ 2 * β ^ 2 * (-g.form x t t) := by
    calc α ^ 2 * g.form x w₂ w₂
        ≤ α ^ 2 * (β ^ 2 * (-g.form x t t)) := mul_le_mul_of_nonneg_left hw₂_le (sq_nonneg α)
      _ = α ^ 2 * β ^ 2 * (-g.form x t t) := by ring
  have hexp : 2 * α * β * g.form x v₁ v₂ =
      2 * α * β * g.form x w₁ w₂ - 2 * (α ^ 2 * β ^ 2 * (-g.form x t t)) := by
    rw [hprod_eq]; ring
  have h2αβ_pos : 0 < 2 * α * β := by positivity
  have hprod_mul : 2 * α * β * g.form x v₁ v₂ < 0 := by
    linarith [hcomb_nn, hcomb_eq, hexp, h1, h2]
  exact neg_of_mul_neg_right hprod_mul h2αβ_pos.le

/-- Proper `C⁰` Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)` into a connected Hausdorff
smooth four-manifold `M_ext` (imposing no `W^{1,2}_loc` assumption, symmetry, or field equation). -/
structure IsProperC0Extension4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Prop where
  smooth_emb : ContMDiff I₄ I₄ ∞ ι
  injective : Function.Injective ι
  isOpenMap : IsOpenMap ι
  proper_range : Set.range ι ≠ Set.univ
  isometry : ∀ (x : M) (u v : TangentSpace I₄ x),
    g_ext.form (ι x) (mfderiv I₄ I₄ ι x u) (mfderiv I₄ I₄ ι x v) = g.form x u v

lemma IsProperC0W12LocExtension4.toProperC0 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext] [SecondCountableTopology M_ext]
    [ConnectedSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h : IsProperC0W12LocExtension4 g g_ext ι) :
    IsProperC0Extension4 g g_ext ι where
  smooth_emb := h.smooth_emb
  injective := h.injective
  isOpenMap := h.isOpenMap
  proper_range := h.proper_range
  isometry := h.isometry

/-- Adapted Lipschitz under-graph future boundary chart
`U_< = {(t, x) ∈ (-ε₀, ε₀) × B(0, r) : t < f(x)}` of a continuous Lorentzian extension. -/
structure UnderGraphBoundaryChart4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) where
  c : OpenPartialHomeomorph M_ext Vec4
  hc_atlas : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext
  ε₀ : ℝ
  r : ℝ
  L_lip : ℝ≥0
  f : Vec3 → ℝ
  hε₀_pos : 0 < ε₀
  hr_pos : 0 < r
  hf_lip : LipschitzWith L_lip f
  hbox_target : ∀ t ∈ Set.Icc (-ε₀) ε₀, ∀ x ∈ Metric.closedBall (0 : Vec3) r,
    joinTimeSpatial4 t x ∈ c.target
  hf_bounds : ∀ x ∈ Metric.closedBall (0 : Vec3) r,
    -ε₀ / 2 ≤ f x ∧ f x ≤ ε₀ / 2
  hunder_range : ∀ x ∈ Metric.ball (0 : Vec3) r, ∀ t ∈ Set.Ioo (-ε₀) (f x),
    c.symm (joinTimeSpatial4 t x) ∈ Set.range ι
  hgraph_exit : ∀ x ∈ Metric.ball (0 : Vec3) r,
    c.symm (joinTimeSpatial4 (f x) x) ∉ Set.range ι
  hdt_timelike : ∀ t ∈ Set.Icc (-ε₀) ε₀, ∀ x ∈ Metric.closedBall (0 : Vec3) r,
    cMetricInChart4 g_ext c (joinTimeSpatial4 t x) 0 0 < 0
  hdt_future : ∀ p : M, ι p ∈ c.source →
    spatialProj4 (c (ι p)) ∈ Metric.ball (0 : Vec3) r →
    -ε₀ < c (ι p) 0 → c (ι p) 0 < f (spatialProj4 (c (ι p))) →
    g_ext.form (ι p) (mfderiv I₄ I₄ ι p (T.field p))
      (AtlasChart.field c (basisVec4 0) (ι p)) < 0

/-- Global hyperbolicity of a 4D time-oriented Lorentzian spacetime `(M, g, T)`. -/
structure IsGloballyHyperbolicSpacetime4 {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) : Prop where
  strongly_causal : T.StronglyCausal
  compact_diamonds : ∀ p q : M, IsCompact (T.causalDiamond p q)

/-- Open future set `B_int ⊆ M`: open in `M` and closed under future-directed causal curves. -/
def IsOpenFutureSet4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) (B_int : Set M) : Prop :=
  IsOpen B_int ∧ ∀ p ∈ B_int, ∀ q : M, T.Causal p q → q ∈ B_int

/-- Exterior future timelike geodesic completeness outside `B_int ⊆ M`: every future-directed
timelike geodesic starting in `M \ B_int` whose forward trajectory never enters `B_int` is
defined for all nonnegative affine times `[0, ∞)`. -/
def IsExteriorTimelikeCompleteOutside4
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) (B_int : Set M) : Prop :=
  ∃ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U),
    g.toPseudoRiemannianMetric.Compatible D ∧ D.torsion = 0 ∧
    ∀ u : TangentBundle I₄ M,
      u.1 ∉ B_int →
      T.FutureTimelikeAt u.1 u.2 →
      (∀ t : ℝ, 0 ≤ t → t ∈ GeodesicFlow.geodesicTimeDomain D hreg u →
        GeodesicFlow.maximalGeodesic D hreg u t ∉ B_int) →
      ∀ t : ℝ, 0 ≤ t → t ∈ GeodesicFlow.geodesicTimeDomain D hreg u

/-- Global future timelike geodesic completeness of `(M, g, T)`. -/
def IsFutureTimelikeGeodesicallyComplete4
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) : Prop :=
  ∃ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U),
    g.toPseudoRiemannianMetric.Compatible D ∧ D.torsion = 0 ∧
    ∀ u : TangentBundle I₄ M,
      T.FutureTimelikeAt u.1 u.2 →
      ∀ t : ℝ, 0 ≤ t → t ∈ GeodesicFlow.geodesicTimeDomain D hreg u

lemma IsFutureTimelikeGeodesicallyComplete4.exteriorEmpty
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h : IsFutureTimelikeGeodesicallyComplete4 g T) :
    IsExteriorTimelikeCompleteOutside4 g T (∅ : Set M) := by
  rcases h with ⟨D, hreg, hmet, htor, hcomp⟩
  exact ⟨D, hreg, hmet, htor, fun u _ hft _ t ht => hcomp u hft t ht⟩

section NearlyMinkowskiCausalChains

/-- Standard Minkowski diagonal entry `diag(-1, 1, 1, 1)` on `Fin 4`. -/
def etaMat4 (a b : Fin 4) : ℝ :=
  if a = b then (if a = 0 then (-1 : ℝ) else 1) else 0

private lemma etaMat4_eq_sc_minkowskiInvMat4 (a b : Fin 4) :
    TruthMines.StrongCosmicCensorship.minkowskiInvMat4 a b = etaMat4 a b := by
  fin_cases a <;> fin_cases b <;>
    simp [TruthMines.StrongCosmicCensorship.minkowskiInvMat4, etaMat4]

/-- Pointwise cone, proper-time speed, and `∂_{w₀}`-pairing estimates for any `(1 / 500)`-nearly
Minkowski matrix `G_mat` and any future-causal vector `ξ : Vec4` (`0 < ξ 0`, `G_mat(ξ, ξ) ≤ 0`). -/
lemma nearlyMinkowski500_causal_bounds
    {G_mat : Fin 4 → Fin 4 → ℝ}
    (hnear : ∀ a b : Fin 4, |G_mat a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    {ξ : Vec4} (hξ0 : 0 < ξ 0)
    (hcausal : ∑ a : Fin 4, ∑ b : Fin 4, G_mat a b * ξ a * ξ b ≤ 0) :
    ‖spatialProj4 ξ‖ ≤ (21 / 20 : ℝ) * (ξ 0) ∧
    -(∑ a : Fin 4, ∑ b : Fin 4, G_mat a b * ξ a * ξ b) ≤ ((11 / 10 : ℝ) * (ξ 0)) ^ 2 ∧
    ∑ b : Fin 4, G_mat 0 b * ξ b < 0 := by
  let S_sp : ℝ := (ξ 1) ^ 2 + (ξ 2) ^ 2 + (ξ 3) ^ 2
  have hsp_sq : ‖spatialProj4 ξ‖ ^ 2 = S_sp := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hS_nn : 0 ≤ S_sp := by dsimp [S_sp]; positivity
  -- Perturbation `Δ a b = G_mat a b - etaMat4 a b` with `|Δ a b| ≤ 1 / 500`
  have hΔ_entry : ∀ a b : Fin 4,
      |(G_mat a b - etaMat4 a b) * ξ a * ξ b| ≤
        (1 / 1000 : ℝ) * ((ξ a) ^ 2 + (ξ b) ^ 2) := by
    intro a b
    have hab : |G_mat a b - etaMat4 a b| ≤ (1 / 500 : ℝ) := hnear a b
    have hxy : |ξ a| * |ξ b| ≤ ((ξ a) ^ 2 + (ξ b) ^ 2) / 2 := by
      have hsq : 0 ≤ (|ξ a| - |ξ b|) ^ 2 := sq_nonneg _
      have ha2 : |ξ a| ^ 2 = (ξ a) ^ 2 := sq_abs _
      have hb2 : |ξ b| ^ 2 = (ξ b) ^ 2 := sq_abs _
      linarith only [hsq, ha2, hb2]
    rw [abs_mul, abs_mul]
    have hm := mul_le_mul hab hxy (by positivity) (by norm_num)
    linarith only [hm]
  have hquad_split :
      ∑ a : Fin 4, ∑ b : Fin 4, G_mat a b * ξ a * ξ b =
        (-(ξ 0) ^ 2 + S_sp) +
          ∑ a : Fin 4, ∑ b : Fin 4, (G_mat a b - etaMat4 a b) * ξ a * ξ b := by
    have heta : ∑ a : Fin 4, ∑ b : Fin 4, etaMat4 a b * ξ a * ξ b = -(ξ 0) ^ 2 + S_sp := by
      simp only [Fin.sum_univ_four, etaMat4, S_sp]
      norm_num
      ring
    rw [← heta, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  have herr_abs :
      |∑ a : Fin 4, ∑ b : Fin 4, (G_mat a b - etaMat4 a b) * ξ a * ξ b| ≤
        (4 / 500 : ℝ) * ((ξ 0) ^ 2 + S_sp) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin 4, |∑ b : Fin 4, (G_mat a b - etaMat4 a b) * ξ a * ξ b|
        ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(G_mat a b - etaMat4 a b) * ξ a * ξ b| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, (1 / 1000 : ℝ) * ((ξ a) ^ 2 + (ξ b) ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hΔ_entry a b
      _ = (4 / 500 : ℝ) * ((ξ 0) ^ 2 + S_sp) := by
          simp only [Fin.sum_univ_four]
          dsimp [S_sp]; ring
  have herr_bds := abs_le.mp herr_abs
  -- 1. `S_sp ≤ (504 / 496) * (ξ 0)^2 ≤ ((21 / 20) * ξ 0)^2`
  have hS_le : S_sp ≤ ((21 / 20 : ℝ) * (ξ 0)) ^ 2 := by
    have h1 : (496 / 500 : ℝ) * S_sp ≤ (504 / 500 : ℝ) * (ξ 0) ^ 2 := by
      linarith only [hcausal, hquad_split, herr_bds.1]
    have h2 : (504 / 496 : ℝ) * (ξ 0) ^ 2 ≤ ((21 / 20 : ℝ) * (ξ 0)) ^ 2 := by
      have h02 : 0 ≤ (ξ 0) ^ 2 := sq_nonneg _
      nlinarith only [h02]
    nlinarith only [h1, h2]
  have hcone : ‖spatialProj4 ξ‖ ≤ (21 / 20 : ℝ) * (ξ 0) := by
    have hrhs_nn : 0 ≤ (21 / 20 : ℝ) * (ξ 0) := by positivity
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
    apply Real.sqrt_le_sqrt
    rwa [hsp_sq]
  -- 2. `-(G_mat(ξ, ξ)) ≤ ((11 / 10) * ξ 0)^2`
  have hspeed_sq :
      -(∑ a : Fin 4, ∑ b : Fin 4, G_mat a b * ξ a * ξ b) ≤ ((11 / 10 : ℝ) * (ξ 0)) ^ 2 := by
    have h1 : -(∑ a : Fin 4, ∑ b : Fin 4, G_mat a b * ξ a * ξ b) ≤
        (504 / 500 : ℝ) * (ξ 0) ^ 2 - (496 / 500 : ℝ) * S_sp := by
      linarith only [hquad_split, herr_bds.1]
    have h02 : 0 ≤ (ξ 0) ^ 2 := sq_nonneg _
    nlinarith only [h1, hS_nn, h02]
  -- 3. `∑ b, G_mat 0 b * ξ b < 0`
  have hpair_neg : ∑ b : Fin 4, G_mat 0 b * ξ b < 0 := by
    rw [Fin.sum_univ_four]
    have h00 : G_mat 0 0 ≤ -499 / 500 := by
      have h := (abs_le.mp (hnear 0 0)).2
      dsimp [etaMat4] at h; linarith only [h]
    have h01 := (abs_le.mp (hnear 0 1)).2
    have h02 := (abs_le.mp (hnear 0 2)).2
    have h03 := (abs_le.mp (hnear 0 3)).2
    have h01' := (abs_le.mp (hnear 0 1)).1
    have h02' := (abs_le.mp (hnear 0 2)).1
    have h03' := (abs_le.mp (hnear 0 3)).1
    dsimp [etaMat4] at h01 h02 h03 h01' h02' h03'
    have hx_i : ∀ i : Fin 3, |ξ i.succ| ≤ (21 / 20 : ℝ) * (ξ 0) := by
      intro i
      have hle : |ξ i.succ| ≤ ‖spatialProj4 ξ‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (spatialProj4 ξ) i
      exact hle.trans hcone
    have hb1 : G_mat 0 1 * ξ 1 ≤ (1 / 500 : ℝ) * |ξ 1| := by
      have ha : |G_mat 0 1 * ξ 1| ≤ (1 / 500 : ℝ) * |ξ 1| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      exact (le_abs_self _).trans ha
    have hb2 : G_mat 0 2 * ξ 2 ≤ (1 / 500 : ℝ) * |ξ 2| := by
      have ha : |G_mat 0 2 * ξ 2| ≤ (1 / 500 : ℝ) * |ξ 2| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      exact (le_abs_self _).trans ha
    have hb3 : G_mat 0 3 * ξ 3 ≤ (1 / 500 : ℝ) * |ξ 3| := by
      have ha : |G_mat 0 3 * ξ 3| ≤ (1 / 500 : ℝ) * |ξ 3| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      exact (le_abs_self _).trans ha
    have hm0 : G_mat 0 0 * ξ 0 ≤ (-499 / 500 : ℝ) * (ξ 0) :=
      mul_le_mul_of_nonneg_right h00 hξ0.le
    have hx1 : |ξ 1| ≤ (21 / 20 : ℝ) * (ξ 0) := hx_i 0
    have hx2 : |ξ 2| ≤ (21 / 20 : ℝ) * (ξ 0) := hx_i 1
    have hx3 : |ξ 3| ≤ (21 / 20 : ℝ) * (ξ 0) := hx_i 2
    linarith only [hm0, hb1, hb2, hb3, hx1, hx2, hx3, hξ0]
  exact ⟨hcone, hspeed_sq, hpair_neg⟩

/-- One smooth future-causal curve piece in `(1 / 500)`-nearly-Minkowski boundary-chart coordinates
inside `Metric.ball 0 R_box` (`0 < R_box ≤ R₀`). -/
structure ExtCausalPiece4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4)
    (R_box : ℝ) (u v : Vec4) where
  start : ℝ
  finish : ℝ
  ordered : start < finish
  curve : ℝ → Vec4
  start_eq : curve start = u
  finish_eq : curve finish = v
  smooth : ∀ s ∈ Set.Icc start finish, ContDiffAt ℝ (⊤ : ℕ∞) curve s
  in_ball : ∀ s ∈ Set.Icc start finish, curve s ∈ Metric.ball (0 : Vec4) R_box
  dt_pos : ∀ s ∈ Set.Icc start finish, 0 < (deriv curve s) 0
  causal : ∀ s ∈ Set.Icc start finish,
    ∑ a : Fin 4, ∑ b : Fin 4,
      cMetricInChart4 g_ext c (curve s) a b * (deriv curve s a) * (deriv curve s b) ≤ 0

namespace ExtCausalPiece4

variable {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
  {g_ext : ContinuousLorentzianMetric4 M_ext} {c : OpenPartialHomeomorph M_ext Vec4}
  {R_box : ℝ} {u v : Vec4}

def speed (p : ExtCausalPiece4 g_ext c R_box u v) (s : ℝ) : ℝ :=
  Real.sqrt (-(∑ a : Fin 4, ∑ b : Fin 4,
    cMetricInChart4 g_ext c (p.curve s) a b * (deriv p.curve s a) * (deriv p.curve s b)))

def length (p : ExtCausalPiece4 g_ext c R_box u v) : ℝ :=
  ∫ s in p.start..p.finish, p.speed s

def restrict (p : ExtCausalPiece4 g_ext c R_box u v) {a b : ℝ}
    (ha : p.start ≤ a) (hb : b ≤ p.finish) (hab : a < b) :
    ExtCausalPiece4 g_ext c R_box (p.curve a) (p.curve b) where
  start := a
  finish := b
  ordered := hab
  curve := p.curve
  start_eq := rfl
  finish_eq := rfl
  smooth := fun s hs => p.smooth s ⟨ha.trans hs.1, hs.2.trans hb⟩
  in_ball := fun s hs => p.in_ball s ⟨ha.trans hs.1, hs.2.trans hb⟩
  dt_pos := fun s hs => p.dt_pos s ⟨ha.trans hs.1, hs.2.trans hb⟩
  causal := fun s hs => p.causal s ⟨ha.trans hs.1, hs.2.trans hb⟩

lemma deriv_continuousOn (p : ExtCausalPiece4 g_ext c R_box u v) :
    ContinuousOn (deriv p.curve) (Set.Icc p.start p.finish) := by
  intro s hs
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) p.curve s := p.smooth s hs
  obtain ⟨U_nb, hU_mem, hcd_on⟩ := hcd.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨ε, hε, hball_U⟩ := Metric.mem_nhds_iff.mp hU_mem
  have hcd_ball : ContDiffOn ℝ 1 p.curve (Metric.ball s ε) := hcd_on.mono hball_U
  have hd_on : ContinuousOn (fderiv ℝ p.curve) (Metric.ball s ε) :=
    hcd_ball.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hev : deriv p.curve =ᶠ[𝓝 s] fun r => (fderiv ℝ p.curve r) (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with r _
    rfl
  have hc_at : ContinuousAt (fun r => (fderiv ℝ p.curve r) (1 : ℝ)) s :=
    (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).continuous.continuousAt.comp
      (hd_on.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)))
  exact (hc_at.congr hev.symm).continuousWithinAt

lemma cMetricInChart4_continuousOn_target
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext) (a b : Fin 4) :
    ContinuousOn (fun w => cMetricInChart4 g_ext c w a b) c.target := by
  intro y hy
  have hp : c.symm y ∈ c.source := c.map_target hy
  have hform : ContMDiffAt I₄ ((𝓘(ℝ, Vec4)).prod 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)) 0
      (fun q => TotalSpace.mk' (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) q (g_ext.form q)) (c.symm y) :=
    (contMDiff_zero_iff.mpr g_ext.continuous_form).contMDiffAt
  have hfa : ContMDiffAt I₄ (𝓘(ℝ, Vec4)).tangent 0
      (fun q => TotalSpace.mk' Vec4 q (AtlasChart.field c (basisVec4 a) q)) (c.symm y) :=
    (AtlasChart.field_smooth c hc (basisVec4 a) hp).of_le zero_le
  have hfb : ContMDiffAt I₄ (𝓘(ℝ, Vec4)).tangent 0
      (fun q => TotalSpace.mk' Vec4 q (AtlasChart.field c (basisVec4 b) q)) (c.symm y) :=
    (AtlasChart.field_smooth c hc (basisVec4 b) hp).of_le zero_le
  have hpair : ContMDiffAt I₄ ((𝓘(ℝ, Vec4)).prod 𝓘(ℝ, ℝ)) 0
      (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M_ext ℝ) q
        (g_ext.form q (AtlasChart.field c (basisVec4 a) q)
          (AtlasChart.field c (basisVec4 b) q))) (c.symm y) :=
    hform.clm_bundle_apply₂ hfa hfb
  have hsec : ContMDiffAt I₄ 𝓘(ℝ, ℝ) 0
      (fun q => g_ext.form q (AtlasChart.field c (basisVec4 a) q)
        (AtlasChart.field c (basisVec4 b) q)) (c.symm y) :=
    (Bundle.contMDiffAt_section (c.symm y)).mp hpair
  have hsymm : ContMDiffAt I₄ I₄ 0 c.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc hy).of_le zero_le
  exact (hsec.comp y hsymm).continuousAt.continuousWithinAt

lemma speed_continuousOn (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (p : ExtCausalPiece4 g_ext c R_box u v) :
    ContinuousOn p.speed (Set.Icc p.start p.finish) := by
  have hderiv_cont := p.deriv_continuousOn
  have hcurve_cont : ContinuousOn p.curve (Set.Icc p.start p.finish) :=
    fun s hs => (p.smooth s hs).continuousAt.continuousWithinAt
  have hmet_cont : ∀ a b : Fin 4,
      ContinuousOn (fun w => cMetricInChart4 g_ext c w a b) (Metric.ball (0 : Vec4) R_box) :=
    fun a b => (cMetricInChart4_continuousOn_target hc a b).mono hball_tgt
  refine ContinuousOn.sqrt (ContinuousOn.neg ?_)
  refine continuousOn_finsetSum Finset.univ fun a _ =>
    continuousOn_finsetSum Finset.univ fun b _ => ?_
  have h1 : ContinuousOn (fun s => cMetricInChart4 g_ext c (p.curve s) a b)
      (Set.Icc p.start p.finish) :=
    (hmet_cont a b).comp hcurve_cont fun s hs => p.in_ball s hs
  have h2 : ContinuousOn (fun s => deriv p.curve s a) (Set.Icc p.start p.finish) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).comp_continuousOn hderiv_cont
  have h3 : ContinuousOn (fun s => deriv p.curve s b) (Set.Icc p.start p.finish) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) b).comp_continuousOn hderiv_cont
  exact (h1.mul h2).mul h3

lemma length_nonneg (p : ExtCausalPiece4 g_ext c R_box u v) : 0 ≤ p.length :=
  intervalIntegral.integral_nonneg p.ordered.le fun _ _ => Real.sqrt_nonneg _

lemma length_split (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (p : ExtCausalPiece4 g_ext c R_box u v) {m : ℝ}
    (hm : m ∈ Set.Ioo p.start p.finish) :
    p.length =
      (p.restrict le_rfl hm.2.le hm.1).length +
        (p.restrict hm.1.le le_rfl hm.2).length := by
  have hcont := p.speed_continuousOn hc hball_tgt
  have hi1 : IntervalIntegrable p.speed volume p.start m :=
    (hcont.mono (Set.Icc_subset_Icc_right hm.2.le)).intervalIntegrable_of_Icc hm.1.le
  have hi2 : IntervalIntegrable p.speed volume m p.finish :=
    (hcont.mono (Set.Icc_subset_Icc_left hm.1.le)).intervalIntegrable_of_Icc hm.2.le
  exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm

lemma piece_bounds (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    (p : ExtCausalPiece4 g_ext c R_box u v) :
    u 0 < v 0 ∧
    ‖spatialProj4 v - spatialProj4 u‖ ≤ (21 / 20 : ℝ) * (v 0 - u 0) ∧
    p.length ≤ (11 / 10 : ℝ) * (v 0 - u 0) := by
  have h0_hd : ∀ s ∈ Set.Icc p.start p.finish,
      HasDerivAt (fun r => (p.curve r) 0) ((deriv p.curve s) 0) s := by
    intro s hs
    have hd : HasDerivAt p.curve (deriv p.curve s) s :=
      ((p.smooth s hs).differentiableAt (by simp)).hasDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt s hd
  have h0_strict : StrictMonoOn (fun r => (p.curve r) 0) (Set.Icc p.start p.finish) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc p.start p.finish) ?_ ?_
    · exact fun s hs => (h0_hd s hs).continuousAt.continuousWithinAt
    · intro s hs
      have hs_icc : s ∈ Set.Icc p.start p.finish := interior_subset hs
      rw [(h0_hd s hs_icc).deriv]
      exact p.dt_pos s hs_icc
  have hu_lt_v : u 0 < v 0 := by
    have hlt : (p.curve p.start) 0 < (p.curve p.finish) 0 :=
      h0_strict ⟨le_rfl, p.ordered.le⟩ ⟨p.ordered.le, le_rfl⟩ p.ordered
    rwa [p.start_eq, p.finish_eq] at hlt
  -- Spatial Lipschitz via `F_sp(s) = spatialProj4 (p.curve s)` vs `G_t(s) = (21/20) * (p.curve s) 0`
  let L_sp : Vec4 →L[ℝ] Vec3 :=
    { toLinearMap :=
        { toFun := spatialProj4
          map_add' := fun x y => by ext i; rfl
          map_smul' := fun r x => by ext i; rfl }
      cont := by
        have h : Continuous (fun x : Vec4 => fun i : Fin 3 => x i.succ) :=
          continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i.succ
        exact (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous.comp h }
  have hsp_hd : ∀ s ∈ Set.Icc p.start p.finish,
      HasDerivAt (fun r => spatialProj4 (p.curve r)) (spatialProj4 (deriv p.curve s)) s := by
    intro s hs
    exact L_sp.hasFDerivAt.comp_hasDerivAt s
      (((p.smooth s hs).differentiableAt (by simp)).hasDerivAt)
  have hpt_bds : ∀ s ∈ Set.Icc p.start p.finish,
      ‖spatialProj4 (deriv p.curve s)‖ ≤ (21 / 20 : ℝ) * ((deriv p.curve s) 0) ∧
      p.speed s ≤ (11 / 10 : ℝ) * ((deriv p.curve s) 0) := by
    intro s hs
    obtain ⟨hc1, hc2, _⟩ := nearlyMinkowski500_causal_bounds
      (hnear (p.curve s) (p.in_ball s hs)) (p.dt_pos s hs) (p.causal s hs)
    refine ⟨hc1, ?_⟩
    have hrhs_nn : 0 ≤ (11 / 10 : ℝ) * ((deriv p.curve s) 0) :=
      mul_nonneg (by norm_num) (p.dt_pos s hs).le
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hc2
  -- Directional projection `⟨e, spatialProj4 v - spatialProj4 u⟩ ≤ (21/20) * (v 0 - u 0)`
  have hsp_le : ‖spatialProj4 v - spatialProj4 u‖ ≤ (21 / 20 : ℝ) * (v 0 - u 0) := by
    by_cases hzero : spatialProj4 v - spatialProj4 u = 0
    · rw [hzero, norm_zero]; positivity
    · let d_vec : Vec3 := spatialProj4 v - spatialProj4 u
      have hd_pos : 0 < ‖d_vec‖ := norm_pos_iff.mpr hzero
      let u_dir : Vec3 := (‖d_vec‖)⁻¹ • d_vec
      have hu_norm : ‖u_dir‖ = 1 := by
        dsimp [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hd_pos.ne']
      let φ_dir : ℝ → ℝ := fun s =>
        (21 / 20 : ℝ) * ((p.curve s) 0) - @inner ℝ Vec3 _ u_dir (spatialProj4 (p.curve s))
      have hφ_hd : ∀ s ∈ Set.Icc p.start p.finish,
          HasDerivAt φ_dir
            ((21 / 20 : ℝ) * ((deriv p.curve s) 0) -
              @inner ℝ Vec3 _ u_dir (spatialProj4 (deriv p.curve s))) s := by
        intro s hs
        have h1 := (h0_hd s hs).const_mul (21 / 20 : ℝ)
        have h2 := ((innerSL ℝ u_dir).hasFDerivAt.comp_hasDerivAt s (hsp_hd s hs))
        exact h1.sub h2
      have hφ_mono_on : MonotoneOn φ_dir (Set.Icc p.start p.finish) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc p.start p.finish) ?_ ?_ ?_
        · exact fun s hs => (hφ_hd s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hφ_hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs_icc : s ∈ Set.Icc p.start p.finish := interior_subset hs
          rw [(hφ_hd s hs_icc).deriv]
          have hcs : @inner ℝ Vec3 _ u_dir (spatialProj4 (deriv p.curve s)) ≤
              ‖spatialProj4 (deriv p.curve s)‖ := by
            calc @inner ℝ Vec3 _ u_dir (spatialProj4 (deriv p.curve s))
                ≤ ‖u_dir‖ * ‖spatialProj4 (deriv p.curve s)‖ := real_inner_le_norm _ _
              _ = ‖spatialProj4 (deriv p.curve s)‖ := by rw [hu_norm, one_mul]
          have hb := (hpt_bds s hs_icc).1
          linarith only [hcs, hb]
      have hφ_mono : φ_dir p.start ≤ φ_dir p.finish :=
        hφ_mono_on ⟨le_rfl, p.ordered.le⟩ ⟨p.ordered.le, le_rfl⟩ p.ordered.le
      have hdiff_inner : @inner ℝ Vec3 _ u_dir (spatialProj4 v) -
          @inner ℝ Vec3 _ u_dir (spatialProj4 u) = ‖d_vec‖ := by
        rw [← inner_sub_right]
        change @inner ℝ Vec3 _ ((‖d_vec‖)⁻¹ • d_vec) d_vec = ‖d_vec‖
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hd_pos.ne']
      dsimp [φ_dir] at hφ_mono
      rw [p.start_eq, p.finish_eq] at hφ_mono
      dsimp [d_vec] at hdiff_inner ⊢
      linarith only [hφ_mono, hdiff_inner]
  -- Proper-time upper bound `p.length ≤ (11/10) * (v 0 - u 0)`
  have hlen_le : p.length ≤ (11 / 10 : ℝ) * (v 0 - u 0) := by
    have hd0_cont : ContinuousOn (fun s => (deriv p.curve s) 0) (Set.Icc p.start p.finish) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp_continuousOn p.deriv_continuousOn
    have hi_sp : IntervalIntegrable p.speed volume p.start p.finish :=
      (p.speed_continuousOn hc hball_tgt).intervalIntegrable_of_Icc p.ordered.le
    have hi_d0 : IntervalIntegrable (fun s => (deriv p.curve s) 0) volume p.start p.finish :=
      hd0_cont.intervalIntegrable_of_Icc p.ordered.le
    have hftc : (∫ s in p.start..p.finish, (deriv p.curve s) 0) = v 0 - u 0 := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le p.ordered.le
        (fun s hs => (h0_hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (h0_hd s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt) hi_d0
      rwa [p.start_eq, p.finish_eq] at h1
    calc p.length
        ≤ ∫ s in p.start..p.finish, (11 / 10 : ℝ) * ((deriv p.curve s) 0) :=
          intervalIntegral.integral_mono_on p.ordered.le hi_sp (hi_d0.const_mul _)
            fun s hs => (hpt_bds s hs).2
      _ = (11 / 10 : ℝ) * (∫ s in p.start..p.finish, (deriv p.curve s) 0) :=
          intervalIntegral.integral_const_mul _ _
      _ = (11 / 10 : ℝ) * (v 0 - u 0) := by rw [hftc]
  exact ⟨hu_lt_v, hsp_le, hlen_le⟩

/-- Split a single piece `p` at any interior height `t ∈ Ioo (u 0) (v 0)`. -/
lemma split_at_time (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (p : ExtCausalPiece4 g_ext c R_box u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (u 0) (v 0)) :
    ∃ (w : Vec4) (p₁ : ExtCausalPiece4 g_ext c R_box u w)
      (p₂ : ExtCausalPiece4 g_ext c R_box w v),
      w 0 = t ∧
      p.length = p₁.length + p₂.length ∧
      (p₁.curve '' Set.Icc p₁.start p₁.finish) ⊆ (p.curve '' Set.Icc p.start p.finish) ∧
      (p₂.curve '' Set.Icc p₂.start p₂.finish) ⊆ (p.curve '' Set.Icc p.start p.finish) := by
  have h0_cont : ContinuousOn (fun r => (p.curve r) 0) (Set.Icc p.start p.finish) :=
    fun s hs => ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).continuousAt.comp
      (p.smooth s hs).continuousAt).continuousWithinAt
  have hmem : t ∈ (fun r => (p.curve r) 0) '' Set.Icc p.start p.finish := by
    apply isPreconnected_Icc.intermediate_value (f := fun r => (p.curve r) 0)
      ⟨le_rfl, p.ordered.le⟩ ⟨p.ordered.le, le_rfl⟩ h0_cont
    dsimp only
    rw [p.start_eq, p.finish_eq]
    exact ⟨ht.1.le, ht.2.le⟩
  rcases hmem with ⟨m, hm_icc, hm_eq⟩
  dsimp only at hm_eq
  have hm_ne_s : m ≠ p.start := by
    intro heq; rw [heq, p.start_eq] at hm_eq; exact ht.1.ne hm_eq
  have hm_ne_f : m ≠ p.finish := by
    intro heq; rw [heq, p.finish_eq] at hm_eq; exact ht.2.ne' hm_eq
  have hm_ioo : m ∈ Set.Ioo p.start p.finish :=
    ⟨lt_of_le_of_ne hm_icc.1 (Ne.symm hm_ne_s), lt_of_le_of_ne hm_icc.2 hm_ne_f⟩
  let q₁ := p.restrict le_rfl hm_ioo.2.le hm_ioo.1
  let q₂ := p.restrict hm_ioo.1.le le_rfl hm_ioo.2
  -- Transport endpoints along `p.start_eq` and `p.finish_eq`
  let p₁ : ExtCausalPiece4 g_ext c R_box u (p.curve m) :=
    { q₁ with start_eq := p.start_eq }
  let p₂ : ExtCausalPiece4 g_ext c R_box (p.curve m) v :=
    { q₂ with finish_eq := p.finish_eq }
  have hlen1 : p₁.length = q₁.length := rfl
  have hlen2 : p₂.length = q₂.length := rfl
  refine ⟨p.curve m, p₁, p₂, hm_eq, ?_, ?_, ?_⟩
  · rw [hlen1, hlen2]
    exact p.length_split hc hball_tgt hm_ioo
  · exact Set.image_mono (Set.Icc_subset_Icc_right hm_ioo.2.le)
  · exact Set.image_mono (Set.Icc_subset_Icc_left hm_ioo.1.le)

end ExtCausalPiece4

/-- Finite concatenation of `ExtCausalPiece4` pieces in `Metric.ball 0 R_box`. -/
inductive ExtCausalChain4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4)
    (R_box : ℝ) (u : Vec4) : Vec4 → Type _ where
  | nil (hu : u ∈ Metric.ball (0 : Vec4) R_box) : ExtCausalChain4 g_ext c R_box u u
  | snoc {w v : Vec4} (prev : ExtCausalChain4 g_ext c R_box u w)
      (p : ExtCausalPiece4 g_ext c R_box w v) : ExtCausalChain4 g_ext c R_box u v

namespace ExtCausalChain4

variable {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
  {g_ext : ContinuousLorentzianMetric4 M_ext} {c : OpenPartialHomeomorph M_ext Vec4}
  {R_box : ℝ}

def length {u : Vec4} : {v : Vec4} → ExtCausalChain4 g_ext c R_box u v → ℝ
  | _, nil _ => 0
  | _, snoc prev p => prev.length + p.length

def image {u : Vec4} : {v : Vec4} → ExtCausalChain4 g_ext c R_box u v → Set Vec4
  | _, nil _ => {u}
  | _, snoc prev p => prev.image ∪ (p.curve '' Set.Icc p.start p.finish)

def append {u w : Vec4} (P : ExtCausalChain4 g_ext c R_box u w) :
    {v : Vec4} → ExtCausalChain4 g_ext c R_box w v → ExtCausalChain4 g_ext c R_box u v
  | _, nil _ => P
  | _, snoc Q p => snoc (P.append Q) p

lemma length_append {u w v : Vec4} (P : ExtCausalChain4 g_ext c R_box u w)
    (Q : ExtCausalChain4 g_ext c R_box w v) :
    (P.append Q).length = P.length + Q.length := by
  induction Q with
  | nil _ => simp [append, length]
  | snoc Q p ih => simp only [append, length, ih]; ring

lemma image_subset_ball {u v : Vec4} (P : ExtCausalChain4 g_ext c R_box u v) :
    P.image ⊆ Metric.ball (0 : Vec4) R_box := by
  induction P with
  | nil hu => simpa [image] using hu
  | snoc prev p ih =>
    simp only [image]
    refine Set.union_subset ih ?_
    rintro _ ⟨s, hs, rfl⟩
    exact p.in_ball s hs

lemma start_mem_image {u v : Vec4} (P : ExtCausalChain4 g_ext c R_box u v) :
    u ∈ P.image := by
  induction P with
  | nil _ => simp [image]
  | snoc prev _ ih =>
    simp only [image]
    exact Or.inl ih

lemma finish_mem_image {u v : Vec4} (P : ExtCausalChain4 g_ext c R_box u v) :
    v ∈ P.image := by
  induction P with
  | nil _ => simp [image]
  | snoc _ p _ =>
    simp only [image]
    exact Or.inr ⟨p.finish, ⟨p.ordered.le, le_rfl⟩, p.finish_eq⟩

lemma chain_bounds (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    {u v : Vec4} (P : ExtCausalChain4 g_ext c R_box u v) :
    u 0 ≤ v 0 ∧
    ‖spatialProj4 v - spatialProj4 u‖ ≤ (21 / 20 : ℝ) * (v 0 - u 0) ∧
    0 ≤ P.length ∧
    P.length ≤ (11 / 10 : ℝ) * (v 0 - u 0) := by
  induction P with
  | nil _ => simp [length]
  | @snoc w v prev p ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨hp1, hp2, hp3⟩ := p.piece_bounds hc hball_tgt hnear
    refine ⟨h1.trans hp1.le, ?_, add_nonneg h3 p.length_nonneg, ?_⟩
    · calc ‖spatialProj4 v - spatialProj4 u‖
          = ‖(spatialProj4 v - spatialProj4 w) + (spatialProj4 w - spatialProj4 u)‖ := by abel_nf
        _ ≤ ‖spatialProj4 v - spatialProj4 w‖ + ‖spatialProj4 w - spatialProj4 u‖ :=
          norm_add_le _ _
        _ ≤ (21 / 20 : ℝ) * (v 0 - w 0) + (21 / 20 : ℝ) * (w 0 - u 0) :=
          add_le_add hp2 h2
        _ = (21 / 20 : ℝ) * (v 0 - u 0) := by ring
    · simp only [length]
      linarith only [h4, hp3]

/-- Split any chain `P : ExtCausalChain4 g_ext c R_box u v` at any height `t ∈ Icc (u 0) (v 0)`. -/
lemma split_at_time (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    {u v : Vec4} (P : ExtCausalChain4 g_ext c R_box u v)
    {t : ℝ} (ht : t ∈ Set.Icc (u 0) (v 0)) :
    ∃ (z : Vec4) (P₁ : ExtCausalChain4 g_ext c R_box u z)
      (P₂ : ExtCausalChain4 g_ext c R_box z v),
      z 0 = t ∧
      P.length = P₁.length + P₂.length ∧
      P₁.image ⊆ P.image ∧
      P₂.image ⊆ P.image := by
  induction P with
  | nil hu =>
    have htu : t = u 0 := le_antisymm ht.2 ht.1
    refine ⟨u, .nil hu, .nil hu, htu.symm, by simp [length], le_rfl, le_rfl⟩
  | @snoc w v prev p ih =>
    have hw_le : u 0 ≤ w 0 := (prev.chain_bounds hc hball_tgt hnear).1
    have hp_lt : w 0 < v 0 := (p.piece_bounds hc hball_tgt hnear).1
    by_cases htw : t ≤ w 0
    · obtain ⟨z, P₁, P₂, hzt, hlen, him1, him2⟩ := ih ⟨ht.1, htw⟩
      refine ⟨z, P₁, .snoc P₂ p, hzt, ?_, him1.trans Set.subset_union_left, ?_⟩
      · simp only [length, hlen]; ring
      · simp only [image]
        exact Set.union_subset_union_left _ him2
    · push Not at htw
      rcases ht.2.eq_or_lt with rfl | htv_lt
      · have hv_ball : v ∈ Metric.ball (0 : Vec4) R_box :=
          p.finish_eq ▸ p.in_ball p.finish ⟨p.ordered.le, le_rfl⟩
        refine ⟨v, .snoc prev p, .nil hv_ball, rfl, by simp [length], le_rfl, ?_⟩
        simpa [image] using (.snoc prev p : ExtCausalChain4 g_ext c R_box u v).finish_mem_image
      · obtain ⟨z, p₁, p₂, hzt, hplen, hpim1, hpim2⟩ :=
          p.split_at_time hc hball_tgt ⟨htw, htv_lt⟩
        refine ⟨z, .snoc prev p₁, .snoc (.nil ?_) p₂, hzt, ?_, ?_, ?_⟩
        · exact p₁.finish_eq ▸ p₁.in_ball p₁.finish ⟨p₁.ordered.le, le_rfl⟩
        · simp only [length, hplen]; ring
        · simp only [image]
          exact Set.union_subset_union_right _ hpim1
        · simp only [image]
          refine Set.union_subset ?_ (hpim2.trans Set.subset_union_right)
          have hz_mem : z ∈ p₂.curve '' Set.Icc p₂.start p₂.finish :=
            ⟨p₂.start, ⟨le_rfl, p₂.ordered.le⟩, p₂.start_eq⟩
          exact Set.singleton_subset_iff.mpr (Or.inr (hpim2 hz_mem))

lemma image_append {u w v : Vec4} (P : ExtCausalChain4 g_ext c R_box u w)
    (Q : ExtCausalChain4 g_ext c R_box w v) :
    (P.append Q).image = P.image ∪ Q.image := by
  induction Q with
  | nil _ =>
    simp only [append, image]
    exact (Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr P.finish_mem_image)).symm
  | snoc Q p ih =>
    simp only [append, image, ih, Set.union_assoc]

lemma mem_image_time_bounds (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    {u v : Vec4} (P : ExtCausalChain4 g_ext c R_box u v)
    {z : Vec4} (hz : z ∈ P.image) :
    u 0 ≤ z 0 ∧ z 0 ≤ v 0 := by
  induction P with
  | nil _ =>
    simp only [image, Set.mem_singleton_iff] at hz
    subst hz; exact ⟨le_rfl, le_rfl⟩
  | @snoc w v prev p ih =>
    have hw_le_v : w 0 ≤ v 0 := (p.piece_bounds hc hball_tgt hnear).1.le
    have hu_le_w : u 0 ≤ w 0 := (prev.chain_bounds hc hball_tgt hnear).1
    rcases hz with hz_prev | ⟨s, hs, rfl⟩
    · exact ⟨(ih hz_prev).1, (ih hz_prev).2.trans hw_le_v⟩
    · refine ⟨hu_le_w.trans ?_, ?_⟩
      · rcases hs.1.eq_or_lt with heq | hlt
        · rw [← heq, p.start_eq]
        · have h := ((p.restrict le_rfl hs.2 hlt).piece_bounds hc hball_tgt hnear).1.le
          rwa [p.start_eq] at h
      · rcases hs.2.eq_or_lt with rfl | hlt
        · rw [p.finish_eq]
        · have h := ((p.restrict hs.1 le_rfl hlt).piece_bounds hc hball_tgt hnear).1.le
          rwa [p.finish_eq] at h

lemma pairwise_lipschitz_of_mem_image (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    {u v : Vec4} (P : ExtCausalChain4 g_ext c R_box u v)
    {z₁ z₂ : Vec4} (hz₁ : z₁ ∈ P.image) (hz₂ : z₂ ∈ P.image) :
    ‖spatialProj4 z₂ - spatialProj4 z₁‖ ≤ (21 / 20 : ℝ) * |z₂ 0 - z₁ 0| := by
  induction P generalizing z₁ z₂ with
  | nil _ =>
    simp only [image, Set.mem_singleton_iff] at hz₁ hz₂
    subst hz₁; subst hz₂; simp
  | @snoc w v prev p ih =>
    have piece_lip : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Icc p.start p.finish →
        s₂ ∈ Set.Icc p.start p.finish →
        ‖spatialProj4 (p.curve s₂) - spatialProj4 (p.curve s₁)‖ ≤
          (21 / 20 : ℝ) * |(p.curve s₂) 0 - (p.curve s₁) 0| := by
      intro s₁ s₂ hs₁ hs₂
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · have hb := (p.restrict hs₁.1 hs₂.2 hlt).piece_bounds hc hball_tgt hnear
        rw [abs_of_nonneg (sub_nonneg.mpr hb.1.le)]
        exact hb.2.1
      · simp
      · have hb := (p.restrict hs₂.1 hs₁.2 hgt).piece_bounds hc hball_tgt hnear
        rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb.1.le)]
        exact hb.2.1
    rcases hz₁ with h1 | ⟨s₁, hs₁, rfl⟩ <;> rcases hz₂ with h2 | ⟨s₂, hs₂, rfl⟩
    · exact ih h1 h2
    · have hz1_le_w : z₁ 0 ≤ w 0 := (prev.mem_image_time_bounds hc hball_tgt hnear h1).2
      have hw_le_s2 : w 0 ≤ (p.curve s₂) 0 := by
        rcases hs₂.1.eq_or_lt with heq | hlt
        · rw [← heq, p.start_eq]
        · have hb := ((p.restrict le_rfl hs₂.2 hlt).piece_bounds hc hball_tgt hnear).1.le
          rwa [p.start_eq] at hb
      have h_left := ih h1 prev.finish_mem_image
      have h_right : ‖spatialProj4 (p.curve s₂) - spatialProj4 w‖ ≤
          (21 / 20 : ℝ) * |(p.curve s₂) 0 - w 0| := by
        have hr := piece_lip ⟨le_rfl, p.ordered.le⟩ hs₂
        rwa [p.start_eq] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hz1_le_w)] at h_left
      rw [abs_of_nonneg (sub_nonneg.mpr hw_le_s2)] at h_right
      rw [abs_of_nonneg (sub_nonneg.mpr (hz1_le_w.trans hw_le_s2))]
      calc ‖spatialProj4 (p.curve s₂) - spatialProj4 z₁‖
          = ‖(spatialProj4 (p.curve s₂) - spatialProj4 w) +
              (spatialProj4 w - spatialProj4 z₁)‖ := by abel_nf
        _ ≤ ‖spatialProj4 (p.curve s₂) - spatialProj4 w‖ +
              ‖spatialProj4 w - spatialProj4 z₁‖ := norm_add_le _ _
        _ ≤ (21 / 20 : ℝ) * ((p.curve s₂) 0 - z₁ 0) := by linarith only [h_left, h_right]
    · have hz2_le_w : z₂ 0 ≤ w 0 := (prev.mem_image_time_bounds hc hball_tgt hnear h2).2
      have hw_le_s1 : w 0 ≤ (p.curve s₁) 0 := by
        rcases hs₁.1.eq_or_lt with heq | hlt
        · rw [← heq, p.start_eq]
        · have hb := ((p.restrict le_rfl hs₁.2 hlt).piece_bounds hc hball_tgt hnear).1.le
          rwa [p.start_eq] at hb
      have h_left := ih h2 prev.finish_mem_image
      have h_right : ‖spatialProj4 (p.curve s₁) - spatialProj4 w‖ ≤
          (21 / 20 : ℝ) * |(p.curve s₁) 0 - w 0| := by
        have hr := piece_lip ⟨le_rfl, p.ordered.le⟩ hs₁
        rwa [p.start_eq] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hz2_le_w)] at h_left
      rw [abs_of_nonneg (sub_nonneg.mpr hw_le_s1)] at h_right
      rw [norm_sub_rev, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hz2_le_w.trans hw_le_s1))]
      calc ‖spatialProj4 (p.curve s₁) - spatialProj4 z₂‖
          = ‖(spatialProj4 (p.curve s₁) - spatialProj4 w) +
              (spatialProj4 w - spatialProj4 z₂)‖ := by abel_nf
        _ ≤ ‖spatialProj4 (p.curve s₁) - spatialProj4 w‖ +
              ‖spatialProj4 w - spatialProj4 z₂‖ := norm_add_le _ _
        _ ≤ (21 / 20 : ℝ) * ((p.curve s₁) 0 - z₂ 0) := by linarith only [h_left, h_right]
    · exact piece_lip hs₁ hs₂

lemma eq_of_mem_image_of_time_eq (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    {u v : Vec4} (P : ExtCausalChain4 g_ext c R_box u v)
    {z₁ z₂ : Vec4} (hz₁ : z₁ ∈ P.image) (hz₂ : z₂ ∈ P.image) (h0 : z₁ 0 = z₂ 0) :
    z₁ = z₂ := by
  have hlip := P.pairwise_lipschitz_of_mem_image hc hball_tgt hnear hz₁ hz₂
  rw [h0, sub_self, abs_zero, mul_zero] at hlip
  have hsp : spatialProj4 z₂ = spatialProj4 z₁ :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hlip)
  ext a
  refine Fin.cases ?_ (fun i => ?_) a
  · exact h0
  · exact (congrArg (fun x : Vec3 => x i) hsp).symm

end ExtCausalChain4

end NearlyMinkowskiCausalChains

/-! ### 2. Elementary Dyadic-Product Arzelà–Ascoli Subsequence Extraction on `[a, b]` -/

section ArzelaAscoliInterval

/-- Elementary Arzelà–Ascoli theorem for uniformly bounded, uniformly `L`-Lipschitz curves
`x_seq : ℕ → ℝ → Vec3` on a compact interval `[a, b]`, proved directly via sequential compactness
(`IsCompact.tendsto_subseq`) of the countable Tychonoff product `ℕ → Metric.closedBall 0 R` over
dyadic sample points in `[a, b]`. -/
lemma exists_uniform_subseq_of_lipschitz_Icc
    {a b L R : ℝ} (hab : a < b) (hL : 0 ≤ L) (_hR : 0 ≤ R)
    {x_seq : ℕ → ℝ → Vec3}
    (hbdd : ∀ n : ℕ, ∀ t ∈ Set.Icc a b, ‖x_seq n t‖ ≤ R)
    (hlip : ∀ n : ℕ, ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
      ‖x_seq n t₂ - x_seq n t₁‖ ≤ L * |t₂ - t₁|) :
    ∃ (φ : ℕ → ℕ) (x_lim : ℝ → Vec3),
      StrictMono φ ∧
      (∀ t ∈ Set.Icc a b, ‖x_lim t‖ ≤ R) ∧
      (∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
        ‖x_lim t₂ - x_lim t₁‖ ≤ L * |t₂ - t₁|) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc a b,
        ‖x_seq (φ k) t - x_lim t‖ < ε) := by
  let Δ : ℝ := b - a
  have hΔ_pos : 0 < Δ := sub_pos.mpr hab
  -- Enumerate dyadic grid points in `[a, b]` via `Nat.unpair`: `m = pair(p, q)` gives
  -- `t_grid q j = a + (min j (2^q) : ℝ) / 2^q * Δ`
  let t_dyad : ℕ → ℕ → ℝ := fun q j =>
    a + ((min j (2 ^ q) : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ) * Δ
  have ht_dyad_mem : ∀ q j : ℕ, t_dyad q j ∈ Set.Icc a b := by
    intro q j
    have h2q : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
    have hle : ((min j (2 ^ q) : ℕ) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) :=
      Nat.cast_le.mpr (min_le_right j (2 ^ q))
    have hdiv_nn : 0 ≤ ((min j (2 ^ q) : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ) := by positivity
    have hdiv_le1 : ((min j (2 ^ q) : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ) ≤ 1 :=
      (div_le_one h2q).mpr hle
    dsimp [t_dyad, Δ]
    exact ⟨by nlinarith only [hdiv_nn, hΔ_pos], by nlinarith only [hdiv_le1, hΔ_pos]⟩
  let samplePt : ℕ → ℝ := fun m => t_dyad m.unpair.1 m.unpair.2
  have hsample_mem : ∀ m : ℕ, samplePt m ∈ Set.Icc a b := fun m => ht_dyad_mem _ _
  -- Embed into the compact countable product `Π_ball := ℕ → Metric.closedBall (0 : Vec3) R`
  let B_R := Metric.closedBall (0 : Vec3) R
  have : CompactSpace B_R := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Vec3) R)
  let seq_prod : ℕ → (ℕ → B_R) := fun n m =>
    ⟨x_seq n (samplePt m), by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hbdd n (samplePt m) (hsample_mem m)⟩
  obtain ⟨y_prod, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := seq_prod) (fun _ => Set.mem_univ _)
  have hpt_tend : ∀ m : ℕ,
      Tendsto (fun k => x_seq (φ k) (samplePt m)) atTop (nhds ((y_prod m).1)) := by
    intro m
    have hm := (continuous_apply m).tendsto y_prod |>.comp hφ_tend
    exact continuous_subtype_val.tendsto (y_prod m) |>.comp hm
  -- Every `t ∈ [a, b]` is within `Δ / 2^q` of some `samplePt (Nat.pair q j)`
  have hdyad_approx : ∀ (q : ℕ) {t : ℝ}, t ∈ Set.Icc a b →
      ∃ m : ℕ, |t - samplePt m| ≤ Δ / ((2 ^ q : ℕ) : ℝ) := by
    intro q t ht
    have h2q : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
    let u : ℝ := (t - a) / Δ * ((2 ^ q : ℕ) : ℝ)
    have hu_nn : 0 ≤ u := by
      dsimp [u]; exact mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hΔ_pos.le) h2q.le
    have hu_le : u ≤ ((2 ^ q : ℕ) : ℝ) := by
      dsimp [u, Δ]
      have hd1 : (t - a) / (b - a) ≤ 1 := (div_le_one hΔ_pos).mpr (by linarith only [ht.2])
      nlinarith only [hd1, h2q]
    let j : ℕ := Nat.floor u
    have hj_le_u : (j : ℝ) ≤ u := Nat.floor_le hu_nn
    have hu_lt_j1 : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
    have hj_le_2q : j ≤ 2 ^ q := Nat.cast_le (α := ℝ).mp (hj_le_u.trans hu_le)
    refine ⟨Nat.pair q j, ?_⟩
    have hsp_eq : samplePt (Nat.pair q j) = a + (j : ℝ) / ((2 ^ q : ℕ) : ℝ) * Δ := by
      dsimp [samplePt, t_dyad]
      rw [Nat.unpair_pair, min_eq_left hj_le_2q]
    rw [hsp_eq]
    have ht_eq : t = a + u / ((2 ^ q : ℕ) : ℝ) * Δ := by
      dsimp [u]; field_simp [hΔ_pos.ne', h2q.ne']; ring
    have hdiff : t - (a + (j : ℝ) / ((2 ^ q : ℕ) : ℝ) * Δ) =
        ((u - (j : ℝ)) / ((2 ^ q : ℕ) : ℝ)) * Δ := by
      conv_lhs => rw [ht_eq]
      ring
    rw [hdiff, abs_mul, abs_of_pos hΔ_pos, abs_div, abs_of_pos h2q,
      abs_of_nonneg (sub_nonneg.mpr hj_le_u)]
    have h1 : (u - (j : ℝ)) / ((2 ^ q : ℕ) : ℝ) ≤ 1 / ((2 ^ q : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hu_lt_j1]) h2q.le
    have h2 : (1 / ((2 ^ q : ℕ) : ℝ)) * Δ = Δ / ((2 ^ q : ℕ) : ℝ) := one_div_mul_eq_div _ _
    nlinarith only [h1, h2, hΔ_pos]
  -- Pointwise Cauchy convergence of `k ↦ x_seq (φ k) t` for every `t ∈ [a, b]`
  have hcauchy_pt : ∀ t ∈ Set.Icc a b,
      CauchySeq (fun k => x_seq (φ k) t) := by
    intro t ht
    rw [Metric.cauchySeq_iff]
    intro ε hε
    -- Pick `q` large enough that `(L + 1) * (Δ / 2^q) < ε / 3`
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (L + 1) * (Δ / ((2 ^ q : ℕ) : ℝ)) < ε / 3 := by
      obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt ((L + 1) * Δ / (ε / 3))
      refine ⟨M_nat, ?_⟩
      have hM_lt_2q : (M_nat : ℝ) < ((2 ^ M_nat : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2q_pos : (0 : ℝ) < ((2 ^ M_nat : ℕ) : ℝ) := by positivity
      have hdiv_lt : (L + 1) * Δ / ((2 ^ M_nat : ℕ) : ℝ) < ε / 3 := by
        rw [div_lt_iff₀ h2q_pos]
        have h1 := (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hM_nat
        nlinarith only [h1, hM_lt_2q, hε]
      rwa [← mul_div_assoc]
    obtain ⟨m, hm_dist⟩ := hdyad_approx q ht
    have hc_m : CauchySeq (fun k => x_seq (φ k) (samplePt m)) := (hpt_tend m).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc_m (ε / 3) (by positivity)
    refine ⟨N, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    rw [dist_eq_norm]
    have hd1 : ‖x_seq (φ k₁) t - x_seq (φ k₁) (samplePt m)‖ < ε / 3 := by
      calc ‖x_seq (φ k₁) t - x_seq (φ k₁) (samplePt m)‖
          ≤ L * |t - samplePt m| := hlip (φ k₁) (samplePt m) (hsample_mem m) t ht
        _ ≤ (L + 1) * (Δ / ((2 ^ q : ℕ) : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hm_dist hL
            have h2 : 0 ≤ Δ / ((2 ^ q : ℕ) : ℝ) := by positivity
            nlinarith only [h1, h2]
        _ < ε / 3 := hq
    have hd2 : ‖x_seq (φ k₁) (samplePt m) - x_seq (φ k₂) (samplePt m)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN k₁ hk₁ k₂ hk₂
    have hd3 : ‖x_seq (φ k₂) (samplePt m) - x_seq (φ k₂) t‖ < ε / 3 := by
      rw [norm_sub_rev]
      calc ‖x_seq (φ k₂) t - x_seq (φ k₂) (samplePt m)‖
          ≤ L * |t - samplePt m| := hlip (φ k₂) (samplePt m) (hsample_mem m) t ht
        _ ≤ (L + 1) * (Δ / ((2 ^ q : ℕ) : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hm_dist hL
            have h2 : 0 ≤ Δ / ((2 ^ q : ℕ) : ℝ) := by positivity
            nlinarith only [h1, h2]
        _ < ε / 3 := hq
    let v₁ : Vec3 := x_seq (φ k₁) t - x_seq (φ k₁) (samplePt m)
    let v₂ : Vec3 := x_seq (φ k₁) (samplePt m) - x_seq (φ k₂) (samplePt m)
    let v₃ : Vec3 := x_seq (φ k₂) (samplePt m) - x_seq (φ k₂) t
    have hsplit : x_seq (φ k₁) t - x_seq (φ k₂) t = v₁ + (v₂ + v₃) := by
      dsimp [v₁, v₂, v₃]; abel
    rw [hsplit]
    have htri := (norm_add_le v₁ (v₂ + v₃)).trans (add_le_add le_rfl (norm_add_le v₂ v₃))
    dsimp [v₁, v₂, v₃] at htri
    linarith only [htri, hd1, hd2, hd3]
  -- Define `x_lim` via `limUnder` on `[a, b]` (`0` outside)
  let x_lim : ℝ → Vec3 := fun t =>
    if t ∈ Set.Icc a b then limUnder atTop (fun k => x_seq (φ k) t) else 0
  have hlim_pt : ∀ t ∈ Set.Icc a b,
      Tendsto (fun k => x_seq (φ k) t) atTop (nhds (x_lim t)) := by
    intro t ht
    have h_eq : x_lim t = limUnder atTop (fun k => x_seq (φ k) t) := by
      dsimp [x_lim]; simp [ht]
    rw [h_eq]
    obtain ⟨y, hy⟩ : ∃ y : Vec3, Tendsto (fun k => x_seq (φ k) t) atTop (nhds y) :=
      cauchySeq_tendsto_of_complete (hcauchy_pt t ht)
    rwa [hy.limUnder_eq]
  have hlim_bdd : ∀ t ∈ Set.Icc a b, ‖x_lim t‖ ≤ R := by
    intro t ht
    have hpt : Tendsto (fun k => ‖x_seq (φ k) t‖) atTop (nhds ‖x_lim t‖) := by
      change Tendsto ((fun v : Vec3 => ‖v‖) ∘ (fun k => x_seq (φ k) t)) atTop (nhds ‖x_lim t‖)
      exact (continuous_norm.tendsto (x_lim t)).comp (hlim_pt t ht)
    exact le_of_tendsto hpt
      (Eventually.of_forall fun k => hbdd (φ k) t ht)
  have hlim_lip : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
      ‖x_lim t₂ - x_lim t₁‖ ≤ L * |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂
    have hsub : Tendsto (fun k => ‖x_seq (φ k) t₂ - x_seq (φ k) t₁‖)
        atTop (nhds ‖x_lim t₂ - x_lim t₁‖) := by
      change Tendsto ((fun v : Vec3 => ‖v‖) ∘ (fun k => x_seq (φ k) t₂ - x_seq (φ k) t₁))
        atTop (nhds ‖x_lim t₂ - x_lim t₁‖)
      exact (continuous_norm.tendsto (x_lim t₂ - x_lim t₁)).comp
        ((hlim_pt t₂ ht₂).sub (hlim_pt t₁ ht₁))
    exact le_of_tendsto hsub
      (Eventually.of_forall fun k => hlip (φ k) t₁ ht₁ t₂ ht₂)
  -- Upgrade pointwise convergence on the finite `2^q`-grid to uniform convergence on `[a, b]`
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc a b,
      ‖x_seq (φ k) t - x_lim t‖ < ε := by
    intro ε hε
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (L + 1) * (Δ / ((2 ^ q : ℕ) : ℝ)) < ε / 3 := by
      obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt ((L + 1) * Δ / (ε / 3))
      refine ⟨M_nat, ?_⟩
      have hM_lt_2q : (M_nat : ℝ) < ((2 ^ M_nat : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2q_pos : (0 : ℝ) < ((2 ^ M_nat : ℕ) : ℝ) := by positivity
      have hdiv_lt : (L + 1) * Δ / ((2 ^ M_nat : ℕ) : ℝ) < ε / 3 := by
        rw [div_lt_iff₀ h2q_pos]
        have h1 := (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hM_nat
        nlinarith only [h1, hM_lt_2q, hε]
      rwa [← mul_div_assoc]
    -- Finite grid `{t_dyad q j | j ≤ 2^q}`
    have hfin_ev : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (2 ^ q + 1),
        ‖x_seq (φ k) (t_dyad q j) - x_lim (t_dyad q j)‖ < ε / 3 := by
      rw [eventually_all_finset]
      intro j _
      have hm := ht_dyad_mem q j
      have hdiff : Tendsto (fun k => x_seq (φ k) (t_dyad q j) - x_lim (t_dyad q j))
          atTop (nhds 0) := by
        simpa only [sub_self] using (hlim_pt (t_dyad q j) hm).sub_const (x_lim (t_dyad q j))
      have ht : Tendsto (fun k => ‖x_seq (φ k) (t_dyad q j) - x_lim (t_dyad q j)‖)
          atTop (nhds 0) := by
        change Tendsto
          ((fun v : Vec3 => ‖v‖) ∘ (fun k => x_seq (φ k) (t_dyad q j) - x_lim (t_dyad q j)))
          atTop (nhds 0)
        rw [← norm_zero (E := Vec3)]
        exact (continuous_norm.tendsto (0 : Vec3)).comp hdiff
      exact ht.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hfin_ev
    refine ⟨N, fun k hk t ht => ?_⟩
    -- Pick `j = Nat.floor ((t - a) / Δ * 2^q) ≤ 2^q`
    have h2q : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
    let u : ℝ := (t - a) / Δ * ((2 ^ q : ℕ) : ℝ)
    have hu_nn : 0 ≤ u :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hΔ_pos.le) h2q.le
    have hu_le : u ≤ ((2 ^ q : ℕ) : ℝ) := by
      have hd1 : (t - a) / (b - a) ≤ 1 := (div_le_one hΔ_pos).mpr (by linarith only [ht.2])
      dsimp [u, Δ]; nlinarith only [hd1, h2q]
    let j : ℕ := Nat.floor u
    have hj_le_u : (j : ℝ) ≤ u := Nat.floor_le hu_nn
    have hu_lt_j1 : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
    have hj_le_2q : j ≤ 2 ^ q := Nat.cast_le (α := ℝ).mp (hj_le_u.trans hu_le)
    have hj_range : j ∈ Finset.range (2 ^ q + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_2q)
    have htd_dist : |t - t_dyad q j| ≤ Δ / ((2 ^ q : ℕ) : ℝ) := by
      have htd_eq : t_dyad q j = a + (j : ℝ) / ((2 ^ q : ℕ) : ℝ) * Δ := by
        dsimp [t_dyad]; rw [min_eq_left hj_le_2q]
      rw [htd_eq]
      have ht_eq : t = a + u / ((2 ^ q : ℕ) : ℝ) * Δ := by
        dsimp [u]; field_simp [hΔ_pos.ne', h2q.ne']; ring
      have hdiff : t - (a + (j : ℝ) / ((2 ^ q : ℕ) : ℝ) * Δ) =
          ((u - (j : ℝ)) / ((2 ^ q : ℕ) : ℝ)) * Δ := by
        conv_lhs => rw [ht_eq]
        ring
      rw [hdiff, abs_mul, abs_of_pos hΔ_pos, abs_div, abs_of_pos h2q,
        abs_of_nonneg (sub_nonneg.mpr hj_le_u)]
      have h1 : (u - (j : ℝ)) / ((2 ^ q : ℕ) : ℝ) ≤ 1 / ((2 ^ q : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hu_lt_j1]) h2q.le
      have h2 : (1 / ((2 ^ q : ℕ) : ℝ)) * Δ = Δ / ((2 ^ q : ℕ) : ℝ) := one_div_mul_eq_div _ _
      nlinarith only [h1, h2, hΔ_pos]
    have hd1 : ‖x_seq (φ k) t - x_seq (φ k) (t_dyad q j)‖ < ε / 3 := by
      calc ‖x_seq (φ k) t - x_seq (φ k) (t_dyad q j)‖
          ≤ L * |t - t_dyad q j| := hlip (φ k) (t_dyad q j) (ht_dyad_mem q j) t ht
        _ ≤ (L + 1) * (Δ / ((2 ^ q : ℕ) : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left htd_dist hL
            have h2 : 0 ≤ Δ / ((2 ^ q : ℕ) : ℝ) := by positivity
            nlinarith only [h1, h2]
        _ < ε / 3 := hq
    have hd2 : ‖x_seq (φ k) (t_dyad q j) - x_lim (t_dyad q j)‖ < ε / 3 :=
      hN k hk j hj_range
    have hd3 : ‖x_lim (t_dyad q j) - x_lim t‖ < ε / 3 := by
      rw [norm_sub_rev]
      calc ‖x_lim t - x_lim (t_dyad q j)‖
          ≤ L * |t - t_dyad q j| := hlim_lip (t_dyad q j) (ht_dyad_mem q j) t ht
        _ ≤ (L + 1) * (Δ / ((2 ^ q : ℕ) : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left htd_dist hL
            have h2 : 0 ≤ Δ / ((2 ^ q : ℕ) : ℝ) := by positivity
            nlinarith only [h1, h2]
        _ < ε / 3 := hq
    let v₁ : Vec3 := x_seq (φ k) t - x_seq (φ k) (t_dyad q j)
    let v₂ : Vec3 := x_seq (φ k) (t_dyad q j) - x_lim (t_dyad q j)
    let v₃ : Vec3 := x_lim (t_dyad q j) - x_lim t
    have hsplit : x_seq (φ k) t - x_lim t = v₁ + (v₂ + v₃) := by
      dsimp [v₁, v₂, v₃]; abel
    rw [hsplit]
    have htri := (norm_add_le v₁ (v₂ + v₃)).trans (add_le_add le_rfl (norm_add_le v₂ v₃))
    dsimp [v₁, v₂, v₃] at htri
    linarith only [htri, hd1, hd2, hd3]
  exact ⟨φ, x_lim, hφ_mono, hlim_bdd, hlim_lip, hunif⟩

end ArzelaAscoliInterval

/-! ### 3. Two-Way Chain Bridge Between `ExtCausalChain4` and `CausalChainWithin`, Local Radial-Geodesic Characterization, and Overlapping Geodesic Gluing -/

section PullbackPushforwardChainBridge

private def toSCMetric4_trap
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) :
    TruthMines.StrongCosmicCensorship.ContinuousLorentzianMetric4 M_ext where
  form := g_ext.form
  continuous_form := g_ext.continuous_form
  symmetric := g_ext.symmetric
  nondegenerate := g_ext.nondegenerate
  index_one := g_ext.index_one

private def toSCTimeOrient4_trap
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) :
    TruthMines.StrongCosmicCensorship.TimeOrientation4 g where
  vec := T.field
  continuous_vec := T.continuous
  timelike := T.timelike

private lemma toSCProperC0_trap
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι) :
    TruthMines.StrongCosmicCensorship.IsProperC0Extension4 g (toSCMetric4_trap g_ext) ι where
  smooth_emb := hc0.smooth_emb
  injective := hc0.injective
  isOpenMap := hc0.isOpenMap
  proper_range := hc0.proper_range
  isometry := hc0.isometry

private lemma vec4_sum_basisVec4 (v : Vec4) :
    v = ∑ a : Fin 4, v a • basisVec4 a := by
  ext b
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases b <;> simp [basisVec4_apply]

private lemma g_form_field_pullbackChart4_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (q_def : M) {q : M}
    (hq : q ∈ (TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def).source)
    (v₁ v₂ : Vec4) :
    let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def
    g.form q (AtlasChart.field cp v₁ q) (AtlasChart.field cp v₂ q) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        cMetricInChart4 g_ext c (cp q) a b * v₁ a * v₂ b := by
  intro cp
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    TruthMines.StrongCosmicCensorship.pullbackChart4_mem_maximalAtlas
      (toSCProperC0_trap hc0) c hc q_def
  have hι_src : ι q ∈ c.source := hq
  have hcp_eq : cp q = c (ι q) := rfl
  have hsymm_cp : c.symm (cp q) = ι q := c.left_inv hι_src
  rw [← hc0.isometry q,
    TruthMines.StrongCosmicCensorship.mfderiv_ι_field_pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def hq v₁,
    TruthMines.StrongCosmicCensorship.mfderiv_ι_field_pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def hq v₂]
  have hlin_c : ∀ u : Vec4,
      AtlasChart.field c u (ι q) = ∑ a : Fin 4, u a • AtlasChart.field c (basisVec4 a) (ι q) := by
    intro u
    obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hι_src
    apply Jc.injective
    change Jc.toContinuousLinearMap _ = Jc.toContinuousLinearMap _
    rw [hJc]
    simp only [Fin.sum_univ_four, map_add, map_smul]
    unfold mvfderiv
    simp only [ContinuousLinearMap.comp_apply]
    rw [AtlasChart.push_field c hc u hι_src,
      AtlasChart.push_field c hc (basisVec4 0) hι_src,
      AtlasChart.push_field c hc (basisVec4 1) hι_src,
      AtlasChart.push_field c hc (basisVec4 2) hι_src,
      AtlasChart.push_field c hc (basisVec4 3) hι_src]
    conv_lhs => rw [vec4_sum_basisVec4 u]
    simp only [Fin.sum_univ_four, map_add, map_smul]
  rw [hlin_c v₁, hlin_c v₂]
  simp only [Fin.sum_univ_four, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    cMetricInChart4]
  rw [hsymm_cp]
  ring

private lemma curveVelocity_eq_field_deriv_chart4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (cp : OpenPartialHomeomorph M Vec4)
    (hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {γ : ℝ → M} {s : ℝ}
    (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ s)
    (hq : γ s ∈ cp.source) :
    curveVelocity (I := I₄) γ s = AtlasChart.field cp (deriv (cp ∘ γ) s) (γ s) := by
  obtain ⟨Jcp, hJcp⟩ := AtlasConnection.mvfderiv_chart_isInvertible cp hcp hq
  apply Jcp.injective
  change Jcp.toContinuousLinearMap (curveVelocity (I := I₄) γ s) =
    Jcp.toContinuousLinearMap (AtlasChart.field cp (deriv (cp ∘ γ) s) (γ s))
  rw [hJcp]
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  rw [AtlasChart.push_field cp hcp (deriv (cp ∘ γ) s) hq]
  have hcp_md : MDifferentiableAt I₄ I₄ cp (γ s) :=
    (contMDiffAt_of_mem_maximalAtlas hcp hq).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp s hcp_md hmd
  have h1 : mfderiv I₄ I₄ cp (γ s) (curveVelocity (I := I₄) γ s) =
      mfderiv 𝓘(ℝ, ℝ) I₄ (cp ∘ γ) s (1 : ℝ) := by
    unfold curveVelocity
    rw [hcomp]; rfl
  rw [h1, mfderiv_eq_fderiv]; rfl

/-- Pull back a single `ExtCausalPiece4` inside `cp.target` (`g_ext(dι(T), ∂_{w₀}) < 0`) to a
future-causal `SmoothCurvePiece` in `(M, g, T)` of identical proper time. -/
private lemma pullbackExtPiece4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {R_box : ℝ}
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    (q_def : M)
    {u v : Vec4} (p : ExtCausalPiece4 g_ext c R_box u v)
    (hin_cp : ∀ s ∈ Set.Icc p.start p.finish,
      p.curve s ∈ (TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def).target)
    (hT_neg : ∀ s ∈ Set.Icc p.start p.finish,
      let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def
      let q := cp.symm (p.curve s)
      g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
        (AtlasChart.field c (basisVec4 0) (ι q)) < 0) :
    let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def
    ∃ c_M : SmoothCurvePiece I₄ (cp.symm u) (cp.symm v),
      c_M.start = p.start ∧ c_M.finish = p.finish ∧
      (∀ s, c_M.curve s = cp.symm (p.curve s)) ∧
      c_M.IsFutureCausal T ∧
      c_M.properTime g = p.length := by
  intro cp
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    TruthMines.StrongCosmicCensorship.pullbackChart4_mem_maximalAtlas
      (toSCProperC0_trap hc0) c hc q_def
  let c_M : SmoothCurvePiece I₄ (cp.symm u) (cp.symm v) :=
    { start := p.start
      finish := p.finish
      ordered := p.ordered
      curve := fun s => cp.symm (p.curve s)
      start_eq := congrArg cp.symm p.start_eq
      finish_eq := congrArg cp.symm p.finish_eq
      smooth := fun s hs =>
        (contMDiffAt_symm_of_mem_maximalAtlas hcp (hin_cp s hs)).comp s
          (p.smooth s hs).contMDiffAt }
  have hvel : ∀ s ∈ Set.Icc p.start p.finish,
      curveVelocity (I := I₄) c_M.curve s =
        AtlasChart.field cp (deriv p.curve s) (c_M.curve s) := by
    intro s hs
    have hq_src : c_M.curve s ∈ cp.source := cp.map_target (hin_cp s hs)
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ c_M.curve s :=
      (c_M.smooth s hs).mdifferentiableAt (by simp)
    rw [curveVelocity_eq_field_deriv_chart4 cp hcp hmd hq_src]
    have hev : (cp ∘ c_M.curve) =ᶠ[𝓝 s] p.curve := by
      have hp_nhds : p.curve ⁻¹' cp.target ∈ 𝓝 s :=
        (p.smooth s hs).continuousAt.preimage_mem_nhds (cp.open_target.mem_nhds (hin_cp s hs))
      filter_upwards [hp_nhds] with r hr
      exact cp.right_inv hr
    rw [hev.deriv_eq]
  have hquad : ∀ s ∈ Set.Icc p.start p.finish,
      g.form (c_M.curve s) (curveVelocity (I := I₄) c_M.curve s)
        (curveVelocity (I := I₄) c_M.curve s) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        cMetricInChart4 g_ext c (p.curve s) a b * (deriv p.curve s a) * (deriv p.curve s b) := by
    intro s hs
    have hq_src : c_M.curve s ∈ cp.source := cp.map_target (hin_cp s hs)
    rw [hvel s hs, g_form_field_pullbackChart4_eq hc0 hc q_def hq_src,
      cp.right_inv (hin_cp s hs)]
  refine ⟨c_M, rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · intro s hs
    have hq_src : c_M.curve s ∈ cp.source := cp.map_target (hin_cp s hs)
    have hvv_le : g.form (c_M.curve s) (curveVelocity (I := I₄) c_M.curve s)
        (curveVelocity (I := I₄) c_M.curve s) ≤ 0 := by
      rw [hquad s hs]; exact p.causal s hs
    -- Future-directedness via `e₀ = AtlasChart.field cp (basisVec4 0) q`
    let q := c_M.curve s
    let e₀ := AtlasChart.field cp (basisVec4 0) q
    have he0_tl : g.form q e₀ e₀ < 0 := by
      dsimp [e₀, q]
      rw [g_form_field_pullbackChart4_eq hc0 hc q_def hq_src, cp.right_inv (hin_cp s hs)]
      have h00 := (abs_le.mp (hnear (p.curve s) (p.in_ball s hs) 0 0)).2
      dsimp [etaMat4] at h00
      have hsum : (∑ a : Fin 4, ∑ b : Fin 4,
          cMetricInChart4 g_ext c (p.curve s) a b * basisVec4 0 a * basisVec4 0 b) =
          cMetricInChart4 g_ext c (p.curve s) 0 0 := by
        simp [basisVec4_apply]
      rw [hsum]; linarith only [h00]
    have hT_e0 : g.form q (T.field q) e₀ < 0 := by
      dsimp [e₀, q]
      rw [← hc0.isometry (c_M.curve s),
        TruthMines.StrongCosmicCensorship.mfderiv_ι_field_pullbackChart4
          (toSCProperC0_trap hc0) c hc q_def hq_src (basisVec4 0)]
      exact hT_neg s hs
    have he0_v : g.form q e₀ (curveVelocity (I := I₄) c_M.curve s) < 0 := by
      dsimp [e₀, q]
      rw [hvel s hs, g_form_field_pullbackChart4_eq hc0 hc q_def hq_src,
        cp.right_inv (hin_cp s hs)]
      have hpair := (nearlyMinkowski500_causal_bounds
        (hnear (p.curve s) (p.in_ball s hs)) (p.dt_pos s hs) (p.causal s hs)).2.2
      have hsum : (∑ a : Fin 4, ∑ b : Fin 4,
          cMetricInChart4 g_ext c (p.curve s) a b * basisVec4 0 a * deriv p.curve s b) =
          ∑ b : Fin 4, cMetricInChart4 g_ext c (p.curve s) 0 b * deriv p.curve s b := by
        simp [basisVec4_apply]
      rwa [hsum]
    have he0_T : g.form q e₀ (T.field q) < 0 := by
      rw [g.symmetric]; exact hT_e0
    have hT_v : g.form q (T.field q) (curveVelocity (I := I₄) c_M.curve s) < 0 :=
      timelike_causal_same_cone_neg g he0_tl (T.timelike q) hvv_le he0_T he0_v
    have hv_ne : curveVelocity (I := I₄) c_M.curve s ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hT_v
      exact lt_irrefl 0 hT_v
    exact ⟨⟨hvv_le, hT_v.le⟩, hv_ne⟩
  · unfold SmoothCurvePiece.properTime ExtCausalPiece4.length
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le p.ordered.le] at hs
    unfold ExtCausalPiece4.speed
    change Real.sqrt (-g.form (c_M.curve s) (curveVelocity (I := I₄) c_M.curve s)
      (curveVelocity (I := I₄) c_M.curve s)) = _
    rw [hquad s hs]

/-- Pull back any `ExtCausalChain4` inside `cp.target` whose image maps into `S ⊆ M` (with
`g_ext(dι(T), ∂_{w₀}) < 0` on `P.image`) to a `T.CausalChainWithin S` of identical length. -/
private lemma pullbackExtChain4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {R_box : ℝ}
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    (q_def : M) (S : Set M)
    {u v : Vec4} (P : ExtCausalChain4 g_ext c R_box u v)
    (hin_cp : P.image ⊆ (TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def).target)
    (hin_S : ∀ w ∈ P.image,
      (TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def).symm w ∈ S)
    (hT_neg : ∀ w ∈ P.image,
      let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def
      let q := cp.symm w
      g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
        (AtlasChart.field c (basisVec4 0) (ι q)) < 0) :
    let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def
    ∃ P_M : T.CausalChainWithin S (cp.symm u) (cp.symm v),
      P_M.length = P.length := by
  intro cp
  induction P with
  | nil _ =>
    refine ⟨.nil (cp.symm u) (hin_S u (by simp [ExtCausalChain4.image])), ?_⟩
    simp [TimeOrientation.CausalChainWithin.length, ExtCausalChain4.length]
  | @snoc w v prev p ih =>
    have hprev_cp : prev.image ⊆ cp.target := Set.Subset.trans Set.subset_union_left hin_cp
    have hprev_S : ∀ z ∈ prev.image, cp.symm z ∈ S :=
      fun z hz => hin_S z (Or.inl hz)
    have hprev_T : ∀ z ∈ prev.image,
        g_ext.form (ι (cp.symm z)) (mfderiv I₄ I₄ ι (cp.symm z) (T.field (cp.symm z)))
          (AtlasChart.field c (basisVec4 0) (ι (cp.symm z))) < 0 :=
      fun z hz => hT_neg z (Or.inl hz)
    obtain ⟨P_prev, hlen_prev⟩ := ih hprev_cp hprev_S hprev_T
    have hp_cp : ∀ s ∈ Set.Icc p.start p.finish, p.curve s ∈ cp.target :=
      fun s hs => hin_cp (Or.inr ⟨s, hs, rfl⟩)
    have hp_T : ∀ s ∈ Set.Icc p.start p.finish,
        g_ext.form (ι (cp.symm (p.curve s)))
          (mfderiv I₄ I₄ ι (cp.symm (p.curve s)) (T.field (cp.symm (p.curve s))))
          (AtlasChart.field c (basisVec4 0) (ι (cp.symm (p.curve s)))) < 0 :=
      fun s hs => hT_neg (p.curve s) (Or.inr ⟨s, hs, rfl⟩)
    obtain ⟨c_M, hst, hfi, hcurve, hcausal, hpt⟩ :=
      pullbackExtPiece4 hc0 hc hnear q_def p hp_cp hp_T
    have hc_in_S : ∀ s ∈ Set.Icc c_M.start c_M.finish, c_M.curve s ∈ S := by
      rw [hst, hfi]
      intro s hs
      rw [hcurve s]
      exact hin_S (p.curve s) (Or.inr ⟨s, hs, rfl⟩)
    refine ⟨.snoc P_prev c_M hcausal hc_in_S, ?_⟩
    simp only [TimeOrientation.CausalChainWithin.length, ExtCausalChain4.length, hlen_prev, hpt]

/-- Push forward a single future-causal `SmoothCurvePiece` in `S ⊆ cp.source`
(`cp '' S ⊆ Metric.ball 0 R_box`, `g_ext(dι(T), ∂_{w₀}) < 0` on `S`) to an `ExtCausalPiece4` of
identical proper time. -/
private lemma pushforwardCausalPiece4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {R_box : ℝ}
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    (q_def : M) {x y : M}
    (c_M : SmoothCurvePiece I₄ x y)
    (hcausal : c_M.IsFutureCausal T)
    (hin_src : ∀ s ∈ Set.Icc c_M.start c_M.finish,
      c_M.curve s ∈ (TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def).source)
    (hin_ball : ∀ s ∈ Set.Icc c_M.start c_M.finish,
      (TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def) (c_M.curve s) ∈ Metric.ball (0 : Vec4) R_box)
    (hT_neg : ∀ s ∈ Set.Icc c_M.start c_M.finish,
      let q := c_M.curve s
      g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
        (AtlasChart.field c (basisVec4 0) (ι q)) < 0) :
    let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def
    ∃ p : ExtCausalPiece4 g_ext c R_box (cp x) (cp y),
      p.start = c_M.start ∧ p.finish = c_M.finish ∧
      (∀ s, p.curve s = cp (c_M.curve s)) ∧
      p.length = c_M.properTime g := by
  intro cp
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    TruthMines.StrongCosmicCensorship.pullbackChart4_mem_maximalAtlas
      (toSCProperC0_trap hc0) c hc q_def
  let β : ℝ → Vec4 := fun s => cp (c_M.curve s)
  have hβ_smooth : ∀ s ∈ Set.Icc c_M.start c_M.finish, ContDiffAt ℝ (⊤ : ℕ∞) β s := by
    intro s hs
    have hm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ β s :=
      (contMDiffAt_of_mem_maximalAtlas hcp (hin_src s hs)).comp s (c_M.smooth s hs)
    exact hm.contDiffAt
  have hquad : ∀ s ∈ Set.Icc c_M.start c_M.finish,
      ∑ a : Fin 4, ∑ b : Fin 4,
        cMetricInChart4 g_ext c (β s) a b * (deriv β s a) * (deriv β s b) =
      g.form (c_M.curve s) (curveVelocity (I := I₄) c_M.curve s)
        (curveVelocity (I := I₄) c_M.curve s) := by
    intro s hs
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ c_M.curve s :=
      (c_M.smooth s hs).mdifferentiableAt (by simp)
    rw [curveVelocity_eq_field_deriv_chart4 cp hcp hmd (hin_src s hs),
      g_form_field_pullbackChart4_eq hc0 hc q_def (hin_src s hs)]
    rfl
  have hβ_causal : ∀ s ∈ Set.Icc c_M.start c_M.finish,
      ∑ a : Fin 4, ∑ b : Fin 4,
        cMetricInChart4 g_ext c (β s) a b * (deriv β s a) * (deriv β s b) ≤ 0 := by
    intro s hs
    rw [hquad s hs]
    exact (hcausal s hs).1.1
  have hβ_dt_pos : ∀ s ∈ Set.Icc c_M.start c_M.finish, 0 < (deriv β s) 0 := by
    intro s hs
    let q := c_M.curve s
    let ξ := deriv β s
    have hq_src : q ∈ cp.source := hin_src s hs
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ c_M.curve s :=
      (c_M.smooth s hs).mdifferentiableAt (by simp)
    have hvel_eq : curveVelocity (I := I₄) c_M.curve s = AtlasChart.field cp ξ q :=
      curveVelocity_eq_field_deriv_chart4 cp hcp hmd hq_src
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      have hv0 : curveVelocity (I := I₄) c_M.curve s = 0 := by
        rw [hvel_eq, h0]
        obtain ⟨Jcp, hJcp⟩ := AtlasConnection.mvfderiv_chart_isInvertible cp hcp hq_src
        apply Jcp.injective
        rw [map_zero]
        change Jcp.toContinuousLinearMap (AtlasChart.field cp 0 q) = 0
        rw [hJcp]
        unfold mvfderiv
        simp [AtlasChart.push_field cp hcp 0 hq_src]
      exact (hcausal s hs).2 hv0
    -- Pair `e₀` with `curveVelocity`: both `e₀` and `v` are `T`-future!
    let e₀ := AtlasChart.field cp (basisVec4 0) q
    have he0_tl : g.form q e₀ e₀ < 0 := by
      dsimp [e₀, q]
      rw [g_form_field_pullbackChart4_eq hc0 hc q_def hq_src]
      have h00 := (abs_le.mp (hnear (β s) (hin_ball s hs) 0 0)).2
      dsimp [etaMat4] at h00
      have hsum : (∑ a : Fin 4, ∑ b : Fin 4,
          cMetricInChart4 g_ext c (β s) a b * basisVec4 0 a * basisVec4 0 b) =
          cMetricInChart4 g_ext c (β s) 0 0 := by
        simp [basisVec4_apply]
      rw [hsum]; linarith only [h00]
    have hT_e0 : g.form q (T.field q) e₀ < 0 := by
      dsimp [e₀, q]
      rw [← hc0.isometry (c_M.curve s),
        TruthMines.StrongCosmicCensorship.mfderiv_ι_field_pullbackChart4
          (toSCProperC0_trap hc0) c hc q_def hq_src (basisVec4 0)]
      exact hT_neg s hs
    have hT_v : g.form q (T.field q) (curveVelocity (I := I₄) c_M.curve s) < 0 :=
      g.pair_neg_of_future (T.timelike q) (T.timelike q) (T.timelike q)
        (hcausal s hs).1 (hcausal s hs).2
    have he0_v : g.form q e₀ (curveVelocity (I := I₄) c_M.curve s) < 0 :=
      timelike_causal_same_cone_neg g (T.timelike q) he0_tl (hcausal s hs).1.1 hT_e0 hT_v
    have hpair_neg : ∑ b : Fin 4, cMetricInChart4 g_ext c (β s) 0 b * ξ b < 0 := by
      have h1 := he0_v
      dsimp [e₀] at h1
      rw [hvel_eq, g_form_field_pullbackChart4_eq hc0 hc q_def hq_src] at h1
      have hsum : (∑ a : Fin 4, ∑ b : Fin 4,
          cMetricInChart4 g_ext c (cp q) a b * basisVec4 0 a * ξ b) =
          ∑ b : Fin 4, cMetricInChart4 g_ext c (β s) 0 b * ξ b := by
        simp [basisVec4_apply, β, q]
      rwa [hsum] at h1
    rcases lt_trichotomy (ξ 0) 0 with hneg | hzero | hpos
    · -- Apply `nearlyMinkowski500_causal_bounds` to `-ξ`
      have hneg0 : 0 < (-ξ) 0 := by simp [hneg]
      have hneg_causal : ∑ a : Fin 4, ∑ b : Fin 4,
          cMetricInChart4 g_ext c (β s) a b * (-ξ) a * (-ξ) b ≤ 0 := by
        have heq : (∑ a : Fin 4, ∑ b : Fin 4,
            cMetricInChart4 g_ext c (β s) a b * (-ξ) a * (-ξ) b) =
            ∑ a : Fin 4, ∑ b : Fin 4,
              cMetricInChart4 g_ext c (β s) a b * ξ a * ξ b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [PiLp.neg_apply]; ring
        rw [heq]; exact hβ_causal s hs
      have hp_neg := (nearlyMinkowski500_causal_bounds
        (hnear (β s) (hin_ball s hs)) hneg0 hneg_causal).2.2
      have hsum_neg : (∑ b : Fin 4, cMetricInChart4 g_ext c (β s) 0 b * (-ξ) b) =
          -(∑ b : Fin 4, cMetricInChart4 g_ext c (β s) 0 b * ξ b) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [PiLp.neg_apply]; ring
      rw [hsum_neg] at hp_neg
      linarith only [hp_neg, hpair_neg]
    · -- If `ξ 0 = 0`, `(1/500)`-nearness + `G(ξ, ξ) ≤ 0` forces `ξ = 0`
      exfalso
      let S_sp : ℝ := (ξ 1) ^ 2 + (ξ 2) ^ 2 + (ξ 3) ^ 2
      have hΔ : ∀ a b : Fin 4,
          |(cMetricInChart4 g_ext c (β s) a b - etaMat4 a b) * ξ a * ξ b| ≤
            (1 / 1000 : ℝ) * ((ξ a) ^ 2 + (ξ b) ^ 2) := by
        intro a b
        have hab := hnear (β s) (hin_ball s hs) a b
        have hxy : |ξ a| * |ξ b| ≤ ((ξ a) ^ 2 + (ξ b) ^ 2) / 2 := by
          have hsq : 0 ≤ (|ξ a| - |ξ b|) ^ 2 := sq_nonneg _
          have ha2 : |ξ a| ^ 2 = (ξ a) ^ 2 := sq_abs _
          have hb2 : |ξ b| ^ 2 = (ξ b) ^ 2 := sq_abs _
          linarith only [hsq, ha2, hb2]
        rw [abs_mul, abs_mul]
        have hm := mul_le_mul hab hxy (by positivity) (by norm_num)
        linarith only [hm]
      have hsplit : ∑ a : Fin 4, ∑ b : Fin 4,
          cMetricInChart4 g_ext c (β s) a b * ξ a * ξ b =
          (-(ξ 0) ^ 2 + S_sp) +
            ∑ a : Fin 4, ∑ b : Fin 4,
              (cMetricInChart4 g_ext c (β s) a b - etaMat4 a b) * ξ a * ξ b := by
        have heta : ∑ a : Fin 4, ∑ b : Fin 4, etaMat4 a b * ξ a * ξ b = -(ξ 0) ^ 2 + S_sp := by
          simp only [Fin.sum_univ_four, etaMat4, S_sp]; norm_num; ring
        rw [← heta, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      have herr : |∑ a : Fin 4, ∑ b : Fin 4,
          (cMetricInChart4 g_ext c (β s) a b - etaMat4 a b) * ξ a * ξ b| ≤
          (4 / 500 : ℝ) * ((ξ 0) ^ 2 + S_sp) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a : Fin 4, |∑ b : Fin 4,
              (cMetricInChart4 g_ext c (β s) a b - etaMat4 a b) * ξ a * ξ b|
            ≤ ∑ a : Fin 4, ∑ b : Fin 4,
              |(cMetricInChart4 g_ext c (β s) a b - etaMat4 a b) * ξ a * ξ b| :=
              Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, (1 / 1000 : ℝ) * ((ξ a) ^ 2 + (ξ b) ^ 2) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hΔ a b
          _ = (4 / 500 : ℝ) * ((ξ 0) ^ 2 + S_sp) := by
              simp only [Fin.sum_univ_four]; dsimp [S_sp]; ring
      have hbc := hβ_causal s hs
      have hb_lo := (abs_le.mp herr).1
      rw [hzero] at hsplit hb_lo
      have hS_le0 : S_sp ≤ 0 := by linarith only [hbc, hsplit, hb_lo]
      have h1_nn : 0 ≤ (ξ 1) ^ 2 := sq_nonneg _
      have h2_nn : 0 ≤ (ξ 2) ^ 2 := sq_nonneg _
      have h3_nn : 0 ≤ (ξ 3) ^ 2 := sq_nonneg _
      have h1_0 : ξ 1 = 0 := sq_eq_zero_iff.mp (by dsimp [S_sp] at hS_le0; linarith)
      have h2_0 : ξ 2 = 0 := sq_eq_zero_iff.mp (by dsimp [S_sp] at hS_le0; linarith)
      have h3_0 : ξ 3 = 0 := sq_eq_zero_iff.mp (by dsimp [S_sp] at hS_le0; linarith)
      apply hξ_ne
      ext a
      fin_cases a <;> simp [hzero, h1_0, h2_0, h3_0]
    · exact hpos
  let p : ExtCausalPiece4 g_ext c R_box (cp x) (cp y) :=
    { start := c_M.start
      finish := c_M.finish
      ordered := c_M.ordered
      curve := β
      start_eq := congrArg cp c_M.start_eq
      finish_eq := congrArg cp c_M.finish_eq
      smooth := hβ_smooth
      in_ball := hin_ball
      dt_pos := hβ_dt_pos
      causal := hβ_causal }
  refine ⟨p, rfl, rfl, fun _ => rfl, ?_⟩
  unfold ExtCausalPiece4.length SmoothCurvePiece.properTime
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le c_M.ordered.le] at hs
  unfold ExtCausalPiece4.speed
  change Real.sqrt (-(∑ a : Fin 4, ∑ b : Fin 4,
    cMetricInChart4 g_ext c (β s) a b * (deriv β s a) * (deriv β s b))) = _
  rw [hquad s hs]

/-- Push forward any `T.CausalChainWithin S x y` (with `S ⊆ cp.source`,
`cp '' S ⊆ Metric.ball 0 R_box`, and `g_ext(dι(T), ∂_{w₀}) < 0` on `S`) to an `ExtCausalChain4`
whose image lies in `cp '' S` and whose proper-time length equals `P_M.length`. -/
private lemma pushforwardCausalChain4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {R_box : ℝ}
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    (q_def : M) {S : Set M}
    (hS_src : S ⊆ (TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def).source)
    (hS_ball : ∀ q ∈ S,
      (TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def) q ∈ Metric.ball (0 : Vec4) R_box)
    (hS_T : ∀ q ∈ S,
      g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
        (AtlasChart.field c (basisVec4 0) (ι q)) < 0)
    {x y : M} (P_M : T.CausalChainWithin S x y) :
    let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def
    ∃ P : ExtCausalChain4 g_ext c R_box (cp x) (cp y),
      P.length = P_M.length ∧ P.image ⊆ cp '' S := by
  intro cp
  induction P_M with
  | nil hx =>
    refine ⟨.nil (hS_ball x hx), ?_, ?_⟩
    · simp [ExtCausalChain4.length, TimeOrientation.CausalChainWithin.length]
    · simpa [ExtCausalChain4.image] using ⟨x, hx, rfl⟩
  | @snoc z y prev c_M hcausal hinside ih =>
    obtain ⟨P_prev, hlen_prev, him_prev⟩ := ih
    obtain ⟨p, hst, hfi, hcurve, hlen_p⟩ := pushforwardCausalPiece4 hc0 hc hnear q_def c_M hcausal
      (fun s hs => hS_src (hinside hs))
      (fun s hs => hS_ball _ (hinside hs))
      (fun s hs => hS_T _ (hinside hs))
    refine ⟨.snoc P_prev p, ?_, ?_⟩
    · simp only [ExtCausalChain4.length, TimeOrientation.CausalChainWithin.length, hlen_prev, hlen_p]
    · simp only [ExtCausalChain4.image]
      refine Set.union_subset him_prev ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [hst, hfi] at hs
      rw [hcurve s]
      exact ⟨c_M.curve s, hinside hs, rfl⟩

end PullbackPushforwardChainBridge

section LocalAffineGeodesicAndGluing

/-- Transport a `T.CausalChainWithin U` across a set equality `U = V`, preserving length and image. -/
private def transportChainSet4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    {U V : Set M} (hUV : U = V) {x y : M}
    (P : T.CausalChainWithin U x y) : T.CausalChainWithin V x y :=
  hUV ▸ P

private lemma transportChainSet4_length
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    {U V : Set M} (hUV : U = V) {x y : M}
    (P : T.CausalChainWithin U x y) :
    (transportChainSet4 T hUV P).length = P.length := by
  subst hUV; rfl

private lemma transportChainSet4_image
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    {U V : Set M} (hUV : U = V) {x y : M}
    (P : T.CausalChainWithin U x y) :
    (transportChainSet4 T hUV P).image = P.image := by
  subst hUV; rfl

/-- Inside any Whitehead `ConvexNormalRegion`, every causal pair `(x, y) ∈ R.causalPairs T` is
connected by a `T.CausalChainWithin R.region x.1 y.1` whose proper-time length equals
`R.radialTime (x, y)`. -/
private lemma exists_chain_within_region_eq_radialTime4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)}
    (R : ConvexNormalRegion D)
    (hmet : g.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (x y : R.region) (hxy : (x, y) ∈ R.causalPairs T) :
    ∃ Q : T.CausalChainWithin R.region x.1 y.1,
      Q.length = R.radialTime (G := g) (x, y) := by
  obtain ⟨N, _, ht, hv⟩ := R.normalChart_vector hmet htor x
  have hcw : T.CausalWithin N.exp.target x.1 y.1 := by
    rw [ht]
    exact (R.causalPairs_iff T hmet htor (x, y)).mp hxy
  obtain ⟨⟨P, hlen, _⟩, _⟩ := N.local_properTime_of_causal_endpoint (T := T) hcw
  have hrad_eq : N.radialTime y.1 = R.radialTime (G := g) (x, y) := by
    unfold NormalChartAt.radialTime ConvexNormalRegion.radialTime
    rw [R.normalVector_base, hv y]
  refine ⟨transportChainSet4 T ht P, ?_⟩
  rw [transportChainSet4_length, hlen, hrad_eq]

/-- Local germ invariance of `IsGeodesicOn`: if `γ` locally agrees on open sets covering `J` with
geodesics of `D`, then `IsGeodesicOn D γ J`. -/
private lemma isGeodesicOn_of_open_cover4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    {γ : ℝ → M} {J : Set ℝ}
    (hcov : ∀ t ∈ J, ∃ (U : Set ℝ) (η : ℝ → M),
      IsOpen U ∧ t ∈ U ∧ IsGeodesicOn D η U ∧ Set.EqOn γ η U) :
    IsGeodesicOn D γ J := by
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨U, η, hU_open, ht_U, hgeo, heq⟩ := hcov t ht
    have hev : γ =ᶠ[𝓝 t] η :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds ht_U, heq⟩
    exact ((hgeo.1.contMDiffAt (hU_open.mem_nhds ht_U)).congr_of_eventuallyEq hev).contMDiffWithinAt
  · intro ch hch t ht hp
    obtain ⟨U, η, hU_open, ht_U, hgeo, heq⟩ := hcov t ht
    have hγ_md_U : ∀ s ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ s := by
      intro s hs
      have hev_s : γ =ᶠ[𝓝 s] η :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hs, heq⟩
      exact (((hgeo.1.contMDiffAt (hU_open.mem_nhds hs)).congr_of_eventuallyEq hev_s).mdifferentiableAt
        (by simp))
    have hcv_eq : Set.EqOn (chartVelocity ch γ) (chartVelocity ch η) U := by
      intro s hs
      obtain ⟨ε, hε, hball_U⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hs)
      have hicc_U : Set.Icc (s - ε / 2) (s + ε / 2) ⊆ U := by
        intro r hr
        apply hball_U
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith only [hr.1, hε], by linarith only [hr.2, hε]⟩
      have hvel_s : (curveVelocity (I := I₄) γ s : Vec4) = curveVelocity (I := I₄) η s :=
        curveVelocity_eqOn_Icc (by linarith only [hε] : s - ε / 2 < s + ε / 2)
          ⟨by linarith only [hε], by linarith only [hε]⟩
          (heq.mono hicc_U) (hγ_md_U s hs)
          ((hgeo.1.contMDiffAt (hU_open.mem_nhds hs)).mdifferentiableAt (by simp))
      exact congrArg₂ (fun (p : M) (w : Vec4) => mvfderiv I₄ ch p w) (heq hs) hvel_s
    have hcv_ev : chartVelocity ch γ =ᶠ[𝓝 t] chartVelocity ch η :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds ht_U, hcv_eq⟩
    have hpt_t : γ t = η t := heq ht_U
    have hcv_t : chartVelocity ch γ t = chartVelocity ch η t := hcv_eq ht_U
    have hp_η : η t ∈ ch.source := hpt_t ▸ hp
    have hd_η := hgeo.2 ch hch t ht_U hp_η
    have hrhs_eq :
        -mvfderiv I₄ ch (γ t)
          (D (AtlasChart.field ch (chartVelocity ch γ t)) (γ t)
            (AtlasChart.field ch (chartVelocity ch γ t) (γ t))) =
        -mvfderiv I₄ ch (η t)
          (D (AtlasChart.field ch (chartVelocity ch η t)) (η t)
            (AtlasChart.field ch (chartVelocity ch η t) (η t))) :=
      congrArg₂
        (fun (p : M) (w : Vec4) =>
          -mvfderiv I₄ ch p (D (AtlasChart.field ch w) p (AtlasChart.field ch w p)))
        hpt_t hcv_t
    rw [hrhs_eq]
    exact hd_η.congr_of_eventuallyEq hcv_ev

/-- Glue two overlapping affine geodesics `γ₁` on `(α₁, β₁)` and `γ₂` on `(α₂, β₂)` that agree on
a nondegenerate closed subinterval `[a_ov, b_ov] ⊆ (α₂, β₁)` (`a_ov < b_ov`). -/
private lemma isGeodesicOn_glue_overlap4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    {α₁ β₁ α₂ β₂ a_ov b_ov : ℝ}
    (hα₂_ov : α₂ ≤ a_ov) (hab_ov : a_ov < b_ov) (hb_β₁ : b_ov ≤ β₁)
    {γ₁ γ₂ : ℝ → M}
    (hgeo₁ : IsGeodesicOn D γ₁ (Set.Ioo α₁ β₁))
    (hgeo₂ : IsGeodesicOn D γ₂ (Set.Ioo α₂ β₂))
    (heq_ov : Set.EqOn γ₁ γ₂ (Set.Icc a_ov b_ov)) :
    ∃ γ_glued : ℝ → M,
      IsGeodesicOn D γ_glued (Set.Ioo α₁ β₂) ∧
      Set.EqOn γ_glued γ₁ (Set.Ioo α₁ b_ov) ∧
      Set.EqOn γ_glued γ₂ (Set.Ioo a_ov β₂) := by
  let σ_mid : ℝ := (a_ov + b_ov) / 2
  let γ_glued : ℝ → M := fun σ => if σ ≤ σ_mid then γ₁ σ else γ₂ σ
  have heq1 : Set.EqOn γ_glued γ₁ (Set.Ioo α₁ b_ov) := by
    intro σ hσ
    dsimp [γ_glued]
    split_ifs with hle
    · rfl
    · push Not at hle
      have hmem : σ ∈ Set.Icc a_ov b_ov := ⟨by dsimp [σ_mid] at hle; linarith, hσ.2.le⟩
      exact (heq_ov hmem).symm
  have heq2 : Set.EqOn γ_glued γ₂ (Set.Ioo a_ov β₂) := by
    intro σ hσ
    dsimp [γ_glued]
    split_ifs with hle
    · have hmem : σ ∈ Set.Icc a_ov b_ov := ⟨hσ.1.le, by dsimp [σ_mid] at hle; linarith⟩
      exact heq_ov hmem
    · rfl
  refine ⟨γ_glued, isGeodesicOn_of_open_cover4 D fun t ht => ?_, heq1, heq2⟩
  by_cases hlt : t < b_ov
  · refine ⟨Set.Ioo α₁ b_ov, γ₁, isOpen_Ioo, ⟨ht.1, hlt⟩, ?_, heq1⟩
    exact ⟨hgeo₁.1.mono (Set.Ioo_subset_Ioo_right hb_β₁),
      fun ch hch s hs hp => hgeo₁.2 ch hch s ⟨hs.1, hs.2.trans_le hb_β₁⟩ hp⟩
  · push Not at hlt
    have ha_lt_t : a_ov < t := hab_ov.trans_le hlt
    refine ⟨Set.Ioo a_ov β₂, γ₂, isOpen_Ioo, ⟨ha_lt_t, ht.2⟩, ?_, heq2⟩
    exact ⟨hgeo₂.1.mono (Set.Ioo_subset_Ioo_left hα₂_ov),
      fun ch hch s hs hp => hgeo₂.2 ch hch s ⟨hα₂_ov.trans_lt hs.1, hs.2⟩ hp⟩

/-- Inside a Whitehead `ConvexNormalRegion R` (`R.region ⊆ cp.source`,
`cp '' R.region ⊆ Metric.ball 0 R_box`, `g_ext(dι(T), ∂_{w₀}) < 0` on `R.region`), if a curve
`γ_lim : ℝ → M` with `(cp (γ_lim t)) 0 = t` lies in `R.region` on `[a, b]` (`a < b`) and satisfies
exact radial-time additivity `R.radialTime(a, m) + R.radialTime(m, b) = R.radialTime(a, b)` for all
`m ∈ [a, b]`, then `γ_lim` on `[a, b]` is the exact image of a unit-interval future-causal affine
geodesic `c_ab : SmoothCurvePiece I₄ (γ_lim a) (γ_lim b)` (`c_ab.start = 0`, `c_ab.finish = 1`)
whose coordinate time `s ↦ (cp (c_ab.curve s)) 0` is strictly increasing from `a` to `b`. -/
private lemma local_radial_additivity_implies_affine_geodesic4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)}
    (R : ConvexNormalRegion D)
    (hmet : g.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {R_box : ℝ}
    (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    (q_def : M)
    (hR_src : R.region ⊆ (TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def).source)
    (hR_ball : ∀ q ∈ R.region,
      (TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def) q ∈ Metric.ball (0 : Vec4) R_box)
    (hR_T : ∀ q ∈ R.region,
      g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
        (AtlasChart.field c (basisVec4 0) (ι q)) < 0)
    {γ_lim : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ_R : ∀ t ∈ Set.Icc a b, γ_lim t ∈ R.region)
    (hγ_time : ∀ t ∈ Set.Icc a b,
      ((TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def) (γ_lim t)) 0 = t)
    (hcausal_am : ∀ m : ℝ, (hm : m ∈ Set.Icc a b) →
      ((⟨γ_lim a, hγ_R a ⟨le_rfl, hab.le⟩⟩ : R.region), ⟨γ_lim m, hγ_R m hm⟩) ∈ R.causalPairs T)
    (hcausal_mb : ∀ m : ℝ, (hm : m ∈ Set.Icc a b) →
      ((⟨γ_lim m, hγ_R m hm⟩ : R.region), ⟨γ_lim b, hγ_R b ⟨hab.le, le_rfl⟩⟩) ∈ R.causalPairs T)
    (hadd : ∀ m : ℝ, (hm : m ∈ Set.Icc a b) →
      R.radialTime (G := g) (⟨γ_lim a, hγ_R a ⟨le_rfl, hab.le⟩⟩, ⟨γ_lim m, hγ_R m hm⟩) +
        R.radialTime (G := g) (⟨γ_lim m, hγ_R m hm⟩, ⟨γ_lim b, hγ_R b ⟨hab.le, le_rfl⟩⟩) =
      R.radialTime (G := g) (⟨γ_lim a, hγ_R a ⟨le_rfl, hab.le⟩⟩, ⟨γ_lim b, hγ_R b ⟨hab.le, le_rfl⟩⟩)) :
    let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
      (toSCProperC0_trap hc0) c hc q_def
    ∃ c_ab : SmoothCurvePiece I₄ (γ_lim a) (γ_lim b),
      c_ab.start = 0 ∧ c_ab.finish = 1 ∧
      c_ab.IsFutureCausal T ∧
      c_ab.IsAffineGeodesic D ∧
      MapsTo c_ab.curve (Set.Icc 0 1) R.region ∧
      c_ab.properTime g =
        R.radialTime (G := g)
          (⟨γ_lim a, hγ_R a ⟨le_rfl, hab.le⟩⟩, ⟨γ_lim b, hγ_R b ⟨hab.le, le_rfl⟩⟩) ∧
      StrictMonoOn (fun s => (cp (c_ab.curve s)) 0) (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, c_ab.curve s = γ_lim ((cp (c_ab.curve s)) 0)) ∧
      c_ab.curve '' Set.Icc 0 1 = γ_lim '' Set.Icc a b := by
  intro cp
  let xa : R.region := ⟨γ_lim a, hγ_R a ⟨le_rfl, hab.le⟩⟩
  let xb : R.region := ⟨γ_lim b, hγ_R b ⟨hab.le, le_rfl⟩⟩
  obtain ⟨N_a, hNa_D, hNa_tgt, hNa_vec⟩ := R.normalChart_vector hmet htor xa
  have hqb_tgt : γ_lim b ∈ N_a.exp.target := hNa_tgt.symm ▸ xb.2
  let v : Vec4 := N_a.exp.symm (γ_lim b)
  have hv_src : v ∈ N_a.exp.source := N_a.exp.map_target hqb_tgt
  have hexp_v : N_a.exp v = γ_lim b := N_a.exp.right_inv hqb_tgt
  have hv_fc : g.FutureCausalAt (T.field (γ_lim a)) v := by
    have hpair := hcausal_am b ⟨hab.le, le_rfl⟩
    change g.FutureCausalAt (T.field (R.normalVector (xa, xb)).1) (R.normalVector (xa, xb)).2
      at hpair
    rw [R.normalVector_base, hNa_vec xb] at hpair
    exact hpair
  have hv_ne : v ≠ 0 := by
    intro h0
    have heq_ab : γ_lim a = γ_lim b := by
      calc γ_lim a = N_a.exp 0 := N_a.exp_zero.symm
        _ = N_a.exp v := by rw [h0]
        _ = γ_lim b := hexp_v
    have h0_eq : a = b := by
      have h1 := hγ_time a ⟨le_rfl, hab.le⟩
      have h2 := hγ_time b ⟨hab.le, le_rfl⟩
      rw [heq_ab] at h1
      exact h1.symm.trans h2
    exact hab.ne h0_eq
  -- Build the unit-interval affine radial geodesic `c_ab` from `N_a.radial_geodesic`
  obtain ⟨α_g, β_g, hα_lt0, hβ_gt1, η_geo, hη_geo, hη_0, _, hη_1, hη_eq_rad⟩ :=
    N_a.radial_geodesic v hv_src
  have hsub_ioo : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo α_g β_g :=
    fun _ hs => ⟨hα_lt0.trans_le hs.1, hs.2.trans_lt hβ_gt1⟩
  let c_ab : SmoothCurvePiece I₄ (γ_lim a) (γ_lim b) :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := η_geo
      start_eq := hη_0
      finish_eq := hη_1.trans hexp_v
      smooth := fun s hs => hη_geo.1.contMDiffAt (isOpen_Ioo.mem_nhds (hsub_ioo hs)) }
  let rad := N_a.radialPiece v hv_src
  have hη_eq_on : Set.EqOn η_geo rad.curve (Set.Icc (0 : ℝ) 1) :=
    fun s hs => hη_eq_rad s hs
  have hvel_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (curveVelocity (I := I₄) c_ab.curve s : Vec4) =
        curveVelocity (I := I₄) rad.curve s := fun s hs =>
    curveVelocity_eqOn_Icc zero_lt_one hs hη_eq_on
      ((c_ab.smooth s hs).mdifferentiableAt (by simp))
      ((rad.smooth s hs).mdifferentiableAt (by simp))
  have hc_ab_fc : c_ab.IsFutureCausal T := by
    intro s hs
    have H := N_a.radialPiece_causal T hv_src hv_fc hv_ne s hs
    have he : c_ab.curve s = rad.curve s := hη_eq_rad s hs
    change g.FutureCausalAt (T.field (c_ab.curve s)) (curveVelocity (I := I₄) c_ab.curve s) ∧
      curveVelocity (I := I₄) c_ab.curve s ≠ 0
    rw [he, hvel_eq s hs]
    exact H
  have hc_ab_geo : c_ab.IsAffineGeodesic D := by
    have hg0 : c_ab.IsAffineGeodesic N_a.connection := ⟨α_g, β_g, hα_lt0, hβ_gt1, hη_geo⟩
    rwa [hNa_D] at hg0
  have hc_ab_maps : MapsTo c_ab.curve (Set.Icc 0 1) R.region := by
    intro s hs
    rw [← hNa_tgt]
    change η_geo s ∈ N_a.exp.target
    rw [hη_eq_rad s hs]
    exact N_a.radialPiece_inside hv_src hs
  have hc_ab_pt : c_ab.properTime g = R.radialTime (G := g) (xa, xb) := by
    have H := N_a.radialPiece_properTime hv_src
    have hrad_v : Real.sqrt (-g.form (γ_lim a) v v) = R.radialTime (G := g) (xa, xb) := by
      unfold ConvexNormalRegion.radialTime
      rw [R.normalVector_base, hNa_vec xb]
    rw [← hrad_v, ← H]
    unfold SmoothCurvePiece.properTime
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have he : c_ab.curve s = rad.curve s := hη_eq_rad s hs
    change Real.sqrt (-g.form (c_ab.curve s)
      (curveVelocity (I := I₄) c_ab.curve s) (curveVelocity (I := I₄) c_ab.curve s)) =
      Real.sqrt (-g.form (rad.curve s)
        (curveVelocity (I := I₄) rad.curve s) (curveVelocity (I := I₄) rad.curve s))
    rw [he, hvel_eq s hs]
  -- Every `γ_lim m` (`m ∈ [a, b]`) lies in `c_ab.curve '' [0, 1] = N_a.radialImage v 0 1`
  have hγ_in_rad : ∀ m ∈ Set.Icc a b, γ_lim m ∈ c_ab.curve '' Set.Icc 0 1 := by
    intro m hm
    let xm : R.region := ⟨γ_lim m, hγ_R m hm⟩
    obtain ⟨Q₁, hQ₁_len⟩ :=
      exists_chain_within_region_eq_radialTime4 R hmet htor xa xm (hcausal_am m hm)
    obtain ⟨Q₂, hQ₂_len⟩ :=
      exists_chain_within_region_eq_radialTime4 R hmet htor xm xb (hcausal_mb m hm)
    let P₁ := transportChainSet4 T hNa_tgt.symm Q₁
    let P₂ := transportChainSet4 T hNa_tgt.symm Q₂
    let P₁₂ : T.CausalChainWithin N_a.exp.target (γ_lim a) (γ_lim b) := P₁.append P₂
    have hP_len : P₁₂.length = N_a.radialTime (γ_lim b) := by
      have h1 : P₁₂.length = Q₁.length + Q₂.length := by
        rw [TimeOrientation.CausalChainWithin.length_append,
          transportChainSet4_length, transportChainSet4_length]
      have hrad_b : N_a.radialTime (γ_lim b) = R.radialTime (G := g) (xa, xb) := by
        unfold NormalChartAt.radialTime ConvexNormalRegion.radialTime
        rw [R.normalVector_base, hNa_vec xb]
      rw [h1, hQ₁_len, hQ₂_len, hadd m hm, hrad_b]
    have hP_img : P₁₂.image = N_a.radialImage v 0 1 :=
      (N_a.chain_equality_iff_radial_image T P₁₂).mp hP_len
    have hm_in_P : γ_lim m ∈ P₁₂.image := by
      have hsub_left : ∀ {z : M} (A : T.CausalChainWithin N_a.exp.target (γ_lim m) z),
          P₁.image ⊆ (P₁.append A).image := by
        intro z A
        induction A with
        | nil _ => exact le_rfl
        | snoc _ _ _ _ ih =>
          simp only [TimeOrientation.CausalChainWithin.append,
            TimeOrientation.CausalChainWithin.image]
          exact ih.trans Set.subset_union_left
      exact hsub_left P₂ P₁.finish_mem
    rw [hP_img] at hm_in_P
    have hrad_eq_c : c_ab.curve '' Set.Icc (0 : ℝ) 1 = N_a.radialImage v 0 1 := by
      change η_geo '' Set.Icc (0 : ℝ) 1 = rad.curve '' Set.Icc (0 : ℝ) 1
      exact Set.image_congr hη_eq_on
    rwa [hrad_eq_c]
  -- Push `c_ab` forward to `ExtCausalPiece4` to obtain strict monotonicity of `s ↦ (cp (c_ab.curve s)) 0`
  obtain ⟨p_ext, hp_st, hp_fi, hp_curve, _⟩ :=
    pushforwardCausalPiece4 hc0 hc hnear q_def c_ab hc_ab_fc
      (fun s hs => hR_src (hc_ab_maps hs))
      (fun s hs => hR_ball _ (hc_ab_maps hs))
      (fun s hs => hR_T _ (hc_ab_maps hs))
  have h0_strict : StrictMonoOn (fun s => (cp (c_ab.curve s)) 0) (Set.Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hs₁' : s₁ ∈ Set.Icc p_ext.start p_ext.finish := by rwa [hp_st, hp_fi]
    have hs₂' : s₂ ∈ Set.Icc p_ext.start p_ext.finish := by rwa [hp_st, hp_fi]
    have hb := ((p_ext.restrict hs₁'.1 hs₂'.2 hlt).piece_bounds hc hball_tgt hnear).1
    change (p_ext.curve s₁) 0 < (p_ext.curve s₂) 0 at hb
    rwa [hp_curve s₁, hp_curve s₂] at hb
  have hc_ab_param : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      c_ab.curve s = γ_lim ((cp (c_ab.curve s)) 0) := by
    intro s hs
    have hm_in_ab : (cp (c_ab.curve s)) 0 ∈ Set.Icc a b := by
      refine ⟨?_, ?_⟩
      · rcases hs.1.eq_or_lt with heq | hlt
        · rw [← heq, c_ab.start_eq, hγ_time a ⟨le_rfl, hab.le⟩]
        · have hlt0 := h0_strict ⟨le_rfl, zero_le_one⟩ hs hlt
          dsimp only at hlt0
          rw [c_ab.start_eq, hγ_time a ⟨le_rfl, hab.le⟩] at hlt0
          exact hlt0.le
      · rcases hs.2.eq_or_lt with rfl | hlt
        · rw [c_ab.finish_eq, hγ_time b ⟨hab.le, le_rfl⟩]
        · have hlt1 := h0_strict hs ⟨zero_le_one, le_rfl⟩ hlt
          dsimp only at hlt1
          rw [c_ab.finish_eq, hγ_time b ⟨hab.le, le_rfl⟩] at hlt1
          exact hlt1.le
    obtain ⟨s', hs', hs'_eq⟩ := hγ_in_rad ((cp (c_ab.curve s)) 0) hm_in_ab
    have htime_s' : (cp (c_ab.curve s')) 0 = (cp (c_ab.curve s)) 0 := by
      rw [hs'_eq, hγ_time _ hm_in_ab]
    have hs'_eq_s : s' = s := by
      rcases lt_trichotomy s' s with hlt | heq | hgt
      · exact False.elim ((h0_strict hs' hs hlt).ne htime_s')
      · exact heq
      · exact False.elim ((h0_strict hs hs' hgt).ne' htime_s')
    rw [← hs'_eq, hs'_eq_s]
  have himg_eq : c_ab.curve '' Set.Icc 0 1 = γ_lim '' Set.Icc a b := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      rw [hc_ab_param s hs]
      refine ⟨(cp (c_ab.curve s)) 0, ?_, rfl⟩
      refine ⟨?_, ?_⟩
      · rcases hs.1.eq_or_lt with heq | hlt
        · rw [← heq, c_ab.start_eq, hγ_time a ⟨le_rfl, hab.le⟩]
        · have hlt0 := h0_strict ⟨le_rfl, zero_le_one⟩ hs hlt
          dsimp only at hlt0
          rw [c_ab.start_eq, hγ_time a ⟨le_rfl, hab.le⟩] at hlt0
          exact hlt0.le
      · rcases hs.2.eq_or_lt with rfl | hlt
        · rw [c_ab.finish_eq, hγ_time b ⟨hab.le, le_rfl⟩]
        · have hlt1 := h0_strict hs ⟨zero_le_one, le_rfl⟩ hlt
          dsimp only at hlt1
          rw [c_ab.finish_eq, hγ_time b ⟨hab.le, le_rfl⟩] at hlt1
          exact hlt1.le
    · intro q hq
      rcases hq with ⟨m, hm, rfl⟩
      exact hγ_in_rad m hm
  exact ⟨c_ab, rfl, rfl, hc_ab_fc, hc_ab_geo, hc_ab_maps, hc_ab_pt,
    h0_strict, hc_ab_param, himg_eq⟩

/-- Inside any Whitehead `ConvexNormalRegion R`, any two unit-interval affine geodesic curves
connecting the same endpoints `p, q ∈ R.region` and remaining inside `R.region` on `[0, 1]` agree
pointwise on `[0, 1]`. -/
private lemma whitehead_unique_unit_geodesic4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)}
    (R : ConvexNormalRegion D) {p q : M} (hp : p ∈ R.region) (hq : q ∈ R.region)
    {η₁ η₂ : ℝ → M} {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : α₁ < 0) (hβ₁ : 1 < β₁) (hα₂ : α₂ < 0) (hβ₂ : 1 < β₂)
    (hgeo₁ : IsGeodesicOn D η₁ (Set.Ioo α₁ β₁))
    (hgeo₂ : IsGeodesicOn D η₂ (Set.Ioo α₂ β₂))
    (h0₁ : η₁ 0 = p) (h1₁ : η₁ 1 = q)
    (h0₂ : η₂ 0 = p) (h1₂ : η₂ 1 = q)
    (hmaps₁ : MapsTo η₁ (Set.Icc 0 1) R.region)
    (hmaps₂ : MapsTo η₂ (Set.Icc 0 1) R.region) :
    Set.EqOn η₁ η₂ (Set.Icc 0 1) := by
  let xp : Vec4 := R.chart p
  let xq : Vec4 := R.chart q
  have hxp : xp ∈ R.domain := R.coordinates_mem hp
  have hxq : xq ∈ R.domain := R.coordinates_mem hq
  have hsymm_p : R.chart.symm xp = p := R.chart.left_inv (R.chart_mem hp)
  have hsymm_q : R.chart.symm xq = q := R.chart.left_inv (R.chart_mem hq)
  obtain ⟨_, _, _, _, _, huniq⟩ := R.family.segment xp hxp xq hxq
  have heq₁ := huniq α₁ β₁ hα₁ hβ₁ η₁ hgeo₁
    (h0₁.trans hsymm_p.symm) (h1₁.trans hsymm_q.symm)
    (fun s hs => ⟨R.chart_mem (hmaps₁ hs), R.coordinates_mem (hmaps₁ hs)⟩)
  have heq₂ := huniq α₂ β₂ hα₂ hβ₂ η₂ hgeo₂
    (h0₂.trans hsymm_p.symm) (h1₂.trans hsymm_q.symm)
    (fun s hs => ⟨R.chart_mem (hmaps₂ hs), R.coordinates_mem (hmaps₂ hs)⟩)
  exact fun s hs => (heq₁ hs).trans (heq₂ hs).symm

/-- Affine reparameterization of a unit-interval future-causal affine geodesic piece `c` onto a
subinterval `[s₀, s₁] ⊆ [0, 1]` (`s₀ < s₁`), yielding a unit-interval future-causal affine geodesic
piece from `c.curve s₀` to `c.curve s₁`. -/
private lemma affinePieceSubinterval4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)}
    {x y : M} (c : SmoothCurvePiece I₄ x y)
    (hst : c.start = 0) (hfi : c.finish = 1)
    (hfc : c.IsFutureCausal T) (hgeo : c.IsAffineGeodesic D)
    {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (hs₀₁ : s₀ < s₁) (hs₁ : s₁ ≤ 1) :
    ∃ c_sub : SmoothCurvePiece I₄ (c.curve s₀) (c.curve s₁),
      c_sub.start = 0 ∧ c_sub.finish = 1 ∧
      (∀ r : ℝ, c_sub.curve r = c.curve ((s₁ - s₀) * r + s₀)) ∧
      c_sub.IsFutureCausal T ∧
      c_sub.IsAffineGeodesic D := by
  have hΔ : 0 < s₁ - s₀ := sub_pos.mpr hs₀₁
  rcases hgeo with ⟨α, β, hα, hβ, hgeo_on⟩
  rw [hst] at hα; rw [hfi] at hβ
  let α' : ℝ := (α - s₀) / (s₁ - s₀)
  let β' : ℝ := (β - s₀) / (s₁ - s₀)
  have hα'_neg : α' < 0 := div_neg_of_neg_of_pos (by linarith only [hα, hs₀]) hΔ
  have hβ'_gt1 : 1 < β' := (one_lt_div hΔ).mpr (by linarith only [hβ, hs₁])
  have hmaps_ioo : MapsTo (fun r : ℝ => (s₁ - s₀) * r + s₀) (Set.Ioo α' β') (Set.Ioo α β) := by
    intro r hr
    have h1 : α - s₀ < r * (s₁ - s₀) := (div_lt_iff₀ hΔ).mp hr.1
    have h2 : r * (s₁ - s₀) < β - s₀ := (lt_div_iff₀ hΔ).mp hr.2
    exact ⟨by nlinarith only [h1], by nlinarith only [h2]⟩
  have hgeo_sub : IsGeodesicOn D (c.curve ∘ fun r : ℝ => (s₁ - s₀) * r + s₀) (Set.Ioo α' β') :=
    hgeo_on.affine_comp isOpen_Ioo isOpen_Ioo (s₁ - s₀) s₀ hmaps_ioo
  have hsub_ioo : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo α' β' :=
    fun _ hr => ⟨hα'_neg.trans_le hr.1, hr.2.trans_lt hβ'_gt1⟩
  let c_sub : SmoothCurvePiece I₄ (c.curve s₀) (c.curve s₁) :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := c.curve ∘ fun r : ℝ => (s₁ - s₀) * r + s₀
      start_eq := by dsimp; congr 1; ring
      finish_eq := by dsimp; congr 1; ring
      smooth := fun r hr => hgeo_sub.1.contMDiffAt (isOpen_Ioo.mem_nhds (hsub_ioo hr)) }
  refine ⟨c_sub, rfl, rfl, fun _ => rfl, ?_, ⟨α', β', hα'_neg, hβ'_gt1, hgeo_sub⟩⟩
  intro r hr
  let u_r : ℝ := (s₁ - s₀) * r + s₀
  have hu_icc : u_r ∈ Set.Icc c.start c.finish := by
    rw [hst, hfi]
    exact ⟨by dsimp [u_r]; nlinarith only [hs₀, hΔ, hr.1],
      by dsimp [u_r]; nlinarith only [hs₁, hΔ, hr.2]⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ c.curve u_r :=
    (c.smooth u_r hu_icc).mdifferentiableAt (by simp)
  have hvel := curveVelocity_affine_comp (a := s₁ - s₀) (b := s₀) (t := r) hmd
  obtain ⟨⟨hvv, hTv⟩, hne⟩ := hfc u_r hu_icc
  change g.FutureCausalAt (T.field (c.curve u_r))
      (curveVelocity (I := I₄) (c.curve ∘ fun s : ℝ => (s₁ - s₀) * s + s₀) r) ∧
    curveVelocity (I := I₄) (c.curve ∘ fun s : ℝ => (s₁ - s₀) * s + s₀) r ≠ 0
  rw [hvel]
  refine ⟨⟨?_, ?_⟩, smul_ne_zero hΔ.ne' hne⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]
    have hΔ2 : 0 ≤ (s₁ - s₀) * (s₁ - s₀) := mul_nonneg hΔ.le hΔ.le
    nlinarith only [hvv, hΔ2]
  · simp only [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hΔ.le hTv

end LocalAffineGeodesicAndGluing

/-! ### 4. Maximizing Boundary Chains, Exterior Timelike-Completeness Contradiction, and Open-Future-Set Recentering -/

section ExteriorBoundaryTrapConstruction

/-- Vertical straight-line `ExtCausalPiece4` `s ↦ joinTimeSpatial4 s x` on `[t₁, t₂]` inside
`Metric.ball 0 R_box`, together with the lower bound `(9 / 10) * (t₂ - t₁) ≤ length`. -/
private lemma exists_verticalExtPiece4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    {c : OpenPartialHomeomorph M_ext Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {R_box : ℝ} (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    (x : Vec3) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hin_ball : ∀ s ∈ Set.Icc t₁ t₂, joinTimeSpatial4 s x ∈ Metric.ball (0 : Vec4) R_box) :
    ∃ p : ExtCausalPiece4 g_ext c R_box (joinTimeSpatial4 t₁ x) (joinTimeSpatial4 t₂ x),
      p.start = t₁ ∧ p.finish = t₂ ∧
      (∀ s, p.curve s = joinTimeSpatial4 s x) ∧
      (9 / 10 : ℝ) * (t₂ - t₁) ≤ p.length := by
  let β : ℝ → Vec4 := fun s => joinTimeSpatial4 s x
  have hβ_eq : β = fun s : ℝ => joinTimeSpatial4 0 x + s • basisVec4 0 := by
    funext s
    ext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [β, joinTimeSpatial4, basisVec4_apply]
    · simp [β, joinTimeSpatial4, basisVec4_apply, Fin.succ_ne_zero]
  have hβ_cd : ContDiff ℝ (⊤ : ℕ∞) β := by
    rw [hβ_eq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hβ_hd : ∀ s : ℝ, HasDerivAt β (basisVec4 0) s := by
    intro s
    rw [hβ_eq]
    simpa using ((hasDerivAt_id s).smul_const (basisVec4 0)).const_add (joinTimeSpatial4 0 x)
  have hβ_deriv : ∀ s : ℝ, deriv β s = basisVec4 0 := fun s => (hβ_hd s).deriv
  have h00_le : ∀ s ∈ Set.Icc t₁ t₂,
      cMetricInChart4 g_ext c (β s) 0 0 ≤ (-499 / 500 : ℝ) := by
    intro s hs
    have h := (abs_le.mp (hnear (β s) (hin_ball s hs) 0 0)).2
    dsimp [etaMat4] at h
    linarith only [h]
  let p : ExtCausalPiece4 g_ext c R_box (joinTimeSpatial4 t₁ x) (joinTimeSpatial4 t₂ x) :=
    { start := t₁
      finish := t₂
      ordered := ht
      curve := β
      start_eq := rfl
      finish_eq := rfl
      smooth := fun s _ => hβ_cd.contDiffAt
      in_ball := hin_ball
      dt_pos := fun s _ => by rw [hβ_deriv s]; simp [basisVec4_apply]
      causal := fun s hs => by
        rw [hβ_deriv s]
        have hsum : (∑ a : Fin 4, ∑ b : Fin 4,
            cMetricInChart4 g_ext c (β s) a b * basisVec4 0 a * basisVec4 0 b) =
            cMetricInChart4 g_ext c (β s) 0 0 := by
          simp [basisVec4_apply]
        rw [hsum]
        linarith only [h00_le s hs] }
  refine ⟨p, rfl, rfl, fun _ => rfl, ?_⟩
  have hsp_ge : ∀ s ∈ Set.Icc t₁ t₂, (9 / 10 : ℝ) ≤ p.speed s := by
    intro s hs
    dsimp [ExtCausalPiece4.speed, p]
    rw [hβ_deriv s]
    have hsum : (∑ a : Fin 4, ∑ b : Fin 4,
        cMetricInChart4 g_ext c (β s) a b * basisVec4 0 a * basisVec4 0 b) =
        cMetricInChart4 g_ext c (β s) 0 0 := by
      simp [basisVec4_apply]
    rw [hsum]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    apply Real.sqrt_le_sqrt
    linarith only [h00_le s hs]
  have hi_sp : IntervalIntegrable p.speed volume t₁ t₂ :=
    (p.speed_continuousOn hc hball_tgt).intervalIntegrable_of_Icc ht.le
  calc (9 / 10 : ℝ) * (t₂ - t₁)
      = ∫ _ in t₁..t₂, (9 / 10 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ s in t₁..t₂, p.speed s :=
        intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hi_sp hsp_ge
    _ = p.length := rfl

/-- Finite telescoping additivity for `L_sub k` along an arithmetic progression `τ j = a + j * h`. -/
private lemma eventually_sum_L_sub_grid4
    {t_0 t_star : ℝ} {L_sub : ℕ → ℝ → ℝ → ℝ}
    (hL_add : ∀ a m b : ℝ, t_0 ≤ a → a ≤ m → m ≤ b → b < t_star →
      ∀ᶠ k in atTop, L_sub k a b = L_sub k a m + L_sub k m b)
    {h_step : ℝ} (hh_pos : 0 < h_step) :
    ∀ m : ℕ, t_0 + (m : ℝ) * h_step < t_star →
      ∀ᶠ k in atTop,
        (m = 0 → True) ∧
        (1 ≤ m →
          L_sub k t_0 (t_0 + (m : ℝ) * h_step) =
            ∑ j ∈ Finset.range m,
              L_sub k (t_0 + (j : ℝ) * h_step) (t_0 + ((j + 1 : ℕ) : ℝ) * h_step)) := by
  intro m hm_lt
  induction m with
  | zero =>
    exact Eventually.of_forall fun _ => ⟨fun _ => trivial, fun h => by omega⟩
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine Eventually.of_forall fun k => ⟨fun _ => trivial, fun _ => ?_⟩
      simp
    · have hm_lt' : t_0 + (m : ℝ) * h_step < t_star := by
        push_cast at hm_lt
        linarith only [hm_lt, hh_pos]
      have h1 := ih hm_lt'
      have h2 := hL_add t_0 (t_0 + (m : ℝ) * h_step) (t_0 + ((m + 1 : ℕ) : ℝ) * h_step)
        le_rfl
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hh_pos.le))
        (by push_cast; linarith only [hh_pos])
        hm_lt
      filter_upwards [h1, h2] with k hk1 hk2
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      rw [Finset.sum_range_succ, ← hk1.2 hm_pos, hk2]

/-- Overlapping Whitehead splicing of `γ_lim` on `[t_0, t_star)` into a single future-directed
timelike `maximalGeodesic D hreg u₀` and contradiction with exterior timelike geodesic completeness
whenever `γ_lim '' [t_0, t_star)` avoids `B_int` and has no limit in `M` as `t ↑ t_star`. -/
private lemma exists_hit_in_B_int_of_local_whitehead_limit4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)}
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (hmet : g.toPseudoRiemannianMetric.Compatible D)
    {B_int : Set M}
    (hcomp : ∀ u : TangentBundle I₄ M,
      u.1 ∉ B_int →
      T.FutureTimelikeAt u.1 u.2 →
      (∀ t : ℝ, 0 ≤ t → t ∈ GeodesicFlow.geodesicTimeDomain D hreg u →
        GeodesicFlow.maximalGeodesic D hreg u t ∉ B_int) →
      ∀ t : ℝ, 0 ≤ t → t ∈ GeodesicFlow.geodesicTimeDomain D hreg u)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {R_box : ℝ} (hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ c.target)
    (hnear : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ))
    (q_def : M)
    {t_0 t_star b_pos δ : ℝ}
    (ht_lt : t_0 < t_star) (hb_pos : b_pos ∈ Set.Ioo t_0 t_star) (hδ_pos : 0 < δ)
    {γ_lim : ℝ → M}
    (hγ_src : ∀ t ∈ Set.Ico t_0 t_star,
      γ_lim t ∈ (TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def).source)
    (hγ_ball : ∀ t ∈ Set.Ico t_0 t_star,
      (TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def) (γ_lim t) ∈ Metric.ball (0 : Vec4) R_box)
    (hγ_T : ∀ t ∈ Set.Ico t_0 t_star,
      g_ext.form (ι (γ_lim t)) (mfderiv I₄ I₄ ι (γ_lim t) (T.field (γ_lim t)))
        (AtlasChart.field c (basisVec4 0) (ι (γ_lim t))) < 0)
    (hγ_time : ∀ t ∈ Set.Ico t_0 t_star,
      ((TruthMines.StrongCosmicCensorship.pullbackChart4
        (toSCProperC0_trap hc0) c hc q_def) (γ_lim t)) 0 = t)
    (hno_lim : ∀ q : M, ¬ Tendsto γ_lim (nhdsWithin t_star (Set.Iio t_star)) (nhds q))
    {L_sub : ℕ → ℝ → ℝ → ℝ}
    (hL_add : ∀ a m b : ℝ, t_0 ≤ a → a ≤ m → m ≤ b → b < t_star →
      ∀ᶠ k in atTop, L_sub k a b = L_sub k a m + L_sub k m b)
    (hL_pos : ∀ᶠ k in atTop, (1 / 10 : ℝ) * δ ≤ L_sub k t_0 b_pos)
    (h_loc_geo : ∀ t ∈ Set.Ico t_0 t_star,
      ∃ (R : ConvexNormalRegion D) (η_t : ℝ),
        0 < η_t ∧ t + η_t < t_star ∧
        ∀ a b : ℝ, t_0 ≤ a → a < b → t - η_t < a → b < t + η_t →
          (∀ s ∈ Set.Icc a b, γ_lim s ∈ R.region) ∧
          ∃ c_ab : SmoothCurvePiece I₄ (γ_lim a) (γ_lim b),
            c_ab.start = 0 ∧ c_ab.finish = 1 ∧
            c_ab.IsFutureCausal T ∧ c_ab.IsAffineGeodesic D ∧
            MapsTo c_ab.curve (Set.Icc 0 1) R.region ∧
            Tendsto (fun k => L_sub k a b) atTop (nhds (c_ab.properTime g)) ∧
            StrictMonoOn
              (fun s => ((TruthMines.StrongCosmicCensorship.pullbackChart4
                (toSCProperC0_trap hc0) c hc q_def) (c_ab.curve s)) 0)
              (Set.Icc 0 1) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1,
              c_ab.curve s =
                γ_lim (((TruthMines.StrongCosmicCensorship.pullbackChart4
                  (toSCProperC0_trap hc0) c hc q_def) (c_ab.curve s)) 0)) ∧
            c_ab.curve '' Set.Icc 0 1 = γ_lim '' Set.Icc a b) :
    ∃ t_hit ∈ Set.Ico t_0 t_star, γ_lim t_hit ∈ B_int := by
  classical
  by_contra hno_hit
  push Not at hno_hit
  let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
    (toSCProperC0_trap hc0) c hc q_def
  -- 1. Fix an initial Whitehead region `(R₀, η₀)` at `t_0` and base initial tangent vector `u₀`
  obtain ⟨R₀, η₀, hη₀_pos, hη₀_lt, hR₀_spec⟩ := h_loc_geo t_0 ⟨le_rfl, ht_lt⟩
  let b₀ : ℝ := t_0 + η₀ / 2
  have hb₀_gt : t_0 < b₀ := by dsimp [b₀]; linarith only [hη₀_pos]
  have hb₀_lt_η : b₀ < t_0 + η₀ := by dsimp [b₀]; linarith only [hη₀_pos]
  have hb₀_lt_star : b₀ < t_star := hb₀_lt_η.trans hη₀_lt
  obtain ⟨hγ_R₀, c_init, hci_st, hci_fi, hci_fc, hci_geo, hci_maps, _, hci_strict, hci_param,
      hci_img⟩ :=
    hR₀_spec t_0 b₀ le_rfl hb₀_gt (by linarith only [hη₀_pos]) hb₀_lt_η
  let u₀ : TangentBundle I₄ M := tangentLift (E := Vec4) c_init.curve 0
  have hu₀_base : u₀.1 = γ_lim t_0 := by
    change c_init.curve 0 = γ_lim t_0
    rw [← hci_st, c_init.start_eq]
  have hu₀_fc : g.FutureCausalAt (T.field u₀.1) u₀.2 ∧ u₀.2 ≠ 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc c_init.start c_init.finish := by
      rw [hci_st, hci_fi]; exact ⟨le_rfl, zero_le_one⟩
    exact hci_fc 0 h0_mem
  let γ_max : ℝ → M := GeodesicFlow.maximalGeodesic D hreg u₀
  let J_max : Set ℝ := GeodesicFlow.geodesicTimeDomain D hreg u₀
  have hJ_open : IsOpen J_max := GeodesicFlow.geodesicTimeDomain_open D hreg u₀
  have hJ_ord : J_max.OrdConnected := GeodesicFlow.geodesicTimeDomain_interval D hreg u₀
  have h0_J : (0 : ℝ) ∈ J_max := GeodesicFlow.geodesicTimeDomain_zero D hreg u₀
  -- `γ_max` agrees with `c_init.curve` on `[0, 1]`
  have hinit_max : Set.Icc (0 : ℝ) 1 ⊆ J_max ∧ Set.EqOn γ_max c_init.curve (Set.Icc 0 1) := by
    rcases hci_geo with ⟨α_i, β_i, hα_i, hβ_i, hgeo_i⟩
    rw [hci_st] at hα_i; rw [hci_fi] at hβ_i
    have h0_ioo : (0 : ℝ) ∈ Set.Ioo α_i β_i := ⟨hα_i, zero_lt_one.trans hβ_i⟩
    obtain ⟨hdom, heq⟩ := GeodesicFlow.maximalGeodesic_maximal D hreg u₀
      isOpen_Ioo Set.ordConnected_Ioo h0_ioo hgeo_i rfl
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo α_i β_i :=
      fun _ hs => ⟨hα_i.trans_le hs.1, hs.2.trans_lt hβ_i⟩
    exact ⟨hsub.trans hdom, heq.mono hsub⟩
  -- 2. Uniform-grid splicing lemma: for EVERY `b ∈ (t_0, t_star)`, `γ_max` reaches `γ_lim b` at
  --    some `S_b > 0` with `[0, S_b] ⊆ J_max`, `γ_max '' [0, S_b] = γ_lim '' [t_0, b]`, and if
  --    `b = b_pos`, at least one grid piece has positive proper time so `g(u₀.2, u₀.2) < 0`!
  have h_splice_all : ∀ b ∈ Set.Ioo t_0 t_star,
      ∃ (N : ℕ) (S_b : ℝ),
        1 ≤ N ∧ 0 < S_b ∧
        Set.Icc 0 S_b ⊆ J_max ∧
        γ_max S_b = γ_lim b ∧
        γ_max '' Set.Icc 0 S_b = γ_lim '' Set.Icc t_0 b ∧
        (∀ j < N, ∃ (S_l S_r : ℝ)
            (c_j : SmoothCurvePiece I₄
              (γ_lim (t_0 + (j : ℝ) * ((b - t_0) / (N : ℝ))))
              (γ_lim (t_0 + ((j + 1 : ℕ) : ℝ) * ((b - t_0) / (N : ℝ))))),
          0 ≤ S_l ∧ S_l < S_r ∧ S_r ≤ S_b ∧
          c_j.start = 0 ∧ c_j.finish = 1 ∧
          c_j.IsFutureCausal T ∧ c_j.IsAffineGeodesic D ∧
          Tendsto (fun k => L_sub k
            (t_0 + (j : ℝ) * ((b - t_0) / (N : ℝ)))
            (t_0 + ((j + 1 : ℕ) : ℝ) * ((b - t_0) / (N : ℝ))))
            atTop (nhds (c_j.properTime g)) ∧
          ∀ r ∈ Set.Icc (0 : ℝ) 1, γ_max (S_l + r * (S_r - S_l)) = c_j.curve r) := by
    intro b hb
    -- Total Whitehead selector on `ℝ` (defaulting to `R₀, 1` outside `[t_0, t_star)`)
    let R_fn : ℝ → ConvexNormalRegion D := fun t =>
      if ht : t ∈ Set.Ico t_0 t_star then Classical.choose (h_loc_geo t ht) else R₀
    let η_fn : ℝ → ℝ := fun t =>
      if ht : t ∈ Set.Ico t_0 t_star then
        Classical.choose (Classical.choose_spec (h_loc_geo t ht))
      else 1
    have hη_fn_pos : ∀ x ∈ Set.Icc t_0 b, 0 < η_fn x := by
      intro x hx
      have hico : x ∈ Set.Ico t_0 t_star := ⟨hx.1, hx.2.trans_lt hb.2⟩
      dsimp [η_fn]; simp only [hico, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (h_loc_geo x hico))).1
    obtain ⟨F_cov, hF_sub, hF_cov⟩ := (isCompact_Icc (a := t_0) (b := b)).elim_nhds_subcover
      (fun x => Metric.ball x (η_fn x / 2))
      (fun x hx => Metric.ball_mem_nhds x (half_pos (hη_fn_pos x hx)))
    have hF_ne : F_cov.Nonempty := by
      have hm := hF_cov (⟨le_rfl, hb.1.le⟩ : t_0 ∈ Set.Icc t_0 b)
      simp only [Set.mem_iUnion] at hm
      rcases hm with ⟨x, hx_F, _⟩
      exact ⟨x, hx_F⟩
    have h_small_interval :
        ∃ ρ_min > 0, ∀ α β : ℝ, t_0 ≤ α → α < β → β ≤ b → β - α < ρ_min →
          ∃ R_loc : ConvexNormalRegion D,
            (∀ s ∈ Set.Icc α β, γ_lim s ∈ R_loc.region) ∧
            ∃ c_ab : SmoothCurvePiece I₄ (γ_lim α) (γ_lim β),
              c_ab.start = 0 ∧ c_ab.finish = 1 ∧
              c_ab.IsFutureCausal T ∧ c_ab.IsAffineGeodesic D ∧
              MapsTo c_ab.curve (Set.Icc 0 1) R_loc.region ∧
              Tendsto (fun k => L_sub k α β) atTop (nhds (c_ab.properTime g)) ∧
              StrictMonoOn (fun s => (cp (c_ab.curve s)) 0) (Set.Icc 0 1) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, c_ab.curve s = γ_lim ((cp (c_ab.curve s)) 0)) ∧
              c_ab.curve '' Set.Icc 0 1 = γ_lim '' Set.Icc α β := by
      let ρ_min : ℝ := F_cov.inf' hF_ne (fun x => η_fn x / 2)
      have hρ_pos : 0 < ρ_min := by
        rw [Finset.lt_inf'_iff]
        intro x hx
        exact half_pos (hη_fn_pos x (hF_sub x hx))
      refine ⟨ρ_min, hρ_pos, fun α β hα_lo hαβ hβ_hi hwidth => ?_⟩
      have hα_mem := hF_cov ⟨hα_lo, hαβ.le.trans hβ_hi⟩
      simp only [Set.mem_iUnion] at hα_mem
      rcases hα_mem with ⟨x, hx_F, hα_ball⟩
      have hx_icc : x ∈ Set.Icc t_0 b := hF_sub x hx_F
      have hx_ico : x ∈ Set.Ico t_0 t_star := ⟨hx_icc.1, hx_icc.2.trans_lt hb.2⟩
      have hρ_le : ρ_min ≤ η_fn x / 2 := Finset.inf'_le (fun z => η_fn z / 2) hx_F
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα_ball
      have h1 : x - η_fn x < α := by
        have hpos := hη_fn_pos x hx_icc
        linarith only [hα_ball.1, hpos]
      have h2 : β < x + η_fn x := by
        linarith only [hα_ball.2, hwidth, hρ_le]
      have hspec := Classical.choose_spec (Classical.choose_spec (h_loc_geo x hx_ico))
      have hη_eq : η_fn x = Classical.choose (Classical.choose_spec (h_loc_geo x hx_ico)) := by
        dsimp [η_fn]; simp only [hx_ico, ↓reduceDIte]
      have hR_eq : R_fn x = Classical.choose (h_loc_geo x hx_ico) := by
        dsimp [R_fn]; simp only [hx_ico, ↓reduceDIte]
      rw [hη_eq] at h1 h2
      refine ⟨R_fn x, ?_⟩
      rw [hR_eq]
      exact hspec.2.2 α β hα_lo hαβ h1 h2
    obtain ⟨ρ_min, hρ_pos, h_loc_width⟩ := h_small_interval
    -- Pick `N ≥ 1` so `2 * ((b - t_0) / N) < ρ_min` and `(b - t_0) / N < b₀ - t_0`
    have hΔb_pos : 0 < b - t_0 := sub_pos.mpr hb.1
    have hΔb₀_pos : 0 < b₀ - t_0 := sub_pos.mpr hb₀_gt
    obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt
      (max (2 * (b - t_0) / ρ_min) ((b - t_0) / (b₀ - t_0)))
    let N : ℕ := M_nat + 1
    have hN_ge1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hM_lt_N : (M_nat : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
    let h_step : ℝ := (b - t_0) / (N : ℝ)
    have hh_pos : 0 < h_step := div_pos hΔb_pos hN_pos
    have h2h_lt_ρ : 2 * h_step < ρ_min := by
      have h1 : 2 * (b - t_0) / ρ_min < (N : ℝ) :=
        lt_trans (lt_of_le_of_lt (le_max_left _ _) hM_nat) hM_lt_N
      have h2 := (div_lt_iff₀ hρ_pos).mp h1
      dsimp [h_step]
      rw [show 2 * ((b - t_0) / (N : ℝ)) = (2 * (b - t_0)) / (N : ℝ) by ring,
        div_lt_iff₀ hN_pos]
      nlinarith only [h2]
    have hh_lt_b₀ : h_step < b₀ - t_0 := by
      have h1 : (b - t_0) / (b₀ - t_0) < (N : ℝ) :=
        lt_trans (lt_of_le_of_lt (le_max_right _ _) hM_nat) hM_lt_N
      have h2 := (div_lt_iff₀ hΔb₀_pos).mp h1
      dsimp [h_step]
      exact (div_lt_iff₀ hN_pos).mpr (by nlinarith only [h2])
    let τ : ℕ → ℝ := fun j => t_0 + (j : ℝ) * h_step
    have hτ_0 : τ 0 = t_0 := by simp [τ]
    have hτ_N : τ N = b := by
      dsimp [τ, h_step]; field_simp [hN_pos.ne']; ring
    have hτ_lt : ∀ j : ℕ, τ j < τ (j + 1) := by
      intro j; dsimp [τ]; push_cast; linarith only [hh_pos]
    have hτ_mono : ∀ {i j : ℕ}, i ≤ j → τ i ≤ τ j := by
      intro i j hij
      dsimp [τ]
      have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      nlinarith only [this, hh_pos]
    -- Pre-select unit-interval affine geodesic `c_step j` on `[τ j, τ (j + 1)]` for each `j < N`
    have h_step_exists : ∀ j : ℕ, (hj : j < N) →
        ∃ c_j : SmoothCurvePiece I₄ (γ_lim (τ j)) (γ_lim (τ (j + 1))),
          c_j.start = 0 ∧ c_j.finish = 1 ∧
          c_j.IsFutureCausal T ∧ c_j.IsAffineGeodesic D ∧
          Tendsto (fun k => L_sub k (τ j) (τ (j + 1))) atTop (nhds (c_j.properTime g)) ∧
          StrictMonoOn (fun s => (cp (c_j.curve s)) 0) (Set.Icc 0 1) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, c_j.curve s = γ_lim ((cp (c_j.curve s)) 0)) ∧
          c_j.curve '' Set.Icc 0 1 = γ_lim '' Set.Icc (τ j) (τ (j + 1)) := by
      intro j hj
      have hj1_le : j + 1 ≤ N := Nat.succ_le_of_lt hj
      have hlo : t_0 ≤ τ j := by rw [← hτ_0]; exact hτ_mono (Nat.zero_le j)
      have hhi : τ (j + 1) ≤ b := by rw [← hτ_N]; exact hτ_mono hj1_le
      have hw : τ (j + 1) - τ j < ρ_min := by
        have hdiff : τ (j + 1) - τ j = h_step := by dsimp [τ]; push_cast; ring
        rw [hdiff]; linarith only [h2h_lt_ρ, hh_pos]
      obtain ⟨_, _, c_j, h1, h2, h3, h4, _, h6, h7, h8, h9⟩ :=
        h_loc_width (τ j) (τ (j + 1)) hlo (hτ_lt j) hhi hw
      exact ⟨c_j, h1, h2, h3, h4, h6, h7, h8, h9⟩
    let c_step : (j : ℕ) → (hj : j < N) → SmoothCurvePiece I₄ (γ_lim (τ j)) (γ_lim (τ (j + 1))) :=
      fun j hj => Classical.choose (h_step_exists j hj)
    have hc_step_spec : ∀ (j : ℕ) (hj : j < N),
        (c_step j hj).start = 0 ∧ (c_step j hj).finish = 1 ∧
        (c_step j hj).IsFutureCausal T ∧ (c_step j hj).IsAffineGeodesic D ∧
        Tendsto (fun k => L_sub k (τ j) (τ (j + 1))) atTop (nhds ((c_step j hj).properTime g)) ∧
        StrictMonoOn (fun s => (cp ((c_step j hj).curve s)) 0) (Set.Icc 0 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (c_step j hj).curve s = γ_lim ((cp ((c_step j hj).curve s)) 0)) ∧
        (c_step j hj).curve '' Set.Icc 0 1 = γ_lim '' Set.Icc (τ j) (τ (j + 1)) :=
      fun j hj => Classical.choose_spec (h_step_exists j hj)
    -- Inductive splicing of `c_step 0, ..., c_step (m - 1)` into `γ_max` for `1 ≤ m ≤ N`
    have h_ind : ∀ (m : ℕ), 1 ≤ m → (hmN : m ≤ N) →
        ∃ S_end : ℝ, 0 < S_end ∧
          Set.Icc 0 S_end ⊆ J_max ∧
          γ_max S_end = γ_lim (τ m) ∧
          γ_max '' Set.Icc 0 S_end = γ_lim '' Set.Icc t_0 (τ m) ∧
          (∀ j : ℕ, (hj : j < m) →
            ∃ S_l S_r : ℝ,
              0 ≤ S_l ∧ S_l < S_r ∧ S_r ≤ S_end ∧
              (j + 1 = m → S_r = S_end) ∧
              ∀ r ∈ Set.Icc (0 : ℝ) 1,
                γ_max (S_l + r * (S_r - S_l)) = (c_step j (lt_of_lt_of_le hj hmN)).curve r) := by
      intro m hm1 hmN
      induction m with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · -- Base case `m = 0` (`m + 1 = 1`): `[t_0, τ 1] ⊂ [t_0, b₀] ⊆ R₀.region`
          have h0_lt_N : 0 < N := hmN
          have hτ1_lt_b₀ : τ 1 < b₀ := by dsimp [τ]; push_cast; linarith only [hh_lt_b₀]
          have hτ1_in_img : γ_lim (τ 1) ∈ c_init.curve '' Set.Icc 0 1 := by
            rw [hci_img]
            exact ⟨τ 1, ⟨(by rw [← hτ_0]; exact (hτ_lt 0).le), hτ1_lt_b₀.le⟩, rfl⟩
          rcases hτ1_in_img with ⟨s₁, hs₁_icc, hs₁_eq⟩
          have hs₁_pos : 0 < s₁ := by
            rcases hs₁_icc.1.eq_or_lt with heq | hlt
            · exfalso
              rw [← heq, ← hci_st, c_init.start_eq] at hs₁_eq
              have htime := congrArg (fun q => (cp q) 0) hs₁_eq
              rw [hγ_time t_0 ⟨le_rfl, ht_lt⟩,
                hγ_time (τ 1) ⟨(by rw [← hτ_0]; exact (hτ_lt 0).le), hτ1_lt_b₀.trans hb₀_lt_star⟩]
                at htime
              have hgt : t_0 < τ 1 := by rw [← hτ_0]; exact hτ_lt 0
              exact hgt.ne htime
            · exact hlt
          -- Reparameterize `c_init` onto `[0, s₁]` and compare with `c_step 0` in `R₀` via Whitehead uniqueness
          obtain ⟨c_sub, hcs_st, hcs_fi, hcs_curve, _, hcs_geo⟩ :=
            affinePieceSubinterval4 c_init hci_st hci_fi hci_fc hci_geo le_rfl hs₁_pos hs₁_icc.2
          obtain ⟨hc0_st, hc0_fi, _, hc0_geo, _, _, _, hc0_img⟩ := hc_step_spec 0 h0_lt_N
          rcases hcs_geo with ⟨α_a, β_a, hα_a, hβ_a, hgeo_a⟩
          rw [hcs_st] at hα_a; rw [hcs_fi] at hβ_a
          rcases hc0_geo with ⟨α_b, β_b, hα_b, hβ_b, hgeo_b⟩
          rw [hc0_st] at hα_b; rw [hc0_fi] at hβ_b
          have hmaps_a : MapsTo c_sub.curve (Set.Icc 0 1) R₀.region := by
            intro r hr
            rw [hcs_curve r]
            apply hci_maps
            exact ⟨by nlinarith only [hs₁_pos, hr.1], by nlinarith only [hs₁_icc.2, hs₁_pos, hr.2]⟩
          have hmaps_b : MapsTo (c_step 0 h0_lt_N).curve (Set.Icc 0 1) R₀.region := by
            intro r hr
            have hmem : (c_step 0 h0_lt_N).curve r ∈ (c_step 0 h0_lt_N).curve '' Set.Icc 0 1 :=
              ⟨r, hr, rfl⟩
            rw [hc0_img] at hmem
            rcases hmem with ⟨t_r, ht_r, htr_eq⟩
            rw [← htr_eq]
            have ht_lo : t_0 ≤ t_r := by have h0 := ht_r.1; rwa [hτ_0] at h0
            exact hγ_R₀ t_r ⟨ht_lo, ht_r.2.trans hτ1_lt_b₀.le⟩
          have heq_unit := whitehead_unique_unit_geodesic4 R₀
            (hγ_R₀ t_0 ⟨le_rfl, hb₀_gt.le⟩)
            (hγ_R₀ (τ 1) ⟨by rw [← hτ_0]; exact (hτ_lt 0).le, hτ1_lt_b₀.le⟩)
            hα_a hβ_a hα_b hβ_b hgeo_a hgeo_b
            (by rw [hcs_curve 0, mul_zero, add_zero, ← hci_st]; exact c_init.start_eq)
            (by rw [hcs_curve 1, mul_one, sub_zero, add_zero]; exact hs₁_eq)
            (by rw [← hc0_st, (c_step 0 h0_lt_N).start_eq, hτ_0])
            (by rw [← hc0_fi, (c_step 0 h0_lt_N).finish_eq])
            hmaps_a hmaps_b
          have hS1_sub : Set.Icc 0 s₁ ⊆ Set.Icc (0 : ℝ) 1 :=
            fun _ hr => ⟨hr.1, hr.2.trans hs₁_icc.2⟩
          have hγ_on_0_s1 : ∀ r ∈ Set.Icc (0 : ℝ) 1,
              γ_max (0 + r * (s₁ - 0)) = (c_step 0 h0_lt_N).curve r := by
            intro r hr
            have hsr_mem : r * s₁ ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hr.1 hs₁_pos.le,
                (mul_le_of_le_one_left hs₁_pos.le hr.2).trans hs₁_icc.2⟩
            calc γ_max (0 + r * (s₁ - 0))
                = γ_max (r * s₁) := by ring_nf
              _ = c_init.curve (r * s₁) := hinit_max.2 hsr_mem
              _ = c_sub.curve r := by rw [hcs_curve r]; congr 1; ring
              _ = (c_step 0 h0_lt_N).curve r := heq_unit hr
          have himg_s1 : γ_max '' Set.Icc 0 s₁ = γ_lim '' Set.Icc t_0 (τ 1) := by
            rw [← hτ_0, ← hc0_img]
            refine Set.Subset.antisymm ?_ ?_
            · rintro _ ⟨σ, hσ, rfl⟩
              refine ⟨σ / s₁, ⟨div_nonneg hσ.1 hs₁_pos.le, (div_le_one hs₁_pos).mpr hσ.2⟩, ?_⟩
              have h1 := hγ_on_0_s1 (σ / s₁)
                ⟨div_nonneg hσ.1 hs₁_pos.le, (div_le_one hs₁_pos).mpr hσ.2⟩
              have h2 : 0 + σ / s₁ * (s₁ - 0) = σ := by field_simp [hs₁_pos.ne']; ring
              rw [h2] at h1
              exact h1.symm
            · rintro _ ⟨r, hr, rfl⟩
              refine ⟨r * s₁, ⟨mul_nonneg hr.1 hs₁_pos.le, mul_le_of_le_one_left hs₁_pos.le hr.2⟩, ?_⟩
              have h1 := hγ_on_0_s1 r hr
              simpa using h1
          refine ⟨s₁, hs₁_pos, hS1_sub.trans hinit_max.1, ?_, himg_s1, ?_⟩
          · rw [hinit_max.2 hs₁_icc, hs₁_eq]
          · intro j hj
            have hj0 : j = 0 := by omega
            subst hj0
            exact ⟨0, s₁, le_rfl, hs₁_pos, le_rfl, fun _ => rfl, hγ_on_0_s1⟩
        · -- Inductive step `m ≥ 1` (`m + 1 ≤ N`): glue `[τ (m - 1), τ m]` and `[τ m, τ (m + 1)]`
          -- inside one length-2 Whitehead block `[τ (m - 1), τ (m + 1)]` of width `2 * h_step < ρ_min`!
          have hm_le_N : m ≤ N := Nat.le_of_succ_le hmN
          obtain ⟨S_m, hSm_pos, hSm_J, hγ_Sm, himg_Sm, hpieces_m⟩ := ih hm_pos hm_le_N
          let j_prev : ℕ := m - 1
          have hj_prev_succ : j_prev + 1 = m := Nat.sub_add_cancel hm_pos
          have hj_prev_lt_m : j_prev < m := by omega
          have hj_prev_lt_N : j_prev < N := lt_of_lt_of_le hj_prev_lt_m hm_le_N
          have hm_lt_N : m < N := hmN
          obtain ⟨S_prev, S_curr_m, hSp_nn, hSp_lt, _, hSc_eq, hγ_prev⟩ :=
            hpieces_m j_prev hj_prev_lt_m
          have hSc_Sm : S_curr_m = S_m := hSc_eq hj_prev_succ
          subst S_curr_m
          -- Length-2 block `[τ j_prev, τ (m + 1)]` has width `2 * h_step < ρ_min`
          have hblk_lo : t_0 ≤ τ j_prev := by rw [← hτ_0]; exact hτ_mono (Nat.zero_le _)
          have hblk_lt : τ j_prev < τ (m + 1) :=
            lt_trans (by rw [← hj_prev_succ]; exact hτ_lt j_prev) (hτ_lt m)
          have hblk_hi : τ (m + 1) ≤ b := by rw [← hτ_N]; exact hτ_mono hmN
          have hblk_w : τ (m + 1) - τ j_prev < ρ_min := by
            have hdiff : τ (m + 1) - τ j_prev = 2 * h_step := by
              have h1 : (m : ℝ) = (j_prev : ℝ) + 1 := by exact_mod_cast hj_prev_succ.symm
              dsimp [τ]; push_cast; rw [h1]; ring
            rw [hdiff]; exact h2h_lt_ρ
          obtain ⟨R_blk, hγ_Rblk, c_blk, hcb_st, hcb_fi, hcb_fc, hcb_geo, hcb_maps, _,
              hcb_strict, _, hcb_img⟩ :=
            h_loc_width (τ j_prev) (τ (m + 1)) hblk_lo hblk_lt hblk_hi hblk_w
          -- Find `s_mid ∈ (0, 1)` with `c_blk.curve s_mid = γ_lim (τ m)`
          have hτm_in_blk : γ_lim (τ m) ∈ c_blk.curve '' Set.Icc 0 1 := by
            rw [hcb_img]
            exact ⟨τ m, ⟨(by rw [← hj_prev_succ]; exact (hτ_lt j_prev).le), (hτ_lt m).le⟩, rfl⟩
          rcases hτm_in_blk with ⟨s_mid, hsmid_icc, hsmid_eq⟩
          have hτm_ico : τ m ∈ Set.Ico t_0 t_star :=
            ⟨by rw [← hτ_0]; exact hτ_mono (Nat.zero_le m),
              (hτ_lt m).trans (hblk_hi.trans_lt hb.2)⟩
          have hτjp_ico : τ j_prev ∈ Set.Ico t_0 t_star :=
            ⟨hblk_lo, hblk_lt.trans (hblk_hi.trans_lt hb.2)⟩
          have hτm1_ico : τ (m + 1) ∈ Set.Ico t_0 t_star :=
            ⟨by rw [← hτ_0]; exact hτ_mono (Nat.zero_le _), hblk_hi.trans_lt hb.2⟩
          have hsmid_ioo : s_mid ∈ Set.Ioo (0 : ℝ) 1 := by
            refine ⟨?_, ?_⟩
            · rcases hsmid_icc.1.eq_or_lt with heq | hlt
              · exfalso
                rw [← heq, ← hcb_st, c_blk.start_eq] at hsmid_eq
                have ht := congrArg (fun q => (cp q) 0) hsmid_eq
                rw [hγ_time _ hτjp_ico, hγ_time _ hτm_ico] at ht
                have hlt' : τ j_prev < τ m := by rw [← hj_prev_succ]; exact hτ_lt j_prev
                exact hlt'.ne ht
              · exact hlt
            · rcases hsmid_icc.2.eq_or_lt with rfl | hlt
              · exfalso
                rw [← hcb_fi, c_blk.finish_eq] at hsmid_eq
                have ht := congrArg (fun q => (cp q) 0) hsmid_eq
                rw [hγ_time _ hτm1_ico, hγ_time _ hτm_ico] at ht
                exact (hτ_lt m).ne' ht
              · exact hlt
          -- Left half of `c_blk` on `[0, s_mid]` equals `c_step j_prev` by Whitehead uniqueness
          obtain ⟨c_left, hcl_st, hcl_fi, hcl_curve, _, hcl_geo⟩ :=
            affinePieceSubinterval4 c_blk hcb_st hcb_fi hcb_fc hcb_geo
              le_rfl hsmid_ioo.1 hsmid_ioo.2.le
          obtain ⟨hcp_st, hcp_fi, _, hcp_geo, _, _, _, hcp_img⟩ :=
            hc_step_spec j_prev hj_prev_lt_N
          have heq_left : Set.EqOn c_left.curve (c_step j_prev hj_prev_lt_N).curve (Set.Icc 0 1) := by
            rcases hcl_geo with ⟨α_1, β_1, hα_1, hβ_1, hgeo_1⟩
            rw [hcl_st] at hα_1; rw [hcl_fi] at hβ_1
            rcases hcp_geo with ⟨α_2, β_2, hα_2, hβ_2, hgeo_2⟩
            rw [hcp_st] at hα_2; rw [hcp_fi] at hβ_2
            refine whitehead_unique_unit_geodesic4 R_blk
              (hγ_Rblk (τ j_prev) ⟨le_rfl, hblk_lt.le⟩)
              (hγ_Rblk (τ m) ⟨(by rw [← hj_prev_succ]; exact (hτ_lt j_prev).le), (hτ_lt m).le⟩)
              hα_1 hβ_1 hα_2 hβ_2 hgeo_1 hgeo_2
              (by rw [hcl_curve 0, mul_zero, add_zero, ← hcb_st]; exact c_blk.start_eq)
              (by rw [hcl_curve 1, mul_one, sub_zero, add_zero]; exact hsmid_eq)
              (by rw [← hcp_st, (c_step j_prev hj_prev_lt_N).start_eq])
              (by
                rw [← hcp_fi]
                exact (c_step j_prev hj_prev_lt_N).finish_eq.trans (by rw [hj_prev_succ]))
              (fun r hr => by
                rw [hcl_curve r]; apply hcb_maps
                exact ⟨by nlinarith only [hsmid_ioo.1, hr.1],
                  by nlinarith only [hsmid_ioo.2, hsmid_ioo.1, hr.2]⟩)
              (fun r hr => by
                have hm_in : (c_step j_prev hj_prev_lt_N).curve r ∈
                    (c_step j_prev hj_prev_lt_N).curve '' Set.Icc 0 1 := ⟨r, hr, rfl⟩
                rw [hcp_img] at hm_in
                rcases hm_in with ⟨t_r, ht_r, htr_eq⟩
                rw [hj_prev_succ] at ht_r
                rw [← htr_eq]
                exact hγ_Rblk t_r ⟨ht_r.1, ht_r.2.trans (hτ_lt m).le⟩)
          -- Right half of `c_blk` on `[s_mid, 1]` equals `c_step m` by Whitehead uniqueness
          obtain ⟨c_right, hcr_st, hcr_fi, hcr_curve, _, hcr_geo⟩ :=
            affinePieceSubinterval4 c_blk hcb_st hcb_fi hcb_fc hcb_geo
              hsmid_ioo.1.le hsmid_ioo.2 le_rfl
          obtain ⟨hcm_st, hcm_fi, _, hcm_geo, _, _, _, hcm_img⟩ :=
            hc_step_spec m hm_lt_N
          have heq_right : Set.EqOn c_right.curve (c_step m hm_lt_N).curve (Set.Icc 0 1) := by
            rcases hcr_geo with ⟨α_1, β_1, hα_1, hβ_1, hgeo_1⟩
            rw [hcr_st] at hα_1; rw [hcr_fi] at hβ_1
            rcases hcm_geo with ⟨α_2, β_2, hα_2, hβ_2, hgeo_2⟩
            rw [hcm_st] at hα_2; rw [hcm_fi] at hβ_2
            refine whitehead_unique_unit_geodesic4 R_blk
              (hγ_Rblk (τ m) ⟨(by rw [← hj_prev_succ]; exact (hτ_lt j_prev).le), (hτ_lt m).le⟩)
              (hγ_Rblk (τ (m + 1)) ⟨hblk_lt.le, le_rfl⟩)
              hα_1 hβ_1 hα_2 hβ_2 hgeo_1 hgeo_2
              (by rw [hcr_curve 0]; simpa using hsmid_eq)
              (by rw [hcr_curve 1, mul_one, sub_add_cancel, ← hcb_fi]; exact c_blk.finish_eq)
              (by rw [← hcm_st, (c_step m hm_lt_N).start_eq])
              (by rw [← hcm_fi, (c_step m hm_lt_N).finish_eq])
              (fun r hr => by
                rw [hcr_curve r]; apply hcb_maps
                exact ⟨by nlinarith only [hsmid_ioo.1, hsmid_ioo.2, hr.1],
                  by nlinarith only [hsmid_ioo.2, hr.2]⟩)
              (fun r hr => by
                have hm_in : (c_step m hm_lt_N).curve r ∈
                    (c_step m hm_lt_N).curve '' Set.Icc 0 1 := ⟨r, hr, rfl⟩
                rw [hcm_img] at hm_in
                rcases hm_in with ⟨t_r, ht_r, htr_eq⟩
                rw [← htr_eq]
                have hjp_le : τ j_prev ≤ t_r :=
                  le_trans (by rw [← hj_prev_succ]; exact (hτ_lt j_prev).le) ht_r.1
                exact hγ_Rblk t_r ⟨hjp_le, ht_r.2⟩)
          -- Rescale `c_blk` to match `γ_max` on `[S_prev, S_m]`
          have hΔS_pos : 0 < S_m - S_prev := sub_pos.mpr hSp_lt
          let κ : ℝ := s_mid / (S_m - S_prev)
          have hκ_pos : 0 < κ := div_pos hsmid_ioo.1 hΔS_pos
          let S_next : ℝ := S_prev + 1 / κ
          have hSm_lt_Snext : S_m < S_next := by
            have h1 : S_next - S_m = (1 - s_mid) * (S_m - S_prev) / s_mid := by
              dsimp [S_next, κ]; field_simp [hsmid_ioo.1.ne', hΔS_pos.ne']; ring
            have h2 : 0 < (1 - s_mid) * (S_m - S_prev) / s_mid :=
              div_pos (mul_pos (sub_pos.mpr hsmid_ioo.2) hΔS_pos) hsmid_ioo.1
            linarith only [h1, h2]
          rcases hcb_geo with ⟨α_cb, β_cb, hα_cb, hβ_cb, hgeo_cb⟩
          rw [hcb_st] at hα_cb; rw [hcb_fi] at hβ_cb
          let α₂ : ℝ := S_prev + α_cb / κ
          let β₂ : ℝ := S_prev + β_cb / κ
          have hα₂_lt_Sp : α₂ < S_prev := by
            dsimp [α₂]; linarith only [div_neg_of_neg_of_pos hα_cb hκ_pos]
          have hSnext_lt_β₂ : S_next < β₂ := by
            dsimp [S_next, β₂]
            linarith only [div_lt_div_of_pos_right hβ_cb hκ_pos]
          let η_blk : ℝ → M := c_blk.curve ∘ fun σ : ℝ => κ * σ + (-κ * S_prev)
          have hgeo_η : IsGeodesicOn D η_blk (Set.Ioo α₂ β₂) := by
            refine hgeo_cb.affine_comp isOpen_Ioo isOpen_Ioo κ (-κ * S_prev) fun σ hσ => ?_
            have h1 : α_cb < κ * (σ - S_prev) := by
              have h' : α_cb / κ < σ - S_prev := by dsimp [α₂] at hσ; linarith only [hσ.1]
              have hm := (div_lt_iff₀ hκ_pos).mp h'
              nlinarith only [hm]
            have h2 : κ * (σ - S_prev) < β_cb := by
              have h' : σ - S_prev < β_cb / κ := by dsimp [β₂] at hσ; linarith only [hσ.2]
              have hm := (lt_div_iff₀ hκ_pos).mp h'
              nlinarith only [hm]
            exact ⟨by linarith only [h1], by linarith only [h2]⟩
          -- `γ_max` and `η_blk` agree on `[S_prev, S_m]`, hence on `[a_ov, S_m]` (`a_ov = (S_prev + S_m) / 2 > 0`)
          let a_ov : ℝ := (S_prev + S_m) / 2
          have ha_ov_pos : 0 < a_ov := by dsimp [a_ov]; linarith only [hSp_nn, hSm_pos]
          have ha_ov_ge_Sp : S_prev ≤ a_ov := by dsimp [a_ov]; linarith only [hSp_lt]
          have ha_ov_lt_Sm : a_ov < S_m := by dsimp [a_ov]; linarith only [hSp_lt]
          have heq_ov : Set.EqOn γ_max η_blk (Set.Icc a_ov S_m) := by
            intro σ hσ
            let r : ℝ := (σ - S_prev) / (S_m - S_prev)
            have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := by
              refine ⟨div_nonneg (by linarith only [ha_ov_ge_Sp, hσ.1]) hΔS_pos.le,
                (div_le_one hΔS_pos).mpr (by linarith only [hσ.2])⟩
            have hσ_eq : S_prev + r * (S_m - S_prev) = σ := by
              dsimp [r]; field_simp [hΔS_pos.ne']; ring
            calc γ_max σ
                = γ_max (S_prev + r * (S_m - S_prev)) := by rw [hσ_eq]
              _ = (c_step j_prev hj_prev_lt_N).curve r := hγ_prev r hr_icc
              _ = c_left.curve r := (heq_left hr_icc).symm
              _ = c_blk.curve ((s_mid - 0) * r + 0) := hcl_curve r
              _ = η_blk σ := by
                  dsimp [η_blk, κ, r]
                  congr 1
                  field_simp [hΔS_pos.ne']; ring
          -- Pick an open interval `(α₁, β₁) ⊆ J_max` containing `[0, S_m]`
          obtain ⟨ε₀, hε₀_pos, hball0⟩ := Metric.mem_nhds_iff.mp (hJ_open.mem_nhds h0_J)
          obtain ⟨ε₁, hε₁_pos, hballSm⟩ := Metric.mem_nhds_iff.mp
            (hJ_open.mem_nhds (hSm_J ⟨hSm_pos.le, le_rfl⟩))
          let α₁ : ℝ := -ε₀ / 2
          let β₁ : ℝ := S_m + ε₁ / 2
          have hIoo1_sub : Set.Ioo α₁ β₁ ⊆ J_max := by
            intro σ hσ
            rcases lt_or_ge σ 0 with hneg | hnn
            · apply hball0
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hneg]
              dsimp [α₁] at hσ; linarith only [hσ.1, hε₀_pos]
            · rcases le_or_gt σ S_m with hle | hgt
              · exact hSm_J ⟨hnn, hle⟩
              · have hSm1_J : S_m + ε₁ / 2 ∈ J_max := by
                  apply hballSm
                  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
                    abs_of_pos (half_pos hε₁_pos)]
                  linarith only [hε₁_pos]
                exact hJ_ord.out (hSm_J ⟨hSm_pos.le, le_rfl⟩) hSm1_J ⟨hgt.le, hσ.2.le⟩
          have hgeo₁ : IsGeodesicOn D γ_max (Set.Ioo α₁ β₁) :=
            ⟨(GeodesicFlow.maximalGeodesic_spec D hreg u₀).1.1.mono hIoo1_sub,
              fun ch hch s hs hp =>
                (GeodesicFlow.maximalGeodesic_spec D hreg u₀).1.2 ch hch s (hIoo1_sub hs) hp⟩
          obtain ⟨γ_glued, hgeo_glued, heq_g1, heq_g2⟩ :=
            isGeodesicOn_glue_overlap4 D (hα₂_lt_Sp.le.trans ha_ov_ge_Sp) ha_ov_lt_Sm
              (by dsimp [β₁]; linarith only [hε₁_pos]) hgeo₁ hgeo_η heq_ov
          -- `γ_glued` agrees with `γ_max` on `(α₁, S_m) ∋ 0`, so `tangentLift γ_glued 0 = u₀`
          have h0_in_g1 : (0 : ℝ) ∈ Set.Ioo α₁ S_m :=
            ⟨by dsimp [α₁]; linarith only [hε₀_pos], hSm_pos⟩
          have hev0 : γ_glued =ᶠ[𝓝 (0 : ℝ)] γ_max :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨Set.Ioo α₁ S_m, isOpen_Ioo.mem_nhds h0_in_g1, heq_g1⟩
          have hinit_glued : tangentLift (E := Vec4) γ_glued 0 = u₀ := by
            have hpt0 : γ_glued 0 = γ_max 0 := heq_g1 h0_in_g1
            have hvel0 : (curveVelocity (I := I₄) γ_glued 0 : Vec4) =
                curveVelocity (I := I₄) γ_max 0 := by
              have hsub0 : Set.Icc (-ε₀ / 4) (min (S_m / 2) (ε₀ / 4)) ⊆ Set.Ioo α₁ S_m := by
                intro r hr
                refine ⟨by dsimp [α₁]; linarith only [hr.1, hε₀_pos], ?_⟩
                have hr2 : r ≤ S_m / 2 := hr.2.trans (min_le_left _ _)
                linarith only [hr2, hSm_pos]
              have hlt0 : -ε₀ / 4 < min (S_m / 2) (ε₀ / 4) :=
                lt_min (by linarith only [hε₀_pos, hSm_pos]) (by linarith only [hε₀_pos])
              exact curveVelocity_eqOn_Icc hlt0
                ⟨by linarith only [hε₀_pos], le_min (by linarith only [hSm_pos]) (by linarith only [hε₀_pos])⟩
                (heq_g1.mono hsub0)
                ((hgeo_glued.1.contMDiffAt (isOpen_Ioo.mem_nhds
                  ⟨by dsimp [α₁]; linarith only [hε₀_pos],
                    hSm_pos.trans (hSm_lt_Snext.trans hSnext_lt_β₂)⟩)).mdifferentiableAt (by simp))
                ((hgeo₁.1.contMDiffAt (isOpen_Ioo.mem_nhds
                  ⟨by dsimp [α₁]; linarith only [hε₀_pos],
                    by dsimp [β₁]; linarith only [hSm_pos, hε₁_pos]⟩)).mdifferentiableAt (by simp))
            have htl_eq : tangentLift (E := Vec4) γ_glued 0 =
                tangentLift (E := Vec4) γ_max 0 := by
              refine TotalSpace.ext hpt0 ?_
              exact heq_of_eq hvel0
            exact htl_eq.trans (GeodesicFlow.maximalGeodesic_initial D hreg u₀)
          obtain ⟨hdom_glued, heq_max_glued⟩ := GeodesicFlow.maximalGeodesic_maximal D hreg u₀
            isOpen_Ioo Set.ordConnected_Ioo
            ⟨by dsimp [α₁]; linarith only [hε₀_pos],
              hSm_pos.trans (hSm_lt_Snext.trans hSnext_lt_β₂)⟩
            hgeo_glued hinit_glued
          have hSnext_pos : 0 < S_next := hSm_pos.trans hSm_lt_Snext
          have hIcc_Snext_sub : Set.Icc 0 S_next ⊆ Set.Ioo α₁ β₂ :=
            fun σ hσ => ⟨(by dsimp [α₁]; linarith only [hε₀_pos] : α₁ < 0).trans_le hσ.1,
              hσ.2.trans_lt hSnext_lt_β₂⟩
          have hγ_step_m : ∀ r ∈ Set.Icc (0 : ℝ) 1,
              γ_max (S_m + r * (S_next - S_m)) = (c_step m hm_lt_N).curve r := by
            intro r hr
            let σ : ℝ := S_m + r * (S_next - S_m)
            have hΔ_next : 0 < S_next - S_m := sub_pos.mpr hSm_lt_Snext
            have hσ_g2 : σ ∈ Set.Ioo a_ov β₂ :=
              ⟨ha_ov_lt_Sm.trans_le (by dsimp [σ]; nlinarith only [hr.1, hΔ_next]),
                (by dsimp [σ]; nlinarith only [hr.2, hΔ_next] : σ ≤ S_next).trans_lt hSnext_lt_β₂⟩
            have hσ_ioo : σ ∈ Set.Ioo α₁ β₂ :=
              ⟨(by dsimp [α₁]; linarith only [hε₀_pos] : α₁ < 0).trans (ha_ov_pos.trans hσ_g2.1),
                hσ_g2.2⟩
            calc γ_max σ
                = γ_glued σ := heq_max_glued hσ_ioo
              _ = η_blk σ := heq_g2 hσ_g2
              _ = c_blk.curve ((1 - s_mid) * r + s_mid) := by
                  dsimp [η_blk, σ, S_next, κ]
                  congr 1
                  field_simp [hsmid_ioo.1.ne', hΔS_pos.ne']; ring
              _ = c_right.curve r := (hcr_curve r).symm
              _ = (c_step m hm_lt_N).curve r := heq_right hr
          have hγ_Snext : γ_max S_next = γ_lim (τ (m + 1)) := by
            have h1 := hγ_step_m 1 ⟨zero_le_one, le_rfl⟩
            rw [one_mul, add_sub_cancel] at h1
            rw [h1, ← hcm_fi, (c_step m hm_lt_N).finish_eq]
          have himg_Snext : γ_max '' Set.Icc 0 S_next = γ_lim '' Set.Icc t_0 (τ (m + 1)) := by
            have hsplit_S : Set.Icc 0 S_next = Set.Icc 0 S_m ∪ Set.Icc S_m S_next :=
              (Set.Icc_union_Icc_eq_Icc hSm_pos.le hSm_lt_Snext.le).symm
            have hsplit_τ : Set.Icc t_0 (τ (m + 1)) =
                Set.Icc t_0 (τ m) ∪ Set.Icc (τ m) (τ (m + 1)) :=
              (Set.Icc_union_Icc_eq_Icc (by rw [← hτ_0]; exact hτ_mono (Nat.zero_le m))
                (hτ_lt m).le).symm
            have himg_right : γ_max '' Set.Icc S_m S_next = γ_lim '' Set.Icc (τ m) (τ (m + 1)) := by
              rw [← hcm_img]
              refine Set.Subset.antisymm ?_ ?_
              · rintro _ ⟨σ, hσ, rfl⟩
                have hΔn : 0 < S_next - S_m := sub_pos.mpr hSm_lt_Snext
                let r : ℝ := (σ - S_m) / (S_next - S_m)
                have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨div_nonneg (sub_nonneg.mpr hσ.1) hΔn.le,
                    (div_le_one hΔn).mpr (by linarith only [hσ.2])⟩
                refine ⟨r, hr, ?_⟩
                have h1 := hγ_step_m r hr
                have h2 : S_m + r * (S_next - S_m) = σ := by
                  dsimp [r]; field_simp [hΔn.ne']; ring
                rw [h2] at h1
                exact h1.symm
              · rintro _ ⟨r, hr, rfl⟩
                have hΔn : 0 < S_next - S_m := sub_pos.mpr hSm_lt_Snext
                refine ⟨S_m + r * (S_next - S_m),
                  ⟨by nlinarith only [hr.1, hΔn], by nlinarith only [hr.2, hΔn]⟩,
                  hγ_step_m r hr⟩
            rw [hsplit_S, Set.image_union, himg_Sm, himg_right, hsplit_τ, Set.image_union]
          refine ⟨S_next, hSnext_pos, hIcc_Snext_sub.trans hdom_glued, hγ_Snext, himg_Snext, ?_⟩
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
          · obtain ⟨S_l, S_r, h1, h2, h3, _, h5⟩ := hpieces_m j hj_lt
            exact ⟨S_l, S_r, h1, h2, h3.trans hSm_lt_Snext.le, fun h => by omega, h5⟩
          · exact ⟨S_m, S_next, hSm_pos.le, hSm_lt_Snext, le_rfl, fun _ => rfl, hγ_step_m⟩
    obtain ⟨S_b, hSb_pos, hSb_J, hγ_Sb, himg_Sb, hpieces_N⟩ := h_ind N hN_ge1 le_rfl
    rw [hτ_N] at hγ_Sb himg_Sb
    refine ⟨N, S_b, hN_ge1, hSb_pos, hSb_J, hγ_Sb, himg_Sb, fun j hj => ?_⟩
    obtain ⟨S_l, S_r, h1, h2, h3, _, h5⟩ := hpieces_N j hj
    obtain ⟨hc_st, hc_fi, hc_fc, hc_geo, hc_tend, _, _, _⟩ := hc_step_spec j hj
    exact ⟨S_l, S_r, c_step j hj, h1, h2, h3, hc_st, hc_fi, hc_fc, hc_geo, hc_tend, h5⟩
  -- 3. Deduce `T.FutureTimelikeAt u₀.1 u₀.2` from `b = b_pos` (`(1 / 10) * δ > 0`)!
  have hu₀_ft : T.FutureTimelikeAt u₀.1 u₀.2 := by
    obtain ⟨N_p, S_p, hNp_ge1, hSp_pos, hSp_J, _, _, hgrid_p⟩ := h_splice_all b_pos hb_pos
    let h_p : ℝ := (b_pos - t_0) / (N_p : ℝ)
    have hhp_pos : 0 < h_p := div_pos (sub_pos.mpr hb_pos.1) (by positivity)
    have hNp_tau : t_0 + (N_p : ℝ) * h_p = b_pos := by
      have hNp_ne : (N_p : ℝ) ≠ 0 := by positivity
      dsimp [h_p]; field_simp [hNp_ne]; ring
    have hev_sum := eventually_sum_L_sub_grid4 hL_add hhp_pos N_p
      (by rw [hNp_tau]; exact hb_pos.2)
    let pt_j : ℕ → ℝ := fun j =>
      if hj : j < N_p then (Classical.choose (Classical.choose_spec
        (Classical.choose_spec (hgrid_p j hj)))).properTime g else 0
    have hpt_tend : ∀ j ∈ Finset.range N_p,
        Tendsto (fun k => L_sub k (t_0 + (j : ℝ) * h_p) (t_0 + ((j + 1 : ℕ) : ℝ) * h_p))
          atTop (nhds (pt_j j)) := by
      intro j hj
      have hj_lt : j < N_p := Finset.mem_range.mp hj
      dsimp [pt_j]; simp only [hj_lt, ↓reduceDIte]
      obtain ⟨_, _, _, _, _, _, _, htend, _⟩ := Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hgrid_p j hj_lt)))
      exact htend
    have hsum_tend : Tendsto (fun k => L_sub k t_0 b_pos)
        atTop (nhds (∑ j ∈ Finset.range N_p, pt_j j)) := by
      have hs1 := tendsto_finsetSum (Finset.range N_p) hpt_tend
      refine hs1.congr' ?_
      filter_upwards [hev_sum] with k hk
      have heq := hk.2 hNp_ge1
      rw [hNp_tau] at heq
      exact heq.symm
    have hsum_pos : (1 / 10 : ℝ) * δ ≤ ∑ j ∈ Finset.range N_p, pt_j j :=
      ge_of_tendsto hsum_tend hL_pos
    have hex_pos : ∃ j < N_p, 0 < pt_j j := by
      by_contra hall_le
      push Not at hall_le
      have hle0 : ∑ j ∈ Finset.range N_p, pt_j j ≤ 0 :=
        Finset.sum_nonpos fun j hj => hall_le j (Finset.mem_range.mp hj)
      linarith only [hsum_pos, hle0, hδ_pos]
    rcases hex_pos with ⟨j_star, hj_lt, hpt_pos⟩
    dsimp [pt_j] at hpt_pos
    simp only [hj_lt, ↓reduceDIte] at hpt_pos
    let S_l := Classical.choose (hgrid_p j_star hj_lt)
    let S_r := Classical.choose (Classical.choose_spec (hgrid_p j_star hj_lt))
    let c_j := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (hgrid_p j_star hj_lt)))
    obtain ⟨hSl_nn, hSl_lt_Sr, hSr_le_Sp, hcj_st, hcj_fi, hcj_fc, hcj_geo, _, hcj_eq_max⟩ :=
      Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hgrid_p j_star hj_lt)))
    -- `c_j` has positive proper time, hence `c_j.IsFutureTimelike T`!
    have hcj_tl : c_j.IsFutureTimelike T :=
      c_j.timelike_of_affine_positive_length hmet hcj_geo hcj_fc hpt_pos
    have hcj_0_neg : g.form (c_j.curve 0)
        (curveVelocity (I := I₄) c_j.curve 0) (curveVelocity (I := I₄) c_j.curve 0) < 0 :=
      (hcj_tl.2 0 ⟨by rw [hcj_st], by rw [hcj_fi]; exact zero_le_one⟩).1
    -- Relate `curveVelocity c_j.curve 0` to `curveVelocity γ_max S_l`
    have hSl_J : S_l ∈ J_max := hSp_J ⟨hSl_nn, hSl_lt_Sr.le.trans hSr_le_Sp⟩
    have hΔS : 0 < S_r - S_l := sub_pos.mpr hSl_lt_Sr
    have hvel_cj : (curveVelocity (I := I₄) c_j.curve 0 : Vec4) =
        (S_r - S_l) • (curveVelocity (I := I₄) γ_max S_l : Vec4) := by
      let φ_aff : ℝ → ℝ := fun r => (S_r - S_l) * r + S_l
      have h0_eq : (S_r - S_l) * 0 + S_l = S_l := by ring
      have hmd_max : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ_max ((S_r - S_l) * 0 + S_l) := by
        have hm : (S_r - S_l) * 0 + S_l ∈ J_max := by rw [h0_eq]; exact hSl_J
        exact (((GeodesicFlow.maximalGeodesic_spec D hreg u₀).1.1.contMDiffAt
          (hJ_open.mem_nhds hm)).mdifferentiableAt (by simp))
      have h1 : (curveVelocity (I := I₄) (γ_max ∘ φ_aff) 0 : Vec4) =
          ((S_r - S_l) • (curveVelocity (I := I₄) γ_max ((S_r - S_l) * 0 + S_l) : Vec4)) :=
        curveVelocity_affine_comp (a := S_r - S_l) (b := S_l) (t := (0 : ℝ)) hmd_max
      have heq_on : Set.EqOn c_j.curve (γ_max ∘ φ_aff) (Set.Icc (0 : ℝ) 1) := by
        intro r hr
        dsimp [φ_aff]
        rw [show (S_r - S_l) * r + S_l = S_l + r * (S_r - S_l) by ring]
        exact (hcj_eq_max r hr).symm
      have h2 : (curveVelocity (I := I₄) c_j.curve 0 : Vec4) =
          curveVelocity (I := I₄) (γ_max ∘ φ_aff) 0 :=
        curveVelocity_eqOn_Icc zero_lt_one ⟨le_rfl, zero_le_one⟩ heq_on
          ((c_j.smooth 0 ⟨by rw [hcj_st], by rw [hcj_fi]; exact zero_le_one⟩).mdifferentiableAt
            (by simp))
          (hmd_max.comp 0 (((hasDerivAt_id (0 : ℝ)).const_mul (S_r - S_l)).add_const
            S_l).differentiableAt.mdifferentiableAt)
      exact h2.trans (h1.trans (congrArg
        (fun t : ℝ => (S_r - S_l) • (curveVelocity (I := I₄) γ_max t : Vec4)) h0_eq))
    have hpt_Sl : c_j.curve 0 = γ_max S_l := by
      have h : γ_max (S_l + 0 * (S_r - S_l)) = c_j.curve 0 :=
        hcj_eq_max 0 ⟨le_rfl, zero_le_one⟩
      rw [zero_mul, add_zero] at h
      exact h.symm
    have hmax_Sl_neg : g.form (γ_max S_l)
        (curveVelocity (I := I₄) γ_max S_l) (curveVelocity (I := I₄) γ_max S_l) < 0 := by
      have hq : g.form (c_j.curve 0)
          (curveVelocity (I := I₄) c_j.curve 0) (curveVelocity (I := I₄) c_j.curve 0) =
          (S_r - S_l) ^ 2 *
            g.form (γ_max S_l)
              (curveVelocity (I := I₄) γ_max S_l) (curveVelocity (I := I₄) γ_max S_l) := by
        have hfn := congrArg₂
          (fun (p : M) (w : Vec4) => g.form p w w) hpt_Sl hvel_cj
        rw [hfn]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      have hΔ2 : 0 < (S_r - S_l) ^ 2 := sq_pos_of_pos hΔS
      nlinarith only [hcj_0_neg, hq, hΔ2]
    have hu₀_uu_neg : g.form u₀.1 u₀.2 u₀.2 < 0 := by
      rw [← GeodesicFlow.geodesic_energy D hreg hmet u₀ hSl_J]
      exact hmax_Sl_neg
    exact ⟨hu₀_uu_neg,
      g.pair_neg_of_future (T.timelike u₀.1) (T.timelike u₀.1) (T.timelike u₀.1)
        hu₀_fc.1 hu₀_fc.2⟩
  -- 4. Uniform affine-parameter upper bound `S_b ≤ S_max` and monotonicity `b₁ < b₂ ⟹ S_{b₁} < S_{b₂}`
  let v_speed : ℝ := Real.sqrt (-g.form u₀.1 u₀.2 u₀.2)
  have hv_speed_pos : 0 < v_speed := Real.sqrt_pos.mpr (neg_pos.mpr hu₀_ft.1)
  let S_max : ℝ := ((11 / 10 : ℝ) * (t_star - t_0)) / v_speed
  let S_fun : ℝ → ℝ := fun b =>
    if hb : b ∈ Set.Ioo t_0 t_star then
      Classical.choose (Classical.choose_spec (h_splice_all b hb))
    else 0
  have hS_spec : ∀ b (hb : b ∈ Set.Ioo t_0 t_star),
      0 < S_fun b ∧
      Set.Icc 0 (S_fun b) ⊆ J_max ∧
      γ_max (S_fun b) = γ_lim b ∧
      γ_max '' Set.Icc 0 (S_fun b) = γ_lim '' Set.Icc t_0 b := by
    intro b hb
    dsimp [S_fun]; simp only [hb, ↓reduceDIte]
    obtain ⟨_, h1, h2, h3, h4, _⟩ :=
      Classical.choose_spec (Classical.choose_spec (h_splice_all b hb))
    exact ⟨h1, h2, h3, h4⟩
  -- Helper: on `[0, S_fun b]`, `γ_max` pushes forward to an `ExtCausalPiece4`
  have hS_bound_and_strict :
      (∀ b ∈ Set.Ioo t_0 t_star, S_fun b ≤ S_max) ∧
      (∀ b₁ ∈ Set.Ioo t_0 t_star, ∀ b₂ ∈ Set.Ioo t_0 t_star,
        b₁ < b₂ → S_fun b₁ < S_fun b₂) := by
    have hpiece_of_S : ∀ b (hb : b ∈ Set.Ioo t_0 t_star),
        ∃ p_ext : ExtCausalPiece4 g_ext c R_box (cp (γ_lim t_0)) (cp (γ_lim b)),
          p_ext.start = 0 ∧ p_ext.finish = S_fun b ∧
          (∀ σ, p_ext.curve σ = cp (γ_max σ)) ∧
          p_ext.length = S_fun b * v_speed := by
      intro b hb
      obtain ⟨hSb_pos, hSb_J, hγ_Sb, himg_Sb⟩ := hS_spec b hb
      obtain ⟨ε_l, hεl_pos, hbl⟩ := Metric.mem_nhds_iff.mp (hJ_open.mem_nhds h0_J)
      obtain ⟨ε_r, hεr_pos, hbr⟩ := Metric.mem_nhds_iff.mp
        (hJ_open.mem_nhds (hSb_J ⟨hSb_pos.le, le_rfl⟩))
      have hIoo_J : Set.Ioo (-ε_l / 2) (S_fun b + ε_r / 2) ⊆ J_max := by
        intro σ hσ
        rcases lt_or_ge σ 0 with hneg | hnn
        · apply hbl
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hneg]
          linarith only [hσ.1, hεl_pos]
        · rcases le_or_gt σ (S_fun b) with hle | hgt
          · exact hSb_J ⟨hnn, hle⟩
          · have hr_J : S_fun b + ε_r / 2 ∈ J_max := by
              apply hbr
              rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
                abs_of_pos (half_pos hεr_pos)]
              linarith only [hεr_pos]
            exact hJ_ord.out (hSb_J ⟨hSb_pos.le, le_rfl⟩) hr_J ⟨hgt.le, hσ.2.le⟩
      let c_tot : SmoothCurvePiece I₄ (γ_lim t_0) (γ_lim b) :=
        { start := 0
          finish := S_fun b
          ordered := hSb_pos
          curve := γ_max
          start_eq := by
            have h0 := congrArg (fun w : TangentBundle I₄ M => w.1)
              (GeodesicFlow.maximalGeodesic_initial D hreg u₀)
            exact h0.trans hu₀_base
          finish_eq := hγ_Sb
          smooth := fun σ hσ =>
            (GeodesicFlow.maximalGeodesic_spec D hreg u₀).1.1.contMDiffAt
              (hJ_open.mem_nhds (hSb_J hσ)) }
      have hc_tot_geo : c_tot.IsAffineGeodesic D :=
        ⟨-ε_l / 2, S_fun b + ε_r / 2, by linarith only [hεl_pos], by linarith only [hεr_pos],
          ⟨(GeodesicFlow.maximalGeodesic_spec D hreg u₀).1.1.mono hIoo_J,
            fun ch hch s hs hp =>
              (GeodesicFlow.maximalGeodesic_spec D hreg u₀).1.2 ch hch s (hIoo_J hs) hp⟩⟩
      have hc_tot_fc : c_tot.IsFutureCausal T := fun σ hσ =>
        GeodesicFlow.geodesic_future_causal D hreg T hmet u₀ hu₀_ft.causal hu₀_ft.ne_zero (hSb_J hσ)
      have hin_ico : ∀ σ ∈ Set.Icc (0 : ℝ) (S_fun b),
          ∃ t_σ ∈ Set.Ico t_0 t_star, γ_max σ = γ_lim t_σ := by
        intro σ hσ
        have hm : γ_max σ ∈ γ_max '' Set.Icc 0 (S_fun b) := ⟨σ, hσ, rfl⟩
        rw [himg_Sb] at hm
        rcases hm with ⟨t_σ, ht_σ, h_eq⟩
        exact ⟨t_σ, ⟨ht_σ.1, ht_σ.2.trans_lt hb.2⟩, h_eq.symm⟩
      obtain ⟨p_ext, hp_st, hp_fi, hp_curve, hp_len⟩ :=
        pushforwardCausalPiece4 hc0 hc hnear q_def c_tot hc_tot_fc
          (fun σ hσ => by
            obtain ⟨t_σ, ht_σ, heq⟩ := hin_ico σ hσ; dsimp [c_tot]; rw [heq]; exact hγ_src t_σ ht_σ)
          (fun σ hσ => by
            obtain ⟨t_σ, ht_σ, heq⟩ := hin_ico σ hσ; dsimp [c_tot]; rw [heq]; exact hγ_ball t_σ ht_σ)
          (fun σ hσ => by
            obtain ⟨t_σ, ht_σ, heq⟩ := hin_ico σ hσ; dsimp [c_tot]; rw [heq]; exact hγ_T t_σ ht_σ)
      have hspeed0 : c_tot.properTimeSpeed g c_tot.start = v_speed := by
        unfold SmoothCurvePiece.properTimeSpeed
        have hinit := GeodesicFlow.maximalGeodesic_initial D hreg u₀
        have heq_form : g.form (γ_max 0)
            (curveVelocity (I := I₄) γ_max 0) (curveVelocity (I := I₄) γ_max 0) =
            g.form u₀.1 u₀.2 u₀.2 :=
          congrArg (fun w : TangentBundle I₄ M => g.form w.1 w.2 w.2) hinit
        dsimp [c_tot, v_speed]
        rw [heq_form]
      have hpt_tot : c_tot.properTime g = S_fun b * v_speed := by
        rw [c_tot.affine_length hmet hc_tot_geo, hspeed0]
        dsimp [c_tot]; ring
      exact ⟨p_ext, hp_st, hp_fi, hp_curve, hp_len.trans hpt_tot⟩
    refine ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨p_ext, _, _, _, hp_len⟩ := hpiece_of_S b hb
      have hbds := (p_ext.piece_bounds hc hball_tgt hnear).2.2
      rw [hp_len, hγ_time b ⟨hb.1.le, hb.2⟩, hγ_time t_0 ⟨le_rfl, ht_lt⟩] at hbds
      have hle : S_fun b * v_speed ≤ (11 / 10 : ℝ) * (t_star - t_0) := by
        linarith only [hbds, hb.2]
      dsimp [S_max]
      exact (le_div_iff₀ hv_speed_pos).mpr hle
    · intro b₁ hb₁ b₂ hb₂ hlt_b
      by_contra hnot_lt
      push Not at hnot_lt
      obtain ⟨p_ext1, hp1_st, hp1_fi, hp1_curve, _⟩ := hpiece_of_S b₁ hb₁
      rcases hnot_lt.eq_or_lt with heq_S | hlt_S
      · have h1 : γ_max (S_fun b₁) = γ_lim b₁ := (hS_spec b₁ hb₁).2.2.1
        have h2 : γ_max (S_fun b₂) = γ_lim b₂ := (hS_spec b₂ hb₂).2.2.1
        rw [heq_S, h1] at h2
        have ht := congrArg (fun q => (cp q) 0) h2
        rw [hγ_time b₁ ⟨hb₁.1.le, hb₁.2⟩, hγ_time b₂ ⟨hb₂.1.le, hb₂.2⟩] at ht
        exact hlt_b.ne ht
      · -- `0 < S_fun b₂ < S_fun b₁`: on `[S_fun b₂, S_fun b₁]`, `(p_ext1.curve σ) 0` increases!
        have hs2_in : S_fun b₂ ∈ Set.Icc p_ext1.start p_ext1.finish := by
          rw [hp1_st, hp1_fi]
          exact ⟨(hS_spec b₂ hb₂).1.le, hlt_S.le⟩
        have hs1_in : S_fun b₁ ∈ Set.Icc p_ext1.start p_ext1.finish := by
          rw [hp1_st, hp1_fi]
          exact ⟨(hS_spec b₁ hb₁).1.le, le_rfl⟩
        have hinc := ((p_ext1.restrict hs2_in.1 hs1_in.2 hlt_S).piece_bounds hc hball_tgt hnear).1
        change (p_ext1.curve (S_fun b₂)) 0 < (p_ext1.curve (S_fun b₁)) 0 at hinc
        rw [hp1_curve, hp1_curve, (hS_spec b₂ hb₂).2.2.1, (hS_spec b₁ hb₁).2.2.1,
          hγ_time b₂ ⟨hb₂.1.le, hb₂.2⟩, hγ_time b₁ ⟨hb₁.1.le, hb₁.2⟩] at hinc
        exact (not_lt_of_gt hlt_b) hinc
  -- 5. Finite supremum `S_star = sSup (S_fun '' (t_0, t_star))` contradicts completeness!
  have hS_img_ne : (S_fun '' Set.Ioo t_0 t_star).Nonempty :=
    ⟨S_fun b_pos, ⟨b_pos, hb_pos, rfl⟩⟩
  have hS_img_bdd : BddAbove (S_fun '' Set.Ioo t_0 t_star) :=
    ⟨S_max, by rintro _ ⟨b, hb, rfl⟩; exact hS_bound_and_strict.1 b hb⟩
  let S_star : ℝ := sSup (S_fun '' Set.Ioo t_0 t_star)
  have hS_star_pos : 0 < S_star :=
    lt_of_lt_of_le (hS_spec b_pos hb_pos).1 (le_csSup hS_img_bdd ⟨b_pos, hb_pos, rfl⟩)
  have hS_tend : Tendsto S_fun (nhdsWithin t_star (Set.Iio t_star)) (nhds S_star) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt_sup : S_star - ε < sSup (S_fun '' Set.Ioo t_0 t_star) := by dsimp [S_star]; linarith
    obtain ⟨_, ⟨b_ε, hb_ε, rfl⟩, hb_gt⟩ := (lt_csSup_iff hS_img_bdd hS_img_ne).mp hlt_sup
    have hev_ioo : Set.Ioo b_ε t_star ∈ nhdsWithin t_star (Set.Iio t_star) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi b_ε, isOpen_Ioi, hb_ε.2,
        fun x hx => ⟨hx.1, hx.2⟩⟩
    filter_upwards [hev_ioo] with b hb
    have hb_full : b ∈ Set.Ioo t_0 t_star := ⟨hb_ε.1.trans hb.1, hb.2⟩
    have hmono : S_fun b_ε < S_fun b := hS_bound_and_strict.2 b_ε hb_ε b hb_full hb.1
    have hle_star : S_fun b ≤ S_star := le_csSup hS_img_bdd ⟨b, hb_full, rfl⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hb_gt, hmono], by linarith only [hle_star, hε]⟩
  have hS_not_J : S_star ∉ J_max := by
    intro hS_in
    have hγ_contAt : ContinuousAt γ_max S_star :=
      ((GeodesicFlow.maximalGeodesic_spec D hreg u₀).1.1.contMDiffAt
        (hJ_open.mem_nhds hS_in)).continuousAt
    have hcomp_tend : Tendsto (fun b => γ_max (S_fun b))
        (nhdsWithin t_star (Set.Iio t_star)) (nhds (γ_max S_star)) :=
      hγ_contAt.tendsto.comp hS_tend
    have hev_eq : (fun b => γ_max (S_fun b)) =ᶠ[nhdsWithin t_star (Set.Iio t_star)] γ_lim := by
      have hev_ioo : Set.Ioo t_0 t_star ∈ nhdsWithin t_star (Set.Iio t_star) :=
        mem_nhdsWithin.mpr ⟨Set.Ioi t_0, isOpen_Ioi, ht_lt, fun x hx => ⟨hx.1, hx.2⟩⟩
      filter_upwards [hev_ioo] with b hb
      exact (hS_spec b hb).2.2.1
    exact hno_lim (γ_max S_star) (hcomp_tend.congr' hev_eq)
  have hall_out : ∀ σ : ℝ, 0 ≤ σ → σ ∈ J_max → γ_max σ ∉ B_int := by
    intro σ hσ_nn hσ_J
    have hσ_lt_star : σ < S_star := by
      by_contra hge
      push Not at hge
      exact hS_not_J (hJ_ord.out h0_J hσ_J ⟨hS_star_pos.le, hge⟩)
    obtain ⟨_, ⟨b, hb, rfl⟩, hσ_lt_Sb⟩ := (lt_csSup_iff hS_img_bdd hS_img_ne).mp hσ_lt_star
    have hmem : γ_max σ ∈ γ_max '' Set.Icc 0 (S_fun b) := ⟨σ, ⟨hσ_nn, hσ_lt_Sb.le⟩, rfl⟩
    rw [(hS_spec b hb).2.2.2] at hmem
    rcases hmem with ⟨t_σ, ht_σ, h_eq⟩
    rw [← h_eq]
    exact hno_hit t_σ ⟨ht_σ.1, ht_σ.2.trans_lt hb.2⟩
  have hu₀_out : u₀.1 ∉ B_int := by
    rw [hu₀_base]
    exact hno_hit t_0 ⟨le_rfl, ht_lt⟩
  exact hS_not_J (hcomp u₀ hu₀_out hu₀_ft hall_out S_star hS_star_pos.le)

private lemma joinTimeSpatial4_toSC_eq_trap (t : ℝ) (x : Vec3) :
    TruthMines.StrongCosmicCensorship.joinTimeSpatial4 t x = joinTimeSpatial4 t x := by
  ext a
  refine Fin.cases ?_ (fun i => ?_) a
  · rfl
  · fin_cases i <;> rfl

private lemma spatialProj4_toSC_eq_trap (y : Vec4) :
    TruthMines.StrongCosmicCensorship.spatialProj4 y = spatialProj4 y := by
  ext i; fin_cases i <;> rfl

private lemma basisVec4_eq_bhu_trap (μ : Fin 4) :
    TruthMines.BlackHoleUniqueness.basisVec4 μ = basisVec4 μ := by
  ext a; fin_cases μ <;> fin_cases a <;>
    simp [TruthMines.BlackHoleUniqueness.basisVec4, basisVec4]

private lemma cMetricInChart4_toSC_eq_trap
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (c : OpenPartialHomeomorph M_ext Vec4)
    (y : Vec4) (a b : Fin 4) :
    TruthMines.StrongCosmicCensorship.cMetricInChart4 (toSCMetric4_trap g_ext) c y a b =
      cMetricInChart4 g_ext c y a b := by
  dsimp [TruthMines.StrongCosmicCensorship.cMetricInChart4, cMetricInChart4, toSCMetric4_trap]
  rw [basisVec4_eq_bhu_trap a, basisVec4_eq_bhu_trap b]

private lemma hasCompactCausalDiamonds4_of_globallyHyperbolic_trap
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T) :
    TruthMines.StrongCosmicCensorship.HasCompactCausalDiamonds4 g (toSCTimeOrient4_trap T) := by
  intro x₀ x₁
  have hcomp : IsCompact (T.causalDiamond x₀ x₁) := h_gh.compact_diamonds x₀ x₁
  refine hcomp.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ hcomp.isClosed
  rintro z ⟨β, hβ_sm, hβ0, hβ1, htime, t, ht, rfl⟩
  let piece : SmoothCurvePiece I₄ x₀ x₁ :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := β
      start_eq := hβ0
      finish_eq := hβ1
      smooth := fun τ _ => hβ_sm.contMDiffAt }
  have hc : piece.IsFutureCausal T := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := htime τ hτ
    have h1' : g.form (β τ) (curveVelocity (I := I₄) β τ) (curveVelocity (I := I₄) β τ) < 0 := h1
    have h2' : g.form (β τ) (T.field (β τ)) (curveVelocity (I := I₄) β τ) < 0 := h2
    refine ⟨⟨h1'.le, h2'.le⟩, fun h0 => ?_⟩
    change curveVelocity (I := I₄) β τ = 0 at h0
    rw [h0] at h1'
    simp at h1'
  exact piece.causal_between hc ht

private lemma mem_sc_futureBoundary4_of_mem_futureBoundary4_trap
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {p_ext : M_ext} (hp : p_ext ∈ futureBoundary4 g T g_ext ι) :
    p_ext ∈ TruthMines.StrongCosmicCensorship.futureBoundary4 g
      (toSCTimeOrient4_trap T) (toSCMetric4_trap g_ext) ι := by
  rcases hp with ⟨hnot, γ, hsm, h1, htl, hfut⟩
  exact ⟨hnot, γ, hsm, h1, htl, hfut⟩

private def translateVec4Chart (w₀ : Vec4) : OpenPartialHomeomorph Vec4 Vec4 where
  toFun z := z - w₀
  invFun y := y + w₀
  source := Set.univ
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' z _ := by simp
  right_inv' y _ := by simp
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_id.sub continuous_const).continuousOn
  continuousOn_invFun := (continuous_id.add continuous_const).continuousOn

private lemma joinTimeSpatial4_add (t₁ t₂ : ℝ) (x₁ x₂ : Vec3) :
    joinTimeSpatial4 t₁ x₁ + joinTimeSpatial4 t₂ x₂ = joinTimeSpatial4 (t₁ + t₂) (x₁ + x₂) := by
  ext a
  refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatial4]

private lemma joinTimeSpatial4_eta4 (w : Vec4) :
    joinTimeSpatial4 (w 0) (spatialProj4 w) = w := by
  ext a
  refine Fin.cases ?_ (fun i => ?_) a
  · rfl
  · fin_cases i <;> rfl

/-- Recenter a `FirstExitGraphChart4` at a boundary graph point `(F.f x_hit, x_hit)` whose local
under-graph cylinder already maps into `ι '' B_int`, producing an adapted `2`-Lipschitz
`UnderGraphBoundaryChart4 g T g_ext ι` whose entire open under-graph maps into `ι '' B_int`. -/
private lemma recenter_trappedUnderGraphBoundaryChart4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {B_int : Set M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {p_ext : M_ext}
    (F : TruthMines.StrongCosmicCensorship.FirstExitGraphChart4 g
      (toSCTimeOrient4_trap T) (toSCMetric4_trap g_ext) ι p_ext)
    (x_hit : Vec3) {ε_hit ρ_hit : ℝ}
    (hε_pos : 0 < ε_hit) (hρ_pos : 0 < ρ_hit)
    (hball_F : ∀ t' ∈ Set.Icc (-ε_hit) ε_hit, ∀ y' ∈ Metric.closedBall (0 : Vec3) ρ_hit,
      joinTimeSpatial4 (t' + F.f x_hit) (y' + x_hit) ∈ Metric.ball (0 : Vec4) F.R₀)
    (hx_Fr : ∀ y' ∈ Metric.closedBall (0 : Vec3) ρ_hit,
      y' + x_hit ∈ Metric.closedBall (0 : Vec3) F.r)
    (hunder_B : ∀ y' ∈ Metric.ball (0 : Vec3) ρ_hit,
      ∀ t' ∈ Set.Ioo (-ε_hit) (F.f (y' + x_hit) - F.f x_hit),
        joinTimeSpatial4 (t' + F.f x_hit) (y' + x_hit) ∈
          TruthMines.StrongCosmicCensorship.underGraphCollar4 F.f F.r (2 * F.τ₀) ∧
        F.c.symm (joinTimeSpatial4 (t' + F.f x_hit) (y' + x_hit)) ∈ ι '' B_int) :
    ∃ B_ug : UnderGraphBoundaryChart4 g T g_ext ι,
      ∀ y' ∈ Metric.ball (0 : Vec3) B_ug.r, ∀ t' ∈ Set.Ioo (-B_ug.ε₀) (B_ug.f y'),
        B_ug.c.symm (joinTimeSpatial4 t' y') ∈ ι '' B_int := by
  let w_center : Vec4 := joinTimeSpatial4 (F.f x_hit) x_hit
  let aff := translateVec4Chart w_center
  let c_new := F.c.trans aff
  have hc_new_atlas : c_new ∈ IsManifold.maximalAtlas I₄ ∞ M_ext := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      have h1 : ContMDiffAt I₄ I₄ ∞ F.c q :=
        contMDiffAt_of_mem_maximalAtlas F.hc_atlas hq.1
      have h2 : ContDiff ℝ ∞ (fun z : Vec4 => z - w_center) :=
        contDiff_id.sub contDiff_const
      exact (h2.contMDiff.contMDiffAt.comp q h1).contMDiffWithinAt
    · intro y hy
      have h2 : ContDiff ℝ ∞ (fun z : Vec4 => z + w_center) :=
        contDiff_id.add contDiff_const
      have h1 : ContMDiffAt I₄ I₄ ∞ F.c.symm (aff.symm y) :=
        contMDiffAt_symm_of_mem_maximalAtlas F.hc_atlas hy.2
      exact (h1.comp y h2.contMDiff.contMDiffAt).contMDiffWithinAt
  have hfield_eq : ∀ {q : M_ext}, q ∈ F.c.source → ∀ u : Vec4,
      AtlasChart.field c_new u q = AtlasChart.field F.c u q := by
    intro q hq u
    have hq_new : q ∈ c_new.source := ⟨hq, trivial⟩
    have haff_fd : HasFDerivAt (aff : Vec4 → Vec4)
        (ContinuousLinearMap.id ℝ Vec4) (F.c q) := by
      simpa [aff, translateVec4Chart] using (hasFDerivAt_id (F.c q)).sub_const w_center
    have haff_mf : mfderiv I₄ I₄ aff (F.c q) = ContinuousLinearMap.id ℝ Vec4 :=
      haff_fd.hasMFDerivAt.mfderiv
    have hmf_apply : ∀ v : TangentSpace I₄ q,
        (mfderiv I₄ I₄ c_new q v : Vec4) = (mfderiv I₄ I₄ F.c q v : Vec4) := by
      intro v
      have hcomp := mfderiv_comp q haff_fd.hasMFDerivAt.mdifferentiableAt
        ((contMDiffAt_of_mem_maximalAtlas F.hc_atlas hq).mdifferentiableAt (by simp))
      have hv := DFunLike.congr_fun hcomp v
      change (mfderiv I₄ I₄ (aff ∘ F.c) q v : Vec4) =
        (mfderiv I₄ I₄ aff (F.c q)) (mfderiv I₄ I₄ F.c q v) at hv
      rw [haff_mf] at hv
      exact hv
    obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c_new hc_new_atlas hq_new
    apply Jc.injective
    change Jc.toContinuousLinearMap (AtlasChart.field c_new u q) =
      Jc.toContinuousLinearMap (AtlasChart.field F.c u q)
    rw [hJc]
    have hp1 : (mfderiv I₄ I₄ c_new q (AtlasChart.field c_new u q) : Vec4) = u :=
      AtlasChart.push_field c_new hc_new_atlas u hq_new
    have hp2 : (mfderiv I₄ I₄ F.c q (AtlasChart.field F.c u q) : Vec4) = u :=
      AtlasChart.push_field F.c F.hc_atlas u hq
    have heq_vec : (mfderiv I₄ I₄ c_new q (AtlasChart.field c_new u q) : Vec4) =
        (mfderiv I₄ I₄ c_new q (AtlasChart.field F.c u q) : Vec4) := by
      rw [hp1, hmf_apply (AtlasChart.field F.c u q), hp2]
    unfold mvfderiv
    simp only [ContinuousLinearMap.comp_apply]
    exact heq_vec
  let r_B : ℝ := min ρ_hit (ε_hit / 8)
  have hr_pos : 0 < r_B := lt_min hρ_pos (by linarith only [hε_pos])
  have hr_le_ρ : r_B ≤ ρ_hit := min_le_left _ _
  have hr_le_ε : r_B ≤ ε_hit / 8 := min_le_right _ _
  let f_new : Vec3 → ℝ := fun y' => F.f (y' + x_hit) - F.f x_hit
  have hf_new_zero : f_new 0 = 0 := by simp [f_new]
  have hf_new_lip : LipschitzWith 2 f_new := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
    have h1 : dist (f_new y₁) (f_new y₂) = dist (F.f (y₁ + x_hit)) (F.f (y₂ + x_hit)) := by
      simp only [f_new, Real.dist_eq]; ring_nf
    have h2 : dist (y₁ + x_hit) (y₂ + x_hit) = dist y₁ y₂ := by
      simp only [dist_eq_norm, add_sub_add_right_eq_sub]
    rw [h1, ← h2]
    simpa using F.hf_lip.dist_le_mul (y₁ + x_hit) (y₂ + x_hit)
  have hf_new_abs : ∀ y' ∈ Metric.closedBall (0 : Vec3) r_B, |f_new y'| ≤ ε_hit / 4 := by
    intro y' hy'
    have hy_norm : ‖y'‖ ≤ r_B := by simpa [Metric.mem_closedBall, dist_zero_right] using hy'
    have hlip : dist (f_new y') (f_new 0) ≤ (2 : ℝ) * dist y' 0 := by
      simpa using hf_new_lip.dist_le_mul y' 0
    rw [hf_new_zero, Real.dist_eq, sub_zero, dist_zero_right] at hlip
    linarith only [hlip, hy_norm, hr_le_ε]
  have hsymm_eq : ∀ t' : ℝ, ∀ y' : Vec3,
      c_new.symm (joinTimeSpatial4 t' y') =
        F.c.symm (joinTimeSpatial4 (t' + F.f x_hit) (y' + x_hit)) := by
    intro t' y'
    change F.c.symm (joinTimeSpatial4 t' y' + w_center) = _
    rw [joinTimeSpatial4_add]
  let B_ug : UnderGraphBoundaryChart4 g T g_ext ι :=
    { c := c_new
      hc_atlas := hc_new_atlas
      ε₀ := ε_hit
      r := r_B
      L_lip := 2
      f := f_new
      hε₀_pos := hε_pos
      hr_pos := hr_pos
      hf_lip := hf_new_lip
      hbox_target := fun t' ht' y' hy' => by
        have hy_ρ : y' ∈ Metric.closedBall (0 : Vec3) ρ_hit :=
          Metric.closedBall_subset_closedBall hr_le_ρ hy'
        refine ⟨trivial, ?_⟩
        change joinTimeSpatial4 t' y' + w_center ∈ F.c.target
        rw [joinTimeSpatial4_add]
        exact F.hball_target (hball_F t' ht' y' hy_ρ)
      hf_bounds := fun y' hy' => by
        have habs := abs_le.mp (hf_new_abs y' hy')
        exact ⟨by linarith only [habs.1, hε_pos], by linarith only [habs.2, hε_pos]⟩
      hunder_range := fun y' hy' t' ht' => by
        rw [hsymm_eq]
        have hy_ρ : y' ∈ Metric.ball (0 : Vec3) ρ_hit :=
          Metric.ball_subset_ball hr_le_ρ hy'
        rcases (hunder_B y' hy_ρ t' ht').2 with ⟨q, _, hq_eq⟩
        exact ⟨q, hq_eq⟩
      hgraph_exit := fun y' hy' => by
        rw [hsymm_eq]
        have hsum_f : f_new y' + F.f x_hit = F.f (y' + x_hit) := by dsimp [f_new]; ring
        rw [hsum_f]
        have hy_cb : y' ∈ Metric.closedBall (0 : Vec3) ρ_hit :=
          Metric.closedBall_subset_closedBall hr_le_ρ (Metric.ball_subset_closedBall hy')
        have hex := (F.hgraph_exit (y' + x_hit) (hx_Fr y' hy_cb)).2
        rwa [joinTimeSpatial4_toSC_eq_trap] at hex
      hdt_timelike := fun t' ht' y' hy' => by
        have hy_ρ : y' ∈ Metric.closedBall (0 : Vec3) ρ_hit :=
          Metric.closedBall_subset_closedBall hr_le_ρ hy'
        have hw_ball := hball_F t' ht' y' hy_ρ
        have hw_tgt : joinTimeSpatial4 (t' + F.f x_hit) (y' + x_hit) ∈ F.c.target :=
          F.hball_target hw_ball
        have hq_src : F.c.symm (joinTimeSpatial4 (t' + F.f x_hit) (y' + x_hit)) ∈ F.c.source :=
          F.c.map_target hw_tgt
        have hcm_eq : cMetricInChart4 g_ext c_new (joinTimeSpatial4 t' y') 0 0 =
            cMetricInChart4 g_ext F.c (joinTimeSpatial4 (t' + F.f x_hit) (y' + x_hit)) 0 0 := by
          dsimp [cMetricInChart4]
          rw [hsymm_eq, hfield_eq hq_src (basisVec4 0)]
        rw [hcm_eq]
        have hnear := F.hM_near _ hw_ball 0 0
        rw [cMetricInChart4_toSC_eq_trap] at hnear
        have hm0 : TruthMines.StrongCosmicCensorship.minkowskiInvMat4 0 0 = -1 := rfl
        rw [hm0] at hnear
        linarith only [(abs_le.mp hnear).2]
      hdt_future := fun p hp_src hsp ht_lo ht_hi => by
        have hp_Fc : ι p ∈ F.c.source := hp_src.1
        rw [hfield_eq hp_Fc (basisVec4 0)]
        let y' := spatialProj4 (c_new (ι p))
        let t' := c_new (ι p) 0
        have hcnew_eta : c_new (ι p) = joinTimeSpatial4 t' y' :=
          (joinTimeSpatial4_eta4 (c_new (ι p))).symm
        have hFc_eq : F.c (ι p) = joinTimeSpatial4 (t' + F.f x_hit) (y' + x_hit) := by
          have h1 : c_new (ι p) = F.c (ι p) - w_center := rfl
          have h2 : F.c (ι p) = c_new (ι p) + w_center := by rw [h1, sub_add_cancel]
          rw [h2, hcnew_eta, joinTimeSpatial4_add]
        have hy_ρ : y' ∈ Metric.ball (0 : Vec3) ρ_hit :=
          Metric.ball_subset_ball hr_le_ρ hsp
        have hcol := (hunder_B y' hy_ρ t' ⟨ht_lo, ht_hi⟩).1
        rw [← hFc_eq] at hcol
        have htc := F.hT_collar p hp_Fc hcol
        dsimp [toSCMetric4_trap, toSCTimeOrient4_trap] at htc
        rwa [basisVec4_eq_bhu_trap 0] at htc }
  refine ⟨B_ug, fun y' hy' t' ht' => ?_⟩
  change c_new.symm (joinTimeSpatial4 t' y') ∈ ι '' B_int
  rw [hsymm_eq]
  exact (hunder_B y' (Metric.ball_subset_ball hr_le_ρ hy') t' ht').2

private lemma continuous_spatialProj4_trap : Continuous spatialProj4 := by
  let e3 : Fin 3 → Vec3 := fun i => WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have heq : spatialProj4 = fun w : Vec4 => ∑ i : Fin 3, (w i.succ) • e3 i := by
    funext w; ext j
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> simp [e3, spatialProj4]
  rw [heq]
  exact continuous_finsetSum _ fun i _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i.succ).smul continuous_const

private lemma continuous_joinTimeSpatial4_prod :
    Continuous (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) := by
  have heq : (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) =
      fun p : ℝ × Vec3 =>
        p.1 • basisVec4 0 + ∑ i : Fin 3, (p.2 i) • basisVec4 i.succ := by
    funext p; ext a
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [joinTimeSpatial4, basisVec4_apply]
    · simp only [joinTimeSpatial4, Fin.cases_succ, basisVec4_apply,
        Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Fin.succ_inj]
      fin_cases j <;> simp
  rw [heq]
  refine (continuous_fst.smul continuous_const).add
    (continuous_finsetSum _ fun i _ => ?_)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd).smul
    continuous_const

/-- **Part 3a — Exterior Timelike-Completeness Boundary Trapping (`C⁰` Under-Graph Localization
into `B_int`)**:
For every globally hyperbolic 4D spacetime `(M, g, T)`, every open future set `B_int ⊆ M`
(`IsOpenFutureSet4 T B_int`) satisfying `IsExteriorTimelikeCompleteOutside4 g T B_int`, and every
proper `C⁰` Lorentzian extension `(M_ext, g_ext, ι)` with `(futureBoundary4 g T g_ext ι).Nonempty`,
there exists an adapted Lipschitz `B_ug : UnderGraphBoundaryChart4 g T g_ext ι` whose entire open
under-graph region maps into `ι '' B_int`. -/
public theorem exists_trappedUnderGraphBoundaryChart4_of_exteriorTimelikeComplete
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    {B_int : Set M}
    (hB_future : IsOpenFutureSet4 T B_int)
    (h_ext_comp : IsExteriorTimelikeCompleteOutside4 g T B_int)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (hne : (futureBoundary4 g T g_ext ι).Nonempty) :
    ∃ B_ug : UnderGraphBoundaryChart4 g T g_ext ι,
      ∀ x ∈ Metric.ball (0 : Vec3) B_ug.r, ∀ t ∈ Set.Ioo (-B_ug.ε₀) (B_ug.f x),
        B_ug.c.symm (joinTimeSpatial4 t x) ∈ ι '' B_int := by
  classical
  rcases hne with ⟨p_ext, hp_ext⟩
  rcases h_ext_comp with ⟨D, hreg, hmet, htor, hcomp⟩
  obtain ⟨F⟩ := TruthMines.StrongCosmicCensorship.exists_firstExitGraphChart4
    (toSCProperC0_trap hc0)
    (hasCompactCausalDiamonds4_of_globallyHyperbolic_trap h_gh)
    (mem_sc_futureBoundary4_of_mem_futureBoundary4_trap hp_ext)
  let R_box : ℝ := F.R₀ / 2
  have hR_box_pos : 0 < R_box := half_pos F.hR₀_pos
  have hR_box_lt : R_box < F.R₀ := half_lt_self F.hR₀_pos
  have hball_sub_R₀ : Metric.ball (0 : Vec4) R_box ⊆ Metric.ball (0 : Vec4) F.R₀ :=
    Metric.ball_subset_ball hR_box_lt.le
  have hball_tgt : Metric.ball (0 : Vec4) R_box ⊆ F.c.target :=
    hball_sub_R₀.trans F.hball_target
  have hnear_box : ∀ y ∈ Metric.ball (0 : Vec4) R_box, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext F.c y a b - etaMat4 a b| ≤ (1 / 500 : ℝ) := by
    intro y hy a b
    have h := F.hM_near y (hball_sub_R₀ hy) a b
    rwa [cMetricInChart4_toSC_eq_trap, etaMat4_eq_sc_minkowskiInvMat4] at h
  let δ : ℝ := min (F.τ₀ / 5) (min (F.r / 4) (R_box / 8))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith only [F.hτ₀_pos])
      (lt_min (by linarith only [F.hr_pos]) (by linarith only [hR_box_pos]))
  have hδ_le_τ : δ ≤ F.τ₀ / 5 := min_le_left _ _
  have hδ_le_r : δ ≤ F.r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_R : δ ≤ R_box / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hf_abs_bound : ∀ x : Vec3, |F.f x| ≤ 2 * ‖x‖ := by
    intro x
    have h := F.hf_lip.dist_le_mul x 0
    simpa [F.hf_zero, Real.dist_eq, dist_zero_right] using h
  -- Open sub-collar `U_under ⊆ underGraphCollar4 F.f F.r (2 * F.τ₀) ∩ Metric.ball 0 R_box`
  let U_under : Set Vec4 :=
    {w : Vec4 | w ∈ Metric.ball (0 : Vec4) R_box ∧
      ‖spatialProj4 w‖ < 3 * δ ∧ -2 * δ < w 0 ∧ w 0 < F.f (spatialProj4 w)}
  have hU_under_open : IsOpen U_under := by
    have ho1 : IsOpen {w : Vec4 | ‖spatialProj4 w‖ < 3 * δ} :=
      isOpen_lt (continuous_norm.comp continuous_spatialProj4_trap) continuous_const
    have ho2 : IsOpen {w : Vec4 | -2 * δ < w 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)
    have ho3 : IsOpen {w : Vec4 | w 0 < F.f (spatialProj4 w)} :=
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)
        (F.hf_lip.continuous.comp continuous_spatialProj4_trap)
    exact Metric.isOpen_ball.inter (ho1.inter (ho2.inter ho3))
  have hU_under_collar :
      U_under ⊆ TruthMines.StrongCosmicCensorship.underGraphCollar4 F.f F.r (2 * F.τ₀) := by
    intro w ⟨_, hsp_lt, ht_gt, ht_lt⟩
    change dist (TruthMines.StrongCosmicCensorship.spatialProj4 w) 0 < F.r ∧
      F.f (TruthMines.StrongCosmicCensorship.spatialProj4 w) - 2 * F.τ₀ < w 0 ∧
      w 0 < F.f (TruthMines.StrongCosmicCensorship.spatialProj4 w)
    rw [spatialProj4_toSC_eq_trap, dist_zero_right]
    have hfb := (abs_le.mp (hf_abs_bound (spatialProj4 w))).2
    exact ⟨by linarith only [hsp_lt, hδ_le_r, hδ_pos],
      by linarith only [ht_gt, hfb, hsp_lt, hδ_le_τ, hδ_pos], ht_lt⟩
  let cp := TruthMines.StrongCosmicCensorship.pullbackChart4
    (toSCProperC0_trap hc0) F.c F.hc_atlas F.x_def
  have hU_under_cp : U_under ⊆ cp.target :=
    fun w hw => ⟨hball_tgt hw.1, F.hU_range (hU_under_collar hw)⟩
  have hU_under_T : ∀ w ∈ U_under,
      g_ext.form (ι (cp.symm w))
        (mfderiv I₄ I₄ ι (cp.symm w) (T.field (cp.symm w)))
        (AtlasChart.field F.c (basisVec4 0) (ι (cp.symm w))) < 0 := by
    intro w hw
    have hwc := hU_under_cp hw
    have hq_src : cp.symm w ∈ cp.source := cp.map_target hwc
    have hFc_src : ι (cp.symm w) ∈ F.c.source := hq_src
    have hFc_eq : F.c (ι (cp.symm w)) = w := cp.right_inv hwc
    have hcol : F.c (ι (cp.symm w)) ∈
        TruthMines.StrongCosmicCensorship.underGraphCollar4 F.f F.r (2 * F.τ₀) := by
      rw [hFc_eq]; exact hU_under_collar hw
    have htc := F.hT_collar (cp.symm w) hFc_src hcol
    dsimp [toSCMetric4_trap, toSCTimeOrient4_trap] at htc
    rwa [basisVec4_eq_bhu_trap 0] at htc
  -- 1. Maximizing sequence `P_seq n : ExtCausalChain4 g_ext F.c R_box w_start w_end`
  let w_start : Vec4 := joinTimeSpatial4 (-δ) 0
  let w_end : Vec4 := joinTimeSpatial4 0 0
  have hvert_ball : ∀ s ∈ Set.Icc (-δ) 0,
      joinTimeSpatial4 s 0 ∈ Metric.ball (0 : Vec4) R_box := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := norm_joinTimeSpatial4_le_add_ms s 0
    rw [norm_zero, add_zero] at h1
    have h2 : |s| ≤ δ := abs_le.mpr ⟨hs.1, hs.2.trans hδ_pos.le⟩
    linarith only [h1, h2, hδ_le_R, hR_box_pos]
  have hw_start_ball : w_start ∈ Metric.ball (0 : Vec4) R_box :=
    hvert_ball (-δ) ⟨le_rfl, (neg_lt_zero.mpr hδ_pos).le⟩
  obtain ⟨p_vert, _, _, _, hp_vert_len⟩ :=
    exists_verticalExtPiece4 g_ext F.hc_atlas hball_tgt hnear_box 0
      (neg_lt_zero.mpr hδ_pos) hvert_ball
  let P_vert : ExtCausalChain4 g_ext F.c R_box w_start w_end :=
    .snoc (.nil hw_start_ball) p_vert
  have hP_vert_len : (9 / 10 : ℝ) * δ ≤ P_vert.length := by
    simp only [ExtCausalChain4.length, P_vert, zero_add]
    linarith only [hp_vert_len]
  let S_len : Set ℝ :=
    {L : ℝ | ∃ P : ExtCausalChain4 g_ext F.c R_box w_start w_end, L = P.length}
  have hS_ne : S_len.Nonempty := ⟨P_vert.length, ⟨P_vert, rfl⟩⟩
  have hS_bdd : BddAbove S_len := by
    refine ⟨(11 / 10 : ℝ) * δ, ?_⟩
    rintro _ ⟨P, rfl⟩
    have hb := (P.chain_bounds F.hc_atlas hball_tgt hnear_box).2.2.2
    change P.length ≤ (11 / 10 : ℝ) * (0 - (-δ)) at hb
    linarith only [hb]
  let L_sup : ℝ := sSup S_len
  have hL_sup_ge : (9 / 10 : ℝ) * δ ≤ L_sup :=
    hP_vert_len.trans (le_csSup hS_bdd ⟨P_vert, rfl⟩)
  have hex_Pseq : ∀ n : ℕ, ∃ P : ExtCausalChain4 g_ext F.c R_box w_start w_end,
      L_sup - 1 / ((n : ℝ) + 1) < P.length := by
    intro n
    have hlt : L_sup - 1 / ((n : ℝ) + 1) < sSup S_len := by
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [L_sup]; linarith only [hpos]
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
    exact ⟨P, hP⟩
  let P_seq : ℕ → ExtCausalChain4 g_ext F.c R_box w_start w_end :=
    fun n => Classical.choose (hex_Pseq n)
  have hP_seq_gt : ∀ n : ℕ, L_sup - 1 / ((n : ℝ) + 1) < (P_seq n).length :=
    fun n => Classical.choose_spec (hex_Pseq n)
  -- 2. Time-slice parametrization `w_seq n t`, `x_seq n t`, `prefLen n t` on `[-δ, 0]`
  have hsplit_all : ∀ (n : ℕ) (t : ℝ),
      ∃ (z : Vec4) (P₁ : ExtCausalChain4 g_ext F.c R_box w_start z)
        (P₂ : ExtCausalChain4 g_ext F.c R_box z w_end),
        (t ∈ Set.Icc (-δ) 0 → z 0 = t) ∧
        (P_seq n).length = P₁.length + P₂.length ∧
        P₁.image ⊆ (P_seq n).image ∧ P₂.image ⊆ (P_seq n).image := by
    intro n t
    by_cases ht : t ∈ Set.Icc (-δ) 0
    · obtain ⟨z, P₁, P₂, h1, h2, h3, h4⟩ :=
        (P_seq n).split_at_time F.hc_atlas hball_tgt hnear_box
          (by simpa [w_start, w_end] using ht)
      exact ⟨z, P₁, P₂, fun _ => h1, h2, h3, h4⟩
    · refine ⟨w_start, .nil hw_start_ball, P_seq n, fun h => (ht h).elim, ?_, ?_, le_rfl⟩
      · simp [ExtCausalChain4.length]
      · simpa [ExtCausalChain4.image] using (P_seq n).start_mem_image
  let w_seq : ℕ → ℝ → Vec4 := fun n t => Classical.choose (hsplit_all n t)
  let P_pref : ∀ (n : ℕ) (t : ℝ) (_ht : t ∈ Set.Icc (-δ) 0),
      ExtCausalChain4 g_ext F.c R_box w_start (w_seq n t) :=
    fun n t _ => Classical.choose (Classical.choose_spec (hsplit_all n t))
  let P_suf : ∀ (n : ℕ) (t : ℝ) (_ht : t ∈ Set.Icc (-δ) 0),
      ExtCausalChain4 g_ext F.c R_box (w_seq n t) w_end :=
    fun n t _ => Classical.choose (Classical.choose_spec (Classical.choose_spec (hsplit_all n t)))
  have hw_seq_spec : ∀ (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-δ) 0),
      (w_seq n t) 0 = t ∧
      (P_seq n).length = (P_pref n t ht).length + (P_suf n t ht).length ∧
      (P_pref n t ht).image ⊆ (P_seq n).image ∧
      (P_suf n t ht).image ⊆ (P_seq n).image ∧
      w_seq n t ∈ (P_seq n).image := by
    intro n t ht
    have hsp := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hsplit_all n t)))
    exact ⟨hsp.1 ht, hsp.2.1, hsp.2.2.1, hsp.2.2.2,
      hsp.2.2.1 (P_pref n t ht).finish_mem_image⟩
  let prefLen : ℕ → ℝ → ℝ := fun n t =>
    if ht : t ∈ Set.Icc (-δ) 0 then (P_pref n t ht).length else 0
  have hpref_start : ∀ n : ℕ, prefLen n (-δ) = 0 := by
    intro n
    have ht : -δ ∈ Set.Icc (-δ) 0 := ⟨le_rfl, (neg_lt_zero.mpr hδ_pos).le⟩
    dsimp [prefLen]; simp only [ht, ↓reduceDIte]
    have hb := ((P_pref n (-δ) ht).chain_bounds F.hc_atlas hball_tgt hnear_box).2.2
    rw [(hw_seq_spec n (-δ) ht).1] at hb
    change 0 ≤ (P_pref n (-δ) ht).length ∧
      (P_pref n (-δ) ht).length ≤ (11 / 10 : ℝ) * (-δ - -δ) at hb
    linarith only [hb.1, hb.2]
  let x_seq : ℕ → ℝ → Vec3 := fun n t => spatialProj4 (w_seq n t)
  have hw_seq_eta : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (-δ) 0 →
      w_seq n t = joinTimeSpatial4 t (x_seq n t) := by
    intro n t ht
    conv_lhs => rw [← joinTimeSpatial4_eta4 (w_seq n t), (hw_seq_spec n t ht).1]
  have hx_seq_start : ∀ n : ℕ, x_seq n (-δ) = 0 := by
    intro n
    have ht : -δ ∈ Set.Icc (-δ) 0 := ⟨le_rfl, (neg_lt_zero.mpr hδ_pos).le⟩
    have heq := (P_seq n).eq_of_mem_image_of_time_eq F.hc_atlas hball_tgt hnear_box
      (hw_seq_spec n (-δ) ht).2.2.2.2 (P_seq n).start_mem_image
      ((hw_seq_spec n (-δ) ht).1)
    dsimp [x_seq]; rw [heq]; ext i; fin_cases i <;> rfl
  have hx_seq_end : ∀ n : ℕ, x_seq n 0 = 0 := by
    intro n
    have ht : (0 : ℝ) ∈ Set.Icc (-δ) 0 := ⟨(neg_lt_zero.mpr hδ_pos).le, le_rfl⟩
    have heq := (P_seq n).eq_of_mem_image_of_time_eq F.hc_atlas hball_tgt hnear_box
      (hw_seq_spec n 0 ht).2.2.2.2 (P_seq n).finish_mem_image
      ((hw_seq_spec n 0 ht).1)
    dsimp [x_seq]; rw [heq]; ext i; fin_cases i <;> rfl
  have hx_seq_lip : ∀ (n : ℕ),
      ∀ t₁ ∈ Set.Icc (-δ) 0, ∀ t₂ ∈ Set.Icc (-δ) 0,
        ‖x_seq n t₂ - x_seq n t₁‖ ≤ (21 / 20 : ℝ) * |t₂ - t₁| := by
    intro n t₁ ht₁ t₂ ht₂
    have hl := (P_seq n).pairwise_lipschitz_of_mem_image F.hc_atlas hball_tgt hnear_box
      (hw_seq_spec n t₁ ht₁).2.2.2.2 (hw_seq_spec n t₂ ht₂).2.2.2.2
    rwa [(hw_seq_spec n t₁ ht₁).1, (hw_seq_spec n t₂ ht₂).1] at hl
  have hx_seq_bdd : ∀ (n : ℕ), ∀ t ∈ Set.Icc (-δ) 0, ‖x_seq n t‖ ≤ (21 / 20 : ℝ) * δ := by
    intro n t ht
    have hl := hx_seq_lip n (-δ) ⟨le_rfl, (neg_lt_zero.mpr hδ_pos).le⟩ t ht
    rw [hx_seq_start n, sub_zero, abs_of_nonneg (by linarith only [ht.1])] at hl
    linarith only [hl, ht.2]
  -- 3. Arzelà–Ascoli uniform limit `(φ, x_lim)` on `[-δ, 0]` and first exit `t_star`
  obtain ⟨φ, x_lim, hφ_mono, hlim_bdd, hlim_lip, hunif⟩ :=
    exists_uniform_subseq_of_lipschitz_Icc (neg_lt_zero.mpr hδ_pos)
      (by norm_num : (0 : ℝ) ≤ 21 / 20)
      (by positivity : (0 : ℝ) ≤ (21 / 20 : ℝ) * δ)
      hx_seq_bdd hx_seq_lip
  have hxlim_start : x_lim (-δ) = 0 := by
    by_contra hne
    have hpos : 0 < ‖x_lim (-δ)‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := hunif (‖x_lim (-δ)‖ / 2) (half_pos hpos)
    have hlt := hN N le_rfl (-δ) ⟨le_rfl, (neg_lt_zero.mpr hδ_pos).le⟩
    rw [hx_seq_start (φ N), zero_sub, norm_neg] at hlt
    linarith only [hlt, hpos]
  have hxlim_end : x_lim 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖x_lim 0‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := hunif (‖x_lim 0‖ / 2) (half_pos hpos)
    have hlt := hN N le_rfl 0 ⟨(neg_lt_zero.mpr hδ_pos).le, le_rfl⟩
    rw [hx_seq_end (φ N), zero_sub, norm_neg] at hlt
    linarith only [hlt, hpos]
  have hxlim_contOn : ContinuousOn x_lim (Set.Icc (-δ) 0) := by
    rw [Metric.continuousOn_iff]
    intro t₁ ht₁ ε hε
    refine ⟨ε / 2, half_pos hε, fun t₂ ht₂ hd => ?_⟩
    rw [dist_eq_norm]
    rw [Real.dist_eq] at hd
    have hl := hlim_lip t₁ ht₁ t₂ ht₂
    linarith only [hl, hd, hε]
  let E_exit : Set ℝ := {t ∈ Set.Icc (-δ) 0 | F.f (x_lim t) ≤ t}
  have h0_exit : (0 : ℝ) ∈ E_exit :=
    ⟨⟨(neg_lt_zero.mpr hδ_pos).le, le_rfl⟩, by rw [hxlim_end, F.hf_zero]⟩
  have hE_ne : E_exit.Nonempty := ⟨0, h0_exit⟩
  have hE_bdd : BddBelow E_exit := ⟨-δ, fun _ ht => ht.1.1⟩
  have hE_closed : IsClosed E_exit := by
    have heq : E_exit = {t ∈ Set.Icc (-δ) 0 | F.f (x_lim t) - t ≤ 0} := by
      ext t; simp [E_exit]
    rw [heq]
    have hc : ContinuousOn (fun t => F.f (x_lim t) - t) (Set.Icc (-δ) 0) :=
      (F.hf_lip.continuous.comp_continuousOn hxlim_contOn).sub continuousOn_id
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t_star : ℝ := sInf E_exit
  have ht_star_mem : t_star ∈ E_exit := hE_closed.csInf_mem hE_ne hE_bdd
  have ht_star_icc : t_star ∈ Set.Icc (-δ) 0 := ht_star_mem.1
  have ht_star_ge : -(21 / 31 : ℝ) * δ ≤ t_star := by
    have hnorm : ‖x_lim t_star‖ ≤ (21 / 20 : ℝ) * (t_star + δ) := by
      have hl := hlim_lip (-δ) ⟨le_rfl, (neg_lt_zero.mpr hδ_pos).le⟩ t_star ht_star_icc
      rw [hxlim_start, sub_zero, sub_neg_eq_add,
        abs_of_nonneg (by linarith only [ht_star_icc.1])] at hl
      exact hl
    have hfb := (abs_le.mp (hf_abs_bound (x_lim t_star))).1
    have hft : F.f (x_lim t_star) ≤ t_star := ht_star_mem.2
    linarith only [hnorm, hfb, hft]
  have ht_0_lt_star : -δ < t_star := by linarith only [ht_star_ge, hδ_pos]
  have hbelow_f : ∀ t ∈ Set.Ico (-δ) t_star, t < F.f (x_lim t) := by
    intro t ht
    by_contra hge
    push Not at hge
    have hmem : t ∈ E_exit := ⟨⟨ht.1, ht.2.le.trans ht_star_icc.2⟩, hge⟩
    have hle : t_star ≤ t := csInf_le hE_bdd hmem
    linarith only [hle, ht.2]
  have hfx_star_eq : F.f (x_lim t_star) = t_star := by
    apply le_antisymm ht_star_mem.2
    let t_apx : ℕ → ℝ := fun m => t_star - (t_star + δ) / ((m : ℝ) + 2)
    have hapx_ico : ∀ m : ℕ, t_apx m ∈ Set.Ico (-δ) t_star := by
      intro m
      have hpos : 0 < t_star + δ := by linarith only [ht_0_lt_star]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hden : (1 : ℝ) < (m : ℝ) + 2 := by linarith only [hm_nn]
      have hdiv_pos : 0 < (t_star + δ) / ((m : ℝ) + 2) := div_pos hpos (by positivity)
      have hdiv_lt : (t_star + δ) / ((m : ℝ) + 2) < t_star + δ :=
        div_lt_self hpos hden
      dsimp [t_apx]
      exact ⟨by linarith only [hdiv_lt], by linarith only [hdiv_pos]⟩
    have hapx_tend : Tendsto t_apx atTop (nhds t_star) := by
      have h1 : Tendsto (fun m : ℕ => (t_star + δ) / ((m : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [t_apx] using tendsto_const_nhds.sub h1
    have hapx_in : ∀ m : ℕ, t_apx m ∈ Set.Icc (-δ) 0 :=
      fun m => ⟨(hapx_ico m).1, (hapx_ico m).2.le.trans ht_star_icc.2⟩
    have hf_tend : Tendsto (fun m => F.f (x_lim (t_apx m))) atTop (nhds (F.f (x_lim t_star))) := by
      have hc_on : ContinuousOn (fun t => F.f (x_lim t)) (Set.Icc (-δ) 0) :=
        F.hf_lip.continuous.comp_continuousOn hxlim_contOn
      exact (hc_on.continuousWithinAt ht_star_icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hapx_tend
          (Eventually.of_forall hapx_in))
    exact le_of_tendsto_of_tendsto hapx_tend hf_tend
      (Eventually.of_forall fun m => (hbelow_f (t_apx m) (hapx_ico m)).le)
  -- 4. Positive prefix proper-time bound `(1 / 10) * δ ≤ L_sub k (-δ) b_pos`
  let L_sub : ℕ → ℝ → ℝ → ℝ := fun k a b => prefLen (φ k) b - prefLen (φ k) a
  have hL_add : ∀ a m b : ℝ, -δ ≤ a → a ≤ m → m ≤ b → b < t_star →
      ∀ᶠ k in atTop, L_sub k a b = L_sub k a m + L_sub k m b :=
    fun _ _ _ _ _ _ _ => Eventually.of_forall fun _ => by dsimp [L_sub]; ring
  let b_pos : ℝ := t_star - (1 / 100 : ℝ) * δ
  have hb_pos_ioo : b_pos ∈ Set.Ioo (-δ) t_star :=
    ⟨by dsimp [b_pos]; linarith only [ht_star_ge, hδ_pos],
      by dsimp [b_pos]; linarith only [hδ_pos]⟩
  have hL_pos : ∀ᶠ k in atTop, (1 / 10 : ℝ) * δ ≤ L_sub k (-δ) b_pos := by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (100 / δ)
    refine eventually_atTop.mpr ⟨K₀, fun k hk => ?_⟩
    have hφk_ge : (K₀ : ℝ) ≤ (φ k : ℝ) :=
      Nat.cast_le.mpr (le_trans hk (hφ_mono.id_le k))
    have h100_lt : 100 / δ < (φ k : ℝ) + 1 :=
      lt_of_lt_of_le hK₀ (by linarith only [hφk_ge])
    have herr_lt : 1 / ((φ k : ℝ) + 1) < (1 / 100 : ℝ) * δ := by
      have hpos1 : 0 < (φ k : ℝ) + 1 := by positivity
      have hm := (div_lt_iff₀ hδ_pos).mp h100_lt
      rw [div_lt_iff₀ hpos1]
      nlinarith only [hm]
    have hb_icc : b_pos ∈ Set.Icc (-δ) 0 :=
      ⟨hb_pos_ioo.1.le, hb_pos_ioo.2.le.trans ht_star_icc.2⟩
    have hsplit_len := (hw_seq_spec (φ k) b_pos hb_icc).2.1
    have hsuf_up := ((P_suf (φ k) b_pos hb_icc).chain_bounds F.hc_atlas hball_tgt hnear_box).2.2.2
    rw [(hw_seq_spec (φ k) b_pos hb_icc).1] at hsuf_up
    change (P_suf (φ k) b_pos hb_icc).length ≤ (11 / 10 : ℝ) * (0 - b_pos) at hsuf_up
    have htot_gt := hP_seq_gt (φ k)
    have hb_eq : b_pos = t_star - (1 / 100 : ℝ) * δ := rfl
    have hpref_b : prefLen (φ k) b_pos = (P_pref (φ k) b_pos hb_icc).length := by
      dsimp [prefLen]; simp only [hb_icc, ↓reduceDIte]
    dsimp [L_sub]
    rw [hpref_start (φ k), sub_zero, hpref_b]
    linarith only [hL_sup_ge, htot_gt, herr_lt, hsplit_len, hsuf_up, ht_star_ge, hb_eq, hδ_pos]
  -- 5. Limit curve `γ_lim` on `[-δ, t_star)` and local Whitehead geodesic convergence
  have hw_lim_U : ∀ t ∈ Set.Ico (-δ) t_star,
      joinTimeSpatial4 t (x_lim t) ∈ U_under := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (-δ) 0 := ⟨ht.1, ht.2.le.trans ht_star_icc.2⟩
    have hx_b := hlim_bdd t ht_icc
    have ht_abs : |t| ≤ δ := abs_le.mpr ⟨ht.1, (ht.2.le.trans ht_star_icc.2).trans hδ_pos.le⟩
    have hw_ball : joinTimeSpatial4 t (x_lim t) ∈ Metric.ball (0 : Vec4) R_box := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 := norm_joinTimeSpatial4_le_add_ms t (x_lim t)
      linarith only [h1, ht_abs, hx_b, hδ_le_R, hδ_pos]
    have hsp_eq : spatialProj4 (joinTimeSpatial4 t (x_lim t)) = x_lim t := by
      ext i; fin_cases i <;> rfl
    refine ⟨hw_ball, ?_, ?_, ?_⟩
    · rw [hsp_eq]; linarith only [hx_b, hδ_pos]
    · change -2 * δ < t; linarith only [ht.1, hδ_pos]
    · rw [hsp_eq]; exact hbelow_f t ht
  let γ_lim : ℝ → M := fun t => cp.symm (joinTimeSpatial4 t (x_lim t))
  have hγ_src : ∀ t ∈ Set.Ico (-δ) t_star, γ_lim t ∈ cp.source :=
    fun t ht => cp.map_target (hU_under_cp (hw_lim_U t ht))
  have hγ_cp_eq : ∀ t ∈ Set.Ico (-δ) t_star,
      cp (γ_lim t) = joinTimeSpatial4 t (x_lim t) :=
    fun t ht => cp.right_inv (hU_under_cp (hw_lim_U t ht))
  have hγ_ball : ∀ t ∈ Set.Ico (-δ) t_star,
      cp (γ_lim t) ∈ Metric.ball (0 : Vec4) R_box := by
    intro t ht; rw [hγ_cp_eq t ht]; exact (hw_lim_U t ht).1
  have hγ_T : ∀ t ∈ Set.Ico (-δ) t_star,
      g_ext.form (ι (γ_lim t)) (mfderiv I₄ I₄ ι (γ_lim t) (T.field (γ_lim t)))
        (AtlasChart.field F.c (basisVec4 0) (ι (γ_lim t))) < 0 :=
    fun t ht => hU_under_T _ (hw_lim_U t ht)
  have hγ_time : ∀ t ∈ Set.Ico (-δ) t_star, (cp (γ_lim t)) 0 = t := by
    intro t ht; rw [hγ_cp_eq t ht]; rfl
  have hno_lim : ∀ q : M, ¬ Tendsto γ_lim (nhdsWithin t_star (Set.Iio t_star)) (nhds q) := by
    intro q hq_tend
    have hι_tend1 : Tendsto (ι ∘ γ_lim) (nhdsWithin t_star (Set.Iio t_star)) (nhds (ι q)) :=
      hc0.smooth_emb.continuous.continuousAt.tendsto.comp hq_tend
    let w_exit : Vec4 := joinTimeSpatial4 t_star (x_lim t_star)
    have hw_exit_ball : w_exit ∈ Metric.ball (0 : Vec4) R_box := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 := norm_joinTimeSpatial4_le_add_ms t_star (x_lim t_star)
      have h2 := hlim_bdd t_star ht_star_icc
      have h3 : |t_star| ≤ δ :=
        abs_le.mpr ⟨ht_star_icc.1, ht_star_icc.2.trans hδ_pos.le⟩
      linarith only [h1, h2, h3, hδ_le_R, hδ_pos]
    have hw_exit_tgt : w_exit ∈ F.c.target := hball_tgt hw_exit_ball
    have hw_tend : Tendsto (fun t => joinTimeSpatial4 t (x_lim t))
        (nhdsWithin t_star (Set.Iio t_star)) (nhds w_exit) := by
      have hc_w : ContinuousOn (fun t => joinTimeSpatial4 t (x_lim t)) (Set.Icc (-δ) 0) :=
        continuous_joinTimeSpatial4_prod.comp_continuousOn
          (continuousOn_id.prodMk hxlim_contOn)
      have hev_icc : ∀ᶠ t in nhdsWithin t_star (Set.Iio t_star), t ∈ Set.Icc (-δ) 0 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_0_lt_star),
          self_mem_nhdsWithin] with t ht_lo ht_hi
        exact ⟨ht_lo.le, ht_hi.le.trans ht_star_icc.2⟩
      exact (hc_w.continuousWithinAt ht_star_icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) hev_icc)
    have hFc_cont : ContinuousAt F.c.symm w_exit :=
      F.c.continuousOn_symm.continuousAt (F.c.open_target.mem_nhds hw_exit_tgt)
    have hev_ι : (fun t => F.c.symm (joinTimeSpatial4 t (x_lim t))) =ᶠ[
        nhdsWithin t_star (Set.Iio t_star)] (ι ∘ γ_lim) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_0_lt_star),
        self_mem_nhdsWithin] with t ht_lo ht_hi
      exact (TruthMines.StrongCosmicCensorship.pullbackChart4_symm_ι
        (toSCProperC0_trap hc0) F.c F.hc_atlas F.x_def
        (hU_under_cp (hw_lim_U t ⟨ht_lo.le, ht_hi⟩))).symm
    have hι_tend2 : Tendsto (ι ∘ γ_lim) (nhdsWithin t_star (Set.Iio t_star))
        (nhds (F.c.symm w_exit)) :=
      (hFc_cont.tendsto.comp hw_tend).congr' hev_ι
    have : Filter.NeBot (nhdsWithin t_star (Set.Iio t_star)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
    have heq_ext : F.c.symm w_exit = ι q := tendsto_nhds_unique hι_tend2 hι_tend1
    have hx_star_cb : x_lim t_star ∈ Metric.closedBall (0 : Vec3) F.r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h2 := hlim_bdd t_star ht_star_icc
      linarith only [h2, hδ_le_r, hδ_pos]
    have hex := (F.hgraph_exit (x_lim t_star) hx_star_cb).2
    rw [joinTimeSpatial4_toSC_eq_trap, hfx_star_eq] at hex
    exact hex ⟨q, heq_ext.symm⟩
  -- 6. Verify local Whitehead geodesic convergence `h_loc_geo` on `[-δ, t_star)`
  let U_M : Set M := cp.source ∩ (cp ⁻¹' U_under)
  have hUM_open : IsOpen U_M :=
    cp.continuousOn.isOpen_inter_preimage cp.open_source hU_under_open
  have h_loc_geo : ∀ t ∈ Set.Ico (-δ) t_star,
      ∃ (R : ConvexNormalRegion D) (η_t : ℝ),
        0 < η_t ∧ t + η_t < t_star ∧
        ∀ a b : ℝ, -δ ≤ a → a < b → t - η_t < a → b < t + η_t →
          (∀ s ∈ Set.Icc a b, γ_lim s ∈ R.region) ∧
          ∃ c_ab : SmoothCurvePiece I₄ (γ_lim a) (γ_lim b),
            c_ab.start = 0 ∧ c_ab.finish = 1 ∧
            c_ab.IsFutureCausal T ∧ c_ab.IsAffineGeodesic D ∧
            MapsTo c_ab.curve (Set.Icc 0 1) R.region ∧
            Tendsto (fun k => L_sub k a b) atTop (nhds (c_ab.properTime g)) ∧
            StrictMonoOn (fun s => (cp (c_ab.curve s)) 0) (Set.Icc 0 1) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, c_ab.curve s = γ_lim ((cp (c_ab.curve s)) 0)) ∧
            c_ab.curve '' Set.Icc 0 1 = γ_lim '' Set.Icc a b := by
    intro t ht
    have hγt_UM : γ_lim t ∈ U_M :=
      ⟨hγ_src t ht, by rw [Set.mem_preimage, hγ_cp_eq t ht]; exact hw_lim_U t ht⟩
    obtain ⟨c_w, r_w, hc_w_atlas, _, _, hball_cw, _, hγt_R, hR_sub_UM, ⟨F_fam⟩⟩ :=
      whitehead_convex_normal_neighborhood D hreg (γ_lim t) hUM_open hγt_UM
    let R : ConvexNormalRegion D :=
      ⟨c_w, Metric.ball (c_w (γ_lim t)) r_w, hc_w_atlas, Metric.isOpen_ball, hball_cw, F_fam⟩
    have hR_src : R.region ⊆ cp.source := fun _ hq => (hR_sub_UM hq).1
    have hR_U : ∀ q ∈ R.region, cp q ∈ U_under := fun _ hq => (hR_sub_UM hq).2
    have hR_ball : ∀ q ∈ R.region, cp q ∈ Metric.ball (0 : Vec4) R_box :=
      fun q hq => (hR_U q hq).1
    have hR_T : ∀ q ∈ R.region,
        g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
          (AtlasChart.field F.c (basisVec4 0) (ι q)) < 0 := by
      intro q hq
      have h1 := hU_under_T (cp q) (hR_U q hq)
      rwa [cp.left_inv (hR_src hq)] at h1
    let V_R : Set Vec4 := cp '' R.region
    have hVR_open : IsOpen V_R :=
      cp.isOpen_image_of_subset_source R.isOpen_region hR_src
    have hwt_VR : joinTimeSpatial4 t (x_lim t) ∈ V_R :=
      ⟨γ_lim t, hγt_R, hγ_cp_eq t ht⟩
    obtain ⟨r_R, hr_R_pos, hball_VR⟩ :=
      Metric.mem_nhds_iff.mp (hVR_open.mem_nhds hwt_VR)
    let η_t : ℝ := min ((t_star - t) / 2) (r_R / 10)
    have hη_pos : 0 < η_t :=
      lt_min (half_pos (sub_pos.mpr ht.2)) (by linarith only [hr_R_pos])
    have htη_lt : t + η_t < t_star := by
      have h1 : η_t ≤ (t_star - t) / 2 := min_le_left _ _
      linarith only [h1, ht.2]
    have hη_le_r : η_t ≤ r_R / 10 := min_le_right _ _
    refine ⟨R, η_t, hη_pos, htη_lt, fun a b ha_lo hab ha_gt hb_lt => ?_⟩
    have hw_in_r2 : ∀ s ∈ Set.Icc a b,
        joinTimeSpatial4 s (x_lim s) ∈ Metric.ball (joinTimeSpatial4 t (x_lim t)) (r_R / 2) := by
      intro s hs
      have hs_icc : s ∈ Set.Icc (-δ) 0 :=
        ⟨ha_lo.trans hs.1, (hs.2.trans_lt (hb_lt.trans htη_lt)).le.trans ht_star_icc.2⟩
      have ht_icc : t ∈ Set.Icc (-δ) 0 := ⟨ht.1, ht.2.le.trans ht_star_icc.2⟩
      have hst_abs : |s - t| < η_t :=
        abs_lt.mpr ⟨by linarith only [ha_gt, hs.1], by linarith only [hb_lt, hs.2]⟩
      have hdiff_eq : joinTimeSpatial4 s (x_lim s) - joinTimeSpatial4 t (x_lim t) =
          joinTimeSpatial4 (s - t) (x_lim s - x_lim t) := by
        ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [joinTimeSpatial4]
      rw [Metric.mem_ball, dist_eq_norm, hdiff_eq]
      have h1 := norm_joinTimeSpatial4_le_add_ms (s - t) (x_lim s - x_lim t)
      have h2 := hlim_lip t ht_icc s hs_icc
      linarith only [h1, h2, hst_abs, hη_le_r, hr_R_pos]
    have hsymm_VR : ∀ {z : Vec4}, z ∈ V_R → z ∈ cp.target ∧ cp.symm z ∈ R.region := by
      rintro z ⟨q, hq_R, rfl⟩
      exact ⟨cp.map_source (hR_src hq_R), by rw [cp.left_inv (hR_src hq_R)]; exact hq_R⟩
    have hγ_R : ∀ s ∈ Set.Icc a b, γ_lim s ∈ R.region := by
      intro s hs
      exact (hsymm_VR (hball_VR (Metric.ball_subset_ball (by linarith only [hr_R_pos])
        (hw_in_r2 s hs)))).2
    -- Subinterval radial-time convergence for any `u₁ ≤ u₂` in `[a, b]`
    have h_rad_conv : ∀ (u₁ u₂ : ℝ) (hu₁ : a ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ b),
        let p₁ : R.region := ⟨γ_lim u₁, hγ_R u₁ ⟨hu₁, hu₁₂.trans hu₂⟩⟩
        let p₂ : R.region := ⟨γ_lim u₂, hγ_R u₂ ⟨hu₁.trans hu₁₂, hu₂⟩⟩
        (p₁, p₂) ∈ R.causalPairs T ∧
        Tendsto (fun k => L_sub k u₁ u₂) atTop (nhds (R.radialTime (G := g) (p₁, p₂))) := by
      intro u₁ u₂ hu₁ hu₁₂ hu₂ p₁ p₂
      rcases hu₁₂.eq_or_lt with rfl | hlt_u
      · have hp_same : p₁ = p₂ := rfl
        rw [hp_same]
        let hnil : T.CausalChainWithin R.region p₂.1 p₂.1 := .nil p₂.1 p₂.2
        have hpair : (p₂, p₂) ∈ R.causalPairs T :=
          (R.causalPairs_iff T hmet htor (p₂, p₂)).2 hnil.causalWithin
        have hrad_ge : 0 ≤ R.radialTime (G := g) (p₂, p₂) := by
          have hb := R.chain_bound T hmet htor p₂ p₂ hnil
          simpa [hnil, TimeOrientation.CausalChainWithin.length] using hb
        obtain ⟨Q_xx, hQ_len⟩ := exists_chain_within_region_eq_radialTime4 R hmet htor p₂ p₂ hpair
        obtain ⟨P_xx, hP_len, _⟩ :=
          pushforwardCausalChain4 hc0 F.hc_atlas hnear_box F.x_def hR_src hR_ball hR_T Q_xx
        have hP_up := (P_xx.chain_bounds F.hc_atlas hball_tgt hnear_box).2.2.2
        have hrad_le : R.radialTime (G := g) (p₂, p₂) ≤ 0 := by
          rw [← hQ_len, ← hP_len]
          linarith only [hP_up]
        have hrad_zero : R.radialTime (G := g) (p₂, p₂) = 0 := le_antisymm hrad_le hrad_ge
        refine ⟨hpair, ?_⟩
        rw [hrad_zero]
        simp [L_sub]
      · obtain ⟨K_u, hK_u⟩ := hunif (r_R / 2) (half_pos hr_R_pos)
        have hu₁_icc : u₁ ∈ Set.Icc (-δ) 0 :=
          ⟨ha_lo.trans hu₁, (hlt_u.le.trans_lt (hu₂.trans_lt (hb_lt.trans htη_lt))).le.trans
            ht_star_icc.2⟩
        have hu₂_icc : u₂ ∈ Set.Icc (-δ) 0 :=
          ⟨ha_lo.trans (hu₁.trans hlt_u.le),
            (hu₂.trans_lt (hb_lt.trans htη_lt)).le.trans ht_star_icc.2⟩
        have hw_k_VR : ∀ k ≥ K_u, ∀ s ∈ Set.Icc u₁ u₂, w_seq (φ k) s ∈ V_R := by
          intro k hk s hs
          have hs_ab : s ∈ Set.Icc a b := ⟨hu₁.trans hs.1, hs.2.trans hu₂⟩
          have hs_icc : s ∈ Set.Icc (-δ) 0 :=
            ⟨hu₁_icc.1.trans hs.1, hs.2.trans hu₂_icc.2⟩
          apply hball_VR
          rw [Metric.mem_ball, dist_eq_norm]
          have hw_eq := hw_seq_eta (φ k) s hs_icc
          have hdiff1 : ‖w_seq (φ k) s - joinTimeSpatial4 s (x_lim s)‖ < r_R / 2 := by
            have hd_eq : w_seq (φ k) s - joinTimeSpatial4 s (x_lim s) =
                joinTimeSpatial4 0 (x_seq (φ k) s - x_lim s) := by
              rw [hw_eq]; ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [joinTimeSpatial4]
            rw [hd_eq]
            have hn1 := norm_joinTimeSpatial4_le_add_ms 0 (x_seq (φ k) s - x_lim s)
            rw [abs_zero, zero_add] at hn1
            exact lt_of_le_of_lt hn1 (hK_u k hk s hs_icc)
          have hdiff2 : ‖joinTimeSpatial4 s (x_lim s) - joinTimeSpatial4 t (x_lim t)‖ <
              r_R / 2 := by
            simpa [Metric.mem_ball, dist_eq_norm] using hw_in_r2 s hs_ab
          let d₁ : Vec4 := w_seq (φ k) s - joinTimeSpatial4 s (x_lim s)
          let d₂ : Vec4 := joinTimeSpatial4 s (x_lim s) - joinTimeSpatial4 t (x_lim t)
          have hsp_d : w_seq (φ k) s - joinTimeSpatial4 t (x_lim t) = d₁ + d₂ := by
            dsimp [d₁, d₂]; abel
          rw [hsp_d]
          linarith only [norm_add_le d₁ d₂, hdiff1, hdiff2]
        let pair_seq : ℕ → R.region × R.region := fun k =>
          if hk : K_u ≤ k then
            (⟨cp.symm (w_seq (φ k) u₁),
                (hsymm_VR (hw_k_VR k hk u₁ ⟨le_rfl, hlt_u.le⟩)).2⟩,
             ⟨cp.symm (w_seq (φ k) u₂),
                (hsymm_VR (hw_k_VR k hk u₂ ⟨hlt_u.le, le_rfl⟩)).2⟩)
          else (p₁, p₂)
        -- Bounds `|L_sub k u₁ u₂ - R.radialTime (pair_seq k)| ≤ 2 / ((φ k : ℝ) + 1)` for `k ≥ K_u`
        have h_pair_est : ∀ k ≥ K_u,
            pair_seq k ∈ R.causalPairs T ∧
            |L_sub k u₁ u₂ - R.radialTime (G := g) (pair_seq k)| ≤
              2 / ((φ k : ℝ) + 1) := by
          intro k hk
          have hps_eq : pair_seq k =
              (⟨cp.symm (w_seq (φ k) u₁),
                  (hsymm_VR (hw_k_VR k hk u₁ ⟨le_rfl, hlt_u.le⟩)).2⟩,
               ⟨cp.symm (w_seq (φ k) u₂),
                  (hsymm_VR (hw_k_VR k hk u₂ ⟨hlt_u.le, le_rfl⟩)).2⟩) := by
            dsimp [pair_seq]; simp only [hk, ↓reduceDIte]
          rw [hps_eq]
          let xk : R.region :=
            ⟨cp.symm (w_seq (φ k) u₁), (hsymm_VR (hw_k_VR k hk u₁ ⟨le_rfl, hlt_u.le⟩)).2⟩
          let yk : R.region :=
            ⟨cp.symm (w_seq (φ k) u₂), (hsymm_VR (hw_k_VR k hk u₂ ⟨hlt_u.le, le_rfl⟩)).2⟩
          change (xk, yk) ∈ R.causalPairs T ∧
            |L_sub k u₁ u₂ - R.radialTime (G := g) (xk, yk)| ≤ 2 / ((φ k : ℝ) + 1)
          have hu1_in_pref2 : u₁ ∈ Set.Icc (w_start 0) ((w_seq (φ k) u₂) 0) := by
            rw [(hw_seq_spec (φ k) u₂ hu₂_icc).1]
            exact ⟨hu₁_icc.1, hlt_u.le⟩
          obtain ⟨z₁_k, P_0u1', Q_u1u2, hz1_0, hpref2_len, him_0u1', him_Q⟩ :=
            (P_pref (φ k) u₂ hu₂_icc).split_at_time F.hc_atlas hball_tgt hnear_box hu1_in_pref2
          have hz1_in_seq : z₁_k ∈ (P_seq (φ k)).image :=
            (hw_seq_spec (φ k) u₂ hu₂_icc).2.2.1 (him_0u1' P_0u1'.finish_mem_image)
          have hz1_eq : z₁_k = w_seq (φ k) u₁ :=
            (P_seq (φ k)).eq_of_mem_image_of_time_eq F.hc_atlas hball_tgt hnear_box
              hz1_in_seq (hw_seq_spec (φ k) u₁ hu₁_icc).2.2.2.2
              (hz1_0.trans ((hw_seq_spec (φ k) u₁ hu₁_icc).1).symm)
          subst z₁_k
          have hε_k_gt := hP_seq_gt (φ k)
          -- Compare `P_0u1'.length` and `(P_pref (φ k) u₁ hu₁_icc).length`
          have hcomp1 : (P_0u1'.append (P_suf (φ k) u₁ hu₁_icc)).length ≤ L_sup :=
            le_csSup hS_bdd ⟨_, rfl⟩
          rw [ExtCausalChain4.length_append] at hcomp1
          have hseq1_len := (hw_seq_spec (φ k) u₁ hu₁_icc).2.1
          have hcomp2 : (((P_pref (φ k) u₁ hu₁_icc).append Q_u1u2).append
              (P_suf (φ k) u₂ hu₂_icc)).length ≤ L_sup :=
            le_csSup hS_bdd ⟨_, rfl⟩
          rw [ExtCausalChain4.length_append, ExtCausalChain4.length_append] at hcomp2
          have hseq2_len := (hw_seq_spec (φ k) u₂ hu₂_icc).2.1
          -- Pull `Q_u1u2` back to `R.region`
          have hQ_VR : ∀ z ∈ Q_u1u2.image, z ∈ V_R := by
            intro z hz
            have hz_bds := Q_u1u2.mem_image_time_bounds F.hc_atlas hball_tgt hnear_box hz
            rw [(hw_seq_spec (φ k) u₁ hu₁_icc).1, (hw_seq_spec (φ k) u₂ hu₂_icc).1] at hz_bds
            have hz_seq : z ∈ (P_seq (φ k)).image :=
              (hw_seq_spec (φ k) u₂ hu₂_icc).2.2.1 (him_Q hz)
            have hz_icc : z 0 ∈ Set.Icc (-δ) 0 :=
              ⟨hu₁_icc.1.trans hz_bds.1, hz_bds.2.trans hu₂_icc.2⟩
            have hz_eq : z = w_seq (φ k) (z 0) :=
              (P_seq (φ k)).eq_of_mem_image_of_time_eq F.hc_atlas hball_tgt hnear_box
                hz_seq (hw_seq_spec (φ k) (z 0) hz_icc).2.2.2.2
                ((hw_seq_spec (φ k) (z 0) hz_icc).1).symm
            rw [hz_eq]
            exact hw_k_VR k hk (z 0) hz_bds
          obtain ⟨Q_M, hQM_len⟩ :=
            pullbackExtChain4 hc0 F.hc_atlas hnear_box F.x_def R.region Q_u1u2
              (fun z hz => (hsymm_VR (hQ_VR z hz)).1)
              (fun z hz => (hsymm_VR (hQ_VR z hz)).2)
              (fun z hz => hR_T _ (hsymm_VR (hQ_VR z hz)).2)
          have hpair_k : (xk, yk) ∈ R.causalPairs T :=
            (R.causalPairs_iff T hmet htor (xk, yk)).2 Q_M.causalWithin
          have hQ_le_rad : Q_u1u2.length ≤ R.radialTime (G := g) (xk, yk) := by
            rw [← hQM_len]
            exact R.chain_bound T hmet htor xk yk Q_M
          -- Push Whitehead radial geodesic back to `ExtCausalChain4` for the lower bound
          obtain ⟨Q_rad_M, hQradM_len⟩ :=
            exists_chain_within_region_eq_radialTime4 R hmet htor xk yk hpair_k
          obtain ⟨Q_rad_ext, hQrad_len, _⟩ :=
            pushforwardCausalChain4 hc0 F.hc_atlas hnear_box F.x_def
              hR_src hR_ball hR_T Q_rad_M
          have hcp_xk : cp xk.1 = w_seq (φ k) u₁ :=
            cp.right_inv (hsymm_VR (hw_k_VR k hk u₁ ⟨le_rfl, hlt_u.le⟩)).1
          have hcp_yk : cp yk.1 = w_seq (φ k) u₂ :=
            cp.right_inv (hsymm_VR (hw_k_VR k hk u₂ ⟨hlt_u.le, le_rfl⟩)).1
          have hex_Qrad' : ∃ Q_rad' : ExtCausalChain4 g_ext F.c R_box
              (w_seq (φ k) u₁) (w_seq (φ k) u₂),
              Q_rad'.length = R.radialTime (G := g) (xk, yk) := by
            rw [← hcp_xk, ← hcp_yk]
            exact ⟨Q_rad_ext, hQrad_len.trans hQradM_len⟩
          obtain ⟨Q_rad', hQrad'_len⟩ := hex_Qrad'
          have hcomp3 : ((P_0u1'.append Q_rad').append
              (P_suf (φ k) u₂ hu₂_icc)).length ≤ L_sup :=
            le_csSup hS_bdd ⟨_, rfl⟩
          rw [ExtCausalChain4.length_append, ExtCausalChain4.length_append, hQrad'_len] at hcomp3
          have hLsub_eq : L_sub k u₁ u₂ =
              (P_pref (φ k) u₂ hu₂_icc).length - (P_pref (φ k) u₁ hu₁_icc).length := by
            dsimp [L_sub, prefLen]
            simp only [hu₁_icc, hu₂_icc, ↓reduceDIte]
          refine ⟨hpair_k, abs_le.mpr ⟨?_, ?_⟩⟩
          · rw [hLsub_eq]
            have herr_eq : 2 / ((φ k : ℝ) + 1) = 1 / ((φ k : ℝ) + 1) + 1 / ((φ k : ℝ) + 1) := by
              ring
            linarith only [herr_eq, hpref2_len, hseq2_len, hε_k_gt, hcomp2, hcomp3]
          · rw [hLsub_eq]
            have hε_pos : 0 < 1 / ((φ k : ℝ) + 1) := by positivity
            have herr_eq : 2 / ((φ k : ℝ) + 1) = 1 / ((φ k : ℝ) + 1) + 1 / ((φ k : ℝ) + 1) := by
              ring
            linarith only [herr_eq, hε_pos, hpref2_len, hseq1_len, hε_k_gt, hcomp1, hQ_le_rad]
        -- Continuity `pair_seq k → (p₁, p₂)` in `R.region × R.region`
        have h_wseq_tend : ∀ u ∈ Set.Icc (-δ) 0,
            Tendsto (fun k => w_seq (φ k) u) atTop (nhds (joinTimeSpatial4 u (x_lim u))) := by
          intro u hu
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N_ε, hN_ε⟩ := hunif ε hε
          refine ⟨N_ε, fun k hk => ?_⟩
          rw [dist_eq_norm, hw_seq_eta (φ k) u hu]
          have hd_eq : joinTimeSpatial4 u (x_seq (φ k) u) - joinTimeSpatial4 u (x_lim u) =
              joinTimeSpatial4 0 (x_seq (φ k) u - x_lim u) := by
            ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [joinTimeSpatial4]
          rw [hd_eq]
          have hn1 := norm_joinTimeSpatial4_le_add_ms 0 (x_seq (φ k) u - x_lim u)
          rw [abs_zero, zero_add] at hn1
          exact lt_of_le_of_lt hn1 (hN_ε k hk u hu)
        have h_pair_tend : Tendsto pair_seq atTop (nhds (p₁, p₂)) := by
          have hc1 : ContinuousAt cp.symm (joinTimeSpatial4 u₁ (x_lim u₁)) :=
            cp.continuousOn_symm.continuousAt
              (cp.open_target.mem_nhds
                (hU_under_cp (hw_lim_U u₁ ⟨hu₁_icc.1,
                  hlt_u.trans (hu₂.trans_lt (hb_lt.trans htη_lt))⟩)))
          have hc2 : ContinuousAt cp.symm (joinTimeSpatial4 u₂ (x_lim u₂)) :=
            cp.continuousOn_symm.continuousAt
              (cp.open_target.mem_nhds
                (hU_under_cp (hw_lim_U u₂ ⟨hu₂_icc.1,
                  hu₂.trans_lt (hb_lt.trans htη_lt)⟩)))
          have ht1 : Tendsto (fun k => (pair_seq k).1.1) atTop (nhds p₁.1) := by
            refine (hc1.tendsto.comp (h_wseq_tend u₁ hu₁_icc)).congr' ?_
            filter_upwards [eventually_ge_atTop K_u] with k hk
            dsimp [pair_seq]; simp only [hk, ↓reduceDIte]
          have ht2 : Tendsto (fun k => (pair_seq k).2.1) atTop (nhds p₂.1) := by
            refine (hc2.tendsto.comp (h_wseq_tend u₂ hu₂_icc)).congr' ?_
            filter_upwards [eventually_ge_atTop K_u] with k hk
            dsimp [pair_seq]; simp only [hk, ↓reduceDIte]
          exact (tendsto_subtype_rng.mpr ht1).prodMk_nhds (tendsto_subtype_rng.mpr ht2)
        have hpair_lim : (p₁, p₂) ∈ R.causalPairs T :=
          (R.isClosed_causalPairs T).mem_of_tendsto h_pair_tend
            (by filter_upwards [eventually_ge_atTop K_u] with k hk; exact (h_pair_est k hk).1)
        have hrad_tend : Tendsto (fun k => R.radialTime (G := g) (pair_seq k))
            atTop (nhds (R.radialTime (G := g) (p₁, p₂))) :=
          (R.radialTime_continuous.tendsto (p₁, p₂)).comp h_pair_tend
        have herr_tend : Tendsto (fun k : ℕ => 2 / ((φ k : ℝ) + 1)) atTop (nhds 0) := by
          have hφ_atTop : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop hφ_atTop
        have hdiff_tend : Tendsto
            (fun k => L_sub k u₁ u₂ - R.radialTime (G := g) (pair_seq k))
            atTop (nhds 0) := by
          refine squeeze_zero_norm' ?_ herr_tend
          filter_upwards [eventually_ge_atTop K_u] with k hk
          rw [Real.norm_eq_abs]
          exact (h_pair_est k hk).2
        have hL_tend : Tendsto (fun k => L_sub k u₁ u₂)
            atTop (nhds (R.radialTime (G := g) (p₁, p₂))) := by
          simpa using hdiff_tend.add hrad_tend
        exact ⟨hpair_lim, hL_tend⟩
    -- Apply `local_radial_additivity_implies_affine_geodesic4`
    have hadd_rad : ∀ m : ℝ, (hm : m ∈ Set.Icc a b) →
        R.radialTime (G := g) (⟨γ_lim a, hγ_R a ⟨le_rfl, hab.le⟩⟩, ⟨γ_lim m, hγ_R m hm⟩) +
          R.radialTime (G := g) (⟨γ_lim m, hγ_R m hm⟩, ⟨γ_lim b, hγ_R b ⟨hab.le, le_rfl⟩⟩) =
        R.radialTime (G := g) (⟨γ_lim a, hγ_R a ⟨le_rfl, hab.le⟩⟩,
          ⟨γ_lim b, hγ_R b ⟨hab.le, le_rfl⟩⟩) := by
      intro m hm
      have ht_am := (h_rad_conv a m le_rfl hm.1 hm.2).2
      have ht_mb := (h_rad_conv m b hm.1 hm.2 le_rfl).2
      have ht_ab := (h_rad_conv a b le_rfl hab.le le_rfl).2
      have ht_sum : Tendsto (fun k => L_sub k a b) atTop
          (nhds (R.radialTime (G := g)
              (⟨γ_lim a, hγ_R a ⟨le_rfl, hab.le⟩⟩, ⟨γ_lim m, hγ_R m hm⟩) +
            R.radialTime (G := g)
              (⟨γ_lim m, hγ_R m hm⟩, ⟨γ_lim b, hγ_R b ⟨hab.le, le_rfl⟩⟩))) := by
        refine (ht_am.add ht_mb).congr' ?_
        filter_upwards [hL_add a m b ha_lo hm.1 hm.2 (hb_lt.trans htη_lt)] with k hk
        exact hk.symm
      exact tendsto_nhds_unique ht_sum ht_ab
    obtain ⟨c_ab, hc_st, hc_fi, hc_fc, hc_geo, hc_maps, hc_pt, hc_strict, hc_param, hc_img⟩ :=
      local_radial_additivity_implies_affine_geodesic4 R hmet htor hc0 F.hc_atlas hball_tgt
        hnear_box F.x_def hR_src hR_ball hR_T hab hγ_R
        (fun s hs => hγ_time s ⟨ha_lo.trans hs.1, hs.2.trans_lt (hb_lt.trans htη_lt)⟩)
        (fun m hm => (h_rad_conv a m le_rfl hm.1 hm.2).1)
        (fun m hm => (h_rad_conv m b hm.1 hm.2 le_rfl).1)
        hadd_rad
    refine ⟨hγ_R, c_ab, hc_st, hc_fi, hc_fc, hc_geo, hc_maps, ?_, hc_strict, hc_param, hc_img⟩
    rw [hc_pt]
    exact (h_rad_conv a b le_rfl hab.le le_rfl).2
  -- 7. Contradict exterior completeness outside `B_int` to obtain `t_hit ∈ [-δ, t_star)` in `B_int`
  obtain ⟨t_hit, ht_hit_ico, hγ_hit⟩ :=
    exists_hit_in_B_int_of_local_whitehead_limit4 hreg hmet hcomp hc0 F.hc_atlas hball_tgt
      hnear_box F.x_def ht_0_lt_star hb_pos_ioo hδ_pos hγ_src hγ_ball hγ_T hγ_time
      hno_lim hL_add hL_pos h_loc_geo
  -- 8. Propagate `B_int` upwards along vertical rays above an open ball around `x_hit := x_lim t_hit`
  let x_hit : Vec3 := x_lim t_hit
  have ht_hit_lt_f : t_hit < F.f x_hit := hbelow_f t_hit ht_hit_ico
  have hxhit_norm : ‖x_hit‖ ≤ (21 / 20 : ℝ) * δ :=
    hlim_bdd t_hit ⟨ht_hit_ico.1, ht_hit_ico.2.le.trans ht_star_icc.2⟩
  let V_hit : Set Vec4 := U_under ∩ (cp.symm ⁻¹' B_int)
  have hV_hit_open : IsOpen V_hit := by
    have h1 : IsOpen (cp.target ∩ (cp.symm ⁻¹' B_int)) :=
      cp.continuousOn_symm.isOpen_inter_preimage cp.open_target hB_future.1
    have heq : V_hit = U_under ∩ (cp.target ∩ (cp.symm ⁻¹' B_int)) := by
      ext w; simp only [V_hit, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hU_under_cp h1, h2⟩, fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩⟩
    rw [heq]
    exact hU_under_open.inter h1
  have hwhit_V : joinTimeSpatial4 t_hit x_hit ∈ V_hit :=
    ⟨hw_lim_U t_hit ht_hit_ico, hγ_hit⟩
  obtain ⟨r_hit, hr_hit_pos, hball_Vhit⟩ :=
    Metric.mem_nhds_iff.mp (hV_hit_open.mem_nhds hwhit_V)
  let ρ_hit : ℝ := min (r_hit / 2) (δ / 4)
  have hρ_pos : 0 < ρ_hit := lt_min (half_pos hr_hit_pos) (by linarith only [hδ_pos])
  have hρ_le_r : ρ_hit ≤ r_hit / 2 := min_le_left _ _
  have hρ_le_δ : ρ_hit ≤ δ / 4 := min_le_right _ _
  let ε_hit : ℝ := min ((F.f x_hit - t_hit) / 2) (δ / 2)
  have hε_pos : 0 < ε_hit :=
    lt_min (half_pos (sub_pos.mpr ht_hit_lt_f)) (half_pos hδ_pos)
  have hε_le_gap : ε_hit ≤ (F.f x_hit - t_hit) / 2 := min_le_left _ _
  have hε_le_δ : ε_hit ≤ δ / 2 := min_le_right _ _
  have hfx_hit_abs : |F.f x_hit| ≤ (42 / 20 : ℝ) * δ := by
    have h1 := hf_abs_bound x_hit
    linarith only [h1, hxhit_norm]
  refine recenter_trappedUnderGraphBoundaryChart4 F x_hit hε_pos hρ_pos ?_ ?_ ?_
  · intro t' ht' y' hy'
    rw [Metric.mem_ball, dist_zero_right]
    have ht'_abs : |t'| ≤ ε_hit := abs_le.mpr ht'
    have hy'_norm : ‖y'‖ ≤ ρ_hit := by simpa [Metric.mem_closedBall, dist_zero_right] using hy'
    have hxy_norm : ‖y' + x_hit‖ ≤ ρ_hit + (21 / 20 : ℝ) * δ :=
      (norm_add_le y' x_hit).trans (add_le_add hy'_norm hxhit_norm)
    have ht_abs : |t' + F.f x_hit| ≤ ε_hit + (42 / 20 : ℝ) * δ :=
      (abs_add_le t' (F.f x_hit)).trans (add_le_add ht'_abs hfx_hit_abs)
    have h1 := norm_joinTimeSpatial4_le_add_ms (t' + F.f x_hit) (y' + x_hit)
    linarith only [h1, hxy_norm, ht_abs, hρ_le_δ, hε_le_δ, hδ_le_R, hR_box_lt, hδ_pos]
  · intro y' hy'
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy'_norm : ‖y'‖ ≤ ρ_hit := by simpa [Metric.mem_closedBall, dist_zero_right] using hy'
    have hxy_norm : ‖y' + x_hit‖ ≤ ρ_hit + (21 / 20 : ℝ) * δ :=
      (norm_add_le y' x_hit).trans (add_le_add hy'_norm hxhit_norm)
    linarith only [hxy_norm, hρ_le_δ, hδ_le_r, hδ_pos]
  · intro y' hy' t' ht'
    let x : Vec3 := y' + x_hit
    let t : ℝ := t' + F.f x_hit
    have hy'_norm : ‖y'‖ < ρ_hit := by simpa [Metric.mem_ball, dist_zero_right] using hy'
    have hx_norm : ‖x‖ < (26 / 20 : ℝ) * δ := by
      have h1 := (norm_add_le y' x_hit).trans_lt (add_lt_add_of_lt_of_le hy'_norm hxhit_norm)
      dsimp [x]; linarith only [h1, hρ_le_δ]
    have ht_gt_hit : t_hit < t := by
      dsimp [t]; linarith only [ht'.1, hε_le_gap, ht_hit_lt_f]
    have ht_lt_fx : t < F.f x := by
      dsimp [t, x]; linarith only [ht'.2]
    have hfx_abs : |F.f x| ≤ (52 / 20 : ℝ) * δ := by
      have h1 := hf_abs_bound x
      linarith only [h1, hx_norm]
    have hseg_U : ∀ s ∈ Set.Icc t_hit t, joinTimeSpatial4 s x ∈ U_under := by
      intro s hs
      have hs_lo : -δ ≤ s := ht_hit_ico.1.trans hs.1
      have hs_hi : s < (52 / 20 : ℝ) * δ :=
        (hs.2.trans_lt ht_lt_fx).trans_le (abs_le.mp hfx_abs).2
      have hs_abs : |s| ≤ (52 / 20 : ℝ) * δ :=
        abs_le.mpr ⟨by linarith only [hs_lo, hδ_pos], hs_hi.le⟩
      have hs_ball : joinTimeSpatial4 s x ∈ Metric.ball (0 : Vec4) R_box := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 := norm_joinTimeSpatial4_le_add_ms s x
        linarith only [h1, hs_abs, hx_norm, hδ_le_R, hδ_pos]
      have hsp_x : spatialProj4 (joinTimeSpatial4 s x) = x := by
        ext i; fin_cases i <;> rfl
      refine ⟨hs_ball, ?_, ?_, ?_⟩
      · rw [hsp_x]; linarith only [hx_norm, hδ_pos]
      · change -2 * δ < s; linarith only [hs_lo, hδ_pos]
      · rw [hsp_x]; exact hs.2.trans_lt ht_lt_fx
    -- Base point `(t_hit, x)` lies in `V_hit`, so `cp.symm (joinTimeSpatial4 t_hit x) ∈ B_int`
    have hbase_V : joinTimeSpatial4 t_hit x ∈ V_hit := by
      apply hball_Vhit
      rw [Metric.mem_ball, dist_eq_norm]
      have hd_eq : joinTimeSpatial4 t_hit x - joinTimeSpatial4 t_hit x_hit =
          joinTimeSpatial4 0 y' := by
        dsimp [x]; ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [joinTimeSpatial4]
      rw [hd_eq]
      have h1 := norm_joinTimeSpatial4_le_add_ms 0 y'
      rw [abs_zero, zero_add] at h1
      linarith only [h1, hy'_norm, hρ_le_r, hr_hit_pos]
    have hbase_B : cp.symm (joinTimeSpatial4 t_hit x) ∈ B_int := hbase_V.2
    -- Vertical causal piece from `(t_hit, x)` to `(t, x)` pulls back to a future-causal curve in `M`
    obtain ⟨p_v, hpv_st, hpv_fi, hpv_curve, _⟩ :=
      exists_verticalExtPiece4 g_ext F.hc_atlas hball_tgt hnear_box x ht_gt_hit
        (fun s hs => (hseg_U s hs).1)
    obtain ⟨c_M, _, _, _, hcM_fc, _⟩ :=
      pullbackExtPiece4 hc0 F.hc_atlas hnear_box F.x_def p_v
        (fun s hs => by
          rw [hpv_st, hpv_fi] at hs; rw [hpv_curve s]
          exact hU_under_cp (hseg_U s hs))
        (fun s hs => by
          rw [hpv_st, hpv_fi] at hs; rw [hpv_curve s]
          exact hU_under_T _ (hseg_U s hs))
    have htarget_B : cp.symm (joinTimeSpatial4 t x) ∈ B_int :=
      hB_future.2 _ hbase_B _ (Relation.ReflTransGen.single ⟨c_M, hcM_fc⟩)
    refine ⟨hU_under_collar (hseg_U t ⟨ht_gt_hit.le, le_rfl⟩), ?_⟩
    refine ⟨cp.symm (joinTimeSpatial4 t x), htarget_B, ?_⟩
    exact TruthMines.StrongCosmicCensorship.pullbackChart4_symm_ι
      (toSCProperC0_trap hc0) F.c F.hc_atlas F.x_def
      (hU_under_cp (hseg_U t ⟨ht_gt_hit.le, le_rfl⟩))

end ExteriorBoundaryTrapConstruction


/-! ### 5. Global Future-Timelike-Completeness `C⁰` and `C⁰ ∩ W^{1,2}_loc` Inextendibility -/

/-- **Galloway–Ling–Sbierski Theorem 3.6 (`futureBoundary4_eq_empty_of_futureTimelikeComplete`)**:
Every globally hyperbolic, future-timelike-geodesically-complete 4D Lorentzian spacetime `(M, g, T)`
has empty future timelike boundary `futureBoundary4 g T g_ext ι = ∅` in every proper `C⁰`
Lorentzian extension `(M_ext, g_ext, ι)`. -/
public theorem futureBoundary4_eq_empty_of_futureTimelikeComplete
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    (h_comp : IsFutureTimelikeGeodesicallyComplete4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι) :
    futureBoundary4 g T g_ext ι = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p_ext hp_ext
  have hB_empty : IsOpenFutureSet4 T (∅ : Set M) := ⟨isOpen_empty, fun _ hp => False.elim hp⟩
  obtain ⟨B_ug, htrap⟩ := exists_trappedUnderGraphBoundaryChart4_of_exteriorTimelikeComplete
    h_gh hB_empty h_comp.exteriorEmpty hc0 ⟨p_ext, hp_ext⟩
  have h0_ball : (0 : Vec3) ∈ Metric.ball (0 : Vec3) B_ug.r := by
    simp [B_ug.hr_pos]
  have hf0_lo : -B_ug.ε₀ < B_ug.f 0 := by
    have hb := (B_ug.hf_bounds 0 (Metric.mem_closedBall_self B_ug.hr_pos.le)).1
    linarith [B_ug.hε₀_pos]
  let t_mid : ℝ := (-B_ug.ε₀ + B_ug.f 0) / 2
  have ht_mid : t_mid ∈ Set.Ioo (-B_ug.ε₀) (B_ug.f 0) := by
    dsimp [t_mid]; constructor <;> linarith
  have hmem := htrap 0 h0_ball t_mid ht_mid
  simp at hmem

/-- **Global Future-Timelike-Completeness `C⁰ ∩ W^{1,2}_loc` Inextendibility
(`not_isFutureC0W12LocExtendible4_of_futureTimelikeComplete`)**:
Every globally hyperbolic, future-timelike-geodesically-complete 4D Lorentzian spacetime `(M, g, T)`
is future-inextendible in `C⁰ ∩ W^{1,2}_loc`. -/
public theorem not_isFutureC0W12LocExtendible4_of_futureTimelikeComplete
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    (h_comp : IsFutureTimelikeGeodesicallyComplete4 g T) :
    ¬ IsFutureC0W12LocExtendible4 g T := by
  rintro ⟨M_ext, ts, hT2, hSC, hConn, cs, hMan, g_ext, ι, hproper, hne⟩
  let _ : TopologicalSpace M_ext := ts
  let _ : ChartedSpace Vec4 M_ext := cs
  have hempty := futureBoundary4_eq_empty_of_futureTimelikeComplete
    h_gh h_comp hproper.toProperC0
  rw [hempty] at hne
  exact Set.not_nonempty_empty hne

end TruthMines.Results.CompactPastVacuumCauchyHorizon
