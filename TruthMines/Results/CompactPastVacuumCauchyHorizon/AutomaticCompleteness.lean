module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.Statement
public import TruthMines.Core.Geometry.Lorentzian.CauchyChart
public import TruthMines.Core.Geometry.Lorentzian.FlatModelConnection
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Completeness
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Automatic Geodesic Completeness of Asymptotically Flat Riemannian 3-Manifolds and Flat Euclidean Witness

For any smooth Hausdorff 3-manifold `S` equipped with `E : AsymptoticallyFlatStructure3 S`, every
smooth positive-definite Riemannian metric `g₃` satisfying the `m = 0` exterior decay bound
`‖x‖ * ‖chartBilin3 (E.endChart a) g₃.form x - euclidBilin3‖ ≤ C₀` on `{E.R₀ + 1 ≤ ‖x‖}` is
automatically geodesically complete (`IsGeodesicallyComplete3 g₃`).

Consequently:
1. Any `D : VacuumInitialData Vec3 S` satisfying the all-order symbol bounds `end_decay` upgrades
   automatically to `AsymptoticallyFlatVacuumData3 E` (`AsymptoticallyFlatVacuumData3.ofEndDecay`),
   eliminating manual geodesic-ODE completeness proofs across initial-data perturbation families.
2. Standard Euclidean space `Vec3` (`ℝ³`) carries a canonical one-ended `euclideanAFStructure3`
   and exact flat vacuum initial data `flatEuclideanVacuumData3 : AsymptoticallyFlatVacuumData3 euclideanAFStructure3`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle Topology
open scoped Manifold ContDiff BigOperators

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

open TruthMines.Core.Geometry.Lorentzian

local notation "I₃" => 𝓘(ℝ, Vec3)

attribute [local instance]
  GeodesicFlow.tangentProductCharts
  GeodesicFlow.tangentProductManifold
  GeodesicFlow.tangentProductT2

/-! ### 1. Constant Geodesic Energy and Chart-Velocity Lower Bounds on Positive-Definite 3-Manifolds -/

/-- Evaluation of `AtlasChart.metricInChart` agrees with `chartBilin3` on `c.target`. -/
lemma metricInChart_eq_chartBilin3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {y : Vec3} (hy : y ∈ c.target) (u v : Vec3) :
    AtlasChart.metricInChart g₃ c y u v = chartBilin3 c g₃.form y u v := by
  change g₃.form (c.symm y) (AtlasChart.field c u (c.symm y))
    (AtlasChart.field c v (c.symm y)) =
    g₃.form (c.symm y) (mfderiv I₃ I₃ c.symm y u) (mfderiv I₃ I₃ c.symm y v)
  rw [AtlasChart.field_eq_inverse_derivative c hc hy,
    AtlasChart.field_eq_inverse_derivative c hc hy]

/-- Evaluating `chartBilin3` on `chartVelocity` recovers the intrinsic velocity pairing. -/
lemma chartBilin3_chartVelocity_eq
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {γ : ℝ → S} {t : ℝ} (hp : γ t ∈ c.source) :
    chartBilin3 c g₃.form (c (γ t))
      (GeodesicExponential.chartVelocity (E := Vec3) c γ t)
      (GeodesicExponential.chartVelocity (E := Vec3) c γ t) =
    g₃.form (γ t) (curveVelocity (I := I₃) γ t) (curveVelocity (I := I₃) γ t) := by
  have cMD : c.MDifferentiable I₃ I₃ :=
    ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
     fun q hq => (contMDiffAt_symm_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  have hleft : (mfderiv I₃ I₃ c.symm (c (γ t))
      (GeodesicExponential.chartVelocity (E := Vec3) c γ t) : Vec3) =
      (curveVelocity (I := I₃) γ t : Vec3) :=
    (cMD.mfderiv hp).left_inv (curveVelocity (I := I₃) γ t)
  change g₃.form (c.symm (c (γ t)))
      (mfderiv I₃ I₃ c.symm (c (γ t)) (GeodesicExponential.chartVelocity (E := Vec3) c γ t))
      (mfderiv I₃ I₃ c.symm (c (γ t)) (GeodesicExponential.chartVelocity (E := Vec3) c γ t)) =
    g₃.form (γ t) (curveVelocity (I := I₃) γ t) (curveVelocity (I := I₃) γ t)
  have hpair : ∀ (p₁ p₂ : S) (v₁ : TangentSpace I₃ p₁) (v₂ : TangentSpace I₃ p₂),
      p₁ = p₂ → (v₁ : Vec3) = (v₂ : Vec3) → g₃.form p₁ v₁ v₁ = g₃.form p₂ v₂ v₂ := by
    intro p₁ p₂ v₁ v₂ hp_eq hv_eq
    subst hp_eq
    have hv' : v₁ = v₂ := hv_eq
    rw [hv']
  exact hpair (c.symm (c (γ t))) (γ t) _ _ (c.left_inv hp) hleft

/-- Along any affine geodesic of a metric-compatible connection on a smooth 3-manifold `(S, g₃)`,
the squared velocity `g₃(γ'(s), γ'(s))` has zero derivative. -/
lemma pseudoRiemannian_energy_deriv_zero
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    {D : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _)}
    (hmet : g₃.Compatible D) {γ : ℝ → S} {J : Set ℝ}
    (oJ : IsOpen J) (geo : GeodesicExponential.IsGeodesicOn D γ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => g₃.form (γ s) (curveVelocity (I := I₃) γ s)
      (curveVelocity (I := I₃) γ s)) 0 t := by
  let c := chartAt Vec3 (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas (γ t)
  have hp : γ t ∈ c.source := mem_chart_source Vec3 (γ t)
  let B := AtlasChart.metricInChart g₃ c
  let W := GeodesicExponential.chartVelocity (E := Vec3) c γ
  let v := W t
  let A := AtlasChart.connectionSymbol (Module.finBasis ℝ Vec3) c D (γ t) v v
  have hg := geo.1.contMDiffAt (oJ.mem_nhds ht)
  have pos : HasDerivAt (fun s => c (γ s)) v t :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp) hg
  have vel := geo.2 c hc t ht hp
  rw [← AtlasChart.connectionSymbol_apply (Module.finBasis ℝ Vec3) c hc D hp] at vel
  have vel' : HasDerivAt W (-A) t := vel
  have sm : ContDiffOn ℝ ∞ B c.target := AtlasChart.metricInChart_smooth g₃ c hc
  have dB : HasFDerivAt B (fderiv ℝ B (c (γ t))) (c (γ t)) :=
    ((sm.contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)).hasFDerivAt
  have db : HasDerivAt (fun s => B (c (γ s))) (fderiv ℝ B (c (γ t)) v) t :=
    HasFDerivAt.comp_hasDerivAt (x := t) (f := fun s : ℝ => c (γ s)) (l := B) dB pos
  have rate := AtlasChart.metricInChart_compatible_rate g₃ D hmet c hc (c.map_source hp) v v v
  rw [c.left_inv hp] at rate
  have rate' : fderiv ℝ B (c (γ t)) v v v = B (c (γ t)) A v + B (c (γ t)) A v := rate
  have sym : B (c (γ t)) v A = B (c (γ t)) A v := g₃.symmetric _ _ _
  have h := (db.clm_apply vel').clm_apply vel'
  have hzero : HasDerivAt (fun s => B (c (γ s)) (W s) (W s)) 0 t := by
    convert h using 1
    change 0 = (fderiv ℝ B (c (γ t)) v v + B (c (γ t)) (-A)) v + B (c (γ t)) v (-A)
    simp only [add_apply, map_neg, neg_apply, rate', sym]
    ring
  apply hzero.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with s hs
  rw [metricInChart_eq_chartBilin3 g₃ c hc (c.map_source hs) (W s) (W s),
    chartBilin3_chartVelocity_eq g₃ c hc hs]

/-- Conservation of `g₃(γ'(t), γ'(t)) = g₃(u.2, u.2)` across the entire maximal affine domain. -/
lemma pseudoRiemannian_geodesic_energy
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (D : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (hreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn Vec3 ∞ D.toFun U)
    (hmet : g₃.Compatible D) (u : TangentBundle I₃ S)
    {t : ℝ} (ht : t ∈ GeodesicFlow.geodesicTimeDomain D hreg u) :
    g₃.form (GeodesicFlow.maximalGeodesic D hreg u t)
      (curveVelocity (I := I₃) (GeodesicFlow.maximalGeodesic D hreg u) t)
      (curveVelocity (I := I₃) (GeodesicFlow.maximalGeodesic D hreg u) t) =
    g₃.form u.1 u.2 u.2 := by
  let J := GeodesicFlow.geodesicTimeDomain D hreg u
  let γ := GeodesicFlow.maximalGeodesic D hreg u
  have oJ := GeodesicFlow.geodesicTimeDomain_open D hreg u
  have ord := GeodesicFlow.geodesicTimeDomain_interval D hreg u
  have geo := (GeodesicFlow.maximalGeodesic_spec D hreg u).1
  have rate := fun s hs => pseudoRiemannian_energy_deriv_zero g₃ hmet oJ geo (t := s) hs
  have eq := oJ.is_const_of_deriv_eq_zero ord.isPreconnected
    (fun s hs => (rate s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (rate s hs).deriv) ht (GeodesicFlow.geodesicTimeDomain_zero D hreg u)
  have init := GeodesicFlow.maximalGeodesic_initial D hreg u
  have pair : g₃.form (γ 0) (curveVelocity (I := I₃) γ 0) (curveVelocity (I := I₃) γ 0) =
      g₃.form u.1 u.2 u.2 :=
    congrArg (fun w : TangentBundle I₃ S => g₃.form w.1 w.2 w.2) init
  exact eq.trans pair

/-- Pointwise quadratic lower bound `(1 / 2) ‖v‖² ≤ B v v` whenever `‖B - δ‖ ≤ 1 / 2`. -/
lemma norm_sq_le_two_mul_of_sub_euclidBilin3_le_half
    {B : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ} (hB : ‖B - euclidBilin3‖ ≤ (1 / 2 : ℝ)) (v : Vec3) :
    ‖v‖ ^ 2 ≤ 2 * B v v := by
  have hdiff : |(B - euclidBilin3) v v| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    calc
      |(B - euclidBilin3) v v| = ‖(B - euclidBilin3) v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(B - euclidBilin3) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ (‖B - euclidBilin3‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ ≤ ((1 / 2 : ℝ) * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg v)) (norm_nonneg v)
      _ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by ring
  have heucl : euclidBilin3 v v = ‖v‖ ^ 2 := by
    change inner ℝ v v = ‖v‖ ^ 2
    exact real_inner_self_eq_norm_sq v
  have hsub : (B - euclidBilin3) v v = B v v - ‖v‖ ^ 2 := by
    simp [heucl]
  rw [hsub] at hdiff
  linarith [(abs_le.mp hdiff).1]

/-! ### 2. Compactness of Bounded-Energy Tangent Sublevels Over Compact Base Sets -/

/-- Chart tangent-bundle lift `(y, v) ↦ T(c⁻¹)(y, v) ∈ TS`. -/
def liftChartTM
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S]
    (c : OpenPartialHomeomorph S Vec3) (z : Vec3 × Vec3) : TangentBundle I₃ S :=
  tangentMap I₃ I₃ c.symm (TotalSpace.mk' Vec3 z.1 z.2)

lemma continuousOn_liftChartTM
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) :
    ContinuousOn (liftChartTM c) (c.target ×ˢ Set.univ) := by
  intro z hz
  let mkZ : Vec3 × Vec3 → TangentBundle I₃ Vec3 := fun p => TotalSpace.mk' Vec3 p.1 p.2
  have hsym : ContMDiffAt I₃ I₃ ∞ c.symm (mkZ z).proj :=
    contMDiffAt_symm_of_mem_maximalAtlas hc hz.1
  have htm : ContMDiffAt (𝓘(ℝ, Vec3)).tangent (𝓘(ℝ, Vec3)).tangent ∞
      (tangentMap I₃ I₃ c.symm) (mkZ z) :=
    hsym.contMDiffAt_tangentMap (le_refl _)
  have hmk : Continuous mkZ :=
    (tangentBundleModelSpaceHomeomorph I₃).symm.continuous
  exact (htm.continuousAt.comp hmk.continuousAt).continuousWithinAt

lemma liftChartTM_chart_inv
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {w : TangentBundle I₃ S} (hw : w.1 ∈ c.source) :
    liftChartTM c (c w.1, mfderiv I₃ I₃ c w.1 w.2) = w := by
  have cMD : c.MDifferentiable I₃ I₃ :=
    ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
     fun q hq => (contMDiffAt_symm_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  rcases w with ⟨p, v⟩
  have hp : p ∈ c.source := hw
  have hbase : c.symm (c p) = p := c.left_inv hp
  have hfib : (mfderiv I₃ I₃ c.symm (c p) (mfderiv I₃ I₃ c p v) : Vec3) = (v : Vec3) :=
    (cMD.mfderiv hp).left_inv v
  dsimp [liftChartTM, tangentMap]
  exact TotalSpace.ext hbase (heq_of_eq hfib)

lemma continuous_metricEnergy3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S) :
    Continuous (fun w : TangentBundle I₃ S => g₃.form w.1 w.2 w.2) :=
  g₃.continuous_pair (FiberBundle.continuous_proj Vec3 (TangentSpace I₃ : S → Type _))
    continuous_id continuous_id

/-- Over any compact subset `B ⊆ c.target` of a smooth chart `c`, a positive-definite metric `g₃`
is uniformly coercive on chart tangent vectors: `∃ m > 0, ∀ y ∈ B, ∀ v, m * ‖v‖² ≤ chartBilin3 c g₃.form y v v`. -/
lemma exists_chartBilin3_lower_bound_on_compact
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (hpos : ∀ (s : S) (v : TangentSpace I₃ s), v ≠ 0 → 0 < g₃.form s v v)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {B : Set Vec3} (hB_comp : IsCompact B) (hB_ne : B.Nonempty) (hB_sub : B ⊆ c.target) :
    ∃ m : ℝ, 0 < m ∧ ∀ y ∈ B, ∀ v : Vec3, m * ‖v‖ ^ 2 ≤ chartBilin3 c g₃.form y v v := by
  let S₂ : Set Vec3 := Metric.sphere (0 : Vec3) 1
  have hS₂_ne : S₂.Nonempty := by
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    simp [S₂]
  have hBS_comp : IsCompact (B ×ˢ S₂) := hB_comp.prod (isCompact_sphere (0 : Vec3) 1)
  have hBS_ne : (B ×ˢ S₂).Nonempty := hB_ne.prod hS₂_ne
  let q : Vec3 × Vec3 → ℝ := fun z => chartBilin3 c g₃.form z.1 z.2 z.2
  have hq_eq : ∀ z : Vec3 × Vec3,
      q z = g₃.form (liftChartTM c z).1 (liftChartTM c z).2 (liftChartTM c z).2 := by
    intro _
    rfl
  have hq_cont : ContinuousOn q (B ×ˢ S₂) := by
    have h1 : ContinuousOn (fun z : Vec3 × Vec3 =>
        g₃.form (liftChartTM c z).1 (liftChartTM c z).2 (liftChartTM c z).2)
        (c.target ×ˢ Set.univ) :=
      (continuous_metricEnergy3 g₃).comp_continuousOn (continuousOn_liftChartTM c hc)
    exact (h1.congr (fun z _ => (hq_eq z).symm)).mono (Set.prod_mono hB_sub (Set.subset_univ _))
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hBS_comp.exists_isMinOn hBS_ne hq_cont
  have hq_pos : 0 < q z₀ := by
    have hy₀ : z₀.1 ∈ c.target := hB_sub hz₀_mem.1
    have hv₀_norm : ‖z₀.2‖ = 1 := by simpa [S₂] using hz₀_mem.2
    have hv₀_ne : z₀.2 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv₀_norm
      norm_num at hv₀_norm
    have hw_ne : mfderiv I₃ I₃ c.symm z₀.1 z₀.2 ≠ 0 := by
      intro hw0
      have hpush : mfderiv I₃ I₃ c (c.symm z₀.1) (mfderiv I₃ I₃ c.symm z₀.1 z₀.2) = z₀.2 := by
        rw [← AtlasChart.field_eq_inverse_derivative c hc hy₀]
        exact AtlasChart.push_field c hc z₀.2 (c.map_target hy₀)
      rw [hw0, map_zero] at hpush
      exact hv₀_ne hpush.symm
    exact hpos (c.symm z₀.1) _ hw_ne
  refine ⟨q z₀, hq_pos, ?_⟩
  intro y hy v
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Vec3 := ‖v‖⁻¹ • v
    have hu_mem : u ∈ S₂ := by
      simp [S₂, u, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hmin_u : q z₀ ≤ q (y, u) := hz₀_min ⟨hy, hu_mem⟩
    have hqu : q (y, u) = (‖v‖⁻¹) ^ 2 * chartBilin3 c g₃.form y v v := by
      dsimp [q, u, chartBilin3, ContinuousLinearMap.bilinearComp_apply]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hqu] at hmin_u
    have hmul := mul_le_mul_of_nonneg_left hmin_u (sq_nonneg ‖v‖)
    have hcancel : ‖v‖ ^ 2 * ((‖v‖⁻¹) ^ 2 * chartBilin3 c g₃.form y v v) =
        chartBilin3 c g₃.form y v v := by
      field_simp [hnv.ne']
    linarith

/-- Over any compact subset `K ⊆ S` of a Hausdorff smooth 3-manifold carrying a positive-definite
metric `g₃`, the energy sublevel `{w : TS | w.1 ∈ K ∧ g₃(w.2, w.2) ≤ M₀}` is compact in `TS`. -/
lemma isCompact_energySublevel_over_compact
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (hpos : ∀ (s : S) (v : TangentSpace I₃ s), v ≠ 0 → 0 < g₃.form s v v)
    {K : Set S} (hK : IsCompact K) (M₀ : ℝ) :
    IsCompact {w : TangentBundle I₃ S | w.1 ∈ K ∧ g₃.form w.1 w.2 w.2 ≤ M₀} := by
  classical
  have hrad : ∀ p : S, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt Vec3 p p) r ⊆ (chartAt Vec3 p).target := by
    intro p
    have hmem : chartAt Vec3 p p ∈ (chartAt Vec3 p).target :=
      (chartAt Vec3 p).map_source (mem_chart_source Vec3 p)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartAt Vec3 p).open_target _ hmem
    refine ⟨r / 2, half_pos hr, ?_⟩
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  choose r hr_pos hr_sub using hrad
  let U : S → Set S := fun p =>
    (chartAt Vec3 p).source ∩ (chartAt Vec3 p) ⁻¹' Metric.ball (chartAt Vec3 p p) (r p)
  have hU_open : ∀ p : S, IsOpen (U p) := fun p =>
    (chartAt Vec3 p).isOpen_inter_preimage Metric.isOpen_ball
  have hK_cov : K ⊆ ⋃ p ∈ K, U p := by
    intro p hp
    refine Set.mem_biUnion hp ⟨mem_chart_source Vec3 p, ?_⟩
    exact Metric.mem_ball_self (hr_pos p)
  obtain ⟨F, _, hF_fin, hK_F⟩ := hK.elim_finite_subcover_image (fun p _ => hU_open p) hK_cov
  let piece : S → Set (TangentBundle I₃ S) := fun p =>
    let c := chartAt Vec3 p
    let hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas p
    let B := Metric.closedBall (c p) (r p)
    let m := Classical.choose (exists_chartBilin3_lower_bound_on_compact g₃ hpos c hc
      (isCompact_closedBall _ _) ⟨c p, Metric.mem_closedBall_self (hr_pos p).le⟩ (hr_sub p))
    liftChartTM c '' (B ×ˢ Metric.closedBall (0 : Vec3) (Real.sqrt (max M₀ 0 / m)))
  have hpiece_comp : ∀ p : S, IsCompact (piece p) := by
    intro p
    let c := chartAt Vec3 p
    have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas p
    let B := Metric.closedBall (c p) (r p)
    have hprod_comp : IsCompact (B ×ˢ Metric.closedBall (0 : Vec3)
        (Real.sqrt (max M₀ 0 / Classical.choose (exists_chartBilin3_lower_bound_on_compact g₃ hpos c hc
          (isCompact_closedBall _ _) ⟨c p, Metric.mem_closedBall_self (hr_pos p).le⟩ (hr_sub p))))) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    refine hprod_comp.image_of_continuousOn ?_
    exact (continuousOn_liftChartTM c hc).mono (Set.prod_mono (hr_sub p) (Set.subset_univ _))
  have hcover_comp : IsCompact (⋃ p ∈ F, piece p) :=
    hF_fin.isCompact_biUnion (fun p _ => hpiece_comp p)
  have hsub : {w : TangentBundle I₃ S | w.1 ∈ K ∧ g₃.form w.1 w.2 w.2 ≤ M₀} ⊆ ⋃ p ∈ F, piece p := by
    intro w ⟨hwK, hwE⟩
    obtain ⟨p, hpF, hwp⟩ := Set.mem_iUnion₂.mp (hK_F hwK)
    refine Set.mem_biUnion hpF ?_
    let c := chartAt Vec3 p
    have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas p
    let B := Metric.closedBall (c p) (r p)
    have hspec := Classical.choose_spec (exists_chartBilin3_lower_bound_on_compact g₃ hpos c hc
      (isCompact_closedBall _ _) ⟨c p, Metric.mem_closedBall_self (hr_pos p).le⟩ (hr_sub p))
    let m := Classical.choose (exists_chartBilin3_lower_bound_on_compact g₃ hpos c hc
      (isCompact_closedBall _ _) ⟨c p, Metric.mem_closedBall_self (hr_pos p).le⟩ (hr_sub p))
    have hm_pos : 0 < m := hspec.1
    have hyB : c w.1 ∈ B := Metric.ball_subset_closedBall hwp.2
    let v : Vec3 := mfderiv I₃ I₃ c w.1 w.2
    have hlift : liftChartTM c (c w.1, v) = w := liftChartTM_chart_inv c hc hwp.1
    have hv_energy : chartBilin3 c g₃.form (c w.1) v v = g₃.form w.1 w.2 w.2 := by
      have : chartBilin3 c g₃.form (c w.1) v v =
          g₃.form (liftChartTM c (c w.1, v)).1 (liftChartTM c (c w.1, v)).2
            (liftChartTM c (c w.1, v)).2 := rfl
      rw [this, hlift]
    have hmv : m * ‖v‖ ^ 2 ≤ max M₀ 0 := by
      calc
        m * ‖v‖ ^ 2 ≤ chartBilin3 c g₃.form (c w.1) v v := hspec.2 (c w.1) hyB v
        _ = g₃.form w.1 w.2 w.2 := hv_energy
        _ ≤ M₀ := hwE
        _ ≤ max M₀ 0 := le_max_left _ _
    have hv_sq : ‖v‖ ^ 2 ≤ max M₀ 0 / m := (le_div_iff₀' hm_pos).mpr hmv
    have hv_norm : ‖v‖ ≤ Real.sqrt (max M₀ 0 / m) := by
      rw [← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt hv_sq
    exact ⟨(c w.1, v), ⟨hyB, by simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm⟩, hlift⟩
  have hclosed : IsClosed {w : TangentBundle I₃ S | w.1 ∈ K ∧ g₃.form w.1 w.2 w.2 ≤ M₀} := by
    have hc1 : IsClosed {w : TangentBundle I₃ S | w.1 ∈ K} :=
      hK.isClosed.preimage (FiberBundle.continuous_proj Vec3 (TangentSpace I₃ : S → Type _))
    have hc2 : IsClosed {w : TangentBundle I₃ S | g₃.form w.1 w.2 w.2 ≤ M₀} :=
      isClosed_le (continuous_metricEnergy3 g₃) continuous_const
    exact hc1.inter hc2
  exact hcover_comp.of_isClosed_subset hclosed hsub

/-! ### 3. Automatic Riemannian Geodesic Completeness of Asymptotically Flat 3-Manifolds -/

/-- Closed Euclidean annulus `{x ∈ ℝ³ : r₁ ≤ ‖x‖ ≤ r₂}` is compact in `Vec3`. -/
lemma isCompact_closedAnnulus3 (r₁ r₂ : ℝ) :
    IsCompact {x : Vec3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} := by
  refine (isCompact_closedBall (0 : Vec3) r₂).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2

/-- **Automatic Geodesic Completeness Theorem**:
On any smooth Hausdorff 3-manifold `S` equipped with `E : AsymptoticallyFlatStructure3 S`, every
positive-definite smooth Riemannian metric `g₃` satisfying a uniform `O(‖x‖⁻¹)` exterior bound
`‖x‖ * ‖chartBilin3 (E.endChart a) g₃.form x - euclidBilin3‖ ≤ C₀` on `{E.R₀ + 1 ≤ ‖x‖}` across
all ends `a : Fin E.numEnds` is geodesically complete (`IsGeodesicallyComplete3 g₃`). -/
theorem isGeodesicallyComplete3_of_end_bound
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (g₃ : PseudoRiemannianMetric I₃ S)
    (hpos : ∀ (s : S) (v : TangentSpace I₃ s), v ≠ 0 → 0 < g₃.form s v v)
    (hend : ∀ a : Fin E.numEnds, ∃ C_a : ℝ, 0 ≤ C_a ∧
      ∀ x : Vec3, E.R₀ + 1 ≤ ‖x‖ →
        ‖x‖ * ‖chartBilin3 (E.endChart a) g₃.form x - euclidBilin3‖ ≤ C_a) :
    IsGeodesicallyComplete3 g₃ := by
  classical
  obtain ⟨D, hmet, htor⟩ := AtlasConnection.existsCompatibleTorsionFree g₃
  let hreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn Vec3 ∞ D.toFun U :=
    g₃.compatible_torsionFree_smooth D hmet htor
  refine ⟨D, hreg, hmet, htor, ?_⟩
  choose C_end hC_end_nn hC_end using hend
  let C₀ : ℝ := ∑ a : Fin E.numEnds, C_end a
  have _hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg (fun a _ => hC_end_nn a)
  have hC_unif : ∀ (a : Fin E.numEnds) (x : Vec3), E.R₀ + 1 ≤ ‖x‖ →
      ‖x‖ * ‖chartBilin3 (E.endChart a) g₃.form x - euclidBilin3‖ ≤ C₀ := by
    intro a x hx
    exact (hC_end a x hx).trans
      (Finset.single_le_sum (fun b _ => hC_end_nn b) (Finset.mem_univ a))
  have hnonneg : ∀ (u : TangentBundle I₃ S) (t : ℝ),
      0 ≤ t → t ∈ GeodesicFlow.geodesicTimeDomain D hreg u := by
    intro u t ht
    by_contra hmissing
    obtain ⟨b, hbp, hlub, _, _, hb_not⟩ :=
      GeodesicFlow.exists_finite_future_endpoint D hreg u ht hmissing
    let J := GeodesicFlow.geodesicTimeDomain D hreg u
    let F := GeodesicFlow.maximalGeodesicFlow D hreg
    let γ := GeodesicFlow.maximalGeodesic D hreg u
    have hzJ : (0 : ℝ) ∈ J := GeodesicFlow.geodesicTimeDomain_zero D hreg u
    have hordJ : J.OrdConnected := GeodesicFlow.geodesicTimeDomain_interval D hreg u
    have hoJ : IsOpen J := GeodesicFlow.geodesicTimeDomain_open D hreg u
    have hIco_sub : Ico (0 : ℝ) b ⊆ J := by
      intro s hs
      have hex : ∃ s' ∈ J, s < s' := by
        by_contra! hall
        exact not_le_of_gt hs.2 (hlub.2 hall)
      obtain ⟨s', hs'J, hs_lt⟩ := hex
      exact hordJ.out hzJ hs'J ⟨hs.1, hs_lt.le⟩
    let E₀ : ℝ := g₃.form u.1 u.2 u.2
    let M₀ : ℝ := max E₀ 0
    let R₁ : ℝ := max (E.R₀ + 2) (2 * C₀ + 1)
    have hR₁_gt_R₀1 : E.R₀ + 1 < R₁ := by
      have : E.R₀ + 2 ≤ R₁ := le_max_left _ _
      linarith
    have _hR₁_gt_R₀ : E.R₀ < R₁ := by linarith [E.hR₀_pos]
    have _hR₁_gt_2C₀ : 2 * C₀ < R₁ := by
      have : 2 * C₀ + 1 ≤ R₁ := le_max_right _ _
      linarith
    let ann_core : Set Vec3 := {x : Vec3 | E.R₀ + 1 ≤ ‖x‖ ∧ ‖x‖ ≤ R₁ + 1}
    have hann_sub : ∀ a : Fin E.numEnds, ann_core ⊆ (E.endChart a).target := by
      intro a x hx
      rw [E.endChart_target a]
      change E.R₀ < ‖x‖
      linarith [hx.1, E.hR₀_pos]
    let K_base : Set S :=
      E.core ∪ ⋃ a : Fin E.numEnds, (E.endChart a).symm '' ann_core
    have hK_base_comp : IsCompact K_base := by
      refine E.isCompact_core.union (isCompact_iUnion (fun a => ?_))
      refine (isCompact_closedAnnulus3 (E.R₀ + 1) (R₁ + 1)).image_of_continuousOn ?_
      exact (E.endChart a).continuousOn_symm.mono (hann_sub a)
    let K_TM : Set (TangentBundle I₃ S) :=
      {w : TangentBundle I₃ S | w.1 ∈ K_base ∧ g₃.form w.1 w.2 w.2 ≤ M₀}
    have hK_TM_comp : IsCompact K_TM :=
      isCompact_energySublevel_over_compact g₃ hpos hK_base_comp M₀
    have hescape_core : {τ : ℝ | F.flow τ u ∉ K_TM} ∈ 𝓝[J] b :=
      F.eventually_escape_compact (p := u) (b := b) hb_not hK_TM_comp
    rw [Metric.mem_nhdsWithin_iff] at hescape_core
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hescape_core
    let t₀ : ℝ := max (b / 2) (b - δ₁ / 2)
    have ht₀_Ioo : t₀ ∈ Ioo (0 : ℝ) b :=
      ⟨lt_of_lt_of_le (half_pos hbp) (le_max_left _ _), max_lt (half_lt_self hbp) (by linarith)⟩
    have hγ_out : ∀ s ∈ Ico t₀ b, γ s ∉ K_base := by
      intro s hs hmemK
      have hsJ : s ∈ J := hIco_sub ⟨ht₀_Ioo.1.le.trans hs.1, hs.2⟩
      have hdist : s ∈ Metric.ball b δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
        have : b - δ₁ / 2 ≤ s := (le_max_right _ _).trans hs.1
        linarith
      have hflow_eq : F.flow s u = GeodesicFlow.tangentLift (E := Vec3) γ s :=
        ((GeodesicFlow.maximalGeodesic_spec D hreg u).2 hsJ).symm
      have henergy : g₃.form (F.flow s u).1 (F.flow s u).2 (F.flow s u).2 ≤ M₀ := by
        rw [hflow_eq]
        change g₃.form (γ s) (curveVelocity (I := I₃) γ s) (curveVelocity (I := I₃) γ s) ≤ M₀
        rw [pseudoRiemannian_geodesic_energy g₃ D hreg hmet u hsJ]
        exact le_max_left _ _
      exact hδ₁ ⟨hdist, hsJ⟩ ⟨hmemK, henergy⟩
    let U_end : Fin E.numEnds → Set S := fun a =>
      (E.endChart a).source ∩ (E.endChart a) ⁻¹' {x : Vec3 | R₁ < ‖x‖}
    have hU_open : ∀ a : Fin E.numEnds, IsOpen (U_end a) := fun a =>
      (E.endChart a).isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm)
    have hcompl_sub : K_baseᶜ ⊆ ⋃ a : Fin E.numEnds, U_end a := by
      intro q hq
      have hq_not_core : q ∉ E.core := fun hc => hq (Or.inl hc)
      obtain ⟨a, x, hx_gt, rfl⟩ := Set.mem_iUnion.mp (E.compl_core_subset hq_not_core)
      have hx_target : x ∈ (E.endChart a).target := by
        rw [E.endChart_target a]
        change E.R₀ < ‖x‖
        have : E.R₀ + 1 < ‖x‖ := hx_gt
        linarith
      have hR₁_lt : R₁ + 1 < ‖x‖ := by
        by_contra hle
        have hann : x ∈ ann_core := ⟨le_of_lt hx_gt, le_of_not_gt hle⟩
        exact hq (Or.inr (Set.mem_iUnion.mpr ⟨a, x, hann, rfl⟩))
      refine Set.mem_iUnion.mpr ⟨a, (E.endChart a).map_target hx_target, ?_⟩
      change R₁ < ‖(E.endChart a) ((E.endChart a).symm x)‖
      rw [(E.endChart a).right_inv hx_target]
      linarith
    obtain ⟨a₀, ha₀_t₀⟩ := Set.mem_iUnion.mp (hcompl_sub (hγ_out t₀ ⟨le_rfl, ht₀_Ioo.2⟩))
    let V_other : Set S := ⋃ a ∈ ({a₀}ᶜ : Set (Fin E.numEnds)), U_end a
    have hV_other_open : IsOpen V_other :=
      isOpen_biUnion (fun a _ => hU_open a)
    have hdisj_ends : Disjoint (U_end a₀) V_other := by
      rw [Set.disjoint_left]
      intro q hq0 hq_other
      obtain ⟨a, ha_ne, hqa⟩ := Set.mem_iUnion₂.mp hq_other
      have hne : a₀ ≠ a := fun heq => ha_ne (heq ▸ rfl)
      exact Set.disjoint_left.mp (E.endChart_disjoint hne) hq0.1 hqa.1
    have hγ_cont_Ico : ContinuousOn γ (Ico t₀ b) :=
      (GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.continuousOn.mono
        (fun s hs => hIco_sub ⟨ht₀_Ioo.1.le.trans hs.1, hs.2⟩)
    have himg_preconn : IsPreconnected (γ '' Ico t₀ b) :=
      isPreconnected_Ico.image γ hγ_cont_Ico
    have himg_cov : γ '' Ico t₀ b ⊆ U_end a₀ ∪ V_other := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcompl_sub (hγ_out s hs))
      by_cases h : a = a₀
      · exact Or.inl (h ▸ ha)
      · exact Or.inr (Set.mem_biUnion h ha)
    have himg_in_a₀ : γ '' Ico t₀ b ⊆ U_end a₀ := by
      intro q hq
      by_contra hq_not
      have hq_other : q ∈ V_other := (himg_cov hq).resolve_left hq_not
      have hne_left : ((γ '' Ico t₀ b) ∩ U_end a₀).Nonempty :=
        ⟨γ t₀, ⟨t₀, ⟨le_rfl, ht₀_Ioo.2⟩, rfl⟩, ha₀_t₀⟩
      have hne_right : ((γ '' Ico t₀ b) ∩ V_other).Nonempty := ⟨q, hq, hq_other⟩
      obtain ⟨w, _, hw_both⟩ := himg_preconn (U_end a₀) V_other
        (hU_open a₀) hV_other_open himg_cov hne_left hne_right
      exact Set.disjoint_left.mp hdisj_ends hw_both.1 hw_both.2
    let c₀ := E.endChart a₀
    have hc₀_mem : c₀ ∈ IsManifold.maximalAtlas I₃ ∞ S := E.endChart_mem a₀
    let x_curve : ℝ → Vec3 := fun s => c₀ (γ s)
    let V₀ : ℝ := Real.sqrt (2 * M₀)
    have hderiv_x : ∀ s ∈ Ico t₀ b,
        HasDerivAt x_curve (GeodesicExponential.chartVelocity (E := Vec3) c₀ γ s) s ∧
        ‖GeodesicExponential.chartVelocity (E := Vec3) c₀ γ s‖ ≤ V₀ := by
      intro s hs
      have hsJ : s ∈ J := hIco_sub ⟨ht₀_Ioo.1.le.trans hs.1, hs.2⟩
      have hs_end : γ s ∈ U_end a₀ := himg_in_a₀ ⟨s, hs, rfl⟩
      have hg_smooth := (GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.contMDiffAt (hoJ.mem_nhds hsJ)
      have hpos_s : HasDerivAt x_curve (GeodesicExponential.chartVelocity (E := Vec3) c₀ γ s) s :=
        chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc₀_mem hs_end.1) hg_smooth
      refine ⟨hpos_s, ?_⟩
      have hx_gt : R₁ < ‖x_curve s‖ := hs_end.2
      have hx_R₀1 : E.R₀ + 1 ≤ ‖x_curve s‖ := le_of_lt (hR₁_gt_R₀1.trans hx_gt)
      have hx_pos : 0 < ‖x_curve s‖ := lt_trans (by linarith [E.hR₀_pos] : (0 : ℝ) < R₁) hx_gt
      have hB_le : ‖chartBilin3 c₀ g₃.form (x_curve s) - euclidBilin3‖ ≤ (1 / 2 : ℝ) := by
        have hmul := hC_unif a₀ (x_curve s) hx_R₀1
        rw [← le_div_iff₀' hx_pos] at hmul
        refine hmul.trans ?_
        rw [div_le_iff₀ hx_pos]
        have : 2 * C₀ + 1 ≤ R₁ := le_max_right _ _
        linarith
      have hsq := norm_sq_le_two_mul_of_sub_euclidBilin3_le_half hB_le
        (GeodesicExponential.chartVelocity (E := Vec3) c₀ γ s)
      rw [chartBilin3_chartVelocity_eq g₃ c₀ hc₀_mem hs_end.1,
        pseudoRiemannian_geodesic_energy g₃ D hreg hmet u hsJ] at hsq
      have hsq_M₀ : ‖GeodesicExponential.chartVelocity (E := Vec3) c₀ γ s‖ ^ 2 ≤ 2 * M₀ :=
        hsq.trans (mul_le_mul_of_nonneg_left (le_max_left E₀ 0) (by norm_num))
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_M₀
    let R₂ : ℝ := ‖x_curve t₀‖ + V₀ * (b - t₀)
    let ann_trap : Set Vec3 := {y : Vec3 | R₁ ≤ ‖y‖ ∧ ‖y‖ ≤ R₂}
    have hann_trap_sub : ann_trap ⊆ c₀.target := by
      intro y hy
      rw [E.endChart_target a₀]
      change E.R₀ < ‖y‖
      linarith [hy.1, hR₁_gt_R₀1, E.hR₀_pos]
    let K_trap : Set (TangentBundle I₃ S) :=
      liftChartTM c₀ '' (ann_trap ×ˢ Metric.closedBall (0 : Vec3) V₀)
    have hK_trap_comp : IsCompact K_trap := by
      refine ((isCompact_closedAnnulus3 R₁ R₂).prod (isCompact_closedBall 0 V₀)).image_of_continuousOn ?_
      exact (continuousOn_liftChartTM c₀ hc₀_mem).mono (Set.prod_mono hann_trap_sub (Set.subset_univ _))
    have hflow_in_trap : ∀ s ∈ Ico t₀ b, F.flow s u ∈ K_trap := by
      intro s hs
      have hsJ : s ∈ J := hIco_sub ⟨ht₀_Ioo.1.le.trans hs.1, hs.2⟩
      have hs_end : γ s ∈ U_end a₀ := himg_in_a₀ ⟨s, hs, rfl⟩
      have hmvt : ‖x_curve s - x_curve t₀‖ ≤ V₀ * (s - t₀) := by
        have hraw := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := x_curve) (f' := GeodesicExponential.chartVelocity (E := Vec3) c₀ γ) (s := Icc t₀ s)
          (fun τ hτ => (hderiv_x τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩).1.hasDerivWithinAt)
          (fun τ hτ => (hderiv_x τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩).2)
          (convex_Icc t₀ s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
        rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hraw
      have hx_upper : ‖x_curve s‖ ≤ R₂ := by
        have hV₀_nn : 0 ≤ V₀ := Real.sqrt_nonneg _
        calc
          ‖x_curve s‖ = ‖x_curve t₀ + (x_curve s - x_curve t₀)‖ := by abel_nf
          _ ≤ ‖x_curve t₀‖ + ‖x_curve s - x_curve t₀‖ := norm_add_le _ _
          _ ≤ ‖x_curve t₀‖ + V₀ * (s - t₀) := by linarith
          _ ≤ ‖x_curve t₀‖ + V₀ * (b - t₀) := by
            gcongr
            exact hs.2.le
      have hx_ann : x_curve s ∈ ann_trap := ⟨le_of_lt hs_end.2, hx_upper⟩
      have hv_ball :
          GeodesicExponential.chartVelocity (E := Vec3) c₀ γ s ∈ Metric.closedBall (0 : Vec3) V₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hderiv_x s hs).2
      have hflow_eq : F.flow s u = GeodesicFlow.tangentLift (E := Vec3) γ s :=
        ((GeodesicFlow.maximalGeodesic_spec D hreg u).2 hsJ).symm
      rw [hflow_eq]
      refine ⟨(x_curve s, GeodesicExponential.chartVelocity (E := Vec3) c₀ γ s), ⟨hx_ann, hv_ball⟩, ?_⟩
      have hlift_eq := liftChartTM_chart_inv c₀ hc₀_mem
        (w := GeodesicFlow.tangentLift (E := Vec3) γ s) hs_end.1
      have hvel_eq : mfderiv I₃ I₃ c₀ (γ s) (curveVelocity (I := I₃) γ s) =
          GeodesicExponential.chartVelocity (E := Vec3) c₀ γ s := rfl
      simpa [GeodesicFlow.tangentLift, hvel_eq] using hlift_eq
    have hescape_trap : {τ : ℝ | F.flow τ u ∉ K_trap} ∈ 𝓝[J] b :=
      F.eventually_escape_compact (p := u) (b := b) hb_not hK_trap_comp
    rw [Metric.mem_nhdsWithin_iff] at hescape_trap
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hescape_trap
    let s₁ : ℝ := max t₀ (b - δ₂ / 2)
    have hs₁_Ico : s₁ ∈ Ico t₀ b :=
      ⟨le_max_left _ _, max_lt ht₀_Ioo.2 (by linarith)⟩
    have hs₁_ball : s₁ ∈ Metric.ball b δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_Ico.2)]
      have : b - δ₂ / 2 ≤ s₁ := le_max_right _ _
      linarith
    have hs₁_J : s₁ ∈ J := hIco_sub ⟨ht₀_Ioo.1.le.trans hs₁_Ico.1, hs₁_Ico.2⟩
    exact hδ₂ ⟨hs₁_ball, hs₁_J⟩ (hflow_in_trap s₁ hs₁_Ico)
  intro u
  ext t
  simp only [Set.mem_univ, iff_true]
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg u t ht
  · have hneg : 0 ≤ -t := by linarith
    have hmem := hnonneg (GeodesicFlow.scaleVector (-1) u) (-t) hneg
    have hresc := (GeodesicFlow.rescale_domain D hreg (-1) u (-t)).1.mp hmem
    simpa using hresc

/-- Smart constructor upgrading any `VacuumInitialData Vec3 S` with all-order symbol decay on ends
to `AsymptoticallyFlatVacuumData3 E` via automatic Riemannian geodesic completeness. -/
def AsymptoticallyFlatVacuumData3.ofEndDecay
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (D : VacuumInitialData Vec3 S)
    (hend : ∀ (a : Fin E.numEnds) (m : ℕ),
      ∃ C_m : ℝ, 0 ≤ C_m ∧
        ∀ x : Vec3, E.R₀ + 1 ≤ ‖x‖ →
          ‖x‖ ^ (m + 1) *
            ‖iteratedFDeriv ℝ m
              (fun y => chartBilin3 (E.endChart a) D.metric.form y -
                euclidBilin3) x‖ ≤ C_m ∧
          ‖x‖ ^ (m + 2) *
            ‖iteratedFDeriv ℝ m
              (chartBilin3 (E.endChart a) D.second) x‖ ≤ C_m) :
    AsymptoticallyFlatVacuumData3 E where
  toVacuumInitialData := D
  complete := isGeodesicallyComplete3_of_end_bound E D.metric D.positive (fun a => by
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := hend a 0
    refine ⟨C₀, hC₀_nn, fun x hx => ?_⟩
    have h0 := (hC₀ x hx).1
    simpa [iteratedFDeriv_zero_eq_comp] using h0)
  end_decay := hend

end TruthMines.Results.CompactPastVacuumCauchyHorizon
