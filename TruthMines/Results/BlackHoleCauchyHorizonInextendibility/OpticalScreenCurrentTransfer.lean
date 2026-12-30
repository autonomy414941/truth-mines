module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.TidalShearPropagation
public import TruthMines.Results.AsymptoticallyKasnerInextendibility.LocalBoxDiamond
public import TruthMines.Results.BlackHoleUniqueness.Defs
import TruthMines.Results.StrongCosmicCensorship.ShiftedCurvatureLp
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Optical Screen-Current Energy Transfer for Spherical Spin-`2` Cauchy Horizons (`1 < s ≤ ∞`)

Proves `volume (sphericalHorizonExitSet4 B H) = 0` for every Sobolev exponent `(1 : ℝ≥0∞) < s`
and every adapted Lipschitz under-graph future boundary chart `B : UnderGraphBoundaryChart4 g T g_ext ι`
of a proper `C⁰ ∩ W^{1,s}_loc` Lorentzian extension `(M_ext, g_ext, ι)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 continuous_spatialProj4 joinTimeSpatialCLE4)

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 1: Under-Graph Smooth Metric, Observer Coercivity & `L^p` Metric Derivatives -/

lemma joinTimeSpatial4_eta_local (w : Vec4) :
    joinTimeSpatial4 (w 0) (spatialProj4 w) = w := by
  ext i
  fin_cases i <;> rfl

/-- Open under-graph region `U_< = {(t, x) ∈ (-ε₀, f(x)) × B(0, r)} ⊆ Vec4` of `B`. -/
def underGraphOpen4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι) : Set Vec4 :=
  {w : Vec4 | spatialProj4 w ∈ Metric.ball (0 : Vec3) B.r ∧
    -B.ε₀ < w 0 ∧ w 0 < B.f (spatialProj4 w)}

/-- Enclosing compact cylinder `[-ε₀, ε₀] × closedBall 0 r ⊆ B.c.target` of `B`. -/
def underGraphBox4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι) : Set Vec4 :=
  joinTimeSpatialCLE4 '' (Set.Icc (-B.ε₀) B.ε₀ ×ˢ Metric.closedBall (0 : Vec3) B.r)

lemma mem_underGraphBox4_iff
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι) (w : Vec4) :
    w ∈ underGraphBox4 B ↔
      w 0 ∈ Set.Icc (-B.ε₀) B.ε₀ ∧ spatialProj4 w ∈ Metric.closedBall (0 : Vec3) B.r := by
  constructor
  · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    have h0 : (joinTimeSpatialCLE4 (t, x)) 0 = t := rfl
    have hs : spatialProj4 (joinTimeSpatialCLE4 (t, x)) = x := by
      ext i; fin_cases i <;> rfl
    rw [h0, hs]
    exact ⟨ht, hx⟩
  · intro ⟨ht, hx⟩
    refine ⟨(w 0, spatialProj4 w), ⟨ht, hx⟩, ?_⟩
    exact joinTimeSpatial4_eta_local w

lemma isOpen_underGraphOpen4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    IsOpen (underGraphOpen4 B) := by
  have h1 : IsOpen {w : Vec4 | spatialProj4 w ∈ Metric.ball (0 : Vec3) B.r} :=
    Metric.isOpen_ball.preimage continuous_spatialProj4
  have h2 : IsOpen {w : Vec4 | -B.ε₀ < w 0} :=
    isOpen_lt continuous_const contDiff_coord0_vec4.continuous
  have h3 : IsOpen {w : Vec4 | w 0 < B.f (spatialProj4 w)} :=
    isOpen_lt contDiff_coord0_vec4.continuous (B.hf_lip.continuous.comp continuous_spatialProj4)
  exact h1.inter (h2.inter h3)

lemma isCompact_underGraphBox4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    IsCompact (underGraphBox4 B) :=
  (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) B.r)).image joinTimeSpatialCLE4.continuous

lemma underGraphBox4_subset_target
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    underGraphBox4 B ⊆ B.c.target := by
  rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
  exact B.hbox_target t ht x hx

lemma underGraphOpen4_subset_box
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    underGraphOpen4 B ⊆ underGraphBox4 B := by
  intro w ⟨hx, ht_lo, ht_hi⟩
  rw [mem_underGraphBox4_iff]
  have hx_cl : spatialProj4 w ∈ Metric.closedBall (0 : Vec3) B.r := Metric.ball_subset_closedBall hx
  have hf_hi := (B.hf_bounds (spatialProj4 w) hx_cl).2
  have hε := B.hε₀_pos
  exact ⟨⟨ht_lo.le, by linarith⟩, hx_cl⟩

/-- `L¹` sum of coordinate metric partial derivatives in `B.c`. -/
def extMetricDerivSum4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (c : OpenPartialHomeomorph M_ext Vec4)
    (w : Vec4) : ℝ :=
  ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    |pderiv4 σ (fun z => cMetricInChart4 g_ext c z μ ν) w|

lemma extMetricDerivSum4_nonneg
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (c : OpenPartialHomeomorph M_ext Vec4)
    (w : Vec4) :
    0 ≤ extMetricDerivSum4 g_ext c w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma basisVec4_eq_bhu (μ : Fin 4) :
    basisVec4 μ = TruthMines.BlackHoleUniqueness.basisVec4 μ := by
  ext ν
  fin_cases μ <;> fin_cases ν <;>
    simp [basisVec4_apply, TruthMines.BlackHoleUniqueness.basisVec4]

lemma pderiv4_eq_bhu (μ : Fin 4) (f : Vec4 → ℝ) (w : Vec4) :
    pderiv4 μ f w = TruthMines.BlackHoleUniqueness.pderiv4 μ f w := by
  unfold pderiv4 TruthMines.BlackHoleUniqueness.pderiv4
  rw [basisVec4_eq_bhu]

/-- Smoothness of `cMetricInChart4 g_ext B.c` on `underGraphOpen4 B`, uniform determinant and
lapse bounds, and uniform Riemannian observer coercivity on `underGraphBox4 B`. -/
lemma underGraph_metric_smooth_and_coercive
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => cMetricInChart4 g_ext B.c w μ ν) (underGraphOpen4 B)) ∧
    ∃ (c_g00 C_g00 c_gdet c_obs : ℝ),
      0 < c_g00 ∧ c_g00 ≤ C_g00 ∧ 0 < c_gdet ∧ 0 < c_obs ∧
      ∀ w ∈ underGraphBox4 B,
        c_g00 ≤ -cMetricInChart4 g_ext B.c w 0 0 ∧
        -cMetricInChart4 g_ext B.c w 0 0 ≤ C_g00 ∧
        c_gdet ≤ |(Matrix.of (cMetricInChart4 g_ext B.c w)).det| ∧
        (∀ u : Fin 4 → ℝ,
          c_obs * (∑ a : Fin 4, (u a) ^ 2) ≤
            (∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * u a * u b) +
              2 * (-cMetricInChart4 g_ext B.c w 0 0)⁻¹ *
                (∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * u b) ^ 2) := by
  have hsmooth : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => cMetricInChart4 g_ext B.c w μ ν) (underGraphOpen4 B) := by
    intro μ ν w hw
    have hw_eta : joinTimeSpatial4 (w 0) (spatialProj4 w) = w := joinTimeSpatial4_eta_local w
    obtain ⟨q₀, hq₀⟩ := B.hunder_range (spatialProj4 w) hw.1 (w 0) ⟨hw.2.1, hw.2.2⟩
    rw [hw_eta] at hq₀
    let cp := pullbackChart4 hc0 B.c B.hc_atlas q₀
    have hcp_atl := pullbackChart4_mem_maximalAtlas hc0 B.c B.hc_atlas q₀
    have hw_box : w ∈ B.c.target := underGraphBox4_subset_target B (underGraphOpen4_subset_box B hw)
    have hιq₀_src : ι q₀ ∈ B.c.source := by rw [hq₀]; exact B.c.map_target hw_box
    have hq₀_cp : q₀ ∈ cp.source := hιq₀_src
    have hw_cp : w ∈ cp.target := by
      have h1 : cp q₀ ∈ cp.target := cp.map_source hq₀_cp
      have h2 : cp q₀ = w := by
        change B.c (ι q₀) = w
        rw [hq₀, B.c.right_inv hw_box]
      rwa [h2] at h1
    have hmc := metricInChart4_contDiffAt g.toPseudoRiemannianMetric cp hcp_atl μ ν hw_cp
    have hev : (fun z => cMetricInChart4 g_ext B.c z μ ν) =ᶠ[𝓝 w]
        (fun z => metricInChart4 g.toPseudoRiemannianMetric cp z μ ν) := by
      filter_upwards [cp.open_target.mem_nhds hw_cp] with z hz
      dsimp [metricInChart4, cMetricInChart4, ContinuousLorentzianMetric.chartComponents]
      have hz_src : cp.symm z ∈ cp.source := cp.map_target hz
      have hsymm := pullbackChart4_symm_ι hc0 B.c B.hc_atlas q₀ hz
      have hmf1 := mfderiv_ι_field_pullbackChart4 hc0 B.c B.hc_atlas q₀ hz_src (basisVec4 μ)
      have hmf2 := mfderiv_ι_field_pullbackChart4 hc0 B.c B.hc_atlas q₀ hz_src (basisVec4 ν)
      rw [← hc0.isometry (cp.symm z), hmf1, hmf2, hsymm]
    exact (hmc.congr_of_eventuallyEq hev).contDiffWithinAt
  have hK_comp := isCompact_underGraphBox4 B
  have hK_sub := underGraphBox4_subset_target B
  have h0_mem : (0 : Vec4) ∈ underGraphBox4 B := by
    rw [mem_underGraphBox4_iff]
    refine ⟨⟨by simp [B.hε₀_pos.le], by simp [B.hε₀_pos.le]⟩, ?_⟩
    have h0s : spatialProj4 (0 : Vec4) = 0 := by ext i; simp [spatialProj4]
    rw [h0s]
    exact Metric.mem_closedBall_self B.hr_pos.le
  have hK_ne : (underGraphBox4 B).Nonempty := ⟨0, h0_mem⟩
  have hM_cont : ∀ a b : Fin 4,
      ContinuousOn (fun w => cMetricInChart4 g_ext B.c w a b) (underGraphBox4 B) :=
    fun a b => (C0ExtensionChart.chartComponents_continuousOn g_ext B.c B.hc_atlas basisVec4 a b).mono hK_sub
  have hg00_pos : ∀ w ∈ underGraphBox4 B, 0 < -cMetricInChart4 g_ext B.c w 0 0 := by
    intro w hw
    obtain ⟨ht, hx⟩ := (mem_underGraphBox4_iff B w).mp hw
    have h := B.hdt_timelike (w 0) ht (spatialProj4 w) hx
    rw [joinTimeSpatial4_eta_local] at h
    linarith
  have hg00_cont : ContinuousOn (fun w => -cMetricInChart4 g_ext B.c w 0 0) (underGraphBox4 B) :=
    (hM_cont 0 0).neg
  obtain ⟨w_lo, hw_lo, hmin_g00⟩ := hK_comp.exists_isMinOn hK_ne hg00_cont
  obtain ⟨w_hi, hw_hi, hmax_g00⟩ := hK_comp.exists_isMaxOn hK_ne hg00_cont
  let c_g00 := -cMetricInChart4 g_ext B.c w_lo 0 0
  let C_g00 := -cMetricInChart4 g_ext B.c w_hi 0 0
  have hc_g00_pos : 0 < c_g00 := hg00_pos w_lo hw_lo
  have hcC_g00 : c_g00 ≤ C_g00 := hmin_g00 hw_hi
  -- Determinant nonvanishing on underGraphBox4 B
  have hdet_cont : ContinuousOn
      (fun w => |(Matrix.of (cMetricInChart4 g_ext B.c w)).det|) (underGraphBox4 B) := by
    have hmat_cont : ContinuousOn (fun w => Matrix.of (cMetricInChart4 g_ext B.c w)) (underGraphBox4 B) :=
      continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => hM_cont a b
    exact (Continuous.matrix_det continuous_id).comp_continuousOn hmat_cont |>.abs
  have hdet_pos : ∀ w ∈ underGraphBox4 B, 0 < |(Matrix.of (cMetricInChart4 g_ext B.c w)).det| := by
    intro w hw
    refine abs_pos.mpr fun hdet0 => ?_
    obtain ⟨v_ker, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let x := B.c.symm w
    have hw_t : w ∈ B.c.target := hK_sub hw
    have hx_src : x ∈ B.c.source := B.c.map_target hw_t
    let u_vec : Vec4 := WithLp.toLp 2 v_ker
    have hu_ne : u_vec ≠ 0 := fun h0 => hv_ne (by ext a; exact congrArg (fun q : Vec4 => q a) h0)
    let X : TangentSpace I₄ x := AtlasChart.field B.c u_vec x
    have hX_ne : X ≠ 0 := by
      intro hX0
      have hp : mvfderiv I₄ B.c x X = u_vec := AtlasChart.push_field B.c B.hc_atlas u_vec hx_src
      rw [hX0, map_zero] at hp
      exact hu_ne hp.symm
    have hdeg : ∀ Y : TangentSpace I₄ x, g_ext.form x X Y = 0 := by
      intro Y
      let y_vec : Vec4 := mvfderiv I₄ B.c x Y
      have hY_eq : Y = AtlasChart.field B.c y_vec x := by
        apply (AtlasChart.deriv_invertible B.c B.hc_atlas hx_src).injective
        exact (AtlasChart.push_field B.c B.hc_atlas y_vec hx_src).symm
      rw [hY_eq]
      change g_ext.form (B.c.symm w) (AtlasChart.field B.c u_vec (B.c.symm w))
        (AtlasChart.field B.c y_vec (B.c.symm w)) = 0
      rw [cMetricInChart4_form_field4 g_ext B.c hw_t u_vec y_vec]
      have hsym : ∀ a b : Fin 4, cMetricInChart4 g_ext B.c w a b = cMetricInChart4 g_ext B.c w b a :=
        fun a b => g_ext.symmetric _ _ _
      calc ∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * u_vec a * y_vec b
          = ∑ b : Fin 4, y_vec b * (∑ a : Fin 4, cMetricInChart4 g_ext B.c w b a * v_ker a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hsym a b]; dsimp [u_vec]; ring
        _ = ∑ b : Fin 4, y_vec b * ((Matrix.of (cMetricInChart4 g_ext B.c w)).mulVec v_ker b) := rfl
        _ = 0 := by simp [hv_mul]
    have hform_zero : g_ext.form x X = g_ext.form x 0 := by
      ext Y; rw [hdeg Y, map_zero, zero_apply]
    exact hX_ne (g_ext.nondegenerate x hform_zero)
  obtain ⟨w_det, hw_det, hmin_det⟩ := hK_comp.exists_isMinOn hK_ne hdet_cont
  let c_gdet := |(Matrix.of (cMetricInChart4 g_ext B.c w_det)).det|
  have hc_gdet_pos : 0 < c_gdet := hdet_pos w_det hw_det
  -- Observer quadratic form on underGraphBox4 B × sphere 0 1
  let Q_obs : Vec4 × Vec4 → ℝ := fun p =>
    (∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c p.1 a b * p.2 a * p.2 b) +
      2 * (-cMetricInChart4 g_ext B.c p.1 0 0)⁻¹ *
        (∑ b : Fin 4, cMetricInChart4 g_ext B.c p.1 0 b * p.2 b) ^ 2
  let S_prod : Set (Vec4 × Vec4) := underGraphBox4 B ×ˢ Metric.sphere (0 : Vec4) 1
  have hS_comp : IsCompact S_prod := hK_comp.prod (isCompact_sphere (0 : Vec4) 1)
  have hb0_sph : basisVec4 0 ∈ Metric.sphere (0 : Vec4) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    rw [Fin.sum_univ_four]
    simp [basisVec4_apply]
  have hS_ne : S_prod.Nonempty := ⟨(0, basisVec4 0), h0_mem, hb0_sph⟩
  have hQ_cont : ContinuousOn Q_obs S_prod := by
    have hm : ∀ a b : Fin 4, ContinuousOn (fun p : Vec4 × Vec4 => cMetricInChart4 g_ext B.c p.1 a b) S_prod :=
      fun a b => (hM_cont a b).comp continuousOn_fst (fun p hp => hp.1)
    have hu : ∀ a : Fin 4, ContinuousOn (fun p : Vec4 × Vec4 => p.2 a) S_prod :=
      fun a => ((EuclideanSpace.proj a : Vec4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
        ((hm a b).mul (hu a)).mul (hu b)
    · refine (continuousOn_const.mul ((hm 0 0).neg.inv₀ fun p hp => (hg00_pos p.1 hp.1).ne')).mul ?_
      exact (continuousOn_finsetSum _ fun b _ => (hm 0 b).mul (hu b)).pow 2
  have hQ_pos : ∀ p ∈ S_prod, 0 < Q_obs p := by
    rintro ⟨w, u⟩ ⟨hw, hu_sph⟩
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hu_ne : u ≠ 0 := fun h0 => by simp [h0] at hu_norm
    let x := B.c.symm w
    have hw_t : w ∈ B.c.target := hK_sub hw
    have hx_src : x ∈ B.c.source := B.c.map_target hw_t
    let T₀ : TangentSpace I₄ x := AtlasChart.field B.c (basisVec4 0) x
    let U : TangentSpace I₄ x := AtlasChart.field B.c u x
    have hT₀_sq : g_ext.form x T₀ T₀ = cMetricInChart4 g_ext B.c w 0 0 := rfl
    have hT₀_neg : g_ext.form x T₀ T₀ < 0 := by
      rw [hT₀_sq]; linarith [hg00_pos w hw]
    have hTU : g_ext.form x T₀ U = ∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * u b := by
      change g_ext.form (B.c.symm w) (AtlasChart.field B.c (basisVec4 0) (B.c.symm w))
        (AtlasChart.field B.c u (B.c.symm w)) = _
      rw [cMetricInChart4_form_field4 g_ext B.c hw_t (basisVec4 0) u]
      simp [Fin.sum_univ_four, basisVec4_apply]
    have hUU : g_ext.form x U U = ∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * u a * u b := by
      change g_ext.form (B.c.symm w) (AtlasChart.field B.c u (B.c.symm w))
        (AtlasChart.field B.c u (B.c.symm w)) = _
      exact cMetricInChart4_form_field4 g_ext B.c hw_t u u
    let α : ℝ := g_ext.form x T₀ U / g_ext.form x T₀ T₀
    let W_perp : TangentSpace I₄ x := U - α • T₀
    have horth : g_ext.form x T₀ W_perp = 0 := by
      dsimp [W_perp, α]; simp [smul_eq_mul, div_mul_cancel₀ _ hT₀_neg.ne]
    have hWW_nn : 0 ≤ g_ext.form x W_perp W_perp := by
      by_cases hW0 : W_perp = 0
      · simp [hW0]
      · exact (g_ext.positive_perpendicular hT₀_neg hW0 horth).le
    have hQ_eq : Q_obs (w, u) = (-g_ext.form x T₀ T₀) * α ^ 2 + g_ext.form x W_perp W_perp := by
      dsimp [Q_obs]
      rw [← hUU, ← hTU, ← hT₀_sq]
      have hU_d : U = W_perp + α • T₀ := by simp [W_perp]
      have hUU_exp : g_ext.form x U U = g_ext.form x W_perp W_perp + α ^ 2 * g_ext.form x T₀ T₀ := by
        conv_lhs => rw [hU_d]
        simp [horth, g_ext.symmetric x W_perp T₀, smul_eq_mul]; ring
      have hTU_exp : g_ext.form x T₀ U = α * g_ext.form x T₀ T₀ := by
        dsimp [α]; exact (div_mul_cancel₀ _ hT₀_neg.ne).symm
      rw [hUU_exp, hTU_exp]
      have hne : -g_ext.form x T₀ T₀ ≠ 0 := by linarith [hT₀_neg]
      field_simp [hne]; ring
    rw [hQ_eq]
    by_cases hα0 : α = 0
    · have hW_ne : W_perp ≠ 0 := by
        rw [show W_perp = U from by simp [W_perp, hα0]]
        intro hU0
        have hp : mvfderiv I₄ B.c x U = u := AtlasChart.push_field B.c B.hc_atlas u hx_src
        rw [hU0, map_zero] at hp
        exact hu_ne hp.symm
      have hWW_pos := g_ext.positive_perpendicular hT₀_neg hW_ne horth
      rw [hα0]; nlinarith [hWW_pos]
    · have h1 : 0 < (-g_ext.form x T₀ T₀) * α ^ 2 :=
        mul_pos (by linarith [hT₀_neg]) (sq_pos_of_ne_zero hα0)
      exact add_pos_of_pos_of_nonneg h1 hWW_nn
  obtain ⟨p_min, hp_min, hmin_Q⟩ := hS_comp.exists_isMinOn hS_ne hQ_cont
  let c_obs := Q_obs p_min
  have hc_obs_pos : 0 < c_obs := hQ_pos p_min hp_min
  refine ⟨hsmooth, c_g00, C_g00, c_gdet, c_obs, hc_g00_pos, hcC_g00, hc_gdet_pos, hc_obs_pos, ?_⟩
  intro w hw
  refine ⟨hmin_g00 hw, hmax_g00 hw, hmin_det hw, fun u => ?_⟩
  let u_lp : Vec4 := WithLp.toLp 2 u
  have hnorm_sq : ‖u_lp‖ ^ 2 = ∑ a : Fin 4, (u a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [u_lp]
  by_cases hu0 : ‖u_lp‖ = 0
  · have hall0 : ∀ a : Fin 4, u a = 0 := by
      have hsq0 : ∑ a : Fin 4, (u a) ^ 2 = 0 := by rw [← hnorm_sq, hu0]; ring
      intro a
      exact sq_eq_zero_iff.mp (le_antisymm
        (Finset.single_le_sum (fun b _ => sq_nonneg (u b)) (Finset.mem_univ a) |>.trans hsq0.le)
        (sq_nonneg _))
    have h1 : ∑ a : Fin 4, (u a) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hall0 a]; ring
    have h2 : ∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * u a * u b = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hall0 b, mul_zero]
    have h3 : ∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * u b = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [hall0 b, mul_zero]
    rw [h1, h2, h3]; ring_nf; exact le_rfl
  · have hpos_n : 0 < ‖u_lp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    let u_unit : Vec4 := ‖u_lp‖⁻¹ • u_lp
    have hu_sph : u_unit ∈ Metric.sphere (0 : Vec4) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0]
    have hq_ge : c_obs ≤ Q_obs (w, u_unit) := hmin_Q ⟨hw, hu_sph⟩
    have hu_unit_apply : ∀ a : Fin 4, u_unit a = ‖u_lp‖⁻¹ * u a := fun _ => rfl
    have hu_lp_apply : ∀ a : Fin 4, u_lp a = u a := fun _ => rfl
    have hscale : Q_obs (w, u_lp) = ‖u_lp‖ ^ 2 * Q_obs (w, u_unit) := by
      dsimp only [Q_obs]
      simp_rw [hu_unit_apply, hu_lp_apply]
      have h1 : (∑ a : Fin 4, ∑ b : Fin 4,
          cMetricInChart4 g_ext B.c w a b * (‖u_lp‖⁻¹ * u a) * (‖u_lp‖⁻¹ * u b)) =
          (‖u_lp‖⁻¹) ^ 2 * (∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * u a * u b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
      have h2 : (∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * (‖u_lp‖⁻¹ * u b)) =
          ‖u_lp‖⁻¹ * (∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * u b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
      rw [h1, h2]
      field_simp [hu0]
    have hmul := mul_le_mul_of_nonneg_left hq_ge (sq_nonneg ‖u_lp‖)
    rw [mul_comm (‖u_lp‖ ^ 2) c_obs, ← hscale, hnorm_sq] at hmul
    dsimp only [Q_obs] at hmul
    simp_rw [hu_lp_apply] at hmul
    exact hmul

/-- Weak-to-classical `L^p(underGraphOpen4 B)` integrability of `extMetricDerivSum4 g_ext B.c`
for `p = (min s 2).toReal ∈ (1, 2]` when `(1 : ℝ≥0∞) < s`. -/
lemma integrableOn_extMetricDerivSum_rpow
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    let p : ℝ := (min s 2).toReal
    1 < p ∧ p ≤ 2 ∧
    IntegrableOn (fun w => (extMetricDerivSum4 g_ext B.c w) ^ p) (underGraphOpen4 B) volume ∧
    IntegrableOn (extMetricDerivSum4 g_ext B.c) (underGraphOpen4 B) volume := by
  intro p
  let s_sub : ℝ≥0∞ := min s 2
  have hs_sub_gt1 : (1 : ℝ≥0∞) < s_sub := lt_min hs (by norm_num)
  have hs_sub_le2 : s_sub ≤ 2 := min_le_right _ _
  have hs_sub_ne_top : s_sub ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hs_sub_le2 ENNReal.coe_lt_top)
  have hp_gt1 : 1 < p := by
    dsimp [p]
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hs_sub_ne_top hs_sub_gt1
  have hp_le2 : p ≤ 2 := by
    dsimp [p]
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by norm_num
    rw [h2]
    exact ENNReal.toReal_mono (by norm_num) hs_sub_le2
  have hp_pos : 0 < p := lt_trans zero_lt_one hp_gt1
  have hofReal_p : ENNReal.ofReal p = s_sub := ENNReal.ofReal_toReal hs_sub_ne_top
  have hle_s : ENNReal.ofReal p ≤ s := hofReal_p.le.trans (min_le_left _ _)
  obtain ⟨hsmooth, _⟩ := underGraph_metric_smooth_and_coercive h_ext.toProperC0 B
  obtain ⟨D_w, hD_lp, hD_weak⟩ := h_ext.weak_w1p B.c B.hc_atlas
  let U := underGraphOpen4 B
  let K := underGraphBox4 B
  have hU_open := isOpen_underGraphOpen4 B
  have hK_comp := isCompact_underGraphBox4 B
  have hK_sub := underGraphBox4_subset_target B
  have hUK := underGraphOpen4_subset_box B
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hUK) hK_comp.measure_lt_top⟩
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hdg_entry_lp : ∀ σ μ ν : Fin 4,
      MemLp (fun w => |pderiv4 σ (fun z => cMetricInChart4 g_ext B.c z μ ν) w|)
        (ENNReal.ofReal p) (volume.restrict U) := by
    intro σ μ ν
    have hD_K_s : MemLp (D_w σ μ ν) s (volume.restrict K) := hD_lp K hK_comp hK_sub σ μ ν
    have hD_K_p : MemLp (D_w σ μ ν) (ENNReal.ofReal p) (volume.restrict K) :=
      hD_K_s.mono_exponent hle_s
    have hD_U_p : MemLp (D_w σ μ ν) (ENNReal.ofReal p) (volume.restrict U) :=
      hD_K_p.mono_measure (Measure.restrict_mono hUK le_rfl)
    have hae := TruthMines.StrongCosmicCensorship.weakDeriv_ae_eq_pderiv4_on_open
      (F := fun z => cMetricInChart4 g_ext B.c z μ ν) (D_σ := D_w σ μ ν)
      (c_target := B.c.target) (U := U) σ hU_open (hUK.trans hK_sub)
      ((hsmooth μ ν).of_le hle1)
      (fun K' hK'c hK'U => by
        let : IsFiniteMeasure (volume.restrict K') :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hK'c.measure_lt_top⟩
        exact (hD_K_p.mono_measure (Measure.restrict_mono (hK'U.trans hUK) le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact hp_gt1.le))
      (fun φ hφ_sm hφ_supp hφ_ts => by
        have heq : (fun y : Vec4 => cMetricInChart4 g_ext B.c y μ ν *
            TruthMines.BlackHoleUniqueness.pderiv4 σ φ y) =
            (fun y : Vec4 => cMetricInChart4 g_ext B.c y μ ν * (fderiv ℝ φ y (basisVec4 σ))) := by
          ext y; rw [← pderiv4_eq_bhu]; rfl
        rw [heq]
        exact hD_weak φ hφ_sm hφ_supp hφ_ts σ μ ν)
    have hdg_lp : MemLp (pderiv4 σ (fun z => cMetricInChart4 g_ext B.c z μ ν))
        (ENNReal.ofReal p) (volume.restrict U) := by
      refine (memLp_congr_ae ?_).mp hD_U_p
      rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
      filter_upwards [hae] with w hw hwU
      rw [hw hwU, ← pderiv4_eq_bhu]
    exact hdg_lp.abs
  have hdg_memLp : MemLp (extMetricDerivSum4 g_ext B.c) (ENNReal.ofReal p) (volume.restrict U) := by
    have heq : extMetricDerivSum4 g_ext B.c =
        ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          fun w => |pderiv4 σ (fun z => cMetricInChart4 g_ext B.c z μ ν) w| := by
      ext w; simp [extMetricDerivSum4]
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun σ _ =>
      memLp_finsetSum' Finset.univ fun μ _ =>
        memLp_finsetSum' Finset.univ fun ν _ => hdg_entry_lp σ μ ν
  have hdg_rpow : IntegrableOn (fun w => (extMetricDerivSum4 g_ext B.c w) ^ p) U volume := by
    have hnorm := hdg_memLp.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at hnorm
    refine hnorm.congr (Eventually.of_forall fun w => ?_)
    change ‖extMetricDerivSum4 g_ext B.c w‖ ^ p = (extMetricDerivSum4 g_ext B.c w) ^ p
    rw [Real.norm_eq_abs, abs_of_nonneg (extMetricDerivSum4_nonneg g_ext B.c w)]
  have hdg_l1 : IntegrableOn (extMetricDerivSum4 g_ext B.c) U volume :=
    hdg_memLp.integrable (by rw [ENNReal.one_le_ofReal]; exact hp_gt1.le)
  exact ⟨hp_gt1, hp_le2, hdg_rpow, hdg_l1⟩

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
