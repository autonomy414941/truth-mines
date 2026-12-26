module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.Statement
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.OpticalScreenCurrentTransfer
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.UnderGraphComponentBoundary
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Measures
import TruthMines.Results.AsymptoticallyKasnerInextendibility.BoundaryBoxChart
import TruthMines.StrongCosmicCensorship.BoundaryChart
import TruthMines.StrongCosmicCensorship.CauchyHorizonScreenCurrentBase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Compactness.Lindelof

/-!
# Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Obstruction for 4D Sub-Ballistic Contracting / Particle-Horizon Singularities

Proves Part 1 of `Claim.multisector_black_hole_w1s_inextendibility`:
- `volume_subBallisticContractingExitSet4_eq_zero`: For every `s ≥ 1`, every 4D smooth
  time-oriented Lorentzian spacetime `(M, g, T)`, every `C : SubBallisticContractingCollar4 g T`,
  every proper `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`, and every adapted Lipschitz
  under-graph future boundary chart `B : UnderGraphBoundaryChart4 g T g_ext ι`,
  `volume (subBallisticContractingExitSet4 B C) = 0`.
- `futureBoundary4_eq_empty_of_globalSubBallisticContracting`: When `(M, g, T)` is globally
  hyperbolic and `IsGlobalSubBallisticContractingSpacetime4 C` holds on `(0, T₀) × ℝ³`,
  `futureBoundary4 g T g_ext ι = ∅`.

Also exports shared `C⁰ ∩ W^{1,1}_loc` (`s ≥ 1`) Fubini–Tonelli ray integrability, coordinate
Euler–Lagrange / Koszul momentum derivative bounds, and `chartLIntegral` volume-comparison helpers
reused in `PositiveAreaCorner.lean`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Shared `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s`) Ray Integrability and `chartGram` Volume Bridge -/

/-- Canonical interior witness point in `M` extracted from the non-empty open under-graph region
above `x = 0` of any `B : UnderGraphBoundaryChart4 g T g_ext ι`. -/
def underGraphDefaultPoint4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι) : M :=
  (B.hunder_range 0 (Metric.mem_ball_self B.hr_pos) (-3 * B.ε₀ / 4)
    ⟨by linarith [B.hε₀_pos],
      lt_of_lt_of_le (by linarith [B.hε₀_pos])
        (B.hf_bounds 0 (Metric.mem_closedBall_self B.hr_pos.le)).1⟩).choose

/-- Weak-to-classical `L¹(underGraphOpen4 B)` integrability of `extMetricDerivSum4 g_ext B.c`
for every exponent `(1 : ℝ≥0∞) ≤ s` (including the critical endpoint `s = 1`). -/
lemma integrableOn_extMetricDerivSum_of_one_le
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) ≤ s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    IntegrableOn (extMetricDerivSum4 g_ext B.c) (underGraphOpen4 B) volume := by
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
        (1 : ℝ≥0∞) (volume.restrict U) := by
    intro σ μ ν
    have hD_K_s : MemLp (D_w σ μ ν) s (volume.restrict K) := hD_lp K hK_comp hK_sub σ μ ν
    have hD_K_1 : MemLp (D_w σ μ ν) (1 : ℝ≥0∞) (volume.restrict K) :=
      hD_K_s.mono_exponent hs
    have hD_U_1 : MemLp (D_w σ μ ν) (1 : ℝ≥0∞) (volume.restrict U) :=
      hD_K_1.mono_measure (Measure.restrict_mono hUK le_rfl)
    have hae := TruthMines.StrongCosmicCensorship.weakDeriv_ae_eq_pderiv4_on_open
      (F := fun z => cMetricInChart4 g_ext B.c z μ ν) (D_σ := D_w σ μ ν)
      (c_target := B.c.target) (U := U) σ hU_open (hUK.trans hK_sub)
      ((hsmooth μ ν).of_le hle1)
      (fun K' hK'c hK'U => by
        let : IsFiniteMeasure (volume.restrict K') :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hK'c.measure_lt_top⟩
        exact (hD_K_1.mono_measure (Measure.restrict_mono (hK'U.trans hUK) le_rfl)).integrable le_rfl)
      (fun φ hφ_sm hφ_supp hφ_ts => by
        have heq : (fun y : Vec4 => cMetricInChart4 g_ext B.c y μ ν *
            TruthMines.BlackHoleUniqueness.pderiv4 σ φ y) =
            (fun y : Vec4 => cMetricInChart4 g_ext B.c y μ ν * (fderiv ℝ φ y (basisVec4 σ))) := by
          ext y; rw [← pderiv4_eq_bhu]; rfl
        rw [heq]
        exact hD_weak φ hφ_sm hφ_supp hφ_ts σ μ ν)
    have hdg_lp : MemLp (pderiv4 σ (fun z => cMetricInChart4 g_ext B.c z μ ν))
        (1 : ℝ≥0∞) (volume.restrict U) := by
      refine (memLp_congr_ae ?_).mp hD_U_1
      rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
      filter_upwards [hae] with w hw hwU
      rw [hw hwU, ← pderiv4_eq_bhu]
    exact hdg_lp.abs
  have hdg_memLp : MemLp (extMetricDerivSum4 g_ext B.c) (1 : ℝ≥0∞) (volume.restrict U) := by
    have heq : extMetricDerivSum4 g_ext B.c =
        ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          fun w => |pderiv4 σ (fun z => cMetricInChart4 g_ext B.c z μ ν) w| := by
      ext w; simp [extMetricDerivSum4]
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun σ _ =>
      memLp_finsetSum' Finset.univ fun μ _ =>
        memLp_finsetSum' Finset.univ fun ν _ => hdg_entry_lp σ μ ν
  exact hdg_memLp.integrable le_rfl

/-- Measure-preserving equivalence `Vec4 ≃ᵐ ℝ × Vec3` splitting `w ↦ (w 0, spatialProj4 w)`. -/
def vec4EquivTimeSpatial4 : Vec4 ≃ᵐ (ℝ × Vec3) :=
  ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

lemma vec4EquivTimeSpatial4_symm_apply (t : ℝ) (x : Vec3) :
    vec4EquivTimeSpatial4.symm (t, x) = joinTimeSpatial4 t x := by
  ext μ
  have h := vec4EquivTimeSpatial4.apply_symm_apply (t, x)
  have ha : vec4EquivTimeSpatial4 (vec4EquivTimeSpatial4.symm (t, x)) =
      (vec4EquivTimeSpatial4.symm (t, x) 0, spatialProj4 (vec4EquivTimeSpatial4.symm (t, x))) := by
    refine Prod.ext rfl ?_
    ext j; fin_cases j <;> rfl
  rw [ha] at h
  fin_cases μ
  · exact congrArg Prod.fst h
  · exact congrArg (fun v : Vec3 => v 0) (congrArg Prod.snd h)
  · exact congrArg (fun v : Vec3 => v 1) (congrArg Prod.snd h)
  · exact congrArg (fun v : Vec3 => v 2) (congrArg Prod.snd h)

lemma measurePreserving_vec4EquivTimeSpatial4 :
    MeasurePreserving vec4EquivTimeSpatial4 (volume : Measure Vec4)
      ((volume : Measure ℝ).prod (volume : Measure Vec3)) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm)

lemma contDiffAt_pderiv4_top4 {μ : Fin 4} {f : Vec4 → ℝ} {z : Vec4}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 μ f) z := by
  unfold pderiv4
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp z
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

/-- Fubini–Tonelli vertical-ray `L¹` integrability of `extMetricDerivSum4 g_ext B.c` for
Lebesgue-a.e. `y ∈ Metric.ball 0 B.r` across all `(1 : ℝ≥0∞) ≤ s`. -/
lemma ae_spatial_ray_extMetricDerivSum_integrable_of_one_le
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) ≤ s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    ∀ᵐ y ∂(volume : Measure Vec3),
      y ∈ Metric.ball (0 : Vec3) B.r →
        IntegrableOn (fun t : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 t y))
          (Set.Ioo (-B.ε₀) (B.f y)) (volume : Measure ℝ) := by
  have hdg_l1 := integrableOn_extMetricDerivSum_of_one_le hs h_ext B
  have hU_open := isOpen_underGraphOpen4 B
  have hF_int : Integrable
      ((underGraphOpen4 B).indicator (extMetricDerivSum4 g_ext B.c)) (volume : Measure Vec4) :=
    hdg_l1.integrable_indicator hU_open.measurableSet
  have hmp_symm := measurePreserving_vec4EquivTimeSpatial4.symm
  have hprod_int : Integrable
      (((underGraphOpen4 B).indicator (extMetricDerivSum4 g_ext B.c)) ∘
        vec4EquivTimeSpatial4.symm)
      ((volume : Measure ℝ).prod (volume : Measure Vec3)) :=
    hmp_symm.integrable_comp_of_integrable hF_int
  have hae := hprod_int.prod_left_ae
  filter_upwards [hae] with y hy_int hy_ball
  have hrestr : IntegrableOn
      (fun t : ℝ => ((underGraphOpen4 B).indicator (extMetricDerivSum4 g_ext B.c))
        (vec4EquivTimeSpatial4.symm (t, y)))
      (Set.Ioo (-B.ε₀) (B.f y)) (volume : Measure ℝ) :=
    hy_int.integrableOn
  refine hrestr.congr_fun ?_ measurableSet_Ioo
  intro t ht
  dsimp only
  rw [vec4EquivTimeSpatial4_symm_apply]
  have hw_mem : joinTimeSpatial4 t y ∈ underGraphOpen4 B := by
    have hs_eq : spatialProj4 (joinTimeSpatial4 t y) = y := by ext j; fin_cases j <;> rfl
    have h0_eq : (joinTimeSpatial4 t y) 0 = t := rfl
    exact ⟨hs_eq.symm ▸ hy_ball, h0_eq.symm ▸ ht.1, by rw [h0_eq, hs_eq]; exact ht.2⟩
  exact Set.indicator_of_mem hw_mem (extMetricDerivSum4 g_ext B.c)

/-- `basisVec4 μ` coincides with `EuclideanSpace.single μ (1 : ℝ)`. -/
lemma basisVec4_eq_single4 (μ : Fin 4) :
    basisVec4 μ = EuclideanSpace.single μ (1 : ℝ) := by
  ext ν
  fin_cases μ <;> fin_cases ν <;> simp [basisVec4_apply]

/-- On `e.target`, `chartGram g.toPseudoRiemannianMetric e z` evaluates `g.form (e.symm z)` on
`AtlasChart.field e (basisVec4 μ)`. -/
lemma chartGram_eq_field_gram4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {e : OpenPartialHomeomorph M Vec4}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) {z : Vec4} (hz : z ∈ e.target) :
    ∀ μ ν : Fin 4,
      chartGram g.toPseudoRiemannianMetric e z μ ν =
        g.form (e.symm z) (AtlasChart.field e (basisVec4 μ) (e.symm z))
          (AtlasChart.field e (basisVec4 ν) (e.symm z)) := by
  intro μ ν
  have hp : e.symm z ∈ e.source := e.map_target hz
  have hvec : ∀ σ : Fin 4,
      mfderivWithin I₄ I₄ (e.extend I₄).symm (range I₄) z (EuclideanSpace.single σ 1) =
        AtlasChart.field e (basisVec4 σ) (e.symm z) := by
    intro σ
    have h1 : mfderivWithin I₄ I₄ (e.extend I₄).symm (range I₄) z (EuclideanSpace.single σ 1) =
        mfderiv I₄ I₄ e.symm z (basisVec4 σ) := by
      have hext_symm : ⇑(e.extend I₄).symm = ⇑e.symm := rfl
      have h_univ : range I₄ = (Set.univ : Set Vec4) := by simp
      rw [hext_symm, h_univ, mfderivWithin_univ, ← basisVec4_eq_single4 σ]
    rw [h1]
    obtain ⟨Je, hJe⟩ := AtlasConnection.mvfderiv_chart_isInvertible e he hp
    apply Je.injective
    change Je.toContinuousLinearMap (mfderiv I₄ I₄ e.symm z (basisVec4 σ)) =
      Je.toContinuousLinearMap (AtlasChart.field e (basisVec4 σ) (e.symm z))
    rw [hJe]
    unfold mvfderiv
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    rw [AtlasChart.push_field e he (basisVec4 σ) hp]
    let v_t : TangentSpace I₄ z := basisVec4 σ
    have hm1 : MDifferentiableAt I₄ I₄ e.symm z :=
      (contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt (by simp)
    have hm2 : MDifferentiableAt I₄ I₄ e (e.symm z) :=
      (contMDiffAt_of_mem_maximalAtlas he hp).mdifferentiableAt (by simp)
    have hcomp_id := mfderiv_comp z hm2 hm1
    have hev_id : (e ∘ e.symm) =ᶠ[𝓝 z] (id : Vec4 → Vec4) := by
      filter_upwards [e.open_target.mem_nhds hz] with u hu
      exact e.right_inv hu
    have hid_app : mfderiv I₄ I₄ (e ∘ e.symm) z v_t = v_t := by
      rw [hev_id.mfderiv_eq, mfderiv_id]; rfl
    exact (congrArg (fun L => L v_t) hcomp_id).symm.trans hid_app
  unfold chartGram
  rw [hvec μ, hvec ν]
  rfl

/-- On `(pullbackChart4 hc0 B.c B.hc_atlas q_def).target`, `chartGram` agrees entrywise with
`cMetricInChart4 g_ext B.c`. -/
lemma chartGram_pullbackChart4_eq_cMetric4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (q_def : M) {w : Vec4}
    (hw : w ∈ (pullbackChart4 hc0 c hc q_def).target) :
    chartGram g.toPseudoRiemannianMetric (pullbackChart4 hc0 c hc q_def) w =
      Matrix.of (cMetricInChart4 g_ext c w) := by
  let cp := pullbackChart4 hc0 c hc q_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas hc0 c hc q_def
  ext μ ν
  rw [chartGram_eq_field_gram4 g hcp hw, Matrix.of_apply]
  have hps : cp.symm w ∈ cp.source := cp.map_target hw
  have hsymm : ι (cp.symm w) = c.symm w := pullbackChart4_symm_ι hc0 c hc q_def hw
  change g.form (cp.symm w) (AtlasChart.field cp (basisVec4 μ) (cp.symm w))
      (AtlasChart.field cp (basisVec4 ν) (cp.symm w)) = cMetricInChart4 g_ext c w μ ν
  rw [← hc0.isometry (cp.symm w),
    mfderiv_ι_field_pullbackChart4 hc0 c hc q_def hps (basisVec4 μ),
    mfderiv_ι_field_pullbackChart4 hc0 c hc q_def hps (basisVec4 ν)]
  dsimp [cMetricInChart4]
  rw [hsymm]

/-- Intrinsic 4-volume invariance between an open tube `U_tube ⊆ underGraphOpen4 B` in `B.c`
coordinates and its diffeomorphic image `(e₂ ∘ cp.symm) '' U_tube` in any maximal-atlas chart
`e₂` on `M`. -/
lemma openTube_chartVolume_compare4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {e₂ : OpenPartialHomeomorph M Vec4}
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {U_tube : Set Vec4} (hU_open : IsOpen U_tube)
    (hU_ug : U_tube ⊆ underGraphOpen4 B)
    (hU_e2 : ∀ w ∈ U_tube,
      (pullbackChart4 hc0 B.c B.hc_atlas (underGraphDefaultPoint4 B)).symm w ∈ e₂.source) :
    ∫⁻ w in U_tube,
        ENNReal.ofReal (Real.sqrt |(Matrix.of (cMetricInChart4 g_ext B.c w)).det|) ∂volume =
      ∫⁻ z in (fun w => e₂ ((pullbackChart4 hc0 B.c B.hc_atlas
          (underGraphDefaultPoint4 B)).symm w)) '' U_tube,
        ENNReal.ofReal (chartVolumeDensity g.toPseudoRiemannianMetric e₂ z) ∂volume := by
  classical
  have hU_meas : MeasurableSet U_tube := hU_open.measurableSet
  let q_def := underGraphDefaultPoint4 B
  let cp := pullbackChart4 hc0 B.c B.hc_atlas q_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas hc0 B.c B.hc_atlas q_def
  have hU_cp : U_tube ⊆ cp.target := by
    intro w hw
    have hw_ug := hU_ug hw
    have hw_eta : joinTimeSpatial4 (w 0) (spatialProj4 w) = w := joinTimeSpatial4_eta_local w
    refine ⟨underGraphBox4_subset_target B (underGraphOpen4_subset_box B hw_ug), ?_⟩
    rw [Set.mem_preimage, ← hw_eta]
    exact B.hunder_range (spatialProj4 w) hw_ug.1 (w 0) ⟨hw_ug.2.1, hw_ug.2.2⟩
  let A_M : Set M := cp.symm '' U_tube
  let f_ind : M → ℝ≥0∞ := A_M.indicator (fun _ => 1)
  have hsupp : ∀ p : M, f_ind p ≠ 0 → p ∈ cp.source ∩ e₂.source := by
    intro p hp
    have hpA : p ∈ A_M := by
      by_contra hnot
      exact hp (Set.indicator_of_notMem hnot _)
    rcases hpA with ⟨w, hw, rfl⟩
    exact ⟨cp.map_target (hU_cp hw), hU_e2 w hw⟩
  have hinv := chartLIntegral_eq_of_support_subset
    (admissibleModel_boundaryless (N := M)) g.toPseudoRiemannianMetric hcp he₂ hsupp
  -- Evaluate LHS (`cp`)
  have hlhs : chartLIntegral g.toPseudoRiemannianMetric cp f_ind =
      ∫⁻ w in U_tube,
        ENNReal.ofReal (Real.sqrt |(Matrix.of (cMetricInChart4 g_ext B.c w)).det|) ∂volume := by
    unfold chartLIntegral
    have hext_t : (cp.extend I₄).target = cp.target := by simp
    have hext_s : ∀ w : Vec4, (cp.extend I₄).symm w = cp.symm w := fun _ => rfl
    simp_rw [hext_t, hext_s]
    rw [← lintegral_indicator cp.open_target.measurableSet, ← lintegral_indicator hU_meas]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ U_tube
    · have hw_t : w ∈ cp.target := hU_cp hw
      have hA : cp.symm w ∈ A_M := ⟨w, hw, rfl⟩
      simp only [Set.indicator_of_mem hw_t, Set.indicator_of_mem hw, f_ind,
        Set.indicator_of_mem hA, mul_one]
      unfold chartVolumeDensity
      rw [chartGram_pullbackChart4_eq_cMetric4 hc0 B.hc_atlas q_def hw_t]
    · simp only [Set.indicator_of_notMem hw]
      by_cases hw_t : w ∈ cp.target
      · have hnotA : cp.symm w ∉ A_M := by
          rintro ⟨w', hw', heq⟩
          have hww' : w' = w := by
            rw [← cp.right_inv (hU_cp hw'), heq, cp.right_inv hw_t]
          exact hw (hww' ▸ hw')
        simp [Set.indicator_of_mem hw_t, f_ind, Set.indicator_of_notMem hnotA]
      · simp [Set.indicator_of_notMem hw_t]
  -- Evaluate RHS (`e₂`)
  let V_img : Set Vec4 := (fun w => e₂ (cp.symm w)) '' U_tube
  have hV_sub : V_img ⊆ e₂.target := by
    rintro _ ⟨w, hw, rfl⟩
    exact e₂.map_source (hU_e2 w hw)
  have hV_pre : e₂.target ∩ (e₂.symm ⁻¹' A_M) = V_img := by
    ext z
    constructor
    · rintro ⟨hz_t, w, hw, hsymm_eq⟩
      refine ⟨w, hw, ?_⟩
      dsimp only
      rw [hsymm_eq, e₂.right_inv hz_t]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e₂.map_source (hU_e2 w hw), w, hw, ?_⟩
      rw [e₂.left_inv (hU_e2 w hw)]
  have hV_meas : MeasurableSet V_img := by
    let E_open : Set Vec4 := e₂.target ∩ (e₂.symm ⁻¹' cp.source)
    have hE_open : IsOpen E_open :=
      e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target cp.open_source
    have hpre_eq : V_img = E_open ∩ ((fun z => cp (e₂.symm z)) ⁻¹' U_tube) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hps : cp.symm w ∈ e₂.source := hU_e2 w hw
        have hpsc : cp.symm w ∈ cp.source := cp.map_target (hU_cp hw)
        refine ⟨⟨e₂.map_source hps, ?_⟩, ?_⟩
        · rw [Set.mem_preimage, e₂.left_inv hps]; exact hpsc
        · rw [Set.mem_preimage, e₂.left_inv hps, cp.right_inv (hU_cp hw)]; exact hw
      · rintro ⟨⟨hz_t, hz_cp⟩, hz_U⟩
        refine ⟨cp (e₂.symm z), hz_U, ?_⟩
        dsimp only
        rw [cp.left_inv hz_cp, e₂.right_inv hz_t]
    rw [hpre_eq]
    have hcont_inv : ContinuousOn (fun z => cp (e₂.symm z)) E_open :=
      cp.continuousOn.comp (e₂.continuousOn_symm.mono Set.inter_subset_left)
        fun z hz => hz.2
    exact (hcont_inv.isOpen_inter_preimage hE_open hU_open).measurableSet
  have hrhs : chartLIntegral g.toPseudoRiemannianMetric e₂ f_ind =
      ∫⁻ z in V_img,
        ENNReal.ofReal (chartVolumeDensity g.toPseudoRiemannianMetric e₂ z) ∂volume := by
    unfold chartLIntegral
    have hext_t : (e₂.extend I₄).target = e₂.target := by simp
    have hext_s : ∀ z : Vec4, (e₂.extend I₄).symm z = e₂.symm z := fun _ => rfl
    simp_rw [hext_t, hext_s]
    rw [← lintegral_indicator e₂.open_target.measurableSet, ← lintegral_indicator hV_meas]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ V_img
    · have hz_t : z ∈ e₂.target := hV_sub hz
      have hz_pre : z ∈ e₂.target ∩ (e₂.symm ⁻¹' A_M) := hV_pre.symm ▸ hz
      have hmemA : e₂.symm z ∈ A_M := hz_pre.2
      simp [Set.indicator_of_mem hz_t, Set.indicator_of_mem hz, f_ind,
        Set.indicator_of_mem hmemA]
    · simp only [Set.indicator_of_notMem hz]
      by_cases hz_t : z ∈ e₂.target
      · have hnotA : e₂.symm z ∉ A_M := fun hA => hz (hV_pre ▸ ⟨hz_t, hA⟩)
        simp [Set.indicator_of_mem hz_t, f_ind, Set.indicator_of_notMem hnotA]
      · simp [Set.indicator_of_notMem hz_t]
  rw [← hlhs, ← hrhs]
  exact hinv

/-- Observer-norm `L¹` bound in `B.c` coordinates from `underGraph_metric_smooth_and_coercive`:
if a vector `x_vec : Fin 4 → ℝ` at `w ∈ underGraphBox4 B` has non-negative `g_w`-norm bounded above
by `Q_max ≥ 0`, then `∑ ν, |x_vec ν| ≤ 2 * √(c_obs⁻¹ * (Q_max + 2 * c_g00⁻¹ * P_val²))` where
`P_val = ∑ b, g_w(w)_{0b} * x_vec b`. -/
lemma observer_l1_norm_le_of_spacelike_or_null4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {c_g00 c_obs Q_max : ℝ} (hc_g00 : 0 < c_g00) (hc_obs : 0 < c_obs) (hQ_nn : 0 ≤ Q_max)
    {w : Vec4}
    (hcoerc : c_g00 ≤ -cMetricInChart4 g_ext B.c w 0 0 ∧
      ∀ u : Fin 4 → ℝ,
        c_obs * (∑ a : Fin 4, (u a) ^ 2) ≤
          (∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * u a * u b) +
            2 * (-cMetricInChart4 g_ext B.c w 0 0)⁻¹ *
              (∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * u b) ^ 2)
    (x_vec : Fin 4 → ℝ)
    (hquad_le : (∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * x_vec a * x_vec b) ≤
      Q_max) :
    let P_val : ℝ := ∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * x_vec b
    ∑ ν : Fin 4, |x_vec ν| ≤
      2 * Real.sqrt (c_obs⁻¹ * (Q_max + 2 * c_g00⁻¹ * 1)) * (1 + |P_val|) := by
  intro P_val
  have h00_pos : 0 < -cMetricInChart4 g_ext B.c w 0 0 := lt_of_lt_of_le hc_g00 hcoerc.1
  have hinv_le : (-cMetricInChart4 g_ext B.c w 0 0)⁻¹ ≤ c_g00⁻¹ :=
    inv_anti₀ hc_g00 hcoerc.1
  have hsq_sum : c_obs * (∑ a : Fin 4, (x_vec a) ^ 2) ≤
      Q_max + 2 * c_g00⁻¹ * P_val ^ 2 := by
    have hc1 := hcoerc.2 x_vec
    have hmul : 2 * (-cMetricInChart4 g_ext B.c w 0 0)⁻¹ * P_val ^ 2 ≤
        2 * c_g00⁻¹ * P_val ^ 2 := by
      have hnn : 0 ≤ P_val ^ 2 := sq_nonneg P_val
      nlinarith
    linarith
  have hfactor : Q_max + 2 * c_g00⁻¹ * P_val ^ 2 ≤
      (Q_max + 2 * c_g00⁻¹ * 1) * (1 + |P_val|) ^ 2 := by
    have h1 : 1 ≤ (1 + |P_val|) ^ 2 := by nlinarith [abs_nonneg P_val]
    have h2 : P_val ^ 2 ≤ (1 + |P_val|) ^ 2 := by
      have hp : P_val ^ 2 = |P_val| ^ 2 := (sq_abs P_val).symm
      nlinarith [abs_nonneg P_val, hp]
    have hcg_nn : 0 ≤ 2 * c_g00⁻¹ := by positivity
    nlinarith
  have hsum_le : ∑ a : Fin 4, (x_vec a) ^ 2 ≤
      (c_obs⁻¹ * (Q_max + 2 * c_g00⁻¹ * 1)) * (1 + |P_val|) ^ 2 := by
    have hdiv : ∑ a : Fin 4, (x_vec a) ^ 2 ≤
        c_obs⁻¹ * ((Q_max + 2 * c_g00⁻¹ * 1) * (1 + |P_val|) ^ 2) := by
      rw [inv_mul_eq_div, le_div_iff₀' hc_obs]
      exact hsq_sum.trans hfactor
    linarith
  -- Cauchy-Schwarz on Fin 4: (∑ |x_vec ν|)² ≤ 4 * ∑ (x_vec ν)²
  have hcs4 : (∑ ν : Fin 4, |x_vec ν|) ^ 2 ≤ 4 * (∑ ν : Fin 4, (x_vec ν) ^ 2) := by
    have hsq : ∀ ν : Fin 4, |x_vec ν| ^ 2 = (x_vec ν) ^ 2 := fun ν => sq_abs (x_vec ν)
    simp only [Fin.sum_univ_four]
    nlinarith [hsq 0, hsq 1, hsq 2, hsq 3,
      sq_nonneg (|x_vec 0| - |x_vec 1|), sq_nonneg (|x_vec 0| - |x_vec 2|),
      sq_nonneg (|x_vec 0| - |x_vec 3|), sq_nonneg (|x_vec 1| - |x_vec 2|),
      sq_nonneg (|x_vec 1| - |x_vec 3|), sq_nonneg (|x_vec 2| - |x_vec 3|)]
  have hl1_nn : 0 ≤ ∑ ν : Fin 4, |x_vec ν| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK_nn : 0 ≤ c_obs⁻¹ * (Q_max + 2 * c_g00⁻¹ * 1) := by positivity
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (c_obs⁻¹ * (Q_max + 2 * c_g00⁻¹ * 1)) * (1 + |P_val|) := by
    positivity
  rw [← Real.sqrt_sq hl1_nn, ← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have hrhs_sq : (2 * Real.sqrt (c_obs⁻¹ * (Q_max + 2 * c_g00⁻¹ * 1)) * (1 + |P_val|)) ^ 2 =
      4 * ((c_obs⁻¹ * (Q_max + 2 * c_g00⁻¹ * 1)) * (1 + |P_val|) ^ 2) := by
    have hsqK : (Real.sqrt (c_obs⁻¹ * (Q_max + 2 * c_g00⁻¹ * 1))) ^ 2 =
        c_obs⁻¹ * (Q_max + 2 * c_g00⁻¹ * 1) := Real.sq_sqrt hK_nn
    nlinarith [hsqK]
  rw [hrhs_sq]
  nlinarith [hcs4, hsum_le]

/-- Open overlap domain in `B.c` coordinates between `underGraphOpen4 B` and any maximal-atlas
chart `e₂` on `M`. -/
def chartOverlapUnderGraphOpen4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (e₂ : OpenPartialHomeomorph M Vec4) : Set Vec4 :=
  underGraphOpen4 B ∩
    ((pullbackChart4 hc0 B.c B.hc_atlas (underGraphDefaultPoint4 B)).symm ⁻¹' e₂.source)

/-- Forward coordinate transition `Φ = e₂ ∘ cp.symm` from `B.c` coordinates to `e₂` coordinates. -/
def chartOverlapPhi4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (e₂ : OpenPartialHomeomorph M Vec4) (w : Vec4) : Vec4 :=
  e₂ ((pullbackChart4 hc0 B.c B.hc_atlas (underGraphDefaultPoint4 B)).symm w)

/-- Inverse coordinate transition `Φ⁻¹ = cp ∘ e₂.symm` from `e₂` coordinates to `B.c` coordinates. -/
def chartOverlapPhiInv4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (e₂ : OpenPartialHomeomorph M Vec4) (z : Vec4) : Vec4 :=
  (pullbackChart4 hc0 B.c B.hc_atlas (underGraphDefaultPoint4 B)) (e₂.symm z)

/-- Smoothness, invertibility, and metric pullback law for `chartOverlapPhi4` on
`chartOverlapUnderGraphOpen4 hc0 B e₂`. -/
lemma chartOverlapPhi4_properties
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {e₂ : OpenPartialHomeomorph M Vec4}
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I₄ ∞ M) :
    let U := chartOverlapUnderGraphOpen4 hc0 B e₂
    let Φ := chartOverlapPhi4 hc0 B e₂
    let Φ_inv := chartOverlapPhiInv4 hc0 B e₂
    IsOpen U ∧
    IsOpen (Φ '' U) ∧
    Φ '' U ⊆ e₂.target ∧
    (∀ w ∈ U, Φ_inv (Φ w) = w) ∧
    (∀ z ∈ Φ '' U, Φ (Φ_inv z) = z) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Φ U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U) ∧
    (∀ w ∈ U, ∀ a b : Fin 4,
      cMetricInChart4 g_ext B.c w a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun r => Φ r α) w *
            chartGram g.toPseudoRiemannianMetric e₂ (Φ w) α β *
            pderiv4 b (fun r => Φ r β) w) := by
  intro U Φ Φ_inv
  let q_def := underGraphDefaultPoint4 B
  let cp := pullbackChart4 hc0 B.c B.hc_atlas q_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas hc0 B.c B.hc_atlas q_def
  have hU_cp : underGraphOpen4 B ⊆ cp.target := by
    intro w hw_ug
    have hw_eta : joinTimeSpatial4 (w 0) (spatialProj4 w) = w := joinTimeSpatial4_eta_local w
    refine ⟨underGraphBox4_subset_target B (underGraphOpen4_subset_box B hw_ug), ?_⟩
    rw [Set.mem_preimage, ← hw_eta]
    exact B.hunder_range (spatialProj4 w) hw_ug.1 (w 0) ⟨hw_ug.2.1, hw_ug.2.2⟩
  have hU_open : IsOpen U := by
    have hpre_open : IsOpen (cp.target ∩ (cp.symm ⁻¹' e₂.source)) :=
      cp.continuousOn_symm.isOpen_inter_preimage cp.open_target e₂.open_source
    have heq : U = underGraphOpen4 B ∩ (cp.target ∩ (cp.symm ⁻¹' e₂.source)) := by
      ext w; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hU_cp h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    rw [heq]
    exact (isOpen_underGraphOpen4 B).inter hpre_open
  have hV_sub : Φ '' U ⊆ e₂.target := by
    rintro _ ⟨w, hw, rfl⟩
    exact e₂.map_source hw.2
  have hleft : ∀ w ∈ U, Φ_inv (Φ w) = w := by
    intro w hw
    dsimp [Φ, Φ_inv, chartOverlapPhi4, chartOverlapPhiInv4]
    rw [e₂.left_inv hw.2, cp.right_inv (hU_cp hw.1)]
  have hright : ∀ z ∈ Φ '' U, Φ (Φ_inv z) = z := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hleft w hw]
  have hV_eq : Φ '' U = (e₂.target ∩ (e₂.symm ⁻¹' cp.source)) ∩ (Φ_inv ⁻¹' U) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨e₂.map_source hw.2, ?_⟩, ?_⟩
      · rw [Set.mem_preimage]
        dsimp [Φ, chartOverlapPhi4]
        rw [e₂.left_inv hw.2]
        exact cp.map_target (hU_cp hw.1)
      · rw [Set.mem_preimage, hleft w hw]; exact hw
    · rintro ⟨⟨hz_t, hz_cp⟩, hz_U⟩
      refine ⟨Φ_inv z, hz_U, ?_⟩
      dsimp [Φ, Φ_inv, chartOverlapPhi4, chartOverlapPhiInv4]
      rw [cp.left_inv hz_cp, e₂.right_inv hz_t]
  have hV_open : IsOpen (Φ '' U) := by
    rw [hV_eq]
    have hE_open : IsOpen (e₂.target ∩ (e₂.symm ⁻¹' cp.source)) :=
      e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target cp.open_source
    have hcont_inv : ContinuousOn Φ_inv (e₂.target ∩ (e₂.symm ⁻¹' cp.source)) :=
      cp.continuousOn.comp (e₂.continuousOn_symm.mono Set.inter_subset_left) fun z hz => hz.2
    exact hcont_inv.isOpen_inter_preimage hE_open hU_open
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U := by
    intro w hw
    have h1 : ContMDiffAt I₄ I₄ ∞ cp.symm w :=
      contMDiffAt_symm_of_mem_maximalAtlas hcp (hU_cp hw.1)
    have h2 : ContMDiffAt I₄ I₄ ∞ e₂ (cp.symm w) :=
      contMDiffAt_of_mem_maximalAtlas he₂ hw.2
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp w h1)).contDiffWithinAt
  have hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U) := by
    rintro _ ⟨w, hw, rfl⟩
    have hz_t : Φ w ∈ e₂.target := e₂.map_source hw.2
    have h1 : ContMDiffAt I₄ I₄ ∞ e₂.symm (Φ w) :=
      contMDiffAt_symm_of_mem_maximalAtlas he₂ hz_t
    have h2 : ContMDiffAt I₄ I₄ ∞ cp (e₂.symm (Φ w)) := by
      have heq : e₂.symm (Φ w) = cp.symm w := e₂.left_inv hw.2
      rw [heq]
      exact contMDiffAt_of_mem_maximalAtlas hcp (cp.map_target (hU_cp hw.1))
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp (Φ w) h1)).contDiffWithinAt
  have hpull : ∀ w ∈ U, ∀ a b : Fin 4,
      cMetricInChart4 g_ext B.c w a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun r => Φ r α) w *
            chartGram g.toPseudoRiemannianMetric e₂ (Φ w) α β *
            pderiv4 b (fun r => Φ r β) w := by
    intro w hw a b
    have hw_cp : w ∈ cp.target := hU_cp hw.1
    have hps_cp : cp.symm w ∈ cp.source := cp.map_target hw_cp
    have hps_e2 : cp.symm w ∈ e₂.source := hw.2
    have hrt_e2 : e₂.symm (Φ w) = cp.symm w := e₂.left_inv hps_e2
    have hgram := chartGram_pullbackChart4_eq_cMetric4 hc0 B.hc_atlas q_def hw_cp
    have h1 : cMetricInChart4 g_ext B.c w a b =
        g.form (cp.symm w) (AtlasChart.field cp (basisVec4 a) (cp.symm w))
          (AtlasChart.field cp (basisVec4 b) (cp.symm w)) := by
      rw [← Matrix.of_apply (cMetricInChart4 g_ext B.c w) a b, ← hgram,
        chartGram_eq_field_gram4 g hcp hw_cp]
    -- Expand `AtlasChart.field cp (basisVec4 σ) (cp.symm w)` in `AtlasChart.field e₂`
    have hfield_decomp : ∀ σ : Fin 4,
        AtlasChart.field cp (basisVec4 σ) (cp.symm w) =
          ∑ α : Fin 4, pderiv4 σ (fun r => Φ r α) w •
            AtlasChart.field e₂ (basisVec4 α) (cp.symm w) := by
      intro σ
      obtain ⟨Je, hJe⟩ := AtlasConnection.mvfderiv_chart_isInvertible e₂ he₂ hps_e2
      apply Je.injective
      change Je.toContinuousLinearMap (AtlasChart.field cp (basisVec4 σ) (cp.symm w)) =
        Je.toContinuousLinearMap (∑ α : Fin 4, pderiv4 σ (fun r => Φ r α) w •
          AtlasChart.field e₂ (basisVec4 α) (cp.symm w))
      rw [hJe, map_sum]
      unfold mvfderiv
      simp only [ContinuousLinearMap.comp_apply, map_smul]
      -- Pushforward under `e₂`
      have hpush_lhs : mfderiv I₄ I₄ e₂ (cp.symm w)
          (AtlasChart.field cp (basisVec4 σ) (cp.symm w)) =
          fderiv ℝ Φ w (basisVec4 σ) := by
        have hm1 : MDifferentiableAt I₄ I₄ cp.symm w :=
          (contMDiffAt_symm_of_mem_maximalAtlas hcp hw_cp).mdifferentiableAt (by simp)
        have hm2 : MDifferentiableAt I₄ I₄ e₂ (cp.symm w) :=
          (contMDiffAt_of_mem_maximalAtlas he₂ hps_e2).mdifferentiableAt (by simp)
        have hfld : AtlasChart.field cp (basisVec4 σ) (cp.symm w) =
            mfderiv I₄ I₄ cp.symm w (basisVec4 σ) := by
          obtain ⟨Jcp, hJcp⟩ := AtlasConnection.mvfderiv_chart_isInvertible cp hcp hps_cp
          apply Jcp.injective
          change Jcp.toContinuousLinearMap _ = Jcp.toContinuousLinearMap _
          rw [hJcp]
          unfold mvfderiv
          simp only [ContinuousLinearMap.comp_apply]
          congr 1
          rw [AtlasChart.push_field cp hcp (basisVec4 σ) hps_cp]
          let v_t : TangentSpace I₄ w := basisVec4 σ
          have hcomp_id := mfderiv_comp w
            ((contMDiffAt_of_mem_maximalAtlas hcp hps_cp).mdifferentiableAt (by simp)) hm1
          have hev_id : (cp ∘ cp.symm) =ᶠ[𝓝 w] (id : Vec4 → Vec4) := by
            filter_upwards [cp.open_target.mem_nhds hw_cp] with u hu
            exact cp.right_inv hu
          have hid_app : mfderiv I₄ I₄ (cp ∘ cp.symm) w v_t = v_t := by
            rw [hev_id.mfderiv_eq, mfderiv_id]; rfl
          exact hid_app.symm.trans (congrArg (fun L => L v_t) hcomp_id)
        rw [hfld]
        have hcomp := mfderiv_comp w hm2 hm1
        change (mfderiv I₄ I₄ e₂ (cp.symm w)).comp (mfderiv I₄ I₄ cp.symm w) (basisVec4 σ) = _
        rw [← hcomp, mfderiv_eq_fderiv]; rfl
      rw [hpush_lhs, Fin.sum_univ_four,
        AtlasChart.push_field e₂ he₂ (basisVec4 0) hps_e2,
        AtlasChart.push_field e₂ he₂ (basisVec4 1) hps_e2,
        AtlasChart.push_field e₂ he₂ (basisVec4 2) hps_e2,
        AtlasChart.push_field e₂ he₂ (basisVec4 3) hps_e2]
      change (fderiv ℝ Φ w) (basisVec4 σ) =
        pderiv4 σ (fun r => Φ r 0) w • basisVec4 0 +
          pderiv4 σ (fun r => Φ r 1) w • basisVec4 1 +
          pderiv4 σ (fun r => Φ r 2) w • basisVec4 2 +
          pderiv4 σ (fun r => Φ r 3) w • basisVec4 3
      ext α
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hb_push : ∀ β : Fin 4, basisVec4 β α = if β = α then 1 else 0 := by
        intro β; fin_cases β <;> fin_cases α <;> simp [basisVec4_apply]
      rw [hb_push 0, hb_push 1, hb_push 2, hb_push 3]
      have hΦ_d : DifferentiableAt ℝ Φ w :=
        (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by simp)
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp w hΦ_d.hasFDerivAt).fderiv
      have hproj : (EuclideanSpace.proj (𝕜 := ℝ) α) (fderiv ℝ Φ w (basisVec4 σ)) =
          pderiv4 σ (fun r => Φ r α) w := by
        change (EuclideanSpace.proj (𝕜 := ℝ) α) (fderiv ℝ Φ w (basisVec4 σ)) =
          fderiv ℝ (fun r => Φ r α) w (basisVec4 σ)
        rw [← ContinuousLinearMap.comp_apply, ← hp]; rfl
      change (EuclideanSpace.proj (𝕜 := ℝ) α) (fderiv ℝ Φ w (basisVec4 σ)) = _
      rw [hproj]
      fin_cases α <;> simp
    rw [h1, hfield_decomp a, hfield_decomp b]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hcg : chartGram g.toPseudoRiemannianMetric e₂ (Φ w) α β =
        g.form (e₂.symm (Φ w)) (AtlasChart.field e₂ (basisVec4 α) (e₂.symm (Φ w)))
          (AtlasChart.field e₂ (basisVec4 β) (e₂.symm (Φ w))) :=
      chartGram_eq_field_gram4 g he₂ (e₂.map_source hps_e2) α β
    rw [hrt_e2] at hcg
    rw [← hcg]
    ring
  exact ⟨hU_open, hV_open, hV_sub, hleft, hright, hΦ_smooth, hΦ_inv_smooth, hpull⟩

/-- Universal coordinate Euler–Lagrange / Koszul vertical-ray momentum derivative bound:
for any maximal-atlas chart `e₂` on `M` with symmetric `C¹` metric matrix `G` on `e₂.target`
agreeing with `chartGram g e₂`, and any vector field `W_field : Vec4 → Fin 4 → ℝ` that is `C¹` on
`e₂.target`, the ray momentum
`P_W(w) = ∑ α γ, pderiv4 0 (Φ · α) w * G (Φ w) α γ * W_field (Φ w) γ` satisfies
`|2 * pderiv4 0 P_W w - (2 * ∑ α β γ, v_α G_{αγ} v_β ∂_β W_γ + ∑ α β γ, v_α v_β W_γ ∂_γ G_{αβ})|
  ≤ 3 * (∑ ν, |x_vec ν|) * extMetricDerivSum4 g_ext B.c w`. -/
lemma koszul_vertical_ray_momentum_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {e₂ : OpenPartialHomeomorph M Vec4}
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hG_eq : ∀ z ∈ e₂.target, G z = chartGram g.toPseudoRiemannianMetric e₂ z)
    (hG_c1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z => G z α β) e₂.target)
    {W_field : Vec4 → Fin 4 → ℝ}
    (hW_c1 : ∀ γ : Fin 4, ContDiffOn ℝ 1 (fun z => W_field z γ) e₂.target)
    {w : Vec4} (hw : w ∈ chartOverlapUnderGraphOpen4 hc0 B e₂) :
    let Φ := chartOverlapPhi4 hc0 B e₂
    let Φ_inv := chartOverlapPhiInv4 hc0 B e₂
    let z := Φ w
    let v : Fin 4 → ℝ := fun α => pderiv4 0 (fun q => Φ q α) w
    let x_vec : Fin 4 → ℝ := fun ν => ∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * W_field z γ
    let P_W : Vec4 → ℝ := fun q =>
      ∑ α : Fin 4, ∑ γ : Fin 4, pderiv4 0 (fun r => Φ r α) q * G (Φ q) α γ * W_field (Φ q) γ
    (∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * x_vec b = P_W w) ∧
    (∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * x_vec a * x_vec b =
      ∑ α : Fin 4, ∑ γ : Fin 4, G z α γ * W_field z α * W_field z γ) ∧
    DifferentiableAt ℝ P_W w ∧
    |2 * pderiv4 0 P_W w -
      (2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            v α * G z α γ * v β * pderiv4 β (fun z' => W_field z' γ) z) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * W_field z γ * pderiv4 γ (fun z' => G z' α β) z))| ≤
      3 * (∑ ν : Fin 4, |x_vec ν|) * extMetricDerivSum4 g_ext B.c w := by
  intro Φ Φ_inv z v x_vec P_W
  obtain ⟨hU_open, hV_open, hV_sub, hleft, _, hΦ_smooth, hΦ_inv_smooth, hpull⟩ :=
    chartOverlapPhi4_properties hc0 B he₂
  have hz_img : z ∈ Φ '' chartOverlapUnderGraphOpen4 hc0 B e₂ := ⟨w, hw, rfl⟩
  have hz_t : z ∈ e₂.target := hV_sub hz_img
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hle2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hG_symm : ∀ z' ∈ e₂.target, (G z').IsSymm := by
    intro z' hz'
    rw [hG_eq z' hz']
    exact chartGram_isSymm g.toPseudoRiemannianMetric e₂ z'
  have hpull_G : ∀ q ∈ chartOverlapUnderGraphOpen4 hc0 B e₂, ∀ a b : Fin 4,
      cMetricInChart4 g_ext B.c q a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun r => Φ r α) q * G (Φ q) α β * pderiv4 b (fun r => Φ r β) q := by
    intro q hq a b
    rw [hpull q hq a b]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hG_eq (Φ q) (hV_sub ⟨q, hq, rfl⟩)]
  have hdelta : ∀ γ β : Fin 4,
      (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) w *
        pderiv4 β (fun z' => Φ_inv z' ν) z) = if γ = β then 1 else 0 := by
    intro γ β
    have hd := TruthMines.StrongCosmicCensorship.pderiv4_comp_inv_eq_delta4
      hU_open hV_open (hΦ_smooth.of_le hle1) (hΦ_inv_smooth.of_le hle1)
      (Set.mapsTo_image Φ _) hleft hw γ β
    simpa only [← pderiv4_eq_bhu] using hd
  have hw_ch_eq : ∀ γ : Fin 4,
      (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) w * x_vec ν) = W_field z γ := by
    intro γ
    dsimp only [x_vec]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hdelta]
    simp
  -- 1. Pairing identity
  have hpair_eq : ∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * x_vec b = P_W w := by
    simp_rw [hpull_G w hw 0, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hsum_b : (∑ b : Fin 4, (pderiv4 0 (fun r => Φ r α) w * G z α γ *
        pderiv4 b (fun r => Φ r γ) w) * x_vec b) =
        pderiv4 0 (fun r => Φ r α) w * G z α γ *
          (∑ b : Fin 4, pderiv4 b (fun r => Φ r γ) w * x_vec b) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hsum_b, hw_ch_eq γ]
  -- 2. Quadratic identity
  have hquad_eq : ∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * x_vec a * x_vec b =
      ∑ α : Fin 4, ∑ γ : Fin 4, G z α γ * W_field z α * W_field z γ := by
    calc ∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * x_vec a * x_vec b
        = ∑ a : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4,
            G z α γ * (pderiv4 a (fun r => Φ r α) w * x_vec a) *
              (pderiv4 b (fun r => Φ r γ) w * x_vec b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hpull_G w hw a b]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => by ring
      _ = ∑ α : Fin 4, ∑ γ : Fin 4, G z α γ *
            (∑ a : Fin 4, pderiv4 a (fun r => Φ r α) w * x_vec a) *
            (∑ b : Fin 4, pderiv4 b (fun r => Φ r γ) w * x_vec b) := by
          trans (∑ a : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4,
            G z α γ * (pderiv4 a (fun r => Φ r α) w * x_vec a) *
              (∑ b : Fin 4, pderiv4 b (fun r => Φ r γ) w * x_vec b))
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ _ => ?_
            have h1 : G z α γ * (∑ a : Fin 4, pderiv4 a (fun r => Φ r α) w * x_vec a) =
                ∑ a : Fin 4, G z α γ * (pderiv4 a (fun r => Φ r α) w * x_vec a) :=
              Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
      _ = ∑ α : Fin 4, ∑ γ : Fin 4, G z α γ * W_field z α * W_field z γ := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
          rw [hw_ch_eq α, hw_ch_eq γ]
  -- 3. Differentiability of `P_W` at `w`
  have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ w := hΦ_smooth.contDiffAt (hU_open.mem_nhds hw)
  have hΦ_d : DifferentiableAt ℝ Φ w := hΦ_at.differentiableAt (by simp)
  have hvel_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun q => pderiv4 0 (fun r => Φ r α) q) w := by
    intro α
    have hα : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Φ r α) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffAt.comp w hΦ_at
    exact (contDiffAt_pderiv4_top4 hα).differentiableAt (by simp)
  have hG_d : ∀ α γ : Fin 4, DifferentiableAt ℝ (fun z' => G z' α γ) z :=
    fun α γ => ((hG_c1 α γ).contDiffAt (e₂.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
  have hW_d : ∀ γ : Fin 4, DifferentiableAt ℝ (fun z' => W_field z' γ) z :=
    fun γ => ((hW_c1 γ).contDiffAt (e₂.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
  have hGΦ_d : ∀ α γ : Fin 4, DifferentiableAt ℝ (fun q => G (Φ q) α γ) w :=
    fun α γ => DifferentiableAt.comp (g := fun z' => G z' α γ) w (hG_d α γ) hΦ_d
  have hWΦ_d : ∀ γ : Fin 4, DifferentiableAt ℝ (fun q => W_field (Φ q) γ) w :=
    fun γ => DifferentiableAt.comp (g := fun z' => W_field z' γ) w (hW_d γ) hΦ_d
  have hPW_d : DifferentiableAt ℝ P_W w := by
    dsimp [P_W]
    exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun γ _ =>
      ((hvel_d α).mul (hGΦ_d α γ)).mul (hWΦ_d γ)
  -- 4. Chain rule for `f ∘ Φ` along `basisVec4 0`
  have hchain0 : ∀ (f : Vec4 → ℝ), DifferentiableAt ℝ f z →
      pderiv4 0 (fun q => f (Φ q)) w = ∑ β : Fin 4, v β * pderiv4 β f z := by
    intro f hf
    change fderiv ℝ (f ∘ Φ) w (basisVec4 0) = _
    rw [fderiv_comp w hf hΦ_d, ContinuousLinearMap.comp_apply]
    have hdec : fderiv ℝ Φ w (basisVec4 0) = ∑ β : Fin 4, (v β) • basisVec4 β := by
      rw [Fin.sum_univ_four]
      ext β
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hb : ∀ σ : Fin 4, basisVec4 σ β = if σ = β then 1 else 0 := by
        intro σ; fin_cases σ <;> fin_cases β <;> simp [basisVec4_apply]
      rw [hb 0, hb 1, hb 2, hb 3]
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) β).hasFDerivAt.comp w hΦ_d.hasFDerivAt).fderiv
      have hproj : (EuclideanSpace.proj (𝕜 := ℝ) β) (fderiv ℝ Φ w (basisVec4 0)) = v β := by
        change (EuclideanSpace.proj (𝕜 := ℝ) β) (fderiv ℝ Φ w (basisVec4 0)) =
          fderiv ℝ (fun r => Φ r β) w (basisVec4 0)
        rw [← ContinuousLinearMap.comp_apply, ← hp]; rfl
      change (EuclideanSpace.proj (𝕜 := ℝ) β) (fderiv ℝ Φ w (basisVec4 0)) = _
      rw [hproj]
      fin_cases β <;> simp
    rw [hdec, map_sum]
    refine Finset.sum_congr rfl fun β _ => by rw [map_smul, smul_eq_mul]; rfl
  -- Expand `pderiv4 0 P_W w`
  have hdPW : pderiv4 0 P_W w =
      ∑ α : Fin 4, ∑ γ : Fin 4,
        (pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r α) q) w * G z α γ * W_field z γ +
          v α * (∑ β : Fin 4, v β * pderiv4 β (fun z' => G z' α γ) z) * W_field z γ +
          v α * G z α γ * (∑ β : Fin 4, v β * pderiv4 β (fun z' => W_field z' γ) z)) := by
    have hterm_hfd : ∀ α γ : Fin 4,
        HasFDerivAt (fun q => pderiv4 0 (fun r => Φ r α) q * G (Φ q) α γ * W_field (Φ q) γ)
          (((pderiv4 0 (fun r => Φ r α) w * G z α γ) • fderiv ℝ (fun q => W_field (Φ q) γ) w) +
            W_field z γ •
              (v α • fderiv ℝ (fun q => G (Φ q) α γ) w +
                G z α γ • fderiv ℝ (fun q => pderiv4 0 (fun r => Φ r α) q) w)) w := by
      intro α γ
      simpa only [z, v] using
        (((hvel_d α).hasFDerivAt.fun_mul (hGΦ_d α γ).hasFDerivAt).fun_mul (hWΦ_d γ).hasFDerivAt)
    have hsum_hfd : HasFDerivAt P_W
        (∑ α : Fin 4, ∑ γ : Fin 4,
          (((pderiv4 0 (fun r => Φ r α) w * G z α γ) • fderiv ℝ (fun q => W_field (Φ q) γ) w) +
            W_field z γ •
              (v α • fderiv ℝ (fun q => G (Φ q) α γ) w +
                G z α γ • fderiv ℝ (fun q => pderiv4 0 (fun r => Φ r α) q) w))) w := by
      dsimp [P_W]
      exact HasFDerivAt.fun_sum fun α _ => HasFDerivAt.fun_sum fun γ _ => hterm_hfd α γ
    change fderiv ℝ P_W w (basisVec4 0) = _
    rw [hsum_hfd.fderiv]
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
    have hcG := hchain0 (fun z' => G z' α γ) (hG_d α γ)
    have hcW := hchain0 (fun z' => W_field z' γ) (hW_d γ)
    change _ = _
    unfold pderiv4 at hcG hcW ⊢
    rw [hcG, hcW]
    dsimp [v, pderiv4, z]
    ring
  -- Invoke `koszul_pullback_identity4` with `u = basisVec4 0` and `x_vec`
  have hpull_bhu : ∀ q ∈ chartOverlapUnderGraphOpen4 hc0 B e₂, ∀ a b : Fin 4,
      cMetricInChart4 g_ext B.c q a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          TruthMines.BlackHoleUniqueness.pderiv4 a (fun r => Φ r α) q * G (Φ q) α β *
            TruthMines.BlackHoleUniqueness.pderiv4 b (fun r => Φ r β) q := by
    intro q hq a b; simp_rw [← pderiv4_eq_bhu]; exact hpull_G q hq a b
  have hkos := TruthMines.StrongCosmicCensorship.koszul_pullback_identity4
    hU_open e₂.open_target (hΦ_smooth.of_le hle2) (fun q hq => hV_sub ⟨q, hq, rfl⟩)
    hG_c1 hG_symm hpull_bhu hw (TruthMines.BlackHoleUniqueness.basisVec4 0) x_vec
  dsimp only at hkos
  simp_rw [← pderiv4_eq_bhu, ← basisVec4_eq_bhu 0] at hkos
  have hu_ch_eq : ∀ α : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * basisVec4 0 μ) = v α := by
    intro α; rw [Fin.sum_univ_four]; simp [v]
  have hu_dd_eq : ∀ α : Fin 4,
      (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) w) =
        pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r α) q) w := by
    intro α; rw [Fin.sum_univ_four]; simp
  have hkos_eq :
      2 * (∑ α : Fin 4, ∑ γ : Fin 4,
            pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r α) q) w * G z α γ * W_field z γ) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * W_field z γ *
            (pderiv4 α (fun z' => G z' γ β) z +
              pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z)) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        basisVec4 0 μ * x_vec ν *
          (pderiv4 μ (fun q => cMetricInChart4 g_ext B.c q 0 ν) w +
            pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q μ ν) w -
            pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q μ 0) w) := by
    refine Eq.trans ?_ hkos
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
      rw [← hu_dd_eq α, ← hw_ch_eq γ]
    · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun γ _ => ?_
      rw [← hu_ch_eq α, ← hw_ch_eq γ]
  -- Symmetry collapse: ∑ α β γ, v α * v β * W γ * ∂_α G_{γβ} = ∑ α β γ, v α * v β * W γ * ∂_β G_{αγ}
  have hsym_sum :
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        v α * v β * W_field z γ * pderiv4 α (fun z' => G z' γ β) z) =
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        v α * v β * W_field z γ * pderiv4 β (fun z' => G z' α γ) z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun γ _ => ?_
    have hGs : (fun z' => G z' γ β) =ᶠ[𝓝 z] (fun z' => G z' β γ) := by
      filter_upwards [e₂.open_target.mem_nhds hz_t] with z' hz'
      exact (hG_symm z' hz').apply β γ
    have hpd_eq : pderiv4 α (fun z' => G z' γ β) z = pderiv4 α (fun z' => G z' β γ) z := by
      unfold pderiv4; rw [hGs.fderiv_eq]
    rw [hpd_eq]; ring
  -- Relate `2 * pderiv4 0 P_W w` to LHS of `hkos`
  have halg_lhs :
      2 * pderiv4 0 P_W w -
        (2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              v α * G z α γ * v β * pderiv4 β (fun z' => W_field z' γ) z) +
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            v α * v β * W_field z γ * pderiv4 γ (fun z' => G z' α β) z)) =
      2 * (∑ α : Fin 4, ∑ γ : Fin 4,
            pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r α) q) w * G z α γ * W_field z γ) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * W_field z γ *
            (pderiv4 α (fun z' => G z' γ β) z +
              pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z)) := by
    have hsplit :
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * W_field z γ *
            (pderiv4 α (fun z' => G z' γ β) z +
              pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z)) =
        2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              v α * v β * W_field z γ * pderiv4 β (fun z' => G z' α γ) z) -
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            v α * v β * W_field z γ * pderiv4 γ (fun z' => G z' α β) z) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym_sum]
      ring
    have hcomm1 :
        (∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4,
          v α * (v β * pderiv4 β (fun z' => G z' α γ) z) * W_field z γ) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * W_field z γ * pderiv4 β (fun z' => G z' α γ) z) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
    have hcomm2 :
        (∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4,
          v α * G z α γ * (v β * pderiv4 β (fun z' => W_field z' γ) z)) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * G z α γ * v β * pderiv4 β (fun z' => W_field z' γ) z) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
    have hdPW_split : pderiv4 0 P_W w =
        (∑ α : Fin 4, ∑ γ : Fin 4,
          pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r α) q) w * G z α γ * W_field z γ) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * W_field z γ * pderiv4 β (fun z' => G z' α γ) z) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * G z α γ * v β * pderiv4 β (fun z' => W_field z' γ) z) := by
      rw [hdPW]
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [hcomm1, hcomm2]
    linarith only [hdPW_split, hsplit]
  refine ⟨hpair_eq, hquad_eq, hPW_d, ?_⟩
  rw [halg_lhs, hkos_eq]
  -- Bound RHS of `hkos` for `u = basisVec4 0`
  have hrhs_simp :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        basisVec4 0 μ * x_vec ν *
          (pderiv4 μ (fun q => cMetricInChart4 g_ext B.c q 0 ν) w +
            pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q μ ν) w -
            pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q μ 0) w)) =
      ∑ ν : Fin 4, x_vec ν *
        (2 * pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q 0 ν) w -
          pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q 0 0) w) := by
    have hb0_0 : basisVec4 0 0 = 1 := rfl
    have hb0_1 : basisVec4 0 1 = 0 := rfl
    have hb0_2 : basisVec4 0 2 = 0 := rfl
    have hb0_3 : basisVec4 0 3 = 0 := rfl
    rw [Fin.sum_univ_four, hb0_0, hb0_1, hb0_2, hb0_3]
    simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [hrhs_simp]
  have hsingle_le : ∀ σ μ ν : Fin 4,
      |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q μ ν) w| ≤
        extMetricDerivSum4 g_ext B.c w := by
    intro σ μ ν
    unfold extMetricDerivSum4
    have h1 : |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q μ ν) w| ≤
        ∑ b : Fin 4, |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q μ b) w| :=
      Finset.single_le_sum
        (f := fun b => |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q μ b) w|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
    have h2 : (∑ b : Fin 4, |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q μ b) w|) ≤
        ∑ a : Fin 4, ∑ b : Fin 4, |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q a b) w| :=
      Finset.single_le_sum
        (f := fun a => ∑ b : Fin 4, |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q a b) w|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
    have h3 : (∑ a : Fin 4, ∑ b : Fin 4, |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q a b) w|) ≤
        ∑ s : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          |pderiv4 s (fun q => cMetricInChart4 g_ext B.c q a b) w| :=
      Finset.single_le_sum
        (f := fun s => ∑ a : Fin 4, ∑ b : Fin 4,
          |pderiv4 s (fun q => cMetricInChart4 g_ext B.c q a b) w|)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
    exact h1.trans (h2.trans h3)
  calc |∑ ν : Fin 4, x_vec ν *
          (2 * pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q 0 ν) w -
            pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q 0 0) w)|
      ≤ ∑ ν : Fin 4, |x_vec ν *
          (2 * pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q 0 ν) w -
            pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q 0 0) w)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ν : Fin 4, |x_vec ν| * (3 * extMetricDerivSum4 g_ext B.c w) := by
        refine Finset.sum_le_sum fun ν _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have htri : |2 * pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q 0 ν) w -
            pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q 0 0) w| ≤
            2 * |pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q 0 ν) w| +
              |pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q 0 0) w| := by
          have h := abs_sub (2 * pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q 0 ν) w)
            (pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q 0 0) w)
          have h2 : |2 * pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q 0 ν) w| =
              2 * |pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q 0 ν) w| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [h, h2]
        linarith only [htri, hsingle_le 0 0 ν, hsingle_le ν 0 0]
    _ = 3 * (∑ ν : Fin 4, |x_vec ν|) * extMetricDerivSum4 g_ext B.c w := by
        rw [← Finset.sum_mul]; ring

end TruthMines.Results.MultiSectorBlackHoleInextendibility
