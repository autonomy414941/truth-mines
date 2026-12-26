module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.OpticalScreenCurrentDiv
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.UnderGraphComponentBoundary

/-!
# Optical Screen-Current Flux Contradiction & Null Horizon Exit Measure (`1 < s ≤ ∞`)

Proves `volume_opticalHorizonExitSet4_eq_zero`: for any `(1 : ℝ≥0∞) < s`, any proper
`C⁰ ∩ W^{1,s}_loc` Lorentzian extension `(M_ext, g_ext, ι)` of `(M, g)`, any adapted Lipschitz
under-graph future boundary chart `B : UnderGraphBoundaryChart4 g T g_ext ι`, and any spherical
spin-`2` Cauchy-horizon collar `H : SphericalOpticalCollar4 g T h_S2`,
`volume (opticalHorizonExitSet4 B H) = 0`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.StrongCosmicCensorship hiding ContinuousLorentzianMetric4 Vec3
  joinTimeSpatial4 spatialProj4

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 1: `S²` Volume-Null Transfer to `ℝ × ℝ` Chart Target & Bilinear `χ_chart` Blow-Up -/

/-- Helper converting `(θ₁, θ₂) : ℝ × ℝ` to `Vec2`. -/
def prodToVec2 (θ : ℝ × ℝ) : Vec2 :=
  WithLp.toLp 2 ![θ.1, θ.2]

@[simp] lemma prodToVec2_0 (θ : ℝ × ℝ) : prodToVec2 θ 0 = θ.1 := rfl
@[simp] lemma prodToVec2_1 (θ : ℝ × ℝ) : prodToVec2 θ 1 = θ.2 := rfl

lemma angProj4_mkNullVec4 (u v : ℝ) (θ : ℝ × ℝ) :
    angProj4 (mkNullVec4 u v θ) = prodToVec2 θ := by
  ext A; fin_cases A <;> simp [angProj4, prodToVec2]

lemma mkCollarVec4_eq_mkNullVec4 (u v : ℝ) (θ : ℝ × ℝ) :
    mkCollarVec4 u v (prodToVec2 θ) = mkNullVec4 u v θ := by
  obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply u v θ
  ext μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, prodToVec2, m0, m1, m2, m3]

lemma norm_prodToVec2_sub_le (θ₁ θ₂ : ℝ × ℝ) :
    ‖prodToVec2 θ₁ - prodToVec2 θ₂‖ ≤ 2 * dist θ₁ θ₂ := by
  have hd1 : |θ₁.1 - θ₂.1| ≤ dist θ₁ θ₂ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |θ₁.2 - θ₂.2| ≤ dist θ₁ θ₂ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hsq : ‖prodToVec2 θ₁ - prodToVec2 θ₂‖ ^ 2 ≤ (2 * dist θ₁ θ₂) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, prodToVec2_0, prodToVec2_1,
      Real.norm_eq_abs, sq_abs]
    have hs1 : (θ₁.1 - θ₂.1) ^ 2 ≤ (dist θ₁ θ₂) ^ 2 := by
      rw [← sq_abs (θ₁.1 - θ₂.1)]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
    have hs2 : (θ₁.2 - θ₂.2) ^ 2 ≤ (dist θ₁ θ₂) ^ 2 := by
      rw [← sq_abs (θ₁.2 - θ₂.2)]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
    have hd_nn : 0 ≤ (dist θ₁ θ₂) ^ 2 := sq_nonneg _
    linarith only [hs1, hs2, hd_nn]
  have hrhs_nn : 0 ≤ 2 * dist θ₁ θ₂ := by positivity
  nlinarith [norm_nonneg (prodToVec2 θ₁ - prodToVec2 θ₂), hsq, hrhs_nn]

/-- Measure-preserving equivalence `Vec2 ≃ᵐ ℝ × ℝ`. -/
def vec2EquivProd : Vec2 ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma vec2EquivProd_symm_apply (θ : ℝ × ℝ) : vec2EquivProd.symm θ = prodToVec2 θ := by
  ext A
  have h := vec2EquivProd.apply_symm_apply θ
  have ha : vec2EquivProd (vec2EquivProd.symm θ) =
      (vec2EquivProd.symm θ 0, vec2EquivProd.symm θ 1) := rfl
  rw [ha] at h
  fin_cases A
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma measurePreserving_vec2EquivProd :
    MeasurePreserving vec2EquivProd (volume : Measure Vec2) (volume : Measure (ℝ × ℝ)) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

/-- Any `ManifoldDivergence.metricVolumeMeasure h_S2`-null subset `N_S2 ⊆ S2` pulls back to a
Euclidean `(volume : Measure (ℝ × ℝ))`-null subset of `e.target`. -/
lemma metricVolumeMeasure_null_to_chart_plane_null
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (h_S2 : PseudoRiemannianMetric I₂ S2)
    {e : OpenPartialHomeomorph S2 Vec2}
    (he : e ∈ IsManifold.maximalAtlas I₂ ∞ S2)
    {N_S2 : Set S2}
    (hN0 : ManifoldDivergence.metricVolumeMeasure h_S2 N_S2 = 0) :
    (volume : Measure (ℝ × ℝ))
      {θ : ℝ × ℝ | prodToVec2 θ ∈ e.target ∧ e.symm (prodToVec2 θ) ∈ N_S2} = 0 := by
  classical
  let μ_S2 := ManifoldDivergence.metricVolumeMeasure h_S2
  let M_S2 := toMeasurable μ_S2 N_S2
  have hM_meas : MeasurableSet M_S2 := measurableSet_toMeasurable μ_S2 N_S2
  have hNM : N_S2 ⊆ M_S2 := subset_toMeasurable μ_S2 N_S2
  have hM0 : μ_S2 M_S2 = 0 := by dsimp [M_S2]; rw [measure_toMeasurable]; exact hN0
  let M_e := M_S2 ∩ e.source
  have hMe_meas : MeasurableSet M_e := hM_meas.inter e.open_source.measurableSet
  have hMe0 : μ_S2 M_e = 0 := le_antisymm ((measure_mono Set.inter_subset_left).trans hM0.le) zero_le
  have hadm : ManifoldDivergence.AdmissibleModel I₂ S2 :=
    ManifoldDivergence.admissibleModel_boundaryless
  let hpart := ManifoldDivergence.exists_finite_chart_partition (I := I₂) (M := S2)
  let ρ := hpart.choose
  let s := hpart.choose_spec.choose
  have hsub := hpart.choose_spec.choose_spec.1
  have hfin := hpart.choose_spec.choose_spec.2
  have hx0_fn : ∀ x ∈ s,
      ((ManifoldDivergence.chartMeasure h_S2 (chartAt Vec2 x)).withDensity
        (fun p => ENNReal.ofReal (ρ x p))) M_e = 0 := by
    intro x hx
    have h1 : Measure.sum (fun b : s =>
        (ManifoldDivergence.chartMeasure h_S2 (chartAt Vec2 b.1)).withDensity
          (fun p => ENNReal.ofReal (ρ b.1 p))) M_e = 0 := hMe0
    rw [Measure.sum_apply _ hMe_meas, ENNReal.tsum_eq_zero] at h1
    exact h1 ⟨x, hx⟩
  have ht_meas := ManifoldDivergence.measurableSet_extend_target (I := I₂) e
  have hae_x : ∀ x ∈ s, ∀ᵐ y ∂(volume.restrict (e.extend I₂).target),
      ENNReal.ofReal (ManifoldDivergence.chartVolumeDensity h_S2 e y) *
        (ENNReal.ofReal (ρ x ((e.extend I₂).symm y)) *
          M_e.indicator 1 ((e.extend I₂).symm y)) = 0 := by
    intro x hx
    have hx0 := hx0_fn x hx
    rw [withDensity_apply _ hMe_meas, ← lintegral_indicator hMe_meas] at hx0
    have hfn_eq : M_e.indicator (fun p => ENNReal.ofReal (ρ x p)) =
        fun p => ENNReal.ofReal (ρ x p) * M_e.indicator 1 p := by
      ext p; by_cases hp : p ∈ M_e <;> simp [hp]
    rw [hfn_eq] at hx0
    have hmeas : Measurable (fun p => ENNReal.ofReal (ρ x p) * M_e.indicator 1 p) :=
      (ENNReal.continuous_ofReal.comp (ρ x).contMDiff.continuous).measurable.mul
        (measurable_const.indicator hMe_meas)
    rw [ManifoldDivergence.chartMeasure_lintegral h_S2
      (IsManifold.chart_mem_maximalAtlas x) hmeas] at hx0
    have hchg := ManifoldDivergence.chartLIntegral_eq_of_support_subset hadm h_S2
      (IsManifold.chart_mem_maximalAtlas x) he
      (f := fun p => ENNReal.ofReal (ρ x p) * M_e.indicator 1 p) fun p hp => by
        have hρ_ne : ρ x p ≠ 0 := by
          intro h0; apply hp; rw [h0, ENNReal.ofReal_zero, zero_mul]
        have hMe_ne : M_e.indicator (1 : S2 → ℝ≥0∞) p ≠ 0 := right_ne_zero_of_mul hp
        have hp_Me : p ∈ M_e := by_contra fun hn => hMe_ne (Set.indicator_of_notMem hn _)
        exact ⟨hsub x (subset_tsupport _ hρ_ne), hp_Me.2⟩
    rw [hchg] at hx0
    unfold ManifoldDivergence.chartLIntegral at hx0
    have hρ_aem : AEMeasurable (fun y => ENNReal.ofReal
        (ManifoldDivergence.chartVolumeDensity h_S2 e y))
        (volume.restrict (e.extend I₂).target) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (ManifoldDivergence.chartVolumeDensity_contDiffOn h_S2 he).continuousOn).aemeasurable ht_meas
    have hcomp_aem : AEMeasurable
        (fun y => ENNReal.ofReal (ρ x ((e.extend I₂).symm y)) *
          M_e.indicator 1 ((e.extend I₂).symm y))
        (volume.restrict (e.extend I₂).target) :=
      hmeas.comp_aemeasurable ((e.continuousOn_extend_symm).aemeasurable ht_meas)
    exact (lintegral_eq_zero_iff' (hρ_aem.mul hcomp_aem)).mp hx0
  have hae_all : ∀ᵐ y ∂(volume : Measure Vec2),
      y ∈ (e.extend I₂).target →
        ∀ x ∈ s, ENNReal.ofReal (ManifoldDivergence.chartVolumeDensity h_S2 e y) *
          (ENNReal.ofReal (ρ x ((e.extend I₂).symm y)) *
            M_e.indicator 1 ((e.extend I₂).symm y)) = 0 := by
    have h1 : ∀ᵐ y ∂(volume.restrict (e.extend I₂).target),
        ∀ x ∈ s, ENNReal.ofReal (ManifoldDivergence.chartVolumeDensity h_S2 e y) *
          (ENNReal.ofReal (ρ x ((e.extend I₂).symm y)) *
            M_e.indicator 1 ((e.extend I₂).symm y)) = 0 :=
      (eventually_all_finset s).mpr hae_x
    rwa [ae_restrict_iff' ht_meas] at h1
  have hvec2_null : (volume : Measure Vec2)
      {y : Vec2 | y ∈ e.target ∧ e.symm y ∈ M_S2} = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [hae_all] with y hy ⟨hyt, hyM⟩
    have hyt_ext : y ∈ (e.extend I₂).target := by
      rw [ManifoldDivergence.mem_extend_target_iff]; exact ⟨⟨y, rfl⟩, hyt⟩
    have hsymm_eq : (e.extend I₂).symm y = e.symm y := rfl
    let p := e.symm y
    have hp_Me : p ∈ M_e := ⟨hyM, e.map_target hyt⟩
    have hind1 : M_e.indicator (1 : S2 → ℝ≥0∞) p = 1 := Set.indicator_of_mem hp_Me _
    have hsum1 : ∑ x ∈ s, ρ x p = 1 := hfin p
    have hex_pos : ∃ x ∈ s, 0 < ρ x p := by
      by_contra hall
      push Not at hall
      have h0 : ∑ x ∈ s, ρ x p ≤ 0 := Finset.sum_nonpos hall
      linarith only [hsum1, h0]
    obtain ⟨x, hxs, hρ_pos⟩ := hex_pos
    have hdens_pos : 0 < ManifoldDivergence.chartVolumeDensity h_S2 e y :=
      ManifoldDivergence.chartVolumeDensity_pos h_S2 he hyt_ext
    have hprod_pos : (0 : ℝ≥0∞) <
        ENNReal.ofReal (ManifoldDivergence.chartVolumeDensity h_S2 e y) *
          (ENNReal.ofReal (ρ x p) * M_e.indicator 1 p) := by
      rw [hind1, mul_one]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hdens_pos).ne'
        (ENNReal.ofReal_pos.mpr hρ_pos).ne'
    have hzero := hy hyt_ext x hxs
    rw [hsymm_eq] at hzero
    exact hprod_pos.ne' hzero
  have hsub_plane : {θ : ℝ × ℝ | prodToVec2 θ ∈ e.target ∧ e.symm (prodToVec2 θ) ∈ N_S2} ⊆
      vec2EquivProd.symm ⁻¹' {y : Vec2 | y ∈ e.target ∧ e.symm y ∈ M_S2} := by
    intro θ ⟨h1, h2⟩
    change vec2EquivProd.symm θ ∈ _ ∧ e.symm (vec2EquivProd.symm θ) ∈ M_S2
    rw [vec2EquivProd_symm_apply]
    exact ⟨h1, hNM h2⟩
  refine measure_mono_null hsub_plane ?_
  have hmp := measurePreserving_vec2EquivProd.symm
  have hmeas_set : MeasurableSet {y : Vec2 | y ∈ e.target ∧ e.symm y ∈ M_S2} := by
    let f_sub : e.target → S2 := e.target.domRestrict e.symm
    have hf_c : Continuous f_sub := continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm
    have himg : {y : Vec2 | y ∈ e.target ∧ e.symm y ∈ M_S2} =
        Subtype.val '' (f_sub ⁻¹' M_S2) := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨y, h1⟩, h2, rfl⟩
      · rintro ⟨⟨y', hy'⟩, h2, rfl⟩; exact ⟨hy', h2⟩
    rw [himg]
    exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr
      (hM_meas.preimage hf_c.measurable)
  rw [hmp.measure_preimage hmeas_set.nullMeasurableSet]
  exact hvec2_null

/-- Bilinear coordinate bound for `H.χ_incoming u v ϑ w₁ w₂` in terms of `χ_chart H i` at fixed
`(u, ϑ)` uniformly in `v ∈ (-H.δ₀, 0)`. -/
lemma χ_incoming_le_sum_χ_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u : ℝ} (hu : u ∈ Set.Ioo H.u_min H.u_f)
    {θ : ℝ × ℝ} (hθ : prodToVec2 θ ∈ (H.e_chart i).target)
    (w₁ w₂ : TangentSpace I₂ ((H.e_chart i).symm (prodToVec2 θ))) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ v ∈ Set.Ioo (-H.δ₀) 0,
        |H.χ_incoming u v ((H.e_chart i).symm (prodToVec2 θ)) w₁ w₂| ≤
          C_w * ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v θ) A D| := by
  let y := prodToVec2 θ
  let ϑ := (H.e_chart i).symm y
  have hϑ : ϑ ∈ (H.e_chart i).source := (H.e_chart i).map_target hθ
  have hy_eq : H.e_chart i ϑ = y := (H.e_chart i).right_inv hθ
  let dchart := mfderiv I₂ I₂ (H.e_chart i) ϑ
  let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
  let dw1 : Vec2 := dchart w₁
  let dw2 : Vec2 := dchart w₂
  let a : Fin 2 → ℝ := fun A => dw1 A
  let b : Fin 2 → ℝ := fun D => dw2 D
  let C_w : ℝ := 1 + ∑ A : Fin 2, ∑ D : Fin 2, |a A * b D|
  have hCw_pos : 0 < C_w := by
    have : 0 ≤ ∑ A : Fin 2, ∑ D : Fin 2, |a A * b D| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [C_w]; linarith
  refine ⟨C_w, hCw_pos, ?_⟩
  intro v hv
  have hvec_decomp : ∀ v2 : Vec2,
      v2 = v2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
           v2 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    intro v2; ext D; fin_cases D <;> simp
  have hw_decomp : ∀ w : TangentSpace I₂ ϑ,
      let dw : Vec2 := dchart w
      w = dw 0 • dsymm (EuclideanSpace.single 0 (1 : ℝ)) +
          dw 1 • dsymm (EuclideanSpace.single 1 (1 : ℝ)) := by
    intro w
    dsimp only
    let dw : Vec2 := dchart w
    have hinv : dsymm dw = w := by
      have h1 : (mfderiv I₂ I₂ (H.e_chart i).symm (H.e_chart i ϑ) dw : Vec2) = w :=
        mfderiv_e_chart_symm_apply H i hϑ w
      have h2 := congrArg (fun y' : Vec2 =>
        (mfderiv I₂ I₂ (H.e_chart i).symm y' dw : Vec2)) hy_eq
      exact h2.symm.trans h1
    conv_lhs => rw [← hinv, hvec_decomp dw]
    rw [map_add, map_smul, map_smul]
  -- Each basis entry `s ↦ H.γ_screen u s (flow_bv u v s ϑ) (dφ e_A) (dφ e_D)` is differentiable at `v`
  let e_tan : Fin 2 → TangentSpace I₂ ϑ := fun A => dsymm (EuclideanSpace.single A (1 : ℝ))
  let f_entry : Fin 2 → Fin 2 → ℝ → ℝ := fun A D s =>
    let ϑ_s := H.flow_bv u v s ϑ
    let dφ := mfderiv I₂ I₂ (H.flow_bv u v s) ϑ
    H.γ_screen u s ϑ_s (dφ (e_tan A)) (dφ (e_tan D))
  have hf_diff : ∀ A D : Fin 2, DifferentiableAt ℝ (f_entry A D) v := by
    intro A D
    let ψ : ℝ × Vec2 → Vec2 := fun p =>
      H.e_chart i (H.flow_bv u v p.1 ((H.e_chart i).symm p.2))
    let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
    have hU_uv_open : IsOpen U_uv :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
    let flow_raw : ℝ × Vec2 → S2 := fun p =>
      H.flow_bv u v p.1 ((H.e_chart i).symm p.2)
    have hflow_raw_cm_at : ∀ {s : ℝ} {y' : Vec2},
        s ∈ Set.Ioo (-H.δ₀) 0 → y' ∈ (H.e_chart i).target →
        ContMDiffAt 𝓘(ℝ, ℝ × Vec2) I₂ ∞ flow_raw (s, y') := by
      intro s y' hs hy'
      let p_map : ℝ × Vec2 → Vec2 × S2 := fun p =>
        (u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
         p.1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
         (H.e_chart i).symm p.2)
      have hp_fst : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec2 =>
          u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          p.1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
        contDiff_const.add (contDiff_fst.smul contDiff_const)
      have hp_snd : ContMDiffAt 𝓘(ℝ, ℝ × Vec2) I₂ ∞
          (fun p : ℝ × Vec2 => (H.e_chart i).symm p.2) (s, y') :=
        (contMDiffAt_symm_of_mem_maximalAtlas (H.he_chart_atlas i) hy').comp (s, y')
          contDiff_snd.contMDiff.contMDiffAt
      have hp_cm : ContMDiffAt 𝓘(ℝ, ℝ × Vec2) (ModelWithCorners.prod I₂ I₂) ∞ p_map (s, y') :=
        hp_fst.contMDiff.contMDiffAt.prodMk hp_snd
      have hp_mem : p_map (s, y') ∈ U_uv ×ˢ Set.univ := by
        refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp [p_map, hu, hs]
      have hfl := (H.hflow_bv_smooth v hv).contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds hp_mem)
      exact (hfl.comp (s, y') hp_cm).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by simp [flow_raw, p_map])
    have hflow_vy : flow_raw (v, y) = ϑ := by
      dsimp [flow_raw]; exact H.hflow_bv_id u hu v hv ϑ
    have hψ_cd : ContDiffAt ℝ (⊤ : ℕ∞) ψ (v, y) := by
      have he_at : ContMDiffAt I₂ I₂ ∞ (H.e_chart i) (flow_raw (v, y)) := by
        rw [hflow_vy]; exact contMDiffAt_of_mem_maximalAtlas (H.he_chart_atlas i) hϑ
      exact contMDiffAt_iff_contDiffAt.mp (he_at.comp (v, y) (hflow_raw_cm_at hv hθ))
    have hW_nhds : ∀ᶠ p : ℝ × Vec2 in 𝓝 (v, y),
        p.1 ∈ Set.Ioo (-H.δ₀) 0 ∧ p.2 ∈ (H.e_chart i).target ∧
        flow_raw p ∈ (H.e_chart i).source := by
      have h1 : ∀ᶠ p : ℝ × Vec2 in 𝓝 (v, y), p.1 ∈ Set.Ioo (-H.δ₀) 0 :=
        continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hv)
      have h2 : ∀ᶠ p : ℝ × Vec2 in 𝓝 (v, y), p.2 ∈ (H.e_chart i).target :=
        continuous_snd.continuousAt ((H.e_chart i).open_target.mem_nhds hθ)
      have h3 : ∀ᶠ p : ℝ × Vec2 in 𝓝 (v, y), flow_raw p ∈ (H.e_chart i).source :=
        (hflow_raw_cm_at hv hθ).continuousAt
          (by rw [hflow_vy]; exact (H.e_chart i).open_source.mem_nhds hϑ)
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩
    obtain ⟨I_s, hIs_nhds, U_y, hUy_nhds, hprod_sub⟩ := mem_nhds_prod_iff.mp hW_nhds
    let J : ℝ → (Vec2 →L[ℝ] Vec2) := fun s => fderiv ℝ (fun y' => ψ (s, y')) y
    have hscreen_ev : f_entry A D =ᶠ[𝓝 v] fun s => ∑ C : Fin 2, ∑ E : Fin 2,
        (J s (EuclideanSpace.single A (1 : ℝ)) C) *
        (J s (EuclideanSpace.single D (1 : ℝ)) E) *
        γ_chart H i (mkCollarVec4 u s (ψ (s, y))) C E := by
      filter_upwards [hIs_nhds] with s hs
      obtain ⟨hs_ioo, _, hfl_src_ϑ⟩ := hprod_sub (Set.mk_mem_prod hs (mem_of_mem_nhds hUy_nhds))
      let g1 : Vec2 → S2 := fun y' => (H.e_chart i).symm y'
      let g2 : S2 → S2 := H.flow_bv u v s
      let g3 : S2 → Vec2 := fun z' => H.e_chart i z'
      have he_fl_md : MDifferentiableAt I₂ I₂ g3 (g2 (g1 y)) :=
        (contMDiffAt_of_mem_maximalAtlas (H.he_chart_atlas i) hfl_src_ϑ).mdifferentiableAt (by simp)
      have hfl_md : MDifferentiableAt I₂ I₂ g2 (g1 y) := by
        let uv_s : Vec2 :=
          u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
        let p_ϑ : S2 → Vec2 × S2 := fun z' => (uv_s, z')
        have hp_mem : p_ϑ ϑ ∈ U_uv ×ˢ Set.univ :=
          ⟨⟨by simp [p_ϑ, uv_s, hu], by simp [p_ϑ, uv_s, hs_ioo]⟩, trivial⟩
        have h1 := (H.hflow_bv_smooth v hv).contMDiffAt
          ((hU_uv_open.prod isOpen_univ).mem_nhds hp_mem)
        have hcomp_ϑ : ContMDiffAt I₂ I₂ ∞
            (fun z' : S2 => H.flow_bv ((p_ϑ z').1 0) v ((p_ϑ z').1 1) (p_ϑ z').2) ϑ :=
          h1.comp ϑ (contMDiffAt_const.prodMk contMDiffAt_id)
        have h2 : ContMDiffAt I₂ I₂ ∞ g2 ϑ :=
          hcomp_ϑ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => by simp [g2, p_ϑ, uv_s])
        exact h2.mdifferentiableAt (by simp)
      have hsymm_y_md : MDifferentiableAt I₂ I₂ g1 y :=
        (contMDiffAt_symm_of_mem_maximalAtlas (H.he_chart_atlas i) hθ).mdifferentiableAt (by simp)
      have hdφ_apply : ∀ K : Fin 2,
          mfderiv I₂ I₂ (H.flow_bv u v s) ϑ (e_tan K) =
            mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (J s (EuclideanSpace.single K (1 : ℝ))) := by
        intro K
        have hc1 := mfderiv_comp y hfl_md hsymm_y_md
        have hc2 := mfderiv_comp y he_fl_md (hfl_md.comp y hsymm_y_md)
        let eK_tan : TangentSpace I₂ y := EuclideanSpace.single K (1 : ℝ)
        have hJ_eval : J s (EuclideanSpace.single K (1 : ℝ)) =
            mfderiv I₂ I₂ (H.e_chart i) (H.flow_bv u v s ϑ)
              (mfderiv I₂ I₂ (H.flow_bv u v s) ϑ (e_tan K)) := by
          have hmf : mfderiv I₂ I₂ (g3 ∘ (g2 ∘ g1)) y eK_tan =
              J s (EuclideanSpace.single K (1 : ℝ)) := by
            rw [mfderiv_eq_fderiv]
            have hcomp_fd : fderiv ℝ (g3 ∘ (g2 ∘ g1)) y = fderiv ℝ (fun y' => ψ (s, y')) y := rfl
            rw [hcomp_fd]; rfl
          rw [← hmf, hc2, hc1]; rfl
        rw [hJ_eval]
        exact (mfderiv_e_chart_symm_apply H i hfl_src_ϑ _).symm
      have hsymm_ψ_eq : (H.e_chart i).symm (ψ (s, y)) = H.flow_bv u v s ϑ :=
        (H.e_chart i).left_inv hfl_src_ϑ
      have hγ_eval : ∀ C E : Fin 2,
          γ_chart H i (mkCollarVec4 u s (ψ (s, y))) C E =
            H.γ_screen u s (H.flow_bv u v s ϑ)
              (mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (EuclideanSpace.single C (1 : ℝ)))
              (mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (EuclideanSpace.single E (1 : ℝ))) := by
        intro C E
        unfold γ_chart
        rw [mkCollarVec4_zero, mkCollarVec4_one]
        have h_ang := congrArg
          (fun y'' : Vec2 =>
            H.γ_screen u s ((H.e_chart i).symm y'')
              (mfderiv I₂ I₂ (H.e_chart i).symm y'' (EuclideanSpace.single C (1 : ℝ)))
              (mfderiv I₂ I₂ (H.e_chart i).symm y'' (EuclideanSpace.single E (1 : ℝ))))
          (angProj4_mkCollarVec4 u s (ψ (s, y)))
        let vC := mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (EuclideanSpace.single C (1 : ℝ))
        let vE := mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (EuclideanSpace.single E (1 : ℝ))
        exact h_ang.trans (congrArg (fun ϑ' : S2 => H.γ_screen u s ϑ' vC vE) hsymm_ψ_eq)
      dsimp only [f_entry]
      rw [hdφ_apply A, hdφ_apply D]
      conv_lhs =>
        rw [hvec_decomp (J s (EuclideanSpace.single A (1 : ℝ))),
            hvec_decomp (J s (EuclideanSpace.single D (1 : ℝ)))]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two,
        ← hγ_eval]
      ring
    -- Differentiability of the RHS of `hscreen_ev` at `s = v`
    have hψ_vy : ψ (v, y) = y := by
      dsimp [ψ, ϑ]; rw [H.hflow_bv_id u hu v hv ϑ, hy_eq]
    have hJ_diff : ∀ K C : Fin 2,
        DifferentiableAt ℝ (fun s => J s (EuclideanSpace.single K (1 : ℝ)) C) v := by
      intro K C
      have hdf_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (v, y) :=
        (hψ_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      let eval_K : ((ℝ × Vec2) →L[ℝ] Vec2) →L[ℝ] ℝ :=
        (EuclideanSpace.proj C : Vec2 →L[ℝ] ℝ).comp
          (ContinuousLinearMap.apply ℝ Vec2 ((0 : ℝ), EuclideanSpace.single K (1 : ℝ)))
      have hev_J : (fun s => J s (EuclideanSpace.single K (1 : ℝ)) C) =ᶠ[𝓝 v]
          fun s => eval_K (fderiv ℝ ψ (s, y)) := by
        filter_upwards [hIs_nhds] with s hs
        have h_inR : HasFDerivAt (fun y' : Vec2 => (s, y'))
            (ContinuousLinearMap.inr ℝ ℝ Vec2) y :=
          (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
        obtain ⟨hs_ioo, _, hfl_src⟩ := hprod_sub (Set.mk_mem_prod hs (mem_of_mem_nhds hUy_nhds))
        have he_at : ContMDiffAt I₂ I₂ ∞ (H.e_chart i) (flow_raw (s, y)) :=
          contMDiffAt_of_mem_maximalAtlas (H.he_chart_atlas i) hfl_src
        have hψ_s : DifferentiableAt ℝ ψ (s, y) :=
          (contMDiffAt_iff_contDiffAt.mp
            (he_at.comp (s, y) (hflow_raw_cm_at hs_ioo hθ))).differentiableAt (by simp)
        have hc := (hψ_s.hasFDerivAt.comp y h_inR).fderiv
        change (fderiv ℝ (ψ ∘ fun y' : Vec2 => (s, y')) y)
          (EuclideanSpace.single K (1 : ℝ)) C = _
        rw [hc]; rfl
      have hcurve_hd : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Vec2)) v :=
        (hasDerivAt_id v).prodMk (hasDerivAt_const v y)
      have hcomp_hd :=
        (eval_K.hasFDerivAt.comp (v, y) hdf_diff.hasFDerivAt).comp_hasDerivAt v hcurve_hd
      exact hcomp_hd.differentiableAt.congr_of_eventuallyEq hev_J
    have hγ_diff : ∀ C E : Fin 2,
        DifferentiableAt ℝ (fun s => γ_chart H i (mkCollarVec4 u s (ψ (s, y))) C E) v := by
      intro C E
      have hcurve_hd : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Vec2)) v :=
        (hasDerivAt_id v).prodMk (hasDerivAt_const v y)
      have hψ_coord_diff : ∀ A : Fin 2, DifferentiableAt ℝ (fun s : ℝ => (ψ (s, y)) A) v := by
        intro A
        have hcomp_A :=
          (((EuclideanSpace.proj A : Vec2 →L[ℝ] ℝ).hasFDerivAt.comp (v, y)
            (hψ_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt v hcurve_hd)
        exact hcomp_A.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hz_t : mkCollarVec4 u v (ψ (v, y)) ∈ (collarChart4 H i).target := by
        rw [hψ_vy]; exact ⟨hu, hv, hθ⟩
      have hγ_at := (contDiffAt_γ_chart H i C E hz_t).differentiableAt (by simp)
      have hmk_diff : DifferentiableAt ℝ (fun s : ℝ => mkCollarVec4 u s (ψ (s, y))) v := by
        have heq_mk : (fun s : ℝ => mkCollarVec4 u s (ψ (s, y))) =
            fun s => mkCollarVec4 u 0 0 + s • basisVec4 1 +
              ((ψ (s, y)) 0) • basisVec4 2 + ((ψ (s, y)) 1) • basisVec4 3 := by
          ext s μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4_apply]
        rw [heq_mk]
        exact (((differentiableAt_const _).add (differentiableAt_id.smul_const _)).add
          ((hψ_coord_diff 0).smul_const _)).add ((hψ_coord_diff 1).smul_const _)
      exact hγ_at.comp v hmk_diff
    exact (DifferentiableAt.fun_sum fun C _ => DifferentiableAt.fun_sum fun E _ =>
      (((hJ_diff A C).fun_mul (hJ_diff D E)).fun_mul (hγ_diff C E))).congr_of_eventuallyEq
        hscreen_ev
  have hbilin_fn : (fun s : ℝ =>
      let ϑ_s := H.flow_bv u v s ϑ
      let dφ := mfderiv I₂ I₂ (H.flow_bv u v s) ϑ
      H.γ_screen u s ϑ_s (dφ w₁) (dφ w₂)) =
      fun s => ∑ A : Fin 2, ∑ D : Fin 2, (a A * b D) * f_entry A D s := by
    ext s
    dsimp only [f_entry, a, b, e_tan]
    conv_lhs => rw [hw_decomp w₁, hw_decomp w₂]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hsum_hd : HasDerivAt (fun s => ∑ A : Fin 2, ∑ D : Fin 2, (a A * b D) * f_entry A D s)
      (∑ A : Fin 2, ∑ D : Fin 2, (a A * b D) * deriv (f_entry A D) v) v := by
    simp only [Fin.sum_univ_two]
    have h0 := ((hf_diff 0 0).hasDerivAt.const_mul (a 0 * b 0)).add
      ((hf_diff 0 1).hasDerivAt.const_mul (a 0 * b 1))
    have h1 := ((hf_diff 1 0).hasDerivAt.const_mul (a 1 * b 0)).add
      ((hf_diff 1 1).hasDerivAt.const_mul (a 1 * b 1))
    exact h0.add h1
  have hχ_exp : H.χ_incoming u v ϑ w₁ w₂ =
      ∑ A : Fin 2, ∑ D : Fin 2, (a A * b D) * χ_chart H i (mkNullVec4 u v θ) A D := by
    have hz_t : mkNullVec4 u v θ ∈ (collarChart4 H i).target := by
      rw [← mkCollarVec4_eq_mkNullVec4]; exact ⟨hu, hv, hθ⟩
    have hentry : ∀ A D : Fin 2,
        χ_chart H i (mkNullVec4 u v θ) A D =
          (1 / 2 : ℝ) * (H.Ω_sq u v ϑ)⁻¹ * deriv (f_entry A D) v := by
      intro A D
      have h := χ_chart_eq_χ_incoming H i hz_t A D
      obtain ⟨m0, m1, _, _⟩ := mkNullVec4_apply u v θ
      have hang : angProj4 (mkNullVec4 u v θ) = y := angProj4_mkNullVec4 u v θ
      have hrhs : H.χ_incoming ((mkNullVec4 u v θ) 0) ((mkNullVec4 u v θ) 1)
          ((H.e_chart i).symm (angProj4 (mkNullVec4 u v θ)))
          (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 (mkNullVec4 u v θ))
            (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 (mkNullVec4 u v θ))
            (EuclideanSpace.single D (1 : ℝ))) =
          H.χ_incoming u v ϑ (e_tan A) (e_tan D) := by
        rw [m0, m1]
        exact congrArg (fun y' : Vec2 =>
          H.χ_incoming u v ((H.e_chart i).symm y')
            (mfderiv I₂ I₂ (H.e_chart i).symm y' (EuclideanSpace.single A (1 : ℝ)))
            (mfderiv I₂ I₂ (H.e_chart i).symm y' (EuclideanSpace.single D (1 : ℝ)))) hang
      exact h.trans hrhs
    simp_rw [hentry]
    unfold SphericalOpticalCollar4.χ_incoming
    rw [hbilin_fn, hsum_hd.deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  rw [hχ_exp]
  calc |∑ A : Fin 2, ∑ D : Fin 2, (a A * b D) * χ_chart H i (mkNullVec4 u v θ) A D|
      ≤ ∑ A : Fin 2, ∑ D : Fin 2, |(a A * b D) * χ_chart H i (mkNullVec4 u v θ) A D| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ =>
          Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ A : Fin 2, ∑ D : Fin 2, |a A * b D| * |χ_chart H i (mkNullVec4 u v θ) A D| := by
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun D _ => abs_mul _ _
    _ ≤ ∑ _A : Fin 2, ∑ _D : Fin 2, C_w * |χ_chart H i (mkNullVec4 u v θ) _A _D| := by
        refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun D _ => ?_
        have hle_Cw : |a A * b D| ≤ C_w := by
          have h1 : |a A * b D| ≤ ∑ D' : Fin 2, |a A * b D'| :=
            Finset.single_le_sum (f := fun D' => |a A * b D'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ D)
          have h2 : ∑ D' : Fin 2, |a A * b D'| ≤ ∑ A' : Fin 2, ∑ D' : Fin 2, |a A' * b D'| :=
            Finset.single_le_sum (f := fun A' => ∑ D' : Fin 2, |a A' * b D'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ A)
          dsimp [C_w]; linarith only [h1, h2]
        exact mul_le_mul_of_nonneg_right hle_Cw (abs_nonneg _)
    _ = C_w * ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v θ) A D| := by
        simp only [← Finset.mul_sum]

/-- For every chart `i`, generator parameter `u_0 ∈ (H.u_min, H.u_f)`, and `p > 1`, for
`(volume : Measure (ℝ × ℝ))`-a.e. `θ : ℝ × ℝ`, if `prodToVec2 θ ∈ (H.e_chart i).target` then for
every `v_late ∈ (-H.δ₀, 0)`,
`∫⁻ v in Set.Ico v_late 0, ENNReal.ofReal ((∑ A, ∑ D, |χ_chart H i (mkNullVec4 u_0 v θ) A D|) ^ p) = ⊤`. -/
lemma ae_plane_chi_chart_Lp_blowup
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u_0 : ℝ} (hu_0 : u_0 ∈ Set.Ioo H.u_min H.u_f)
    {p : ℝ} (hp1 : 1 < p)
    (hdiv :
      ∀ᵐ ϑ ∂(ManifoldDivergence.metricVolumeMeasure h_S2),
        ∃ (v₁ : ℝ) (w₁ w₂ : TangentSpace I₂ ϑ),
          -H.δ₀ < v₁ ∧ v₁ < 0 ∧
          ∫⁻ v in Set.Ico v₁ 0,
            ENNReal.ofReal (Real.rpow |H.χ_incoming u_0 v ϑ w₁ w₂| p) = ⊤) :
    ∀ᵐ θ ∂(volume : Measure (ℝ × ℝ)),
      prodToVec2 θ ∈ (H.e_chart i).target →
        ∀ v_late ∈ Set.Ioo (-H.δ₀) 0,
          ∫⁻ v in Set.Ico v_late 0,
            ENNReal.ofReal
              ((∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u_0 v θ) A D|) ^ p) = ⊤ := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  let P_S2 : S2 → Prop := fun ϑ =>
    ∃ (v₁ : ℝ) (w₁ w₂ : TangentSpace I₂ ϑ),
      -H.δ₀ < v₁ ∧ v₁ < 0 ∧
      ∫⁻ v in Set.Ico v₁ 0,
        ENNReal.ofReal (Real.rpow |H.χ_incoming u_0 v ϑ w₁ w₂| p) = ⊤
  have hae_P : ∀ᵐ ϑ ∂(ManifoldDivergence.metricVolumeMeasure h_S2), P_S2 ϑ := hdiv
  have hnull_S2 : ManifoldDivergence.metricVolumeMeasure h_S2 {ϑ : S2 | ¬P_S2 ϑ} = 0 :=
    ae_iff.mp hae_P
  have hnull_plane := metricVolumeMeasure_null_to_chart_plane_null h_S2
    (H.he_chart_atlas i) hnull_S2
  rw [← compl_mem_ae_iff] at hnull_plane
  filter_upwards [hnull_plane] with θ hθ_good hθ_tgt v_late hv_late
  have hP : P_S2 ((H.e_chart i).symm (prodToVec2 θ)) :=
    by_contra fun hn => hθ_good ⟨hθ_tgt, hn⟩
  obtain ⟨v₁, w₁, w₂, hv₁_lo, hv₁_hi, htop_v1⟩ := hP
  obtain ⟨C_w, hCw_pos, hCw_le⟩ := χ_incoming_le_sum_χ_chart H i hu_0 hθ_tgt w₁ w₂
  -- First show `∫⁻_{Ico v₁ 0} (∑ |χ_chart|)^p = ⊤`
  let S_fn : ℝ → ℝ := fun v =>
    ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u_0 v θ) A D|
  have hS_cont : ContinuousOn S_fn (Set.Ioo (-H.δ₀) 0) := by
    refine continuousOn_finsetSum Finset.univ fun A _ =>
      continuousOn_finsetSum Finset.univ fun D _ => ?_
    intro v hv
    have hz_t : mkNullVec4 u_0 v θ ∈ (collarChart4 H i).target := by
      rw [← mkCollarVec4_eq_mkNullVec4]; exact ⟨hu_0, hv, hθ_tgt⟩
    have hcd := contDiffAt_χ_chart H i hz_t A D
    have hmk_cont : Continuous (fun s : ℝ => mkNullVec4 u_0 s θ) :=
      continuous_mkNullVec4.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact (ContinuousAt.comp (g := fun z => |χ_chart H i z A D|)
      (f := fun s : ℝ => mkNullVec4 u_0 s θ)
      hcd.continuousAt.abs (hmk_cont.continuousAt (x := v))).continuousWithinAt
  have hS_top_v1 : ∫⁻ v in Set.Ico v₁ 0, ENNReal.ofReal ((S_fn v) ^ p) = ⊤ := by
    by_contra hne
    have hlt : ∫⁻ v in Set.Ico v₁ 0, ENNReal.ofReal ((S_fn v) ^ p) < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    have hpt : ∀ᵐ v ∂(volume.restrict (Set.Ico v₁ 0)),
        ENNReal.ofReal (Real.rpow |H.χ_incoming u_0 v ((H.e_chart i).symm (prodToVec2 θ)) w₁ w₂| p) ≤
          ENNReal.ofReal (C_w ^ p) * ENNReal.ofReal ((S_fn v) ^ p) := by
      rw [ae_restrict_iff' measurableSet_Ico]
      refine Filter.Eventually.of_forall fun v hv => ?_
      have hv_ioo : v ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_of_lt_of_le hv₁_lo hv.1, hv.2⟩
      have hS_nn : 0 ≤ S_fn v :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hrp : Real.rpow |H.χ_incoming u_0 v ((H.e_chart i).symm (prodToVec2 θ)) w₁ w₂| p ≤
          C_w ^ p * (S_fn v) ^ p := by
        calc _ ≤ (C_w * S_fn v) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) (hCw_le v hv_ioo) hp_pos.le
          _ = C_w ^ p * (S_fn v) ^ p := Real.mul_rpow hCw_pos.le hS_nn
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hCw_pos.le _)]
      exact ENNReal.ofReal_le_ofReal hrp
    have hlt2 : ∫⁻ v in Set.Ico v₁ 0,
        ENNReal.ofReal (Real.rpow |H.χ_incoming u_0 v ((H.e_chart i).symm (prodToVec2 θ)) w₁ w₂| p) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt
    exact hlt2.ne htop_v1
  -- Transfer from `Ico v₁ 0` to `Ico v_late 0` (using compactness on `[v₁, v_late]` if `v₁ < v_late`)
  by_cases hle : v_late ≤ v₁
  · exact top_unique (hS_top_v1 ▸ lintegral_mono_set (Set.Ico_subset_Ico_left hle))
  · push Not at hle
    by_contra hne_late
    have hlt_late : ∫⁻ v in Set.Ico v_late 0, ENNReal.ofReal ((S_fn v) ^ p) < ⊤ :=
      lt_top_iff_ne_top.mpr hne_late
    have hsub_ioo : Set.Icc v₁ v_late ⊆ Set.Ioo (-H.δ₀) 0 := fun v hv =>
      ⟨lt_of_lt_of_le hv₁_lo hv.1, lt_of_le_of_lt hv.2 hv_late.2⟩
    have hSp_cont : ContinuousOn (fun v => (S_fn v) ^ p) (Set.Icc v₁ v_late) :=
      (hS_cont.mono hsub_ioo).rpow_const fun _ _ => Or.inr hp_pos.le
    have hlt_head : ∫⁻ v in Set.Ico v₁ v_late, ENNReal.ofReal ((S_fn v) ^ p) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono_set Set.Ico_subset_Icc_self) ?_
      exact (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun v => Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) _)).mp
        hSp_cont.integrableOn_Icc.2
    have hunion : Set.Ico v₁ 0 = Set.Ico v₁ v_late ∪ Set.Ico v_late 0 :=
      (Set.Ico_union_Ico_eq_Ico hle.le hv_late.2.le).symm
    have htot_lt : ∫⁻ v in Set.Ico v₁ 0, ENNReal.ofReal ((S_fn v) ^ p) < ⊤ := by
      rw [hunion]
      exact lt_of_le_of_lt (lintegral_union_le _ _ _)
        (ENNReal.add_lt_top.mpr ⟨hlt_head, hlt_late⟩)
    exact htot_lt.ne hS_top_v1

/-! ## Section 2: Fubini A.E.-Ray `L¹` Integrability & Vertical Ray Koszul ODE Bounds -/

/-- Measure-preserving equivalence `Vec4 ≃ᵐ ℝ × Vec3` splitting `w ↦ (w 0, spatialProj4 w)`. -/
def vec4EquivTimeSpatial : Vec4 ≃ᵐ (ℝ × Vec3) :=
  ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

lemma vec4EquivTimeSpatial_symm_apply (t : ℝ) (x : Vec3) :
    vec4EquivTimeSpatial.symm (t, x) = joinTimeSpatial4 t x := by
  ext μ
  have h := vec4EquivTimeSpatial.apply_symm_apply (t, x)
  have ha : vec4EquivTimeSpatial (vec4EquivTimeSpatial.symm (t, x)) =
      (vec4EquivTimeSpatial.symm (t, x) 0, spatialProj4 (vec4EquivTimeSpatial.symm (t, x))) := by
    refine Prod.ext rfl ?_
    ext j; fin_cases j <;> rfl
  rw [ha] at h
  fin_cases μ
  · exact congrArg Prod.fst h
  · exact congrArg (fun v : Vec3 => v 0) (congrArg Prod.snd h)
  · exact congrArg (fun v : Vec3 => v 1) (congrArg Prod.snd h)
  · exact congrArg (fun v : Vec3 => v 2) (congrArg Prod.snd h)

lemma measurePreserving_vec4EquivTimeSpatial :
    MeasurePreserving vec4EquivTimeSpatial (volume : Measure Vec4)
      ((volume : Measure ℝ).prod (volume : Measure Vec3)) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm)

/-- By Tonelli/Fubini on `IntegrableOn (extMetricDerivSum4 g_ext B.c) (underGraphOpen4 B)`,
for `(volume : Measure Vec3)`-a.e. `x ∈ ℝ³`, if `x ∈ Metric.ball (0 : Vec3) B.r` then
`t ↦ extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 t x)` is `L¹` on `(-B.ε₀, B.f x)`. -/
lemma ae_spatial_ray_extMetricDerivSum_integrable
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    ∀ᵐ x ∂(volume : Measure Vec3),
      x ∈ Metric.ball (0 : Vec3) B.r →
        IntegrableOn (fun t : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 t x))
          (Set.Ioo (-B.ε₀) (B.f x)) (volume : Measure ℝ) := by
  obtain ⟨_, _, _, hdg_l1⟩ := integrableOn_extMetricDerivSum_rpow hs h_ext B
  have hU_open := isOpen_underGraphOpen4 B
  have hF_int : Integrable
      ((underGraphOpen4 B).indicator (extMetricDerivSum4 g_ext B.c)) (volume : Measure Vec4) :=
    hdg_l1.integrable_indicator hU_open.measurableSet
  have hmp_symm := measurePreserving_vec4EquivTimeSpatial.symm
  have hprod_int : Integrable
      (((underGraphOpen4 B).indicator (extMetricDerivSum4 g_ext B.c)) ∘
        vec4EquivTimeSpatial.symm)
      ((volume : Measure ℝ).prod (volume : Measure Vec3)) :=
    hmp_symm.integrable_comp_of_integrable hF_int
  have hae := hprod_int.prod_left_ae
  filter_upwards [hae] with x hx_int hx_ball
  have hrestr : IntegrableOn
      (fun t : ℝ => ((underGraphOpen4 B).indicator (extMetricDerivSum4 g_ext B.c))
        (vec4EquivTimeSpatial.symm (t, x)))
      (Set.Ioo (-B.ε₀) (B.f x)) (volume : Measure ℝ) :=
    hx_int.integrableOn
  refine hrestr.congr_fun ?_ measurableSet_Ioo
  intro t ht
  dsimp only
  rw [vec4EquivTimeSpatial_symm_apply]
  have hw_mem : joinTimeSpatial4 t x ∈ underGraphOpen4 B := by
    have hs_eq : spatialProj4 (joinTimeSpatial4 t x) = x := by ext j; fin_cases j <;> rfl
    have h0_eq : (joinTimeSpatial4 t x) 0 = t := rfl
    exact ⟨hs_eq.symm ▸ hx_ball, h0_eq.symm ▸ ht.1, by rw [h0_eq, hs_eq]; exact ht.2⟩
  exact Set.indicator_of_mem hw_mem (extMetricDerivSum4 g_ext B.c)

/-- Along any `L¹`-good exit ray `x ∈ opticalHorizonExitSet4 B H`, integrating Bound 1 of
`sph_four_koszul_bounds4` (`∂_t log b_T`) and `sph_ray_covW_koszul_bound4` (`∂_t log (1 + w_A^2)`)
yields uniform positive/upper bounds on `sphLapseBT4` and `sphVel4` on `[B.f x - τ_ray, B.f x)`. -/
lemma vertical_ray_ode_bounds4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2)
    {x : Vec3} (hx_exit : x ∈ opticalHorizonExitSet4 B H)
    (hray_l1 : IntegrableOn (fun t : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 t x))
      (Set.Ioo (-B.ε₀) (B.f x)) volume) :
    ∃ (i : Fin H.k_charts) (u_lim : ℝ) (θ_lim : ℝ × ℝ),
      u_lim ∈ Set.Ioo H.u_min H.u_f ∧
      prodToVec2 θ_lim ∈ (H.e_chart i).target ∧
      ∀ {u_0 δ_u : ℝ} {θ_0 : ℝ × ℝ} {δ_y : ℝ},
        0 < δ_u → 0 < δ_y →
        u_lim ∈ Set.Ioo (u_0 - δ_u / 2) (u_0 + δ_u / 2) →
        θ_lim ∈ Metric.ball θ_0 (δ_y / 2) →
        Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ Set.Ioo H.u_min H.u_f →
        Metric.closedBall (prodToVec2 θ_0) (8 * δ_y) ⊆ (H.e_chart i).target →
        ∃ (τ_ray : ℝ) (k_bound : ℕ),
          0 < τ_ray ∧ -B.ε₀ < B.f x - τ_ray ∧
          (∀ s ∈ Set.Ioc (0 : ℝ) τ_ray,
            let w := joinTimeSpatial4 (B.f x - s) x
            let z := collarTransitionPhi4 B H i w
            w ∈ collarUnderGraphOpen4 B H i ∧
            z 0 ∈ Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ∧
            z 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 ∧
            (z 2, z 3) ∈ Metric.closedBall θ_0 (δ_y / 2) ∧
            sphLapseBT4 B H i z ∈ Set.Icc (((k_bound : ℝ) + 1)⁻¹) ((k_bound : ℝ) + 1) ∧
            sphVel4 B H i z 0 ≤ (k_bound : ℝ) + 1 ∧
            (((k_bound : ℝ) + 1)⁻¹) ≤ sphVel4 B H i z 1 ∧
            sphVel4 B H i z 1 ≤ (k_bound : ℝ) + 1 ∧
            |sphVel4 B H i z 2| ≤ (k_bound : ℝ) + 1 ∧
            |sphVel4 B H i z 3| ≤ (k_bound : ℝ) + 1 ∧
            -(((k_bound : ℝ) + 1) * s) ≤ z 1 ∧
            z 1 ≤ -((((k_bound : ℝ) + 1)⁻¹) * s)) := by
  rcases hx_exit with ⟨hx_ball, t₀, u_lim, ϑ_lim, γ_exit, ht₀_lo, ht₀_hi, hu_lim, hγ_col,
    hv_tend, hu_tend, hϑ_tend⟩
  have hmem_cov : ϑ_lim ∈ ⋃ i : Fin H.k_charts, (H.e_chart i).source := by
    rw [H.he_chart_cover]; trivial
  obtain ⟨i, hϑ_lim_src⟩ := Set.mem_iUnion.mp hmem_cov
  let y_lim_vec : Vec2 := H.e_chart i ϑ_lim
  have hy_lim_tgt : y_lim_vec ∈ (H.e_chart i).target := (H.e_chart i).map_source hϑ_lim_src
  let θ_lim : ℝ × ℝ := (y_lim_vec 0, y_lim_vec 1)
  have hθ_lim_vec : prodToVec2 θ_lim = y_lim_vec := by
    ext A; fin_cases A <;> rfl
  refine ⟨i, u_lim, θ_lim, hu_lim, hθ_lim_vec.symm ▸ hy_lim_tgt, ?_⟩
  intro u_0 δ_u θ_0 δ_y hδ_u hδ_y hu_in hθ_in hu_box hθ_box
  let Φ := collarTransitionPhi4 B H i
  let Φ_inv := collarTransitionPhiInv4 B H i
  obtain ⟨hU_open, _, _, hV_sub, _, hleft, _, hΦ_eq_q, hΦ_smooth, _, _, hpos_time⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  -- Strip constants on `[u_0 - 4 δ_u, u_0 + 4 δ_u] × [-(H.δ₀ / 2), 0) × closedBall (prodToVec2 θ_0) (8 * δ_y)`
  have hv1_lo : -H.δ₀ < -(H.δ₀ / 2) := by linarith [H.hδ₀_pos]
  have hv1_hi : -(H.δ₀ / 2) < 0 := by linarith [H.hδ₀_pos]
  have hu1_lo : H.u_min < u_0 - 4 * δ_u := (hu_box ⟨le_rfl, by linarith⟩).1
  have hu2_hi : u_0 + 4 * δ_u < H.u_f := (hu_box ⟨by linarith, le_rfl⟩).2
  have hKang_comp : IsCompact (Metric.closedBall (prodToVec2 θ_0) (8 * δ_y)) :=
    isCompact_closedBall _ _
  have hKang_ne : (Metric.closedBall (prodToVec2 θ_0) (8 * δ_y)).Nonempty :=
    ⟨prodToVec2 θ_0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨c_0, c_γ, C_H, _, hc0_pos, hc0_le, hcγ_pos, hcγ_le, _, _, _, _, hstrip⟩ :=
    collar_strip_pderiv_bounds4 H i hv1_lo hv1_hi hu1_lo (by linarith) hu2_hi
      hKang_comp hKang_ne hθ_box
  obtain ⟨c_g00, C_g00, _, _, C_obs, hc_g00_pos, hcC_g00, _, _, _, hobs_all⟩ :=
    sph_observer_and_jacobian_bounds4 hc0 B H i hc0_pos hc0_le hcγ_pos hcγ_le
  obtain ⟨C_kosz, hCk_pos, hkosz_all⟩ :=
    sph_four_koszul_bounds4 hc0 B H i hc0_pos hc0_le hcγ_pos hcγ_le
  obtain ⟨C_covW, hCcovW_pos, hcovW_all⟩ :=
    sph_ray_covW_koszul_bound4 hc0 B H i hc0_pos hc0_le hcγ_pos hcγ_le
  -- Convergence of `(u, v, y⁰, y¹)` along `t ↑ B.f x`
  have he_tend : Tendsto (fun t => H.e_chart i (H.ϑ_coord (γ_exit t)))
      (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds y_lim_vec) :=
    ((H.e_chart i).continuousAt hϑ_lim_src).tendsto.comp hϑ_tend
  have hθ_tend : Tendsto (fun t =>
      ((H.e_chart i (H.ϑ_coord (γ_exit t))) 0, (H.e_chart i (H.ϑ_coord (γ_exit t))) 1))
      (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds θ_lim) :=
    (((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).continuous.tendsto y_lim_vec).comp
      he_tend).prodMk_nhds
      (((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).continuous.tendsto y_lim_vec).comp
        he_tend)
  have hev_t0 : ∀ᶠ t in nhdsWithin (B.f x) (Set.Iio (B.f x)), t₀ < t :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioi.mem_nhds ht₀_hi)
  have hev_u : ∀ᶠ t in nhdsWithin (B.f x) (Set.Iio (B.f x)),
      H.u_coord (γ_exit t) ∈ Set.Ioo (u_0 - δ_u / 2) (u_0 + δ_u / 2) :=
    hu_tend.eventually (isOpen_Ioo.mem_nhds hu_in)
  have hv0_mem : (0 : ℝ) ∈ Set.Ioo (-(H.δ₀ / 2)) (H.δ₀ / 2) :=
    ⟨by linarith [H.hδ₀_pos], by linarith [H.hδ₀_pos]⟩
  have hev_v : ∀ᶠ t in nhdsWithin (B.f x) (Set.Iio (B.f x)),
      H.v_coord (γ_exit t) ∈ Set.Ioo (-(H.δ₀ / 2)) (H.δ₀ / 2) :=
    hv_tend.eventually (isOpen_Ioo.mem_nhds hv0_mem)
  have hev_ϑ : ∀ᶠ t in nhdsWithin (B.f x) (Set.Iio (B.f x)),
      H.ϑ_coord (γ_exit t) ∈ (H.e_chart i).source :=
    hϑ_tend.eventually ((H.e_chart i).open_source.mem_nhds hϑ_lim_src)
  have hev_θ : ∀ᶠ t in nhdsWithin (B.f x) (Set.Iio (B.f x)),
      ((H.e_chart i (H.ϑ_coord (γ_exit t))) 0, (H.e_chart i (H.ϑ_coord (γ_exit t))) 1) ∈
        Metric.ball θ_0 (δ_y / 2) :=
    hθ_tend.eventually (Metric.isOpen_ball.mem_nhds hθ_in)
  have hev_all := hev_t0.and (hev_u.and (hev_v.and (hev_ϑ.and hev_θ)))
  obtain ⟨ε_nhds, hε_nhds_pos, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
  let τ_ray : ℝ := min (ε_nhds / 2) ((B.f x - t₀) / 2)
  have hτ_pos : 0 < τ_ray := lt_min (half_pos hε_nhds_pos) (by linarith only [ht₀_hi])
  let t₁ : ℝ := B.f x - τ_ray
  have ht₁_gt_t0 : t₀ < t₁ := by
    have hle : τ_ray ≤ (B.f x - t₀) / 2 := min_le_right _ _
    dsimp [t₁]; linarith only [hle, ht₀_hi]
  have ht₁_gt_ε0 : -B.ε₀ < t₁ := lt_trans ht₀_lo ht₁_gt_t0
  let γ_w : ℝ → Vec4 := fun τ => joinTimeSpatial4 τ x
  have hγ_w_eq : γ_w = fun τ => joinTimeSpatial4 0 x + τ • basisVec4 0 := by
    ext τ μ; fin_cases μ <;> simp [γ_w, joinTimeSpatial4, basisVec4_apply] <;> rfl
  have hγ_w_hd : ∀ τ : ℝ, HasDerivAt γ_w (basisVec4 0) τ := by
    intro τ; rw [hγ_w_eq]
    simpa using ((hasDerivAt_id τ).smul_const (basisVec4 0)).const_add (joinTimeSpatial4 0 x)
  -- Pointwise membership & strip localization for all `t ∈ Ico t₁ (B.f x)`
  have hray_mem : ∀ t ∈ Set.Ico t₁ (B.f x),
      γ_w t ∈ collarUnderGraphOpen4 B H i ∧
      (Φ (γ_w t)) 0 ∈ Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ∧
      (Φ (γ_w t)) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 ∧
      ((Φ (γ_w t)) 2, (Φ (γ_w t)) 3) ∈ Metric.closedBall θ_0 (δ_y / 2) ∧
      angProj4 (Φ (γ_w t)) ∈ Metric.closedBall (prodToVec2 θ_0) (8 * δ_y) := by
    intro t ⟨ht_ge, ht_lt⟩
    have ht_dist : t ∈ Metric.ball (B.f x) ε_nhds ∩ Set.Iio (B.f x) := by
      refine ⟨?_, ht_lt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith only [ht_lt])]
      have hle : τ_ray ≤ ε_nhds / 2 := min_le_left _ _
      dsimp [t₁] at ht_ge
      linarith only [ht_ge, hle, hε_nhds_pos]
    obtain ⟨ht0_lt, hu_t, hv_t, hϑ_t, hθ_t⟩ := hε_sub ht_dist
    obtain ⟨hcol_t, hι_t⟩ := hγ_col t ⟨ht0_lt.le, ht_lt⟩
    have hq_src : γ_exit t ∈ (collarChart4 H i).source := ⟨hcol_t, hϑ_t⟩
    have hw_ug : γ_w t ∈ underGraphOpen4 B := by
      have hs : spatialProj4 (γ_w t) = x := by ext j; fin_cases j <;> rfl
      have h0 : (γ_w t) 0 = t := rfl
      exact ⟨hs.symm ▸ hx_ball, by rw [h0]; linarith only [ht₀_lo, ht0_lt], by rw [h0, hs]; exact ht_lt⟩
    have hw_U : γ_w t ∈ collarUnderGraphOpen4 B H i :=
      ⟨hw_ug, ⟨γ_exit t, hq_src, hι_t⟩⟩
    have hΦ_eq : Φ (γ_w t) = collarChart4 H i (γ_exit t) :=
      (hΦ_eq_q (γ_w t) hw_U (γ_exit t) hι_t).2
    have hz0 : (Φ (γ_w t)) 0 = H.u_coord (γ_exit t) := by rw [hΦ_eq]; rfl
    have hz1 : (Φ (γ_w t)) 1 = H.v_coord (γ_exit t) := by rw [hΦ_eq]; rfl
    have hz2 : (Φ (γ_w t)) 2 = (H.e_chart i (H.ϑ_coord (γ_exit t))) 0 := by rw [hΦ_eq]; rfl
    have hz3 : (Φ (γ_w t)) 3 = (H.e_chart i (H.ϑ_coord (γ_exit t))) 1 := by rw [hΦ_eq]; rfl
    have hv_neg : H.v_coord (γ_exit t) < 0 := (H.hΦ_right_inv (γ_exit t) hcol_t).2.1.2
    have hy_cl : ((Φ (γ_w t)) 2, (Φ (γ_w t)) 3) ∈ Metric.closedBall θ_0 (δ_y / 2) := by
      rw [hz2, hz3]; exact Metric.ball_subset_closedBall hθ_t
    have hang_cl : angProj4 (Φ (γ_w t)) ∈ Metric.closedBall (prodToVec2 θ_0) (8 * δ_y) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have heq_a : angProj4 (Φ (γ_w t)) = prodToVec2 ((Φ (γ_w t)) 2, (Φ (γ_w t)) 3) := by
        ext A; fin_cases A <;> rfl
      rw [heq_a]
      calc ‖prodToVec2 ((Φ (γ_w t)) 2, (Φ (γ_w t)) 3) - prodToVec2 θ_0‖
          ≤ 2 * dist ((Φ (γ_w t)) 2, (Φ (γ_w t)) 3) θ_0 := norm_prodToVec2_sub_le _ _
        _ ≤ 2 * (δ_y / 2) := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy_cl) zero_le_two
        _ ≤ 8 * δ_y := by linarith only [hδ_y]
    exact ⟨hw_U, by rw [hz0]; exact ⟨hu_t.1.le, hu_t.2.le⟩,
      by rw [hz1]; exact ⟨hv_t.1.le, hv_neg⟩, hy_cl, hang_cl⟩
  -- Chain rule helper along `γ_w`
  have hcomp_ray_hd : ∀ {F : Vec4 → ℝ} {t : ℝ},
      DifferentiableAt ℝ F (γ_w t) →
      HasDerivAt (fun τ => F (γ_w τ)) (pderiv4 0 F (γ_w t)) t := by
    intro F t hFd
    exact hFd.hasFDerivAt.comp_hasDerivAt t (hγ_w_hd t)
  have hΦ1_eq_v : ∀ t ∈ Set.Ico t₁ (B.f x), (Φ (γ_w t)) 1 = H.v_coord (γ_exit t) := by
    intro t ⟨ht_ge, ht_lt⟩
    have ht_dist : t ∈ Metric.ball (B.f x) ε_nhds ∩ Set.Iio (B.f x) := by
      refine ⟨?_, ht_lt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith only [ht_lt])]
      have hle : τ_ray ≤ ε_nhds / 2 := min_le_left _ _
      dsimp [t₁] at ht_ge
      linarith only [ht_ge, hle, hε_nhds_pos]
    obtain ⟨ht0_lt, _, _, _, _⟩ := hε_sub ht_dist
    obtain ⟨_, hι_t⟩ := hγ_col t ⟨ht0_lt.le, ht_lt⟩
    have hΦ_eq : Φ (γ_w t) = collarChart4 H i (γ_exit t) :=
      (hΦ_eq_q (γ_w t) (hray_mem t ⟨ht_ge, ht_lt⟩).1 (γ_exit t) hι_t).2
    rw [hΦ_eq]; rfl
  have hhd1_ray : ∀ τ ∈ Set.Ico t₁ (B.f x),
      HasDerivAt (fun s => Φ (γ_w s) 1) (sphVel4 B H i (Φ (γ_w τ)) 1) τ := by
    intro τ hτ
    have hw_U := (hray_mem τ hτ).1
    have hv_cd1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (Φ r) 1) (γ_w τ) :=
      (EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp (γ_w τ)
        (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw_U))
    have hd := hcomp_ray_hd (hv_cd1.differentiableAt (by simp))
    have heq_v : pderiv4 0 (fun r => Φ r 1) (γ_w τ) = sphVel4 B H i (Φ (γ_w τ)) 1 := by
      dsimp [sphVel4]; rw [hleft (γ_w τ) hw_U]
    rwa [heq_v] at hd
  -- `L¹` budget of `extMetricDerivSum4` on `(t₁, B.f x)`
  let dg_ray : ℝ → ℝ := fun τ => extMetricDerivSum4 g_ext B.c (γ_w τ)
  let I_dg : ℝ := ∫ τ in Set.Ioo (-B.ε₀) (B.f x), dg_ray τ
  have hIdg_nn : 0 ≤ I_dg :=
    setIntegral_nonneg measurableSet_Ioo fun τ _ => extMetricDerivSum4_nonneg g_ext B.c (γ_w τ)
  have hdg_seg_le : ∀ t ∈ Set.Ico t₁ (B.f x),
      IntegrableOn dg_ray (Set.Icc t₁ t) volume ∧
      (∫ τ in Set.Icc t₁ t, dg_ray τ) ≤ I_dg := by
    intro t ⟨ht_ge, ht_lt⟩
    have hsub : Set.Icc t₁ t ⊆ Set.Ioo (-B.ε₀) (B.f x) := fun τ hτ =>
      ⟨lt_of_lt_of_le ht₁_gt_ε0 hτ.1, lt_of_le_of_lt hτ.2 ht_lt⟩
    refine ⟨hray_l1.mono_set hsub, ?_⟩
    exact setIntegral_mono_set hray_l1
      (Eventually.of_forall fun τ => extMetricDerivSum4_nonneg g_ext B.c (γ_w τ))
      hsub.eventuallyLE
  -- Velocity integrals `∫_{t₁}^t (v^0 + v^1) ≤ δ_u + H.δ₀ / 2`
  have hvel_cont_and_int : ∀ t ∈ Set.Ico t₁ (B.f x),
      ContinuousOn (fun τ => sphVel4 B H i (Φ (γ_w τ)) 0) (Set.Icc t₁ t) ∧
      ContinuousOn (fun τ => sphVel4 B H i (Φ (γ_w τ)) 1) (Set.Icc t₁ t) ∧
      (∫ τ in Set.Icc t₁ t,
        (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1)) ≤ δ_u + H.δ₀ / 2 := by
    intro t ⟨ht_ge, ht_lt⟩
    have hsub_ico : Set.Icc t₁ t ⊆ Set.Ico t₁ (B.f x) := fun τ hτ =>
      ⟨hτ.1, lt_of_le_of_lt hτ.2 ht_lt⟩
    have hv_cd : ∀ (α : Fin 4) (τ : ℝ), τ ∈ Set.Icc t₁ t →
        ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (Φ r) α) (γ_w τ) := by
      intro α τ hτ
      have hw_U := (hray_mem τ (hsub_ico hτ)).1
      exact (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp (γ_w τ)
        (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw_U))
    have hv0_c : ContinuousOn (fun τ => sphVel4 B H i (Φ (γ_w τ)) 0) (Set.Icc t₁ t) := by
      intro τ hτ
      have hw_U := (hray_mem τ (hsub_ico hτ)).1
      have hcd := contDiffAt_pderiv4_top (μ := 0) (hv_cd 0 τ hτ)
      have hev : (fun τ' => sphVel4 B H i (Φ (γ_w τ')) 0) =ᶠ[𝓝 τ]
          fun τ' => pderiv4 0 (fun r => Φ r 0) (γ_w τ') := by
        filter_upwards [((hγ_w_hd τ).continuousAt).eventually (hU_open.mem_nhds hw_U)] with τ' hτ'
        dsimp [sphVel4]; rw [hleft (γ_w τ') hτ']
      exact ((hcd.continuousAt.comp (hγ_w_hd τ).continuousAt).congr hev.symm).continuousWithinAt
    have hv1_c : ContinuousOn (fun τ => sphVel4 B H i (Φ (γ_w τ)) 1) (Set.Icc t₁ t) := by
      intro τ hτ
      have hw_U := (hray_mem τ (hsub_ico hτ)).1
      have hcd := contDiffAt_pderiv4_top (μ := 0) (hv_cd 1 τ hτ)
      have hev : (fun τ' => sphVel4 B H i (Φ (γ_w τ')) 1) =ᶠ[𝓝 τ]
          fun τ' => pderiv4 0 (fun r => Φ r 1) (γ_w τ') := by
        filter_upwards [((hγ_w_hd τ).continuousAt).eventually (hU_open.mem_nhds hw_U)] with τ' hτ'
        dsimp [sphVel4]; rw [hleft (γ_w τ') hτ']
      exact ((hcd.continuousAt.comp (hγ_w_hd τ).continuousAt).congr hev.symm).continuousWithinAt
    refine ⟨hv0_c, hv1_c, ?_⟩
    have hhd0 : ∀ τ ∈ Set.Icc t₁ t,
        HasDerivAt (fun s => Φ (γ_w s) 0) (sphVel4 B H i (Φ (γ_w τ)) 0) τ := by
      intro τ hτ
      have hw_U := (hray_mem τ (hsub_ico hτ)).1
      have hd := hcomp_ray_hd ((hv_cd 0 τ hτ).differentiableAt (by simp))
      have heq_v : pderiv4 0 (fun r => Φ r 0) (γ_w τ) = sphVel4 B H i (Φ (γ_w τ)) 0 := by
        dsimp [sphVel4]; rw [hleft (γ_w τ) hw_U]
      rwa [heq_v] at hd
    have hhd1 : ∀ τ ∈ Set.Icc t₁ t,
        HasDerivAt (fun s => Φ (γ_w s) 1) (sphVel4 B H i (Φ (γ_w τ)) 1) τ := by
      intro τ hτ
      have hw_U := (hray_mem τ (hsub_ico hτ)).1
      have hd := hcomp_ray_hd ((hv_cd 1 τ hτ).differentiableAt (by simp))
      have heq_v : pderiv4 0 (fun r => Φ r 1) (γ_w τ) = sphVel4 B H i (Φ (γ_w τ)) 1 := by
        dsimp [sphVel4]; rw [hleft (γ_w τ) hw_U]
      rwa [heq_v] at hd
    have hint_sum : ∫ τ in Set.Icc t₁ t,
        (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1) =
        (Φ (γ_w t) 0 + Φ (γ_w t) 1) - (Φ (γ_w t₁) 0 + Φ (γ_w t₁) 1) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht_ge]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => (hhd0 τ ⟨(Set.uIcc_of_le ht_ge ▸ hτ).1, (Set.uIcc_of_le ht_ge ▸ hτ).2⟩).add
          (hhd1 τ ⟨(Set.uIcc_of_le ht_ge ▸ hτ).1, (Set.uIcc_of_le ht_ge ▸ hτ).2⟩))
        ((hv0_c.add hv1_c).intervalIntegrable_of_Icc ht_ge)
    have h_end := hray_mem t ⟨ht_ge, ht_lt⟩
    have h_beg := hray_mem t₁ ⟨le_rfl, sub_lt_self _ hτ_pos⟩
    rw [hint_sum]
    linarith only [h_end.2.1.2, h_end.2.2.1.2, h_beg.2.1.1, h_beg.2.2.1.1]
  -- Pointwise strip bounds at `Φ (γ_w τ)` for any `τ ∈ Ico t₁ (B.f x)`
  have hpt_strip : ∀ τ ∈ Set.Ico t₁ (B.f x),
      let w := γ_w τ
      let z := Φ w
      0 < sphLapseBT4 B H i z ∧
      |pderiv4 0 (fun q => sphLapseBT4 B H i (Φ q)) w| ≤
        C_kosz * sphLapseBT4 B H i z *
          (sphVel4 B H i z 0 + sphVel4 B H i z 1 + dg_ray τ) ∧
      ∀ A : Fin 2,
        |pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) w| ≤
          C_covW * ((1 + (sphLapseBT4 B H i z) ^ 2) *
            (sphVel4 B H i z 0 + sphVel4 B H i z 1) +
            (1 + |sphCovW4 B H i z A|) * dg_ray τ) := by
    intro τ hτ
    obtain ⟨hw_U, hu_z, hv_z, _, hang_z⟩ := hray_mem τ hτ
    have hu4 : (Φ (γ_w τ)) 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
      ⟨by linarith only [hu_z.1, hδ_u], by linarith only [hu_z.2, hδ_u]⟩
    obtain ⟨_, hΩ_lo, hΩ_hi, hγ_b, hbv_b, hdΩ_0, hdΩ_a, hdγ_b, _⟩ :=
      hstrip (Φ (γ_w τ)) hu4 hv_z hang_z
    have hbT_pos := (hobs_all (γ_w τ) hw_U hΩ_lo hΩ_hi hγ_b).1
    have hk1 := (hkosz_all (γ_w τ) hw_U hΩ_lo hΩ_hi hγ_b hbv_b ⟨hdΩ_0, hdΩ_a⟩ hdγ_b).1
    have hcw : ∀ A : Fin 2, _ := fun A =>
      hcovW_all (γ_w τ) hw_U hΩ_lo hΩ_hi hγ_b
        (fun E D => (hbv_b E).2.2 D) hdΩ_a (fun E D F => (hdγ_b E D).2 F) A
    exact ⟨hbT_pos, hk1, hcw⟩
  -- 1D FTC bound on `log (sphLapseBT4 (Φ (γ_w t)))`
  let z_t1 := Φ (γ_w t₁)
  have ht1_mem : t₁ ∈ Set.Ico t₁ (B.f x) := ⟨le_rfl, sub_lt_self _ hτ_pos⟩
  have hbT_t1_pos : 0 < sphLapseBT4 B H i z_t1 := (hpt_strip t₁ ht1_mem).1
  let M_log_b : ℝ := C_kosz * (δ_u + H.δ₀ / 2 + I_dg)
  let b_lo : ℝ := sphLapseBT4 B H i z_t1 * Real.exp (-M_log_b)
  let b_hi : ℝ := sphLapseBT4 B H i z_t1 * Real.exp M_log_b
  have hb_lo_pos : 0 < b_lo := mul_pos hbT_t1_pos (Real.exp_pos _)
  have hb_hi_pos : 0 < b_hi := mul_pos hbT_t1_pos (Real.exp_pos _)
  have hbT_bounds : ∀ t ∈ Set.Ico t₁ (B.f x),
      b_lo ≤ sphLapseBT4 B H i (Φ (γ_w t)) ∧ sphLapseBT4 B H i (Φ (γ_w t)) ≤ b_hi := by
    intro t ht
    have hsub_ico : Set.Icc t₁ t ⊆ Set.Ico t₁ (B.f x) := fun τ hτ =>
      ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    let fb : ℝ → ℝ := fun τ => Real.log (sphLapseBT4 B H i (Φ (γ_w τ)))
    let dfb : ℝ → ℝ := fun τ =>
      (sphLapseBT4 B H i (Φ (γ_w τ)))⁻¹ *
        pderiv4 0 (fun q => sphLapseBT4 B H i (Φ q)) (γ_w τ)
    have hfb_hd : ∀ τ ∈ Set.Icc t₁ t, HasDerivAt fb (dfb τ) τ := by
      intro τ hτ
      have hw_U := (hray_mem τ (hsub_ico hτ)).1
      have hz_img : Φ (γ_w τ) ∈ Φ '' collarUnderGraphOpen4 B H i := ⟨γ_w τ, hw_U, rfl⟩
      obtain ⟨_, hbT_cd, _, _, _, _, _, _, _, _⟩ := contDiffAt_sphCurrent_fields4 hc0 B H i hz_img
      have hb_comp_d : DifferentiableAt ℝ (fun q => sphLapseBT4 B H i (Φ q)) (γ_w τ) :=
        (hbT_cd.comp (γ_w τ) (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw_U))).differentiableAt (by simp)
      have h1 := hcomp_ray_hd hb_comp_d
      have hpos := (hpt_strip τ (hsub_ico hτ)).1
      simpa [fb, dfb, div_eq_inv_mul] using h1.log hpos.ne'
    obtain ⟨hv0_c, hv1_c, hvel_le⟩ := hvel_cont_and_int t ht
    obtain ⟨hdg_i, hdg_le⟩ := hdg_seg_le t ht
    have hv01_int : IntegrableOn
        (fun τ => sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1)
        (Set.Icc t₁ t) volume :=
      (hv0_c.add hv1_c).integrableOn_Icc
    have hdom_i : IntegrableOn
        (fun τ => C_kosz * ((sphVel4 B H i (Φ (γ_w τ)) 0 +
          sphVel4 B H i (Φ (γ_w τ)) 1) + dg_ray τ)) (Set.Icc t₁ t) volume :=
      (hv01_int.add hdg_i).const_mul C_kosz
    have hpt_le : ∀ᵐ τ ∂(volume.restrict (Set.Icc t₁ t)),
        ‖dfb τ‖ ≤ C_kosz * ((sphVel4 B H i (Φ (γ_w τ)) 0 +
          sphVel4 B H i (Φ (γ_w τ)) 1) + dg_ray τ) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun τ hτ => ?_
      obtain ⟨hb_pos, hkb, _⟩ := hpt_strip τ (hsub_ico hτ)
      rw [Real.norm_eq_abs]; dsimp [dfb]; rw [abs_mul, abs_inv, abs_of_pos hb_pos]
      calc (sphLapseBT4 B H i (Φ (γ_w τ)))⁻¹ *
            |pderiv4 0 (fun q => sphLapseBT4 B H i (Φ q)) (γ_w τ)|
          ≤ (sphLapseBT4 B H i (Φ (γ_w τ)))⁻¹ *
              (C_kosz * sphLapseBT4 B H i (Φ (γ_w τ)) *
                (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1 + dg_ray τ)) :=
            mul_le_mul_of_nonneg_left hkb (inv_nonneg.mpr hb_pos.le)
        _ = C_kosz * ((sphVel4 B H i (Φ (γ_w τ)) 0 +
              sphVel4 B H i (Φ (γ_w τ)) 1) + dg_ray τ) := by
            field_simp [hb_pos.ne']
    have hdf_int : IntervalIntegrable dfb volume t₁ t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      have hdf_c : ContinuousOn dfb (Set.Icc t₁ t) := by
        intro τ hτ
        have hw_U := (hray_mem τ (hsub_ico hτ)).1
        have hz_img : Φ (γ_w τ) ∈ Φ '' collarUnderGraphOpen4 B H i := ⟨γ_w τ, hw_U, rfl⟩
        obtain ⟨_, hbT_cd, _, _, _, _, _, _, _, _⟩ := contDiffAt_sphCurrent_fields4 hc0 B H i hz_img
        have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => sphLapseBT4 B H i (Φ q)) (γ_w τ) :=
          hbT_cd.comp (γ_w τ) (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw_U))
        have hpos := (hpt_strip τ (hsub_ico hτ)).1
        exact (((hcomp_cd.continuousAt.comp (hγ_w_hd τ).continuousAt).inv₀ hpos.ne').mul
          ((contDiffAt_pderiv4_top hcomp_cd).continuousAt.comp
            (hγ_w_hd τ).continuousAt)).continuousWithinAt
      exact hdom_i.mono' (hdf_c.aestronglyMeasurable measurableSet_Icc) hpt_le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ => hfb_hd τ ⟨(Set.uIcc_of_le ht.1 ▸ hτ).1, (Set.uIcc_of_le ht.1 ▸ hτ).2⟩)
      hdf_int
    have habs_int : |fb t - fb t₁| ≤ M_log_b := by
      rw [← hftc, intervalIntegral.integral_of_le ht.1,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      calc |∫ τ in Set.Icc t₁ t, dfb τ|
          = ‖∫ τ in Set.Icc t₁ t, dfb τ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ τ in Set.Icc t₁ t,
              C_kosz * ((sphVel4 B H i (Φ (γ_w τ)) 0 +
                sphVel4 B H i (Φ (γ_w τ)) 1) + dg_ray τ) :=
            norm_integral_le_of_norm_le hdom_i hpt_le
        _ = C_kosz * ((∫ τ in Set.Icc t₁ t,
              (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1)) +
              (∫ τ in Set.Icc t₁ t, dg_ray τ)) := by
            rw [integral_const_mul, integral_add hv01_int hdg_i]
        _ ≤ C_kosz * ((δ_u + H.δ₀ / 2) + I_dg) :=
            mul_le_mul_of_nonneg_left (add_le_add hvel_le hdg_le) hCk_pos.le
        _ = M_log_b := rfl
    have hb_pos_t := (hpt_strip t ht).1
    have hlog_b := abs_le.mp habs_int
    have hexp_t : sphLapseBT4 B H i (Φ (γ_w t)) = Real.exp (fb t) :=
      (Real.exp_log hb_pos_t).symm
    have hexp_t1 : sphLapseBT4 B H i z_t1 = Real.exp (fb t₁) :=
      (Real.exp_log hbT_t1_pos).symm
    refine ⟨?_, ?_⟩
    · calc b_lo = Real.exp (fb t₁) * Real.exp (-M_log_b) := by dsimp [b_lo]; rw [hexp_t1]
        _ = Real.exp (fb t₁ + (-M_log_b)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (fb t) := Real.exp_le_exp.mpr (by linarith only [hlog_b.1])
        _ = sphLapseBT4 B H i (Φ (γ_w t)) := hexp_t.symm
    · calc sphLapseBT4 B H i (Φ (γ_w t)) = Real.exp (fb t) := hexp_t
        _ ≤ Real.exp (fb t₁ + M_log_b) := Real.exp_le_exp.mpr (by linarith only [hlog_b.2])
        _ = Real.exp (fb t₁) * Real.exp M_log_b := Real.exp_add _ _
        _ = b_hi := by dsimp [b_hi]; rw [hexp_t1]
  -- 1D FTC bound on `log (1 + (sphCovW4 (Φ (γ_w t)) A)^2)`
  have h1bhi_pos : 0 < 1 + b_hi ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg b_hi)
  have h3C_pos : 0 < 3 * C_covW := mul_pos (by norm_num) hCcovW_pos
  have hquad_alg : ∀ r : ℝ,
      |2 * r / (1 + r ^ 2)| ≤ 1 ∧
      |2 * r / (1 + r ^ 2)| * (1 + |r|) ≤ 3 ∧
      |r| ≤ 1 + r ^ 2 := by
    intro r
    have hd : 0 < 1 + r ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg r)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hd, div_le_one hd, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      nlinarith [sq_nonneg (|r| - 1), sq_abs r]
    · rw [abs_div, abs_of_pos hd, div_mul_eq_mul_div, div_le_iff₀ hd,
        abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      nlinarith [sq_nonneg (|r| - 1), sq_abs r, abs_nonneg r]
    · nlinarith [sq_nonneg (|r| - 1), sq_abs r]
  let M_log_W0 : ℝ := Real.log (1 + (sphCovW4 B H i z_t1 0) ^ 2) +
    Real.log (1 + (sphCovW4 B H i z_t1 1) ^ 2) +
    3 * C_covW * ((1 + b_hi ^ 2) * (δ_u + H.δ₀ / 2) + I_dg)
  let W_hi : ℝ := Real.exp M_log_W0
  have hW_hi_pos : 0 < W_hi := Real.exp_pos M_log_W0
  have hW_bounds : ∀ t ∈ Set.Ico t₁ (B.f x), ∀ A : Fin 2,
      |sphCovW4 B H i (Φ (γ_w t)) A| ≤ W_hi := by
    intro t ht A
    have hsub_ico : Set.Icc t₁ t ⊆ Set.Ico t₁ (B.f x) := fun τ hτ =>
      ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    let fw : ℝ → ℝ := fun τ => Real.log (1 + (sphCovW4 B H i (Φ (γ_w τ)) A) ^ 2)
    let dfw : ℝ → ℝ := fun τ =>
      (2 * sphCovW4 B H i (Φ (γ_w τ)) A / (1 + (sphCovW4 B H i (Φ (γ_w τ)) A) ^ 2)) *
        pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) (γ_w τ)
    have hcov_cd : ∀ τ ∈ Set.Icc t₁ t,
        ContDiffAt ℝ (⊤ : ℕ∞) (fun q => sphCovW4 B H i (Φ q) A) (γ_w τ) := by
      intro τ hτ
      have hw_U := (hray_mem τ (hsub_ico hτ)).1
      have hz_img : Φ (γ_w τ) ∈ Φ '' collarUnderGraphOpen4 B H i := ⟨γ_w τ, hw_U, rfl⟩
      have hz_t : Φ (γ_w τ) ∈ (collarChart4 H i).target := hV_sub hz_img
      obtain ⟨hvel_cd, _, _, _, _, _, _, _, _, _⟩ := contDiffAt_sphCurrent_fields4 hc0 B H i hz_img
      have hcw_z : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphCovW4 B H i r A) (Φ (γ_w τ)) := by
        unfold sphCovW4 sphTildeVel4
        exact ContDiffAt.sum fun D _ =>
          (contDiffAt_γ_chart H i A D hz_t).mul
            ((hvel_cd (angIdx4 D)).sub
              ((contDiffAt_bv_chart_coord H i D hz_t).mul (hvel_cd 1)))
      exact hcw_z.comp (γ_w τ) (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw_U))
    have hfw_hd : ∀ τ ∈ Set.Icc t₁ t, HasDerivAt fw (dfw τ) τ := by
      intro τ hτ
      have h1 := hcomp_ray_hd ((hcov_cd τ hτ).differentiableAt (by simp))
      have hsq : HasDerivAt (fun s => 1 + (sphCovW4 B H i (Φ (γ_w s)) A) ^ 2)
          (2 * sphCovW4 B H i (Φ (γ_w τ)) A *
            pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) (γ_w τ)) τ := by
        simpa [pow_two, two_mul, add_mul] using (h1.pow 2).const_add 1
      have hden_pos : 0 < 1 + (sphCovW4 B H i (Φ (γ_w τ)) A) ^ 2 :=
        add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
      simpa [fw, dfw, div_mul_eq_mul_div] using hsq.log hden_pos.ne'
    have hdfw_bound : ∀ τ ∈ Set.Icc t₁ t,
        |dfw τ| ≤ 3 * C_covW * ((1 + b_hi ^ 2) *
          (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1) + dg_ray τ) := by
      intro τ hτ
      have hτ_ico := hsub_ico hτ
      obtain ⟨_, _, hcw_b⟩ := hpt_strip τ hτ_ico
      obtain ⟨hb_lo_τ, hb_hi_τ⟩ := hbT_bounds τ hτ_ico
      let wA := sphCovW4 B H i (Φ (γ_w τ)) A
      obtain ⟨hw1, hw2, _⟩ := hquad_alg wA
      have hv01_nn : 0 ≤ sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1 := by
        have hw_U := (hray_mem τ hτ_ico).1
        have hp := hpos_time (γ_w τ) hw_U
        have hv0 : sphVel4 B H i (Φ (γ_w τ)) 0 = pderiv4 0 (fun r => Φ r 0) (γ_w τ) := by
          dsimp [sphVel4]; rw [hleft (γ_w τ) hw_U]
        have hv1 : sphVel4 B H i (Φ (γ_w τ)) 1 = pderiv4 0 (fun r => Φ r 1) (γ_w τ) := by
          dsimp [sphVel4]; rw [hleft (γ_w τ) hw_U]
        linarith only [hp.1, hp.2, hv0, hv1]
      have hb_sq : (sphLapseBT4 B H i (Φ (γ_w τ))) ^ 2 ≤ b_hi ^ 2 :=
        pow_le_pow_left₀ (le_trans hb_lo_pos.le hb_lo_τ) hb_hi_τ 2
      have hdg_nn := extMetricDerivSum4_nonneg g_ext B.c (γ_w τ)
      dsimp [dfw]
      rw [abs_mul]
      calc |2 * wA / (1 + wA ^ 2)| * |pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) (γ_w τ)|
          ≤ |2 * wA / (1 + wA ^ 2)| *
              (C_covW * ((1 + b_hi ^ 2) *
                (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1) +
                (1 + |wA|) * dg_ray τ)) :=
            mul_le_mul_of_nonneg_left
              ((hcw_b A).trans (mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hb_sq]) hv01_nn) le_rfl)
                hCcovW_pos.le))
              (abs_nonneg _)
        _ = C_covW * (|2 * wA / (1 + wA ^ 2)| *
              ((1 + b_hi ^ 2) *
                (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1)) +
              (|2 * wA / (1 + wA ^ 2)| * (1 + |wA|)) * dg_ray τ) := by ring
        _ ≤ C_covW * (1 * ((1 + b_hi ^ 2) *
              (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1)) +
              3 * dg_ray τ) :=
            mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_right hw1 (mul_nonneg h1bhi_pos.le hv01_nn))
                (mul_le_mul_of_nonneg_right hw2 hdg_nn))
              hCcovW_pos.le
        _ ≤ 3 * C_covW * ((1 + b_hi ^ 2) *
              (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1) + dg_ray τ) := by
            have hex : 0 ≤ 2 * C_covW * ((1 + b_hi ^ 2) *
                (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1)) :=
              mul_nonneg (mul_nonneg zero_le_two hCcovW_pos.le) (mul_nonneg h1bhi_pos.le hv01_nn)
            linarith only [hex]
    obtain ⟨hv0_c, hv1_c, hvel_le⟩ := hvel_cont_and_int t ht
    obtain ⟨hdg_i, hdg_le⟩ := hdg_seg_le t ht
    have hv01_int : IntegrableOn
        (fun τ => sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1)
        (Set.Icc t₁ t) volume :=
      (hv0_c.add hv1_c).integrableOn_Icc
    have hdom_w : IntegrableOn
        (fun τ => 3 * C_covW * ((1 + b_hi ^ 2) *
          (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1) + dg_ray τ))
        (Set.Icc t₁ t) volume :=
      ((hv01_int.const_mul (1 + b_hi ^ 2)).add hdg_i).const_mul (3 * C_covW)
    have hdfw_c : ContinuousOn dfw (Set.Icc t₁ t) := by
      intro τ hτ
      have hcd := hcov_cd τ hτ
      have hc1 : ContinuousAt (fun s => sphCovW4 B H i (Φ (γ_w s)) A) τ :=
        hcd.continuousAt.comp (hγ_w_hd τ).continuousAt
      have hc2 : ContinuousAt (fun s => pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) (γ_w s)) τ :=
        (contDiffAt_pderiv4_top hcd).continuousAt.comp (hγ_w_hd τ).continuousAt
      have hden_c : ContinuousAt (fun s => 1 + (sphCovW4 B H i (Φ (γ_w s)) A) ^ 2) τ :=
        continuousAt_const.add (hc1.pow 2)
      have hden_ne : 1 + (sphCovW4 B H i (Φ (γ_w τ)) A) ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
      exact (((hc1.const_mul 2).div hden_c hden_ne).mul hc2).continuousWithinAt
    have hdfw_int : IntervalIntegrable dfw volume t₁ t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      refine hdom_w.mono' (hdfw_c.aestronglyMeasurable measurableSet_Icc) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun τ hτ => by
        rw [Real.norm_eq_abs]; exact hdfw_bound τ hτ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ => hfw_hd τ ⟨(Set.uIcc_of_le ht.1 ▸ hτ).1, (Set.uIcc_of_le ht.1 ▸ hτ).2⟩)
      hdfw_int
    have hfw_diff : fw t - fw t₁ ≤
        3 * C_covW * ((1 + b_hi ^ 2) * (δ_u + H.δ₀ / 2) + I_dg) := by
      have hle_abs : fw t - fw t₁ ≤ |fw t - fw t₁| := le_abs_self _
      refine hle_abs.trans ?_
      rw [← hftc, intervalIntegral.integral_of_le ht.1,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← Real.norm_eq_abs]
      calc ‖∫ τ in Set.Icc t₁ t, dfw τ‖
          ≤ ∫ τ in Set.Icc t₁ t,
              3 * C_covW * ((1 + b_hi ^ 2) *
                (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1) + dg_ray τ) := by
            refine norm_integral_le_of_norm_le hdom_w ?_
            rw [ae_restrict_iff' measurableSet_Icc]
            exact Eventually.of_forall fun τ hτ => by
              rw [Real.norm_eq_abs]; exact hdfw_bound τ hτ
        _ = 3 * C_covW * ((1 + b_hi ^ 2) *
              (∫ τ in Set.Icc t₁ t,
                (sphVel4 B H i (Φ (γ_w τ)) 0 + sphVel4 B H i (Φ (γ_w τ)) 1)) +
              (∫ τ in Set.Icc t₁ t, dg_ray τ)) := by
            rw [integral_const_mul,
              integral_add (hv01_int.const_mul (1 + b_hi ^ 2)) hdg_i,
              integral_const_mul]
        _ ≤ 3 * C_covW * ((1 + b_hi ^ 2) * (δ_u + H.δ₀ / 2) + I_dg) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hvel_le h1bhi_pos.le) hdg_le)
              h3C_pos.le
    have hfw_le : fw t ≤ M_log_W0 := by
      have hl0 : 0 ≤ Real.log (1 + (sphCovW4 B H i z_t1 0) ^ 2) :=
        Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
      have hl1 : 0 ≤ Real.log (1 + (sphCovW4 B H i z_t1 1) ^ 2) :=
        Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
      have hdiff' : fw t ≤ fw t₁ +
          3 * C_covW * ((1 + b_hi ^ 2) * (δ_u + H.δ₀ / 2) + I_dg) :=
        sub_le_iff_le_add'.mp hfw_diff
      refine hdiff'.trans ?_
      dsimp [M_log_W0, fw]
      change Real.log (1 + (sphCovW4 B H i z_t1 A) ^ 2) + _ ≤ _
      fin_cases A
      · dsimp only; exact add_le_add (le_add_of_nonneg_right hl1) le_rfl
      · dsimp only; exact add_le_add (le_add_of_nonneg_left hl0) le_rfl
    have hexp_le : 1 + (sphCovW4 B H i (Φ (γ_w t)) A) ^ 2 ≤ W_hi := by
      have h1 : Real.exp (fw t) ≤ Real.exp M_log_W0 := Real.exp_le_exp.mpr hfw_le
      rwa [Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))] at h1
    exact (hquad_alg (sphCovW4 B H i (Φ (γ_w t)) A)).2.2.trans hexp_le
  -- Uniform velocity bounds and uniform `k_bound : ℕ`
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hc0_pos hc0_le
  let Q_hi : ℝ := 2 * c_γ⁻¹ * (W_hi / b_lo) ^ 2
  have hQ_hi_nn : 0 ≤ Q_hi :=
    mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hcγ_pos.le)) (sq_nonneg _)
  let v0_hi : ℝ := (C_g00 + b_hi ^ 2 * Q_hi) / (2 * b_lo)
  let v1_lo : ℝ := b_lo / (2 * C_H)
  let v1_hi : ℝ := b_hi / (2 * c_0)
  let vy_hi : ℝ := Real.sqrt (c_γ⁻¹ * b_hi ^ 2 * Q_hi + 1) + C_H * v1_hi
  have hv1_lo_pos : 0 < v1_lo := div_pos hb_lo_pos (mul_pos zero_lt_two hCH_pos)
  have hz_t1_neg : z_t1 1 < 0 := (hray_mem t₁ ht1_mem).2.2.1.2
  have hv_init_pos : 0 < -z_t1 1 := neg_pos.mpr hz_t1_neg
  let B_big : ℝ := max (max (max b_hi b_lo⁻¹) (max v0_hi v1_hi))
    (max (max vy_hi v1_lo⁻¹) (-z_t1 1)⁻¹)
  obtain ⟨k_bound, hk_gt⟩ := exists_nat_gt B_big
  have hB_le_k : B_big ≤ (k_bound : ℝ) + 1 := by linarith only [hk_gt]
  have hk1_pos : 0 < (k_bound : ℝ) + 1 := Nat.cast_add_one_pos k_bound
  have hv1_bounds_at : ∀ τ ∈ Set.Ico t₁ (B.f x),
      v1_lo ≤ sphVel4 B H i (Φ (γ_w τ)) 1 ∧ sphVel4 B H i (Φ (γ_w τ)) 1 ≤ v1_hi := by
    intro τ hτ_mem
    obtain ⟨hw_U, hu_z, hv_z, _, hang_z⟩ := hray_mem τ hτ_mem
    have hu4 : (Φ (γ_w τ)) 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
      ⟨by linarith only [hu_z.1, hδ_u], by linarith only [hu_z.2, hδ_u]⟩
    obtain ⟨_, hΩ_lo, hΩ_hi, hγ_b, _, _⟩ := hstrip (Φ (γ_w τ)) hu4 hv_z hang_z
    obtain ⟨hbT_pos, _, _, _, _, _⟩ := hobs_all (γ_w τ) hw_U hΩ_lo hΩ_hi hγ_b
    obtain ⟨hb_lo_τ, hb_hi_τ⟩ := hbT_bounds τ hτ_mem
    have hΩ_pos : 0 < Ω_chart H i (Φ (γ_w τ)) := lt_of_lt_of_le hc0_pos hΩ_lo
    have hv1_eq : sphVel4 B H i (Φ (γ_w τ)) 1 =
        sphLapseBT4 B H i (Φ (γ_w τ)) / (2 * Ω_chart H i (Φ (γ_w τ))) := by
      unfold sphLapseBT4
      have hΩ_ne : Ω_chart H i (Φ (γ_w τ)) ≠ 0 := hΩ_pos.ne'
      field_simp [hΩ_ne]
    rw [hv1_eq]
    exact ⟨div_le_div₀ hbT_pos.le hb_lo_τ (mul_pos zero_lt_two hΩ_pos) (by linarith only [hΩ_hi]),
      div_le_div₀ hb_hi_pos.le hb_hi_τ (mul_pos zero_lt_two hc0_pos) (by linarith only [hΩ_lo])⟩
  refine ⟨τ_ray, k_bound, hτ_pos, ht₁_gt_ε0, ?_⟩
  intro s ⟨hs_pos, hs_le⟩
  let t := B.f x - s
  have ht_mem : t ∈ Set.Ico t₁ (B.f x) := ⟨by dsimp [t, t₁]; linarith only [hs_le],
    by dsimp [t]; linarith only [hs_pos]⟩
  obtain ⟨hw_U, hu_z, hv_z, hy_z, hang_z⟩ := hray_mem t ht_mem
  have hu4 : (Φ (γ_w t)) 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
    ⟨by linarith only [hu_z.1, hδ_u], by linarith only [hu_z.2, hδ_u]⟩
  obtain ⟨_, hΩ_lo, hΩ_hi, hγ_b, hbv_b, _⟩ := hstrip (Φ (γ_w t)) hu4 hv_z hang_z
  obtain ⟨hbT_pos, hq_nn, _, hg00_hi, htv_q, _⟩ := hobs_all (γ_w t) hw_U hΩ_lo hΩ_hi hγ_b
  obtain ⟨hb_lo_t, hb_hi_t⟩ := hbT_bounds t ht_mem
  have hZ_b : ∀ A : Fin 2, |sphBoostZ4 B H i (Φ (γ_w t)) A| ≤ W_hi / b_lo := by
    intro A
    unfold sphBoostZ4
    rw [abs_div, abs_of_pos hbT_pos]
    exact div_le_div₀ hW_hi_pos.le (hW_bounds t ht_mem A) hb_lo_pos hb_lo_t
  have hγ_sym : (γ_mat2 H i (Φ (γ_w t))).IsSymm := by
    ext E D; simp [γ_mat2, Matrix.transpose_apply, γ_chart_symm H i _ D E]
  obtain ⟨_, _, _, _, _, _, _, _, _, hmat_quad⟩ :=
    mat2Inv_properties hγ_sym hcγ_pos hcγ_le hγ_b
  have hq_le : sphBoostQ4 B H i (Φ (γ_w t)) ≤ Q_hi := by
    have h1 := (hmat_quad (sphBoostZ4 B H i (Φ (γ_w t)))).2.2.2.1
    have hZ0 : (sphBoostZ4 B H i (Φ (γ_w t)) 0) ^ 2 ≤ (W_hi / b_lo) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_b 0) 2
    have hZ1 : (sphBoostZ4 B H i (Φ (γ_w t)) 1) ^ 2 ≤ (W_hi / b_lo) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_b 1) 2
    unfold sphBoostQ4
    calc _ ≤ c_γ⁻¹ * ((sphBoostZ4 B H i (Φ (γ_w t)) 0) ^ 2 +
            (sphBoostZ4 B H i (Φ (γ_w t)) 1) ^ 2) := h1
      _ ≤ c_γ⁻¹ * ((W_hi / b_lo) ^ 2 + (W_hi / b_lo) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hZ0 hZ1) (inv_nonneg.mpr hcγ_pos.le)
      _ = Q_hi := by dsimp [Q_hi]; ring
  have hv0_le : sphVel4 B H i (Φ (γ_w t)) 0 ≤ v0_hi := by
    have h1 : 2 * b_lo * sphVel4 B H i (Φ (γ_w t)) 0 ≤ C_g00 + b_hi ^ 2 * Q_hi := by
      have hv0_pos : 0 < sphVel4 B H i (Φ (γ_w t)) 0 := by
        dsimp [sphVel4]; rw [hleft (γ_w t) hw_U]; exact (hpos_time (γ_w t) hw_U).1
      have hm1 : 2 * b_lo * sphVel4 B H i (Φ (γ_w t)) 0 ≤
          2 * sphLapseBT4 B H i (Φ (γ_w t)) * sphVel4 B H i (Φ (γ_w t)) 0 :=
        mul_le_mul_of_nonneg_right (by linarith only [hb_lo_t]) hv0_pos.le
      have hm2 : (sphLapseBT4 B H i (Φ (γ_w t))) ^ 2 * sphBoostQ4 B H i (Φ (γ_w t)) ≤
          b_hi ^ 2 * Q_hi :=
        mul_le_mul (pow_le_pow_left₀ hbT_pos.le hb_hi_t 2) hq_le hq_nn (sq_nonneg b_hi)
      linarith only [hg00_hi, hm1, hm2]
    dsimp [v0_hi]
    rw [le_div_iff₀ (mul_pos zero_lt_two hb_lo_pos)]
    linarith only [h1]
  have hv1_bounds : v1_lo ≤ sphVel4 B H i (Φ (γ_w t)) 1 ∧
      sphVel4 B H i (Φ (γ_w t)) 1 ≤ v1_hi := hv1_bounds_at t ht_mem
  have hvy_bounds : ∀ A : Fin 2, |sphVel4 B H i (Φ (γ_w t)) (angIdx4 A)| ≤ vy_hi := by
    intro A
    have htv_le : |sphTildeVel4 B H i (Φ (γ_w t)) A| ≤
        Real.sqrt (c_γ⁻¹ * b_hi ^ 2 * Q_hi + 1) := by
      have hsq : (sphTildeVel4 B H i (Φ (γ_w t)) A) ^ 2 ≤ c_γ⁻¹ * b_hi ^ 2 * Q_hi + 1 := by
        have hle_sum : (sphTildeVel4 B H i (Φ (γ_w t)) A) ^ 2 ≤
            (sphTildeVel4 B H i (Φ (γ_w t)) 0) ^ 2 +
              (sphTildeVel4 B H i (Φ (γ_w t)) 1) ^ 2 := by
          fin_cases A <;> simp [sq_nonneg]
        have hm : c_γ⁻¹ * (sphLapseBT4 B H i (Φ (γ_w t))) ^ 2 *
            sphBoostQ4 B H i (Φ (γ_w t)) ≤ c_γ⁻¹ * b_hi ^ 2 * Q_hi :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hbT_pos.le hb_hi_t 2) (inv_nonneg.mpr hcγ_pos.le))
            hq_le hq_nn (mul_nonneg (inv_nonneg.mpr hcγ_pos.le) (sq_nonneg b_hi))
        linarith only [hle_sum, htv_q, hm]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hdecomp : sphVel4 B H i (Φ (γ_w t)) (angIdx4 A) =
        sphTildeVel4 B H i (Φ (γ_w t)) A +
          bv_chart H i (Φ (γ_w t)) A * sphVel4 B H i (Φ (γ_w t)) 1 := by
      dsimp [sphTildeVel4]; ring
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (le_trans hv1_lo_pos.le hv1_bounds.1)]
    have hbm : |bv_chart H i (Φ (γ_w t)) A| * sphVel4 B H i (Φ (γ_w t)) 1 ≤ C_H * v1_hi :=
      mul_le_mul (hbv_b A).1 hv1_bounds.2 (le_trans hv1_lo_pos.le hv1_bounds.1) hCH_pos.le
    dsimp [vy_hi]; linarith only [htv_le, hbm]
  have hblo_ge : (((k_bound : ℝ) + 1)⁻¹) ≤ b_lo := by
    rw [inv_le_comm₀ hk1_pos hb_lo_pos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      hB_le_k
  have hbhi_le : b_hi ≤ (k_bound : ℝ) + 1 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hB_le_k
  have hv0_k : v0_hi ≤ (k_bound : ℝ) + 1 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hB_le_k
  have hv1_hi_k : v1_hi ≤ (k_bound : ℝ) + 1 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hB_le_k
  have hvy_k : vy_hi ≤ (k_bound : ℝ) + 1 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hB_le_k
  have hv1_lo_k : (((k_bound : ℝ) + 1)⁻¹) ≤ v1_lo := by
    rw [inv_le_comm₀ hk1_pos hv1_lo_pos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      hB_le_k
  -- Two-sided `v`-rate via MVT along `[t, B.f x - s / (n + 2)]` and `v → 0`
  have hv_rate : -(((k_bound : ℝ) + 1) * s) ≤ (Φ (γ_w t)) 1 ∧
      (Φ (γ_w t)) 1 ≤ -((((k_bound : ℝ) + 1)⁻¹) * s) := by
    let t_seq : ℕ → ℝ := fun n => B.f x - s / ((n : ℝ) + 2)
    have hdiv_tend : Tendsto (fun n : ℕ => s / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_seq_tend : Tendsto t_seq atTop (nhds (B.f x)) := by
      simpa [t_seq] using (tendsto_const_nhds (x := B.f x)).sub hdiv_tend
    have ht_seq_bounds : ∀ n : ℕ, t < t_seq n ∧ t_seq n < B.f x := by
      intro n
      have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hden_gt : (1 : ℝ) < (n : ℝ) + 2 := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith only [hn_nn]
      have hq_pos : 0 < s / ((n : ℝ) + 2) := div_pos hs_pos hden_pos
      have hq_lt : s / ((n : ℝ) + 2) < s := div_lt_self hs_pos hden_gt
      exact ⟨by dsimp [t, t_seq]; linarith only [hq_lt],
        by dsimp [t_seq]; linarith only [hq_pos]⟩
    have ht_seq_nhdsW : Tendsto t_seq atTop (nhdsWithin (B.f x) (Set.Iio (B.f x))) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_seq_tend,
        Eventually.of_forall fun n => (ht_seq_bounds n).2⟩
    have hv_seq_tend : Tendsto (fun n : ℕ => (Φ (γ_w (t_seq n))) 1) atTop (nhds 0) := by
      have heq : (fun n : ℕ => (Φ (γ_w (t_seq n))) 1) =
          fun n : ℕ => H.v_coord (γ_exit (t_seq n)) := by
        ext n
        exact hΦ1_eq_v (t_seq n)
          ⟨le_trans ht_mem.1 (ht_seq_bounds n).1.le, (ht_seq_bounds n).2⟩
      rw [heq]
      exact hv_tend.comp ht_seq_nhdsW
    have hdiff_tend : Tendsto (fun n : ℕ => (Φ (γ_w (t_seq n))) 1 - (Φ (γ_w t)) 1)
        atTop (nhds (0 - (Φ (γ_w t)) 1)) :=
      hv_seq_tend.sub tendsto_const_nhds
    have hstep_tend : Tendsto (fun n : ℕ => t_seq n - t) atTop (nhds s) := by
      have heq_s : (fun n : ℕ => t_seq n - t) = fun n : ℕ => s - s / ((n : ℝ) + 2) := by
        ext n; dsimp [t_seq, t]; ring
      rw [heq_s]
      simpa using (tendsto_const_nhds (x := s)).sub hdiv_tend
    have hmvt_n : ∀ n : ℕ,
        (((k_bound : ℝ) + 1)⁻¹) * (t_seq n - t) ≤ (Φ (γ_w (t_seq n))) 1 - (Φ (γ_w t)) 1 ∧
        (Φ (γ_w (t_seq n))) 1 - (Φ (γ_w t)) 1 ≤ ((k_bound : ℝ) + 1) * (t_seq n - t) := by
      intro n
      have hlt_n := (ht_seq_bounds n).1
      have hsub_n : Set.Icc t (t_seq n) ⊆ Set.Ico t₁ (B.f x) := fun τ hτ =>
        ⟨le_trans ht_mem.1 hτ.1, lt_of_le_of_lt hτ.2 (ht_seq_bounds n).2⟩
      have hcont_n : ContinuousOn (fun τ => (Φ (γ_w τ)) 1) (Set.Icc t (t_seq n)) :=
        fun τ hτ => (hhd1_ray τ (hsub_n hτ)).continuousAt.continuousWithinAt
      have hderiv_n : ∀ τ ∈ Set.Ioo t (t_seq n),
          HasDerivAt (fun r => (Φ (γ_w r)) 1) (sphVel4 B H i (Φ (γ_w τ)) 1) τ :=
        fun τ hτ => hhd1_ray τ (hsub_n ⟨hτ.1.le, hτ.2.le⟩)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun τ => (Φ (γ_w τ)) 1)
        (fun τ => sphVel4 B H i (Φ (γ_w τ)) 1) hlt_n hcont_n hderiv_n
      have hc_b := hv1_bounds_at c (hsub_n ⟨hc_mem.1.le, hc_mem.2.le⟩)
      have hdt_pos : 0 < t_seq n - t := sub_pos.mpr hlt_n
      have hlo_c : (((k_bound : ℝ) + 1)⁻¹) ≤
          ((Φ (γ_w (t_seq n))) 1 - (Φ (γ_w t)) 1) / (t_seq n - t) := by
        rw [← hc_eq]; exact hv1_lo_k.trans hc_b.1
      have hhi_c : ((Φ (γ_w (t_seq n))) 1 - (Φ (γ_w t)) 1) / (t_seq n - t) ≤
          (k_bound : ℝ) + 1 := by
        rw [← hc_eq]; exact hc_b.2.trans hv1_hi_k
      exact ⟨(le_div_iff₀ hdt_pos).mp hlo_c, (div_le_iff₀ hdt_pos).mp hhi_c⟩
    have hlo_lim : (((k_bound : ℝ) + 1)⁻¹) * s ≤ 0 - (Φ (γ_w t)) 1 :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hstep_tend) hdiff_tend
        (Eventually.of_forall fun n => (hmvt_n n).1)
    have hhi_lim : 0 - (Φ (γ_w t)) 1 ≤ ((k_bound : ℝ) + 1) * s :=
      le_of_tendsto_of_tendsto hdiff_tend (tendsto_const_nhds.mul hstep_tend)
        (Eventually.of_forall fun n => (hmvt_n n).2)
    exact ⟨by linarith only [hhi_lim], by linarith only [hlo_lim]⟩
  exact ⟨hw_U, hu_z, hv_z, hy_z, ⟨hblo_ge.trans hb_lo_t, hb_hi_t.trans hbhi_le⟩,
    hv0_le.trans hv0_k, hv1_lo_k.trans hv1_bounds.1, hv1_bounds.2.trans hv1_hi_k,
    (hvy_bounds 0).trans hvy_k, (hvy_bounds 1).trans hvy_k, hv_rate.1, hv_rate.2⟩

/-! ### 3. Countable Compact Tube Pigeonhole & Bottom-Anchored Connected Collar Domain -/

open scoped Classical in
/-- Extending a `ContinuousOn f U` function by `0` outside an open set `U` is Borel measurable. -/
lemma measurable_indicator_of_continuousOn_open4
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  refine measurable_of_isOpen fun O hO => ?_
  have hopen_part : IsOpen (U ∩ f ⁻¹' O) := hf.isOpen_inter_preimage hU hO
  have hpre : U.indicator f ⁻¹' O = (U ∩ f ⁻¹' O) ∪ (if (0 : ℝ) ∈ O then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U <;> by_cases h0 : (0 : ℝ) ∈ O <;> simp [Set.indicator, hx, h0]
  rw [hpre]
  refine hopen_part.measurableSet.union ?_
  by_cases h0 : (0 : ℝ) ∈ O
  · simp only [h0, ↓reduceIte]; exact hU.measurableSet.compl
  · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty

lemma splitSliceVEquiv4_symm_eq_mkNullVec4_local (V : ℝ) (x : ℝ × (ℝ × ℝ)) :
    splitSliceVEquiv4.symm (V, x) = mkNullVec4 x.1 V x.2 := by
  ext i
  obtain ⟨h0, h1, h2, h3⟩ := splitSliceVEquiv4_symm_apply V x.1 x.2.1 x.2.2
  obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply x.1 V x.2
  fin_cases i
  · exact h0.trans m0.symm
  · exact h1.trans m1.symm
  · exact h2.trans m2.symm
  · exact h3.trans m3.symm

lemma continuous_splitSliceVEquiv4_symm_local : Continuous splitSliceVEquiv4.symm :=
  (continuous_mkNullVec4.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).congr fun q =>
    (splitSliceVEquiv4_symm_eq_mkNullVec4_local q.1 q.2).symm

/-- `Vec4` Tonelli slicing identity across `v ∈ (v_top, -ε)` via `splitSliceVEquiv4`. -/
lemma slab_tonelli_splitSliceVEquiv4_local
    {W_img : Set Vec4} (hW_open : IsOpen W_img)
    (v_top ε : ℝ) {F_z : Vec4 → ℝ≥0∞} (hFz_m : Measurable F_z) :
    (∫⁻ z in {z ∈ W_img | z 1 ∈ Set.Ioo v_top (-ε)}, F_z z) =
    ∫⁻ v in Set.Ioo v_top (-ε),
      ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ W_img},
        F_z (mkNullVec4 x.1 v x.2) := by
  let S_slab : Set Vec4 := {z ∈ W_img | z 1 ∈ Set.Ioo v_top (-ε)}
  have hS_open : IsOpen S_slab :=
    hW_open.inter (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous)
  let T_slab : Set (ℝ × (ℝ × (ℝ × ℝ))) := splitSliceVEquiv4.symm ⁻¹' S_slab
  have hT_open : IsOpen T_slab := hS_open.preimage continuous_splitSliceVEquiv4_symm_local
  have hmp_symm : MeasurePreserving splitSliceVEquiv4.symm volume volume :=
    measurePreserving_splitSliceVEquiv4.symm
  have himg_T : splitSliceVEquiv4.symm '' T_slab = S_slab :=
    Set.image_preimage_eq S_slab splitSliceVEquiv4.symm.surjective
  change (∫⁻ z in S_slab, F_z z) = _
  rw [← himg_T,
    ← hmp_symm.setLIntegral_comp_emb splitSliceVEquiv4.symm.measurableEmbedding F_z T_slab,
    ← lintegral_indicator hT_open.measurableSet]
  have hT_m : Measurable (T_slab.indicator (fun r => F_z (splitSliceVEquiv4.symm r))) :=
    (hFz_m.comp splitSliceVEquiv4.symm.measurable).indicator hT_open.measurableSet
  have hprod :
      (∫⁻ q : ℝ × (ℝ × (ℝ × ℝ)), T_slab.indicator (fun r => F_z (splitSliceVEquiv4.symm r)) q) =
      ∫⁻ v : ℝ, ∫⁻ x : ℝ × (ℝ × ℝ),
        T_slab.indicator (fun r => F_z (splitSliceVEquiv4.symm r)) (v, x) := by
    change (∫⁻ q, _ ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × (ℝ × ℝ))))) = _
    exact lintegral_prod _ hT_m.aemeasurable
  rw [hprod]
  symm
  let g_V : ℝ → ℝ≥0∞ := fun v =>
    ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ W_img}, F_z (mkNullVec4 x.1 v x.2)
  change (∫⁻ v in Set.Ioo v_top (-ε), g_V v) = _
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun v => ?_
  dsimp only [g_V]
  let O_v : Set (ℝ × (ℝ × ℝ)) := {x | mkNullVec4 x.1 v x.2 ∈ W_img}
  have hOv_open : IsOpen O_v :=
    hW_open.preimage (continuous_mkNullVec4.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  by_cases hv : v ∈ Set.Ioo v_top (-ε)
  · rw [Set.indicator_of_mem hv, ← lintegral_indicator hOv_open.measurableSet]
    refine lintegral_congr fun x => ?_
    have hiff : (v, x) ∈ T_slab ↔ x ∈ O_v := by
      change splitSliceVEquiv4.symm (v, x) ∈ S_slab ↔ x ∈ O_v
      rw [splitSliceVEquiv4_symm_eq_mkNullVec4_local]
      constructor
      · exact fun h => h.1
      · intro hx
        have hm1 : (mkNullVec4 x.1 v x.2).ofLp 1 = v := (mkNullVec4_apply x.1 v x.2).2.1
        exact ⟨hx, hm1.symm ▸ hv⟩
    by_cases hx : x ∈ O_v
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mpr hx),
        splitSliceVEquiv4_symm_eq_mkNullVec4_local]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hiff.mp h))]
  · rw [Set.indicator_of_notMem hv]
    have h0 : ∀ x : ℝ × (ℝ × ℝ),
        T_slab.indicator (fun r => F_z (splitSliceVEquiv4.symm r)) (v, x) = 0 := by
      intro x
      have hnot : (v, x) ∉ T_slab := by
        intro hm
        change splitSliceVEquiv4.symm (v, x) ∈ S_slab at hm
        rw [splitSliceVEquiv4_symm_eq_mkNullVec4_local] at hm
        have hm2 : (mkNullVec4 x.1 v x.2) 1 ∈ Set.Ioo v_top (-ε) := hm.2
        rw [(mkNullVec4_apply x.1 v x.2).2.1] at hm2
        exact hv hm2
      exact Set.indicator_of_notMem hnot _
    simp [h0]

set_option maxHeartbeats 800000 in
open scoped Classical in
/-- If `volume (opticalHorizonExitSet4 B H) ≠ 0`, countable rational tube pigeonhole plus a
bottom-anchored connected collar neighborhood `U_i_conn ⊆ collarUnderGraphOpen4 B H i` yields a
compact positive-measure base `E₃ ⊆ Vec3`, a smooth cutoff `χ_ug`, single-pass integrability of
`∂_0 Φ^0` on `U_i_conn`, and compact slice support inside `O_v_conn` for every slice
`v ∈ (-(3 * H.δ₀ / 8), 0)`. -/
lemma exists_compact_localized_tube_and_conn_domain4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2)
    (hpos_exit : volume (opticalHorizonExitSet4 B H) ≠ 0) :
    ∃ (i : Fin H.k_charts) (u_0 δ_u : ℝ) (θ_0 : ℝ × ℝ) (δ_y τ_small : ℝ) (k_bound : ℕ)
      (x_c : Vec3) (r_sub C_χy : ℝ) (E₃ : Set Vec3) (χ_ug : Vec4 → ℝ) (U_i_conn : Set Vec4),
      let K_k : ℝ := (k_bound : ℝ) + 1
      let c_k : ℝ := K_k⁻¹
      let Φ := collarTransitionPhi4 B H i
      0 < δ_u ∧ 0 < δ_y ∧ 0 < τ_small ∧ K_k * τ_small ≤ 3 * H.δ₀ / 8 ∧
      0 < r_sub ∧ 0 ≤ C_χy ∧
      Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ Set.Ioo H.u_min H.u_f ∧
      Metric.closedBall (prodToVec2 θ_0) (8 * δ_y) ⊆ (H.e_chart i).target ∧
      IsCompact E₃ ∧ 0 < volume E₃ ∧ E₃ ⊆ Metric.closedBall x_c (r_sub / 3) ∧
      Metric.closedBall x_c r_sub ⊆ Metric.ball (0 : Vec3) B.r ∧
      IsOpen U_i_conn ∧ U_i_conn ⊆ collarUnderGraphOpen4 B H i ∧ IsOpen (Φ '' U_i_conn) ∧
      ContDiff ℝ (⊤ : ℕ∞) χ_ug ∧
      (∀ w : Vec4, 0 ≤ χ_ug w ∧ χ_ug w ≤ 1) ∧
      (∀ w ∈ U_i_conn, (∑ μ : Fin 4, |pderiv4 μ χ_ug w|) ≤ C_χy) ∧
      (∀ x ∈ E₃, ∀ s_d ∈ Set.Ioc (0 : ℝ) τ_small,
        let w := joinTimeSpatial4 (B.f x - s_d) x
        let z := Φ w
        w ∈ collarUnderGraphOpen4 B H i ∧
        (s_d ≤ 3 * τ_small / 8 → w ∈ U_i_conn ∧ χ_ug w = 1) ∧
        z 0 ∈ Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ∧
        z 1 ∈ Set.Ico (-(3 * H.δ₀ / 8)) 0 ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 (δ_y / 2) ∧
        sphLapseBT4 B H i z ∈ Set.Icc c_k K_k ∧
        sphVel4 B H i z 0 ≤ K_k ∧
        sphVel4 B H i z 1 ∈ Set.Icc c_k K_k ∧
        |sphVel4 B H i z 2| ≤ K_k ∧
        |sphVel4 B H i z 3| ≤ K_k ∧
        -(K_k * s_d) ≤ z 1 ∧ z 1 ≤ -(c_k * s_d)) ∧
      IntegrableOn (fun w => pderiv4 0 (fun r => Φ r 0) w) U_i_conn volume ∧
      (∀ (bT_lo bT_hi : ℝ) (v : ℝ),
        v ∈ Set.Ioo (-(3 * H.δ₀ / 8)) 0 →
        let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y bT_lo bT_hi
        let O_v := {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn}
        (∀ w ∈ U_i_conn, (Φ w) 1 = v → Wb (Φ w) ≠ 0 →
          (Φ w) 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
          ((Φ w) 2, (Φ w) 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y)) →
        ∃ K_supp : Set (ℝ × (ℝ × ℝ)),
          IsCompact K_supp ∧ K_supp ⊆ O_v ∧
          ∀ x ∈ O_v, x ∉ K_supp → Wb (mkNullVec4 x.1 v x.2) = 0) := by
  have hc0 : IsProperC0Extension4 g g_ext ι := h_ext.toProperC0
  -- 1. Restrict to `L¹`-good vertical rays
  have hae_l1 := ae_spatial_ray_extMetricDerivSum_integrable hs h_ext B
  let N_bad : Set Vec3 := {x ∈ Metric.ball (0 : Vec3) B.r |
    ¬ IntegrableOn (fun t : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 t x))
        (Set.Ioo (-B.ε₀) (B.f x)) volume}
  have hN_zero : volume N_bad = 0 := by
    rw [MeasureTheory.ae_iff] at hae_l1
    refine MeasureTheory.measure_mono_null ?_ hae_l1
    intro x hx himp
    exact hx.2 (himp hx.1)
  let E_good : Set Vec3 := {x ∈ opticalHorizonExitSet4 B H |
    IntegrableOn (fun t : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 t x))
      (Set.Ioo (-B.ε₀) (B.f x)) volume}
  have hEgood_pos : 0 < volume E_good := by
    have hsub : opticalHorizonExitSet4 B H ⊆ E_good ∪ N_bad := by
      intro x hx
      by_cases hl1 : IntegrableOn
          (fun t : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 t x))
          (Set.Ioo (-B.ε₀) (B.f x)) volume
      · exact Or.inl ⟨hx, hl1⟩
      · exact Or.inr ⟨hx.1, hl1⟩
    have hle : volume (opticalHorizonExitSet4 B H) ≤ volume E_good + volume N_bad :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hN_zero, add_zero] at hle
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos_exit) hle
  -- 2. Countable family of compact parameterized exit tubes
  let TubeParam := Fin H.k_charts × ℚ × ℚ × ℚ × ℚ × (ℚ × ℚ) × ℚ × ℚ × ℕ
  have : Countable TubeParam := inferInstance
  let validParam : TubeParam → Prop := fun p =>
    match p with
    | (i, q_r, q_gap, q_u0, q_δu, (q_y0, q_y1), q_δy, q_τ, k_bound) =>
      0 < (q_r : ℝ) ∧ (q_r : ℝ) < B.r ∧ 0 < (q_gap : ℝ) ∧
      0 < (q_δu : ℝ) ∧ 0 < (q_δy : ℝ) ∧ 0 < (q_τ : ℝ) ∧
      ((k_bound : ℝ) + 1) * (q_τ : ℝ) ≤ 3 * H.δ₀ / 8 ∧
      Set.Icc ((q_u0 : ℝ) - 4 * (q_δu : ℝ)) ((q_u0 : ℝ) + 4 * (q_δu : ℝ)) ⊆
        Set.Ioo H.u_min H.u_f ∧
      Metric.closedBall (prodToVec2 ((q_y0 : ℝ), (q_y1 : ℝ))) (8 * (q_δy : ℝ)) ⊆
        (H.e_chart i).target
  let TubeSlice : TubeParam → ℝ → Set Vec3 := fun p s_d =>
    match p with
    | (i, q_r, q_gap, q_u0, q_δu, (q_y0, q_y1), q_δy, q_τ, k_bound) =>
      let r_ball : ℝ := q_r
      let ε_gap : ℝ := q_gap
      let u_0 : ℝ := q_u0
      let δ_u : ℝ := q_δu
      let θ_0 : ℝ × ℝ := (q_y0, q_y1)
      let δ_y : ℝ := q_δy
      let τ_small : ℝ := q_τ
      let K_k : ℝ := (k_bound : ℝ) + 1
      let c_k : ℝ := K_k⁻¹
      let Φ := collarTransitionPhi4 B H i
      let Base : Set Vec3 :=
        {x ∈ Metric.closedBall (0 : Vec3) r_ball | -B.ε₀ + ε_gap ≤ B.f x - τ_small}
      let K_s : Set Vec4 := splitSliceVEquiv4.symm ''
        (Set.Icc (-(K_k * s_d)) (-(c_k * s_d)) ×ˢ
          (Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ×ˢ Metric.closedBall θ_0 (δ_y / 2)))
      let L_s : Set M_ext := ι '' ((collarChart4 H i).symm '' K_s)
      {x ∈ Base |
        let w := joinTimeSpatial4 (B.f x - s_d) x
        B.c.symm w ∈ L_s ∧
        sphLapseBT4 B H i (Φ w) ∈ Set.Icc c_k K_k ∧
        sphVel4 B H i (Φ w) 0 ≤ K_k ∧
        sphVel4 B H i (Φ w) 1 ∈ Set.Icc c_k K_k ∧
        |sphVel4 B H i (Φ w) 2| ≤ K_k ∧
        |sphVel4 B H i (Φ w) 3| ≤ K_k}
  let TubeSet : TubeParam → Set Vec3 := fun p =>
    if validParam p then
      match p with
      | (_, q_r, q_gap, _, _, _, _, q_τ, _) =>
        {x ∈ Metric.closedBall (0 : Vec3) (q_r : ℝ) |
          -B.ε₀ + (q_gap : ℝ) ≤ B.f x - (q_τ : ℝ)} ∩
        ⋂ (s_d : Set.Ioc (0 : ℝ) (q_τ : ℝ)), TubeSlice p s_d.1
    else ∅
  -- Every `x ∈ E_good` belongs to some `TubeSet p`
  have hEgood_cov : E_good ⊆ ⋃ p : TubeParam, TubeSet p := by
    rintro x ⟨hx_exit, hray_l1⟩
    have hx_ball : x ∈ Metric.ball (0 : Vec3) B.r := hx_exit.1
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    obtain ⟨i, u_lim, θ_lim, hu_lim, hθ_lim_tgt, hode⟩ :=
      vertical_ray_ode_bounds4 hc0 B H hx_exit hray_l1
    -- Rational box around `u_lim ∈ Ioo H.u_min H.u_f`
    let ε_u : ℝ := min (u_lim - H.u_min) (H.u_f - u_lim) / 10
    have hε_u_pos : 0 < ε_u :=
      div_pos (lt_min (sub_pos.mpr hu_lim.1) (sub_pos.mpr hu_lim.2)) (by norm_num)
    obtain ⟨q_δu, hq_δu_lo, hq_δu_hi⟩ := exists_rat_btwn (half_lt_self hε_u_pos)
    have hδu_pos : 0 < (q_δu : ℝ) := lt_trans (half_pos hε_u_pos) hq_δu_lo
    obtain ⟨q_u0, hq_u0_lo, hq_u0_hi⟩ :=
      exists_rat_btwn (by linarith only [hδu_pos] : u_lim - (q_δu : ℝ) / 2 < u_lim + (q_δu : ℝ) / 2)
    have hu_in_q : u_lim ∈ Set.Ioo ((q_u0 : ℝ) - (q_δu : ℝ) / 2) ((q_u0 : ℝ) + (q_δu : ℝ) / 2) :=
      ⟨by linarith only [hq_u0_hi], by linarith only [hq_u0_lo]⟩
    have hu_box_q : Set.Icc ((q_u0 : ℝ) - 4 * (q_δu : ℝ)) ((q_u0 : ℝ) + 4 * (q_δu : ℝ)) ⊆
        Set.Ioo H.u_min H.u_f := by
      intro u hu
      have h1 : ε_u ≤ (u_lim - H.u_min) / 10 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2 : ε_u ≤ (H.u_f - u_lim) / 10 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith only [hu.1, hq_u0_lo, hq_δu_hi, h1, hu_lim.1],
        by linarith only [hu.2, hq_u0_hi, hq_δu_hi, h2, hu_lim.2]⟩
    -- Rational box around `θ_lim` inside open `(H.e_chart i).target`
    obtain ⟨ε_y, hε_y_pos, hε_y_sub⟩ :=
      Metric.isOpen_iff.mp (H.e_chart i).open_target (prodToVec2 θ_lim) hθ_lim_tgt
    obtain ⟨q_δy, hq_δy_lo, hq_δy_hi⟩ :=
      exists_rat_btwn (half_lt_self (div_pos hε_y_pos (by norm_num : (0 : ℝ) < 20)))
    have hδy_pos : 0 < (q_δy : ℝ) :=
      lt_trans (half_pos (div_pos hε_y_pos (by norm_num))) hq_δy_lo
    obtain ⟨q_y0, hqy0_lo, hqy0_hi⟩ :=
      exists_rat_btwn (by linarith only [hδy_pos] : θ_lim.1 - (q_δy : ℝ) / 2 < θ_lim.1 + (q_δy : ℝ) / 2)
    obtain ⟨q_y1, hqy1_lo, hqy1_hi⟩ :=
      exists_rat_btwn (by linarith only [hδy_pos] : θ_lim.2 - (q_δy : ℝ) / 2 < θ_lim.2 + (q_δy : ℝ) / 2)
    let θ_0_q : ℝ × ℝ := (q_y0, q_y1)
    have hθ_in_q : θ_lim ∈ Metric.ball θ_0_q ((q_δy : ℝ) / 2) := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hqy0_lo, hqy0_hi],
        by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hqy1_lo, hqy1_hi]⟩
    have hθ_box_q : Metric.closedBall (prodToVec2 θ_0_q) (8 * (q_δy : ℝ)) ⊆
        (H.e_chart i).target := by
      intro y hy
      refine hε_y_sub ?_
      rw [Metric.mem_ball]
      have hd0 : dist (prodToVec2 θ_0_q) (prodToVec2 θ_lim) ≤ 2 * dist θ_0_q θ_lim := by
        rw [dist_eq_norm]; exact norm_prodToVec2_sub_le θ_0_q θ_lim
      have hd1 : dist θ_0_q θ_lim < (q_δy : ℝ) / 2 := by
        rw [dist_comm]; exact Metric.mem_ball.mp hθ_in_q
      calc dist y (prodToVec2 θ_lim)
          ≤ dist y (prodToVec2 θ_0_q) + dist (prodToVec2 θ_0_q) (prodToVec2 θ_lim) :=
            dist_triangle _ _ _
        _ ≤ 8 * (q_δy : ℝ) + 2 * ((q_δy : ℝ) / 2) :=
            add_le_add (Metric.mem_closedBall.mp hy) (hd0.trans (by linarith only [hd1]))
        _ < ε_y := by linarith only [hq_δy_hi, hε_y_pos]
    -- Apply `vertical_ray_ode_bounds4`
    obtain ⟨τ_ray, k_bound, hτ_ray_pos, ht1_gt, hray_all⟩ :=
      hode hδu_pos hδy_pos hu_in_q hθ_in_q hu_box_q hθ_box_q
    let K_k : ℝ := (k_bound : ℝ) + 1
    have hKk_pos : 0 < K_k := Nat.cast_add_one_pos k_bound
    let τ_cap : ℝ := min τ_ray ((3 * H.δ₀ / 8) / K_k)
    have hτ_cap_pos : 0 < τ_cap :=
      lt_min hτ_ray_pos (div_pos (by linarith [H.hδ₀_pos]) hKk_pos)
    obtain ⟨q_τ, hq_τ_lo, hq_τ_hi⟩ := exists_rat_btwn (half_lt_self hτ_cap_pos)
    have hτ_q_pos : 0 < (q_τ : ℝ) := lt_trans (half_pos hτ_cap_pos) hq_τ_lo
    have hτ_q_le_ray : (q_τ : ℝ) ≤ τ_ray := hq_τ_hi.le.trans (min_le_left _ _)
    have hKk_τ_le : K_k * (q_τ : ℝ) ≤ 3 * H.δ₀ / 8 := by
      have hle : (q_τ : ℝ) ≤ (3 * H.δ₀ / 8) / K_k := hq_τ_hi.le.trans (min_le_right _ _)
      rwa [le_div_iff₀' hKk_pos] at hle
    obtain ⟨q_r, hqr_lo, hqr_hi⟩ :=
      exists_rat_btwn (show max ‖x‖ (B.r / 2) < B.r from max_lt hx_ball (half_lt_self B.hr_pos))
    have hqr_pos : 0 < (q_r : ℝ) := lt_of_le_of_lt (le_trans (half_pos B.hr_pos).le (le_max_right _ _)) hqr_lo
    have hgap_avail : 0 < (B.f x - (q_τ : ℝ)) - (-B.ε₀) := by
      linarith only [ht1_gt, hτ_q_le_ray]
    obtain ⟨q_gap, hqgap_lo, hqgap_hi⟩ := exists_rat_btwn (half_lt_self hgap_avail)
    have hqgap_pos : 0 < (q_gap : ℝ) := lt_trans (half_pos hgap_avail) hqgap_lo
    let p_wit : TubeParam := (i, q_r, q_gap, q_u0, q_δu, (q_y0, q_y1), q_δy, q_τ, k_bound)
    have hvp : validParam p_wit :=
      ⟨hqr_pos, hqr_hi, hqgap_pos, hδu_pos, hδy_pos, hτ_q_pos, hKk_τ_le, hu_box_q, hθ_box_q⟩
    refine Set.mem_iUnion.mpr ⟨p_wit, ?_⟩
    dsimp only [TubeSet]
    simp only [hvp, ↓reduceIte]
    have hx_base : x ∈ {x' ∈ Metric.closedBall (0 : Vec3) (q_r : ℝ) |
        -B.ε₀ + (q_gap : ℝ) ≤ B.f x' - (q_τ : ℝ)} := by
      refine ⟨?_, by linarith only [hqgap_hi]⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_max_left _ _).trans hqr_lo.le
    refine ⟨hx_base, Set.mem_iInter.mpr ?_⟩
    rintro ⟨s_d, hs_pos, hs_le⟩
    obtain ⟨hw_U, hu_z, hv_z, hy_z, hbT_z, hv0_z, hv1_lo_z, hv1_hi_z, hv2_z, hv3_z, hvr_lo, hvr_hi⟩ :=
      hray_all s_d ⟨hs_pos, hs_le.trans hτ_q_le_ray⟩
    obtain ⟨_, _, _, hV_sub, _, _, _, hΦ_eq_q, _, _, _, _⟩ :=
      collarTransitionPhi4_properties hc0 B H i
    let w := joinTimeSpatial4 (B.f x - s_d) x
    let z := collarTransitionPhi4 B H i w
    have hz_in_Ks : z ∈ splitSliceVEquiv4.symm ''
        (Set.Icc (-(K_k * s_d)) (-(K_k⁻¹ * s_d)) ×ˢ
          (Set.Icc ((q_u0 : ℝ) - (q_δu : ℝ) / 2) ((q_u0 : ℝ) + (q_δu : ℝ) / 2) ×ˢ
            Metric.closedBall θ_0_q ((q_δy : ℝ) / 2))) := by
      refine ⟨(z 1, (z 0, (z 2, z 3))), ⟨⟨hvr_lo, hvr_hi⟩, hu_z, hy_z⟩, ?_⟩
      rw [splitSliceVEquiv4_symm_eq_mkNullVec4_local]
      exact mkNullVec4_eq_self z
    have hw_in_Ls : B.c.symm w ∈ ι '' ((collarChart4 H i).symm ''
        (splitSliceVEquiv4.symm ''
          (Set.Icc (-(K_k * s_d)) (-(K_k⁻¹ * s_d)) ×ˢ
            (Set.Icc ((q_u0 : ℝ) - (q_δu : ℝ) / 2) ((q_u0 : ℝ) + (q_δu : ℝ) / 2) ×ˢ
              Metric.closedBall θ_0_q ((q_δy : ℝ) / 2))))) := by
      rcases hw_U.2 with ⟨q_m, hq_src, hι_q⟩
      have hΦ_q : z = collarChart4 H i q_m := (hΦ_eq_q w hw_U q_m hι_q).2
      refine ⟨q_m, ⟨z, hz_in_Ks, ?_⟩, hι_q⟩
      rw [hΦ_q, (collarChart4 H i).left_inv hq_src]
    exact ⟨hx_base, hw_in_Ls, hbT_z, hv0_z, ⟨hv1_lo_z, hv1_hi_z⟩, hv2_z, hv3_z⟩
  -- Countable pigeonhole selects one `p` with `0 < volume (TubeSet p)`
  have hex_p : ∃ p : TubeParam, 0 < volume (TubeSet p) := by
    by_contra hall
    push Not at hall
    have hzero : volume E_good = 0 :=
      le_antisymm ((measure_mono hEgood_cov).trans
        (measure_iUnion_null fun p => le_antisymm (hall p) zero_le).le) zero_le
    exact hEgood_pos.ne' hzero
  obtain ⟨⟨i, q_r, q_gap, q_u0, q_δu, ⟨q_y0, q_y1⟩, q_δy, q_τ, k_bound⟩, hp_pos⟩ := hex_p
  let p₀ : TubeParam := (i, q_r, q_gap, q_u0, q_δu, (q_y0, q_y1), q_δy, q_τ, k_bound)
  have hvp₀ : validParam p₀ := by
    by_contra hnv
    have h0 : TubeSet p₀ = ∅ := by dsimp [TubeSet]; simp only [hnv, ↓reduceIte]
    rw [h0, measure_empty] at hp_pos
    exact lt_irrefl 0 hp_pos
  rcases hvp₀ with ⟨hr_ball_pos, hr_ball_lt, hε_gap_pos, hδ_u_pos, hδ_y_pos, hτ_pos,
    hKk_τ_le, hu_box, hθ_box⟩
  let r_ball : ℝ := q_r
  let ε_gap : ℝ := q_gap
  let u_0 : ℝ := q_u0
  let δ_u : ℝ := q_δu
  let θ_0 : ℝ × ℝ := (q_y0, q_y1)
  let δ_y : ℝ := q_δy
  let τ_small : ℝ := q_τ
  let K_k : ℝ := (k_bound : ℝ) + 1
  let c_k : ℝ := K_k⁻¹
  have hKk_pos : 0 < K_k := Nat.cast_add_one_pos k_bound
  have hck_pos : 0 < c_k := inv_pos.mpr hKk_pos
  let Φ := collarTransitionPhi4 B H i
  let Φ_inv := collarTransitionPhiInv4 B H i
  obtain ⟨hU_open, hV_open, hU_sub, hV_sub, hbij, hleft, hright, hΦ_eq_q,
    hΦ_smooth, hΦ_inv_smooth, hpull_g, hpos_time⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  -- 3. Compactness & ray properties of `E₀ := TubeSet p₀`
  let E₀ : Set Vec3 := TubeSet p₀
  have hE₀_pos : 0 < volume E₀ := hp_pos
  let Base₀ : Set Vec3 :=
    {x ∈ Metric.closedBall (0 : Vec3) r_ball | -B.ε₀ + ε_gap ≤ B.f x - τ_small}
  have hBase₀_closed : IsClosed Base₀ :=
    Metric.isClosed_closedBall.inter (isClosed_le continuous_const (B.hf_lip.continuous.sub continuous_const))
  have hBase₀_comp : IsCompact Base₀ :=
    (isCompact_closedBall (0 : Vec3) r_ball).of_isClosed_subset hBase₀_closed inter_subset_left
  -- Unpack membership in `TubeSlice p₀ s_d` and prove `IsClosed (TubeSlice p₀ s_d)`
  have hSlice_props : ∀ s_d ∈ Set.Ioc (0 : ℝ) τ_small,
      IsClosed (TubeSlice p₀ s_d) ∧
      ∀ x ∈ TubeSlice p₀ s_d,
        let w := joinTimeSpatial4 (B.f x - s_d) x
        let z := Φ w
        w ∈ collarUnderGraphOpen4 B H i ∧
        z 0 ∈ Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ∧
        z 1 ∈ Set.Ico (-(3 * H.δ₀ / 8)) 0 ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 (δ_y / 2) ∧
        sphLapseBT4 B H i z ∈ Set.Icc c_k K_k ∧
        sphVel4 B H i z 0 ≤ K_k ∧
        sphVel4 B H i z 1 ∈ Set.Icc c_k K_k ∧
        |sphVel4 B H i z 2| ≤ K_k ∧
        |sphVel4 B H i z 3| ≤ K_k ∧
        -(K_k * s_d) ≤ z 1 ∧ z 1 ≤ -(c_k * s_d) := by
    intro s_d ⟨hs_pos, hs_le⟩
    let w_fn : Vec3 → Vec4 := fun x => joinTimeSpatial4 (B.f x - s_d) x
    have hw_cont : Continuous w_fn :=
      joinTimeSpatialCLE4.continuous.comp
        ((B.hf_lip.continuous.sub continuous_const).prodMk continuous_id)
    have hw_in_ug : ∀ x ∈ Base₀, w_fn x ∈ underGraphOpen4 B := by
      intro x ⟨hx_cb, hx_lo⟩
      have hx_b : x ∈ Metric.ball (0 : Vec3) B.r :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hx_cb) hr_ball_lt
      have hs_eq : spatialProj4 (w_fn x) = x := by ext j; fin_cases j <;> rfl
      have h0_eq : (w_fn x) 0 = B.f x - s_d := rfl
      exact ⟨hs_eq.symm ▸ hx_b,
        by rw [h0_eq]; linarith only [hx_lo, hε_gap_pos, hs_le],
        by rw [h0_eq, hs_eq]; linarith only [hs_pos]⟩
    let K_s : Set Vec4 := splitSliceVEquiv4.symm ''
      (Set.Icc (-(K_k * s_d)) (-(c_k * s_d)) ×ˢ
        (Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ×ˢ Metric.closedBall θ_0 (δ_y / 2)))
    have hKs_comp : IsCompact K_s :=
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).image
        continuous_splitSliceVEquiv4_symm_local
    have hKs_sub_tgt : K_s ⊆ (collarChart4 H i).target := by
      rintro _ ⟨⟨v_s, u_s, y_s⟩, ⟨hv_s, hu_s, hy_s⟩, rfl⟩
      rw [splitSliceVEquiv4_symm_eq_mkNullVec4_local]
      obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply u_s v_s y_s
      have hu4 : u_s ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
        ⟨by linarith only [hu_s.1, hδ_u_pos], by linarith only [hu_s.2, hδ_u_pos]⟩
      have hK_le : K_k * s_d ≤ 3 * H.δ₀ / 8 :=
        (mul_le_mul_of_nonneg_left hs_le hKk_pos.le).trans hKk_τ_le
      have hv_ioo : v_s ∈ Set.Ioo (-H.δ₀) 0 :=
        ⟨by linarith only [hv_s.1, hK_le, H.hδ₀_pos],
          lt_of_le_of_lt hv_s.2 (neg_neg_of_pos (mul_pos hck_pos hs_pos))⟩
      have hy_tgt : angProj4 (mkNullVec4 u_s v_s y_s) ∈ (H.e_chart i).target := by
        refine hθ_box ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        have heq_a : angProj4 (mkNullVec4 u_s v_s y_s) = prodToVec2 y_s := by
          ext A; fin_cases A <;> simp [angProj4, prodToVec2, m2, m3]
        rw [heq_a]
        calc ‖prodToVec2 y_s - prodToVec2 θ_0‖
            ≤ 2 * dist y_s θ_0 := norm_prodToVec2_sub_le _ _
          _ ≤ 2 * (δ_y / 2) := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy_s) zero_le_two
          _ ≤ 8 * δ_y := by linarith only [hδ_y_pos]
      exact ⟨m0.symm ▸ hu_box hu4, m1.symm ▸ hv_ioo, hy_tgt⟩
    let L_s : Set M_ext := ι '' ((collarChart4 H i).symm '' K_s)
    have hLs_comp : IsCompact L_s :=
      (hKs_comp.image_of_continuousOn
        ((collarChart4 H i).continuousOn_invFun.mono hKs_sub_tgt)).image hc0.smooth_emb.continuous
    let C₁ : Set Vec3 := {x ∈ Base₀ | B.c.symm (w_fn x) ∈ L_s}
    have hcsymm_cont : ContinuousOn (fun x => B.c.symm (w_fn x)) Base₀ :=
      B.c.continuousOn_invFun.comp hw_cont.continuousOn fun x hx =>
        underGraphBox4_subset_target B (underGraphOpen4_subset_box B (hw_in_ug x hx))
    have hC₁_closed : IsClosed C₁ :=
      hcsymm_cont.preimage_isClosed_of_isClosed hBase₀_closed hLs_comp.isClosed
    have hC₁_mem : ∀ x ∈ C₁, w_fn x ∈ collarUnderGraphOpen4 B H i ∧ Φ (w_fn x) ∈ K_s := by
      rintro x ⟨hx_b, q_m, ⟨z_m, hz_Ks, rfl⟩, hι_eq⟩
      have hq_src : (collarChart4 H i).symm z_m ∈ (collarChart4 H i).source :=
        (collarChart4 H i).map_target (hKs_sub_tgt hz_Ks)
      have hw_U : w_fn x ∈ collarUnderGraphOpen4 B H i :=
        ⟨hw_in_ug x hx_b, ⟨(collarChart4 H i).symm z_m, hq_src, hι_eq⟩⟩
      have hΦ_eq : Φ (w_fn x) = z_m := by
        dsimp only [Φ]
        rw [(hΦ_eq_q (w_fn x) hw_U _ hι_eq).2, (collarChart4 H i).right_inv (hKs_sub_tgt hz_Ks)]
      exact ⟨hw_U, hΦ_eq.symm ▸ hz_Ks⟩
    -- Continuity of `sphVel4 ∘ Φ ∘ w_fn` and `sphLapseBT4 ∘ Φ ∘ w_fn` on `C₁`
    have hvel_cont : ∀ α : Fin 4, ContinuousOn (fun x => sphVel4 B H i (Φ (w_fn x)) α) C₁ := by
      intro α
      have hU_c : ContinuousOn (fun w => sphVel4 B H i (Φ w) α) (collarUnderGraphOpen4 B H i) := by
        intro w hw
        have hcd := contDiffAt_pderiv4_top (μ := 0)
          ((EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp w
            (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw)))
        have hev : (fun r => sphVel4 B H i (Φ r) α) =ᶠ[𝓝 w]
            fun r => pderiv4 0 (fun q => Φ q α) r := by
          filter_upwards [hU_open.mem_nhds hw] with r hr
          dsimp [sphVel4]; rw [hleft r hr]
        exact (hcd.continuousAt.congr hev.symm).continuousWithinAt
      exact hU_c.comp hw_cont.continuousOn fun x hx => (hC₁_mem x hx).1
    have hbT_cont : ContinuousOn (fun x => sphLapseBT4 B H i (Φ (w_fn x))) C₁ := by
      have hΩ_c : ContinuousOn (fun x => Ω_chart H i (Φ (w_fn x))) C₁ := by
        have hΦ_c : ContinuousOn (fun x => Φ (w_fn x)) C₁ :=
          hΦ_smooth.continuousOn.comp hw_cont.continuousOn fun x hx => (hC₁_mem x hx).1
        have hΩ_t : ContinuousOn (Ω_chart H i) (collarChart4 H i).target :=
          fun z hz => (contDiffAt_Ω_chart H i hz).continuousAt.continuousWithinAt
        exact hΩ_t.comp hΦ_c fun x hx => hKs_sub_tgt (hC₁_mem x hx).2
      exact (continuousOn_const.mul hΩ_c).mul (hvel_cont 1)
    let tup_fn : Vec3 → ℝ × ℝ × ℝ × ℝ × ℝ := fun x =>
      (sphLapseBT4 B H i (Φ (w_fn x)), sphVel4 B H i (Φ (w_fn x)) 0,
        sphVel4 B H i (Φ (w_fn x)) 1, |sphVel4 B H i (Φ (w_fn x)) 2|,
        |sphVel4 B H i (Φ (w_fn x)) 3|)
    have htup_cont : ContinuousOn tup_fn C₁ :=
      hbT_cont.prodMk ((hvel_cont 0).prodMk ((hvel_cont 1).prodMk
        ((continuous_abs.comp_continuousOn (hvel_cont 2)).prodMk
          (continuous_abs.comp_continuousOn (hvel_cont 3)))))
    let T_closed : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
      Set.Icc c_k K_k ×ˢ (Set.Iic K_k ×ˢ (Set.Icc c_k K_k ×ˢ (Set.Iic K_k ×ˢ Set.Iic K_k)))
    have hT_closed : IsClosed T_closed :=
      isClosed_Icc.prod (isClosed_Iic.prod (isClosed_Icc.prod (isClosed_Iic.prod isClosed_Iic)))
    have hSlice_eq : TubeSlice p₀ s_d = C₁ ∩ tup_fn ⁻¹' T_closed := by
      ext x
      constructor
      · rintro ⟨hx_b, hw_L, hbT, hv0, hv1, hv2, hv3⟩
        exact ⟨⟨hx_b, hw_L⟩, hbT, hv0, hv1, hv2, hv3⟩
      · rintro ⟨⟨hx_b, hw_L⟩, hbT, hv0, hv1, hv2, hv3⟩
        exact ⟨hx_b, hw_L, hbT, hv0, hv1, hv2, hv3⟩
    refine ⟨hSlice_eq ▸ htup_cont.preimage_isClosed_of_isClosed hC₁_closed hT_closed, ?_⟩
    intro x hx
    rw [hSlice_eq] at hx
    obtain ⟨hw_U, hz_Ks⟩ := hC₁_mem x hx.1
    rcases hz_Ks with ⟨⟨v_s, u_s, y_s⟩, ⟨hv_s, hu_s, hy_s⟩, hz_eq⟩
    rw [splitSliceVEquiv4_symm_eq_mkNullVec4_local] at hz_eq
    obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply u_s v_s y_s
    have hz0 : (Φ (w_fn x)) 0 = u_s := by rw [← hz_eq, m0]
    have hz1 : (Φ (w_fn x)) 1 = v_s := by rw [← hz_eq, m1]
    have hz23 : ((Φ (w_fn x)) 2, (Φ (w_fn x)) 3) = y_s := by rw [← hz_eq, m2, m3]
    have hK_le : K_k * s_d ≤ 3 * H.δ₀ / 8 :=
      (mul_le_mul_of_nonneg_left hs_le hKk_pos.le).trans hKk_τ_le
    have hv_ico : (Φ (w_fn x)) 1 ∈ Set.Ico (-(3 * H.δ₀ / 8)) 0 := by
      rw [hz1]
      exact ⟨by linarith only [hv_s.1, hK_le],
        lt_of_le_of_lt hv_s.2 (neg_neg_of_pos (mul_pos hck_pos hs_pos))⟩
    rcases hx.2 with ⟨hbT_x, hv0_x, hv1_x, hv2_x, hv3_x⟩
    exact ⟨hw_U, hz0.symm ▸ hu_s, hv_ico, hz23.symm ▸ hy_s, hbT_x, hv0_x, hv1_x,
      hv2_x, hv3_x, hz1.symm ▸ hv_s.1, hz1.symm ▸ hv_s.2⟩
  have hE₀_eq : E₀ = Base₀ ∩ ⋂ (s_d : Set.Ioc (0 : ℝ) τ_small), TubeSlice p₀ s_d.1 := by
    have hv_ok : validParam p₀ := ⟨hr_ball_pos, hr_ball_lt, hε_gap_pos, hδ_u_pos, hδ_y_pos,
      hτ_pos, hKk_τ_le, hu_box, hθ_box⟩
    dsimp only [E₀, TubeSet]
    simp only [hv_ok, ↓reduceIte]
    rfl
  have hE₀_closed : IsClosed E₀ := by
    rw [hE₀_eq]
    exact hBase₀_closed.inter (isClosed_iInter fun s_d => (hSlice_props s_d.1 s_d.2).1)
  have hE₀_comp : IsCompact E₀ :=
    hBase₀_comp.of_isClosed_subset hE₀_closed (by rw [hE₀_eq]; exact inter_subset_left)
  -- 4. Support point `x_c ∈ E₀` and small radius `r_sub > 0` anchoring `t_bot` in `H.collarSet`
  have hex_xc : ∃ x_c ∈ E₀, ∀ r > 0, 0 < volume (E₀ ∩ Metric.ball x_c r) := by
    by_contra hall
    push Not at hall
    have hall_sub : ∀ x : ↥E₀, ∃ r > 0, volume (E₀ ∩ Metric.ball x.1 r) ≤ 0 :=
      fun x => hall x.1 x.2
    choose r_fn hr_pos hr_zero using hall_sub
    obtain ⟨F_cov, hF_cov⟩ := hE₀_comp.elim_finite_subcover
      (fun x : ↥E₀ => Metric.ball x.1 (r_fn x))
      (fun _ => Metric.isOpen_ball)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩)
    have hE₀_sub : E₀ ⊆ ⋃ x ∈ F_cov, (E₀ ∩ Metric.ball x.1 (r_fn x)) := by
      intro y hy
      rcases Set.mem_iUnion₂.mp (hF_cov hy) with ⟨x, hxF, hy_b⟩
      exact Set.mem_iUnion₂.mpr ⟨x, hxF, hy, hy_b⟩
    have hzero : volume E₀ = 0 := by
      refine le_antisymm ((measure_mono hE₀_sub).trans ?_) zero_le
      refine (measure_biUnion_finset_le F_cov _).trans ?_
      have hsum0 : ∑ x ∈ F_cov, volume (E₀ ∩ Metric.ball x.1 (r_fn x)) = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (hr_zero x) zero_le
      rw [hsum0]
    exact hE₀_pos.ne' hzero
  obtain ⟨x_c, hxc_E₀, hxc_supp⟩ := hex_xc
  have hxc_Base : x_c ∈ Base₀ := by rw [hE₀_eq] at hxc_E₀; exact hxc_E₀.1
  let s_bot : ℝ := 7 * τ_small / 8
  have hs_bot_mem : s_bot ∈ Set.Ioc (0 : ℝ) τ_small :=
    ⟨by dsimp [s_bot]; linarith only [hτ_pos], by dsimp [s_bot]; linarith only [hτ_pos]⟩
  let t_bot : ℝ := B.f x_c - s_bot
  have hxc_bot := (hSlice_props s_bot hs_bot_mem).2 x_c
    (by rw [hE₀_eq] at hxc_E₀; exact Set.mem_iInter.mp hxc_E₀.2 ⟨s_bot, hs_bot_mem⟩)
  let bot_map : Vec3 → Vec4 := fun x' => joinTimeSpatial4 t_bot x'
  have hbot_cont : Continuous bot_map :=
    joinTimeSpatialCLE4.continuous.comp (continuous_const.prodMk continuous_id)
  let W_bot : Set Vec3 :=
    {x' : Vec3 | bot_map x' ∈ collarUnderGraphOpen4 B H i ∧
      (Φ (bot_map x')) 0 ∈ Set.Ioo (u_0 - δ_u) (u_0 + δ_u) ∧
      (Φ (bot_map x')) 1 ∈ Set.Ioo (-(7 * H.δ₀ / 16)) 0}
  have hW_bot_open : IsOpen W_bot := by
    have h1 : IsOpen (bot_map ⁻¹' collarUnderGraphOpen4 B H i) := hU_open.preimage hbot_cont
    have hΦ_bot_c : ContinuousOn (fun x' => Φ (bot_map x')) (bot_map ⁻¹' collarUnderGraphOpen4 B H i) :=
      hΦ_smooth.continuousOn.comp hbot_cont.continuousOn fun _ h => h
    have h0_c : ContinuousOn (fun x' => (Φ (bot_map x')) 0) (bot_map ⁻¹' collarUnderGraphOpen4 B H i) :=
      (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn hΦ_bot_c
    have h1_c : ContinuousOn (fun x' => (Φ (bot_map x')) 1) (bot_map ⁻¹' collarUnderGraphOpen4 B H i) :=
      (EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn hΦ_bot_c
    have h_eq : W_bot = ((bot_map ⁻¹' collarUnderGraphOpen4 B H i) ∩
        (fun x' => (Φ (bot_map x')) 0) ⁻¹' Set.Ioo (u_0 - δ_u) (u_0 + δ_u)) ∩
        ((bot_map ⁻¹' collarUnderGraphOpen4 B H i) ∩
        (fun x' => (Φ (bot_map x')) 1) ⁻¹' Set.Ioo (-(7 * H.δ₀ / 16)) 0) := by
      ext x'; simp [W_bot]; tauto
    rw [h_eq]
    exact (h0_c.isOpen_inter_preimage h1 isOpen_Ioo).inter
      (h1_c.isOpen_inter_preimage h1 isOpen_Ioo)
  have hxc_Wbot : x_c ∈ W_bot :=
    ⟨hxc_bot.1,
      ⟨by linarith only [hxc_bot.2.1.1, hδ_u_pos], by linarith only [hxc_bot.2.1.2, hδ_u_pos]⟩,
      ⟨by linarith only [hxc_bot.2.2.1.1, H.hδ₀_pos], hxc_bot.2.2.1.2⟩⟩
  obtain ⟨r_bot, hr_bot_pos, hr_bot_sub⟩ := Metric.isOpen_iff.mp hW_bot_open x_c hxc_Wbot
  let r_sub : ℝ := min (min (r_bot / 2) ((B.r - r_ball) / 2))
    ((τ_small / 16) / (1 + (B.L_lip : ℝ)))
  have hr_sub_pos : 0 < r_sub := by
    refine lt_min (lt_min (half_pos hr_bot_pos) (half_pos (sub_pos.mpr hr_ball_lt))) ?_
    exact div_pos (by linarith only [hτ_pos]) (by positivity)
  have hr_sub_in_Br : Metric.closedBall x_c r_sub ⊆ Metric.ball (0 : Vec3) B.r := by
    intro x' hx'
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : dist x' x_c ≤ (B.r - r_ball) / 2 :=
      (Metric.mem_closedBall.mp hx').trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : ‖x_c‖ ≤ r_ball := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hxc_Base.1
    have h3 : ‖x'‖ ≤ dist x' x_c + ‖x_c‖ := by
      simpa [dist_eq_norm] using norm_add_le (x' - x_c) x_c
    linarith only [h1, h2, h3, hr_ball_lt]
  have hr_sub_lip : (1 + (B.L_lip : ℝ)) * r_sub ≤ τ_small / 16 := by
    have hle : r_sub ≤ (τ_small / 16) / (1 + (B.L_lip : ℝ)) := min_le_right _ _
    rwa [le_div_iff₀' (by positivity : (0 : ℝ) < 1 + (B.L_lip : ℝ))] at hle
  have hbot_on_ball : ∀ x' ∈ Metric.closedBall x_c r_sub, x' ∈ W_bot := by
    intro x' hx'
    refine hr_bot_sub ?_
    rw [Metric.mem_ball]
    calc dist x' x_c ≤ r_sub := Metric.mem_closedBall.mp hx'
      _ ≤ r_bot / 2 := (min_le_left _ _).trans (min_le_left _ _)
      _ < r_bot := half_lt_self hr_bot_pos
  let E₃ : Set Vec3 := E₀ ∩ Metric.closedBall x_c (r_sub / 3)
  have hE₃_comp : IsCompact E₃ := hE₀_comp.inter (isCompact_closedBall _ _)
  have hE₃_pos : 0 < volume E₃ :=
    lt_of_lt_of_le (hxc_supp (r_sub / 3) (by positivity))
      (measure_mono (Set.inter_subset_inter_right E₀ Metric.ball_subset_closedBall))
  -- 5. Translated cutoff `χ_ug` and connected bottom-anchored collar domain `U_i_conn`
  let w_center : Vec4 := joinTimeSpatial4 (B.f x_c) x_c
  let χ_ug : Vec4 → ℝ := fun w => yCollarCutoff4 (τ_small / 2) r_sub (w - w_center)
  obtain ⟨hyc_cd, hyc_Icc, hyc_one, hyc_supp, C_χy, hC_χy_nn, hyc_pd⟩ :=
    yCollarCutoff4_properties (half_pos hτ_pos) hr_sub_pos
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_ug := hyc_cd.comp (contDiff_id.sub contDiff_const)
  let W_col : Set Vec4 := ⋃ j : Fin H.k_charts, collarUnderGraphOpen4 B H j
  have hW_col_open : IsOpen W_col :=
    isOpen_iUnion fun j => (collarTransitionPhi4_properties hc0 B H j).1
  have hW_col_iff : ∀ w : Vec4,
      w ∈ W_col ↔ w ∈ underGraphOpen4 B ∧ ∃ q ∈ H.collarSet, ι q = B.c.symm w := by
    intro w
    constructor
    · intro hw
      rcases Set.mem_iUnion.mp hw with ⟨j, hw_ug, q, hq_src, hι_q⟩
      exact ⟨hw_ug, q, hq_src.1, hι_q⟩
    · rintro ⟨hw_ug, q, hq_col, hι_q⟩
      have hcov : H.ϑ_coord q ∈ ⋃ j : Fin H.k_charts, (H.e_chart j).source := by
        rw [H.he_chart_cover]; trivial
      rcases Set.mem_iUnion.mp hcov with ⟨j, hj_src⟩
      exact Set.mem_iUnion.mpr ⟨j, hw_ug, q, ⟨hq_col, hj_src⟩, hι_q⟩
  let U_collar_conn : Set Vec4 :=
    {w ∈ underGraphOpen4 B |
      t_bot < w 0 ∧ spatialProj4 w ∈ Metric.ball x_c r_sub ∧
      ∀ τ ∈ Set.Icc t_bot (w 0), joinTimeSpatial4 τ (spatialProj4 w) ∈ W_col}
  have hU_conn_open : IsOpen U_collar_conn := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hw_ug, ht_gt, hx_b, hseg⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ug⟩ := Metric.isOpen_iff.mp (isOpen_underGraphOpen4 B) w hw_ug
    obtain ⟨δ₂, hδ₂_pos, hδ₂_xb⟩ :=
      Metric.isOpen_iff.mp
        (Metric.isOpen_ball.preimage AsymptoticallyKasnerInextendibility.continuous_spatialProj4)
        w hx_b
    let seg_map : ℝ × Vec3 → Vec4 := fun p => joinTimeSpatial4 p.1 p.2
    have hseg_cont : Continuous seg_map := joinTimeSpatialCLE4.continuous
    -- Compact tube lemma along `[t_bot, w 0]`
    have hex_tube : ∀ τ : ↥(Set.Icc t_bot (w 0)),
        ∃ r_τ > 0, ∀ p : ℝ × Vec3, dist p (τ.1, spatialProj4 w) < 2 * r_τ → seg_map p ∈ W_col := by
      intro τ
      obtain ⟨ε_τ, hε_τ_pos, hε_τ⟩ :=
        Metric.isOpen_iff.mp (hW_col_open.preimage hseg_cont) (τ.1, spatialProj4 w) (hseg τ.1 τ.2)
      exact ⟨ε_τ / 2, half_pos hε_τ_pos, fun p hp => hε_τ (by rw [Metric.mem_ball]; linarith)⟩
    choose r_τ hr_τ_pos hr_τ_sub using hex_tube
    obtain ⟨F_t, hF_t⟩ := isCompact_Icc.elim_finite_subcover
      (fun τ : ↥(Set.Icc t_bot (w 0)) => Metric.ball τ.1 (r_τ τ))
      (fun _ => Metric.isOpen_ball)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_τ_pos ⟨y, hy⟩)⟩)
    have hFt_ne : F_t.Nonempty := by
      rcases Set.mem_iUnion₂.mp (hF_t ⟨le_rfl, ht_gt.le⟩) with ⟨τ, hτF, _⟩
      exact ⟨τ, hτF⟩
    let δ_tube : ℝ := F_t.inf' hFt_ne fun τ => r_τ τ
    have hδ_tube_pos : 0 < δ_tube :=
      (Finset.lt_inf'_iff hFt_ne).mpr fun τ _ => hr_τ_pos τ
    let δ_all : ℝ := min (min δ₁ δ₂) (min ((w 0 - t_bot) / 2) (δ_tube / 2))
    have hδ_all_pos : 0 < δ_all :=
      lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min (half_pos (sub_pos.mpr ht_gt)) (half_pos hδ_tube_pos))
    refine ⟨δ_all, hδ_all_pos, ?_⟩
    intro w' hw'
    have hw'_ug : w' ∈ underGraphOpen4 B :=
      hδ₁_ug (Metric.mem_ball.mpr (lt_of_lt_of_le hw' ((min_le_left _ _).trans (min_le_left _ _))))
    have hw'_xb : spatialProj4 w' ∈ Metric.ball x_c r_sub :=
      hδ₂_xb (Metric.mem_ball.mpr (lt_of_lt_of_le hw' ((min_le_left _ _).trans (min_le_right _ _))))
    have hw'0_dist : |w' 0 - w 0| < δ_all := by
      calc |w' 0 - w 0| = ‖(w' - w) 0‖ := rfl
        _ ≤ ‖w' - w‖ := PiLp.norm_apply_le (w' - w) 0
        _ < δ_all := by rwa [← dist_eq_norm]
    have hsp_dist : dist (spatialProj4 w') (spatialProj4 w) < δ_all := by
      rw [dist_eq_norm]
      have hsq : ‖spatialProj4 w' - spatialProj4 w‖ ^ 2 ≤ ‖w' - w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_three]
        change ‖w' 1 - w 1‖ ^ 2 + ‖w' 2 - w 2‖ ^ 2 + ‖w' 3 - w 3‖ ^ 2 ≤
          ‖w' 0 - w 0‖ ^ 2 + ‖w' 1 - w 1‖ ^ 2 + ‖w' 2 - w 2‖ ^ 2 + ‖w' 3 - w 3‖ ^ 2
        linarith [sq_nonneg ‖w' 0 - w 0‖]
      exact lt_of_le_of_lt (by simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq)
        (by rwa [← dist_eq_norm])
    have hw'0_gt : t_bot < w' 0 := by
      have hle : δ_all ≤ (w 0 - t_bot) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [(abs_lt.mp hw'0_dist).1, hle]
    refine ⟨hw'_ug, hw'0_gt, hw'_xb, ?_⟩
    intro τ' ⟨hτ'_lo, hτ'_hi⟩
    let τ_cl : ℝ := min τ' (w 0)
    have hτ_cl_mem : τ_cl ∈ Set.Icc t_bot (w 0) :=
      ⟨le_min hτ'_lo ht_gt.le, min_le_right _ _⟩
    have hτ_cl_dist : |τ' - τ_cl| < δ_all := by
      dsimp [τ_cl]
      rcases le_total τ' (w 0) with hle_w | hge_w
      · rw [min_eq_left hle_w, sub_self, abs_zero]; exact hδ_all_pos
      · rw [min_eq_right hge_w, abs_of_nonneg (sub_nonneg.mpr hge_w)]
        linarith [(abs_lt.mp hw'0_dist).2, hτ'_hi]
    rcases Set.mem_iUnion₂.mp (hF_t hτ_cl_mem) with ⟨τ₀, hτ₀_F, hτ_in_b⟩
    have hδ_le_r : δ_tube ≤ r_τ τ₀ := Finset.inf'_le _ hτ₀_F
    have hδ_all_le : δ_all ≤ δ_tube / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hr0_pos : 0 < r_τ τ₀ := hr_τ_pos τ₀
    refine hr_τ_sub τ₀ (τ', spatialProj4 w') ?_
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, lt_of_lt_of_le hsp_dist (by linarith only [hδ_le_r, hδ_all_le, hr0_pos])⟩
    calc dist τ' τ₀.1 ≤ dist τ' τ_cl + dist τ_cl τ₀.1 := dist_triangle _ _ _
      _ < δ_all + r_τ τ₀ := add_lt_add hτ_cl_dist (Metric.mem_ball.mp hτ_in_b)
      _ < 2 * r_τ τ₀ := by linarith only [hδ_le_r, hδ_all_le, hr0_pos]
  let U_i_conn : Set Vec4 := U_collar_conn ∩ collarUnderGraphOpen4 B H i
  have hUi_open : IsOpen U_i_conn := hU_conn_open.inter hU_open
  have hΦ_Ui_open : IsOpen (Φ '' U_i_conn) := by
    have heq : Φ '' U_i_conn = (Φ '' collarUnderGraphOpen4 B H i) ∩ (Φ_inv ⁻¹' U_i_conn) := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw_c, hw_i⟩, rfl⟩
        refine ⟨⟨w, hw_i, rfl⟩, ?_⟩
        change Φ_inv (Φ w) ∈ U_i_conn
        dsimp only [Φ, Φ_inv]; rw [hleft w hw_i]; exact ⟨hw_c, hw_i⟩
      · rintro ⟨⟨w, hw_i, rfl⟩, hinv⟩
        change Φ_inv (Φ w) ∈ U_i_conn at hinv
        dsimp only [Φ, Φ_inv] at hinv; rw [hleft w hw_i] at hinv
        exact ⟨w, hinv, rfl⟩
    rw [heq]
    exact hΦ_inv_smooth.continuousOn.isOpen_inter_preimage hV_open hUi_open
  -- Bounds on `pderiv4 μ χ_ug` on `U_i_conn`
  have hχ_pd_Ui : ∀ w ∈ U_i_conn, (∑ μ : Fin 4, |pderiv4 μ χ_ug w|) ≤ C_χy := by
    intro w ⟨⟨hw_ug, _, hsp_b, _⟩, _⟩
    have hpd_eq : ∀ μ : Fin 4,
        pderiv4 μ χ_ug w =
          BlackHoleUniqueness.pderiv4 μ (yCollarCutoff4 (τ_small / 2) r_sub) (w - w_center) := by
      intro μ
      have htr : HasFDerivAt (fun r : Vec4 => r - w_center) (ContinuousLinearMap.id ℝ Vec4) w :=
        (hasFDerivAt_id w).sub_const w_center
      have hcomp_fd : HasFDerivAt χ_ug
          ((fderiv ℝ (yCollarCutoff4 (τ_small / 2) r_sub) (w - w_center)).comp
            (ContinuousLinearMap.id ℝ Vec4)) w :=
        (((hyc_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp w htr)
      rw [pderiv4, hcomp_fd.fderiv, ContinuousLinearMap.comp_id, ← pderiv4_eq_bhu]
      rfl
    simp_rw [hpd_eq]
    refine hyc_pd (w - w_center) ?_
    change w 0 - B.f x_c ≤ 2 * (τ_small / 2)
    have hlip_f : B.f (spatialProj4 w) - B.f x_c ≤ (B.L_lip : ℝ) * r_sub := by
      calc B.f (spatialProj4 w) - B.f x_c
          ≤ dist (B.f (spatialProj4 w)) (B.f x_c) := le_abs_self _
        _ ≤ (B.L_lip : ℝ) * dist (spatialProj4 w) x_c := B.hf_lip.dist_le_mul _ _
        _ ≤ (B.L_lip : ℝ) * r_sub :=
            mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hsp_b).le (NNReal.coe_nonneg B.L_lip)
    have hr_nn : 0 ≤ r_sub := hr_sub_pos.le
    have h1 : (B.L_lip : ℝ) * r_sub ≤ τ_small / 16 := by linarith only [hr_sub_lip, hr_nn]
    linarith only [hw_ug.2.2, hlip_f, h1, hτ_pos]
  -- Global collar coordinate extractors `u_col`, `v_col` on `W_col`
  let u_col : Vec4 → ℝ := fun w =>
    if h : ∃ q ∈ H.collarSet, ι q = B.c.symm w then H.u_coord (Classical.choose h) else 0
  let v_col : Vec4 → ℝ := fun w =>
    if h : ∃ q ∈ H.collarSet, ι q = B.c.symm w then H.v_coord (Classical.choose h) else 0
  have huv_col_chart : ∀ (j : Fin H.k_charts) (w : Vec4), w ∈ collarUnderGraphOpen4 B H j →
      u_col w = (collarTransitionPhi4 B H j w) 0 ∧
      v_col w = (collarTransitionPhi4 B H j w) 1 := by
    intro j w hw_j
    have hex : ∃ q ∈ H.collarSet, ι q = B.c.symm w := by
      rcases hw_j.2 with ⟨q, hq_src, hι_q⟩
      exact ⟨q, hq_src.1, hι_q⟩
    have hΦj_eq := ((collarTransitionPhi4_properties hc0 B H j).2.2.2.2.2.2.2.1 w hw_j
      (Classical.choose hex) (Classical.choose_spec hex).2).2
    dsimp only [u_col, v_col]
    simp only [hex, ↓reduceDIte, hΦj_eq]
    exact ⟨rfl, rfl⟩
  have hu_col_bounds : ∀ w ∈ W_col, H.u_min < u_col w ∧ u_col w < H.u_f := by
    intro w hw
    rcases (hW_col_iff w).mp hw with ⟨_, hex⟩
    dsimp only [u_col]; simp only [hex, ↓reduceDIte]
    exact (H.hΦ_right_inv _ (Classical.choose_spec hex).1).1
  -- Monotonicity & FTC of `u_col`, `v_col` along any vertical segment `[t_bot, t] ⊆ W_col_x'`
  have hseg_mono_and_ftc : ∀ (x' : Vec3) (t : ℝ), t_bot ≤ t →
      (∀ τ ∈ Set.Icc t_bot t, joinTimeSpatial4 τ x' ∈ W_col) →
      (∀ τ ∈ Set.Icc t_bot t,
        u_col (joinTimeSpatial4 t_bot x') ≤ u_col (joinTimeSpatial4 τ x') ∧
        u_col (joinTimeSpatial4 τ x') ≤ u_col (joinTimeSpatial4 t x') ∧
        v_col (joinTimeSpatial4 t_bot x') ≤ v_col (joinTimeSpatial4 τ x') ∧
        v_col (joinTimeSpatial4 τ x') ≤ v_col (joinTimeSpatial4 t x')) ∧
      (∫⁻ τ in Set.Icc t_bot t,
        ENNReal.ofReal ((U_i_conn.indicator (fun w => pderiv4 0 (fun r => Φ r 0) w))
          (joinTimeSpatial4 τ x'))) ≤ ENNReal.ofReal (H.u_f - H.u_min) := by
    intro x' t htb_le hseg
    let γ_x : ℝ → Vec4 := fun τ => joinTimeSpatial4 τ x'
    have hγ_x_eq : γ_x = fun τ => joinTimeSpatial4 0 x' + τ • basisVec4 0 := by
      ext τ μ; fin_cases μ <;> simp [γ_x, joinTimeSpatial4, basisVec4_apply] <;> rfl
    have hγ_x_hd : ∀ τ : ℝ, HasDerivAt γ_x (basisVec4 0) τ := by
      intro τ; rw [hγ_x_eq]
      simpa using ((hasDerivAt_id τ).smul_const (basisVec4 0)).const_add (joinTimeSpatial4 0 x')
    let u_ray : ℝ → ℝ := fun τ => u_col (γ_x τ)
    let v_ray : ℝ → ℝ := fun τ => v_col (γ_x τ)
    have hray_hd : ∀ τ ∈ Set.Icc t_bot t,
        ∃ du dv : ℝ, 0 < du ∧ 0 < dv ∧
          HasDerivAt u_ray du τ ∧ HasDerivAt v_ray dv τ ∧
          (γ_x τ ∈ collarUnderGraphOpen4 B H i → du = pderiv4 0 (fun r => Φ r 0) (γ_x τ)) := by
      intro τ hτ
      rcases Set.mem_iUnion.mp (hseg τ hτ) with ⟨j, hw_j⟩
      obtain ⟨hUj_open, _, _, _, _, _, _, _, hΦj_smooth, _, _, hpos_j⟩ :=
        collarTransitionPhi4_properties hc0 B H j
      let Φj := collarTransitionPhi4 B H j
      have hcd0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Φj r 0) (γ_x τ) :=
        (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp (γ_x τ)
          (hΦj_smooth.contDiffAt (hUj_open.mem_nhds hw_j))
      have hcd1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Φj r 1) (γ_x τ) :=
        (EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp (γ_x τ)
          (hΦj_smooth.contDiffAt (hUj_open.mem_nhds hw_j))
      have hhd0 : HasDerivAt (fun s => Φj (γ_x s) 0) (pderiv4 0 (fun r => Φj r 0) (γ_x τ)) τ :=
        (hcd0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ (hγ_x_hd τ)
      have hhd1 : HasDerivAt (fun s => Φj (γ_x s) 1) (pderiv4 0 (fun r => Φj r 1) (γ_x τ)) τ :=
        (hcd1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ (hγ_x_hd τ)
      have hev_j : ∀ᶠ s in 𝓝 τ, γ_x s ∈ collarUnderGraphOpen4 B H j :=
        (hγ_x_hd τ).continuousAt.eventually (hUj_open.mem_nhds hw_j)
      have hev_u : u_ray =ᶠ[𝓝 τ] fun s => Φj (γ_x s) 0 := by
        filter_upwards [hev_j] with s hs; exact (huv_col_chart j (γ_x s) hs).1
      have hev_v : v_ray =ᶠ[𝓝 τ] fun s => Φj (γ_x s) 1 := by
        filter_upwards [hev_j] with s hs; exact (huv_col_chart j (γ_x s) hs).2
      have hu_hd := hhd0.congr_of_eventuallyEq hev_u
      have hv_hd := hhd1.congr_of_eventuallyEq hev_v
      refine ⟨pderiv4 0 (fun r => Φj r 0) (γ_x τ), pderiv4 0 (fun r => Φj r 1) (γ_x τ),
        (hpos_j (γ_x τ) hw_j).1, (hpos_j (γ_x τ) hw_j).2, hu_hd, hv_hd, ?_⟩
      intro hw_i
      have hcd_i : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Φ r 0) (γ_x τ) :=
        (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp (γ_x τ)
          (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw_i))
      have hhd_i : HasDerivAt (fun s => Φ (γ_x s) 0) (pderiv4 0 (fun r => Φ r 0) (γ_x τ)) τ :=
        (hcd_i.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ (hγ_x_hd τ)
      have hev_u_i : u_ray =ᶠ[𝓝 τ] fun s => Φ (γ_x s) 0 := by
        filter_upwards [(hγ_x_hd τ).continuousAt.eventually (hU_open.mem_nhds hw_i)] with s hs
        exact (huv_col_chart i (γ_x s) hs).1
      exact hu_hd.unique (hhd_i.congr_of_eventuallyEq hev_u_i)
    have hu_mono : MonotoneOn u_ray (Set.Icc t_bot t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t_bot t)
        (fun τ hτ => let ⟨_, _, _, _, hhd, _, _⟩ := hray_hd τ hτ; hhd.continuousAt.continuousWithinAt)
        (fun τ hτ => by
          rw [interior_Icc] at hτ
          let ⟨_, _, _, _, hhd, _, _⟩ := hray_hd τ ⟨hτ.1.le, hτ.2.le⟩
          exact hhd.differentiableAt.differentiableWithinAt)
        fun τ hτ => by
          rw [interior_Icc] at hτ
          let ⟨du, _, hdu_pos, _, hhd, _, _⟩ := hray_hd τ ⟨hτ.1.le, hτ.2.le⟩
          rw [hhd.deriv]; exact hdu_pos.le
    have hv_mono : MonotoneOn v_ray (Set.Icc t_bot t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t_bot t)
        (fun τ hτ => let ⟨_, _, _, _, _, hhd, _⟩ := hray_hd τ hτ; hhd.continuousAt.continuousWithinAt)
        (fun τ hτ => by
          rw [interior_Icc] at hτ
          let ⟨_, _, _, _, _, hhd, _⟩ := hray_hd τ ⟨hτ.1.le, hτ.2.le⟩
          exact hhd.differentiableAt.differentiableWithinAt)
        fun τ hτ => by
          rw [interior_Icc] at hτ
          let ⟨_, dv, _, hdv_pos, _, hhd, _⟩ := hray_hd τ ⟨hτ.1.le, hτ.2.le⟩
          rw [hhd.deriv]; exact hdv_pos.le
    refine ⟨fun τ hτ => ⟨hu_mono ⟨le_rfl, htb_le⟩ hτ hτ.1, hu_mono hτ ⟨htb_le, le_rfl⟩ hτ.2,
      hv_mono ⟨le_rfl, htb_le⟩ hτ hτ.1, hv_mono hτ ⟨htb_le, le_rfl⟩ hτ.2⟩, ?_⟩
    -- FTC for `deriv u_ray` on `[t_bot, t]`
    have hdu_cont : ContinuousOn (deriv u_ray) (Set.Icc t_bot t) := by
      intro τ hτ
      rcases Set.mem_iUnion.mp (hseg τ hτ) with ⟨j, hw_j⟩
      obtain ⟨hUj_open, _, _, _, _, _, _, _, hΦj_smooth, _, _, _⟩ :=
        collarTransitionPhi4_properties hc0 B H j
      let Φj := collarTransitionPhi4 B H j
      have hcd_pd := contDiffAt_pderiv4_top (μ := 0)
        ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp (γ_x τ)
          (hΦj_smooth.contDiffAt (hUj_open.mem_nhds hw_j)))
      have hev_d : deriv u_ray =ᶠ[𝓝 τ] fun s => pderiv4 0 (fun r => Φj r 0) (γ_x s) := by
        filter_upwards [(hγ_x_hd τ).continuousAt.eventually (hUj_open.mem_nhds hw_j)] with s hs
        have hcd_s : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Φj r 0) (γ_x s) :=
          (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp (γ_x s)
            (hΦj_smooth.contDiffAt (hUj_open.mem_nhds hs))
        have hhd_s : HasDerivAt (fun q => Φj (γ_x q) 0) (pderiv4 0 (fun r => Φj r 0) (γ_x s)) s :=
          (hcd_s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ_x_hd s)
        have hev_s : u_ray =ᶠ[𝓝 s] fun q => Φj (γ_x q) 0 := by
          filter_upwards [(hγ_x_hd s).continuousAt.eventually (hUj_open.mem_nhds hs)] with q hq
          exact (huv_col_chart j (γ_x q) hq).1
        exact (hhd_s.congr_of_eventuallyEq hev_s).deriv
      exact ((hcd_pd.continuousAt.comp (hγ_x_hd τ).continuousAt).congr hev_d.symm).continuousWithinAt
    have hint_ftc : ∫ τ in Set.Icc t_bot t, deriv u_ray τ = u_ray t - u_ray t_bot := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htb_le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => by
          have hτ' : τ ∈ Set.Icc t_bot t := Set.uIcc_of_le htb_le ▸ hτ
          let ⟨du, _, _, _, hhd, _, _⟩ := hray_hd τ hτ'
          rwa [hhd.deriv])
        (hdu_cont.intervalIntegrable_of_Icc htb_le)
    have hdu_intOn : IntegrableOn (deriv u_ray) (Set.Icc t_bot t) volume :=
      hdu_cont.integrableOn_compact isCompact_Icc
    have hdu_nn : ∀ τ ∈ Set.Icc t_bot t, 0 ≤ deriv u_ray τ := by
      intro τ hτ
      let ⟨du, _, hdu_pos, _, hhd, _, _⟩ := hray_hd τ hτ
      rw [hhd.deriv]; exact hdu_pos.le
    have hpt_le : ∀ τ ∈ Set.Icc t_bot t,
        (U_i_conn.indicator (fun w => pderiv4 0 (fun r => Φ r 0) w)) (γ_x τ) ≤ deriv u_ray τ := by
      intro τ hτ
      by_cases hm : γ_x τ ∈ U_i_conn
      · rw [Set.indicator_of_mem hm]
        let ⟨du, _, _, _, hhd, _, heq_i⟩ := hray_hd τ hτ
        rw [hhd.deriv, heq_i hm.2]
      · rw [Set.indicator_of_notMem hm]; exact hdu_nn τ hτ
    calc (∫⁻ τ in Set.Icc t_bot t,
            ENNReal.ofReal ((U_i_conn.indicator (fun w => pderiv4 0 (fun r => Φ r 0) w)) (γ_x τ)))
        ≤ ∫⁻ τ in Set.Icc t_bot t, ENNReal.ofReal (deriv u_ray τ) :=
          setLIntegral_mono' measurableSet_Icc fun τ hτ => ENNReal.ofReal_le_ofReal (hpt_le τ hτ)
      _ = ENNReal.ofReal (∫ τ in Set.Icc t_bot t, deriv u_ray τ) :=
          (ofReal_integral_eq_lintegral_ofReal hdu_intOn
            ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hdu_nn))).symm
      _ = ENNReal.ofReal (u_ray t - u_ray t_bot) := by rw [hint_ftc]
      _ ≤ ENNReal.ofReal (H.u_f - H.u_min) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hb_t := hu_col_bounds (γ_x t) (hseg t ⟨htb_le, le_rfl⟩)
          have hb_0 := hu_col_bounds (γ_x t_bot) (hseg t_bot ⟨le_rfl, htb_le⟩)
          linarith only [hb_t.2, hb_0.1]
  -- 6. Single-pass `L¹` integrability of `∂_0 Φ^0` on `U_i_conn`
  have hint_pd0 : IntegrableOn (fun w => pderiv4 0 (fun r => Φ r 0) w) U_i_conn volume := by
    let F_ind : Vec4 → ℝ := U_i_conn.indicator (fun w => pderiv4 0 (fun r => Φ r 0) w)
    have hF_meas : Measurable F_ind := by
      refine measurable_indicator_of_continuousOn_open4 hUi_open ?_
      intro w hw
      exact (contDiffAt_pderiv4_top (μ := 0)
        ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp w
          (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw.2)))).continuousAt.continuousWithinAt
    have hF_nn : ∀ w : Vec4, 0 ≤ F_ind w := by
      intro w
      by_cases hw : w ∈ U_i_conn
      · simp only [F_ind, Set.indicator_of_mem hw]; exact (hpos_time w hw.2).1.le
      · simp only [F_ind, Set.indicator_of_notMem hw]; exact le_rfl
    refine (integrable_indicator_iff hUi_open.measurableSet).mp ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF_nn)]
    have hmp := measurePreserving_vec4EquivTimeSpatial.symm
    have heq_lint : (∫⁻ w : Vec4, ENNReal.ofReal (F_ind w)) =
        ∫⁻ x' : Vec3, ∫⁻ τ : ℝ, ENNReal.ofReal (F_ind (joinTimeSpatial4 τ x')) := by
      have hcomp := hmp.lintegral_comp (f := fun w => ENNReal.ofReal (F_ind w)) hF_meas.ennreal_ofReal
      rw [← hcomp]
      refine (MeasureTheory.lintegral_prod_symm
        (fun p : ℝ × Vec3 => ENNReal.ofReal (F_ind (vec4EquivTimeSpatial.symm p)))
        (hF_meas.ennreal_ofReal.comp vec4EquivTimeSpatial.symm.measurable).aemeasurable).trans ?_
      refine lintegral_congr fun x' => lintegral_congr fun τ => ?_
      simp [vec4EquivTimeSpatial_symm_apply]
    rw [heq_lint]
    have hfiber_le : ∀ x' : Vec3,
        (∫⁻ τ : ℝ, ENNReal.ofReal (F_ind (joinTimeSpatial4 τ x'))) ≤
        (Metric.ball x_c r_sub).indicator (fun _ => ENNReal.ofReal (H.u_f - H.u_min)) x' := by
      intro x'
      by_cases hxb : x' ∈ Metric.ball x_c r_sub
      · rw [Set.indicator_of_mem hxb]
        let I_x : Set ℝ := {τ : ℝ | joinTimeSpatial4 τ x' ∈ U_collar_conn}
        by_cases hne : I_x.Nonempty
        · have hIx_open : IsOpen I_x :=
            hU_conn_open.preimage (AsymptoticallyKasnerInextendibility.joinTimeSpatialCLE4.continuous.comp
              (continuous_id.prodMk continuous_const))
          have hIx_bdd : BddAbove I_x := ⟨B.f x', fun τ hτ => by
            have hs_eq : spatialProj4 (joinTimeSpatial4 τ x') = x' := by ext j; fin_cases j <;> rfl
            have h0_eq : (joinTimeSpatial4 τ x') 0 = τ := rfl
            have hlt := hτ.1.2.2; exact (by rwa [h0_eq, hs_eq] at hlt : τ < B.f x').le⟩
          let T_sup : ℝ := sSup I_x
          have htb_lt_T : t_bot < T_sup :=
            let ⟨τ₀, hτ₀⟩ := hne; lt_of_lt_of_le hτ₀.2.1 (le_csSup hIx_bdd hτ₀)
          have hIx_sub : I_x ⊆ Set.Ioo t_bot T_sup := by
            intro τ hτ
            obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hIx_open τ hτ
            have hmem_add : τ + δ / 2 ∈ I_x := hδ_sub (by
              rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
              exact half_lt_self hδ_pos)
            exact ⟨hτ.2.1, lt_of_lt_of_le (by linarith only [hδ_pos]) (le_csSup hIx_bdd hmem_add)⟩
          have hdown : ∀ τ ∈ Set.Ioo t_bot T_sup, τ ∈ I_x := by
            intro τ ⟨hτ_gt, hτ_lt⟩
            obtain ⟨t_w, htw_mem, hτ_lt_tw⟩ := (lt_csSup_iff hIx_bdd hne).mp hτ_lt
            have hs_eq : spatialProj4 (joinTimeSpatial4 τ x') = x' := by ext j; fin_cases j <;> rfl
            have htw_s : spatialProj4 (joinTimeSpatial4 t_w x') = x' := by ext j; fin_cases j <;> rfl
            have h0_eq : (joinTimeSpatial4 τ x') 0 = τ := rfl
            have htw_0 : (joinTimeSpatial4 t_w x') 0 = t_w := rfl
            have htw_ug := htw_mem.1
            dsimp [underGraphOpen4] at htw_ug
            have htw_ug' : x' ∈ Metric.ball 0 B.r ∧ -B.ε₀ < t_w ∧ t_w < B.f x' := by
              simpa [htw_s, htw_0] using htw_ug
            have hbot_ug : (joinTimeSpatial4 t_bot x') ∈ underGraphOpen4 B :=
              (hbot_on_ball x' (Metric.ball_subset_closedBall hxb)).1.1
            have hb0 : (joinTimeSpatial4 t_bot x') 0 = t_bot := rfl
            refine ⟨⟨hs_eq.symm ▸ htw_ug'.1, by rw [h0_eq]; linarith [hbot_ug.2.1, hb0],
              by rw [h0_eq, hs_eq]; linarith [htw_ug'.2.2]⟩, hτ_gt, hs_eq.symm ▸ hxb, ?_⟩
            intro s_t hs_t
            rw [hs_eq]
            have hsub_t := htw_mem.2.2.2
            rw [htw_0, htw_s] at hsub_t
            exact hsub_t s_t ⟨hs_t.1, hs_t.2.trans hτ_lt_tw.le⟩
          let t_seq : ℕ → ℝ := fun n => T_sup - (T_sup - t_bot) / ((n : ℝ) + 2)
          have ht_seq_in : ∀ n : ℕ, t_seq n ∈ Set.Ioo t_bot T_sup := by
            intro n
            have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hden_gt : (1 : ℝ) < (n : ℝ) + 2 := by
              have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
            exact ⟨by dsimp [t_seq]; linarith [div_lt_self (sub_pos.mpr htb_lt_T) hden_gt],
              by dsimp [t_seq]; linarith [div_pos (sub_pos.mpr htb_lt_T) hden_pos]⟩
          let g_seq : ℕ → ℝ → ℝ≥0∞ := fun n τ =>
            (Set.Icc t_bot (t_seq n)).indicator
              (fun s => ENNReal.ofReal (F_ind (joinTimeSpatial4 s x'))) τ
          have hg_mono : Monotone g_seq := by
            intro n m hnm τ
            have htn_le : t_seq n ≤ t_seq m := by
              dsimp [t_seq]
              refine sub_le_sub_left ?_ _
              exact div_le_div_of_nonneg_left (sub_pos.mpr htb_lt_T).le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hnm 2)
            dsimp [g_seq]
            by_cases hτ_in : τ ∈ Set.Icc t_bot (t_seq n)
            · rw [Set.indicator_of_mem hτ_in,
                Set.indicator_of_mem (Set.Icc_subset_Icc_right htn_le hτ_in)]
            · rw [Set.indicator_of_notMem hτ_in]; exact bot_le
          have hg_meas : ∀ n : ℕ, Measurable (g_seq n) := fun n =>
            ((ENNReal.measurable_ofReal.comp hF_meas).comp
              (AsymptoticallyKasnerInextendibility.joinTimeSpatialCLE4.continuous.comp
                (continuous_id.prodMk continuous_const)).measurable).indicator measurableSet_Icc
          have hsup_eq : ∀ τ : ℝ, ENNReal.ofReal (F_ind (joinTimeSpatial4 τ x')) = ⨆ n, g_seq n τ := by
            intro τ
            by_cases hτ_ui : joinTimeSpatial4 τ x' ∈ U_i_conn
            · have hτ_ioo : τ ∈ Set.Ioo t_bot T_sup := hIx_sub hτ_ui.1
              obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((T_sup - t_bot) / (T_sup - τ))
              have hτ_le_n : τ ≤ t_seq n₀ := by
                have hpos_d : 0 < T_sup - τ := sub_pos.mpr hτ_ioo.2
                have h1 : (T_sup - t_bot) / ((n₀ : ℝ) + 2) ≤ T_sup - τ := by
                  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n₀ : ℝ) + 2)]
                  have h2 := (div_lt_iff₀ hpos_d).mp hn₀
                  linarith [mul_nonneg hpos_d.le (zero_le_two : (0 : ℝ) ≤ 2)]
                dsimp [t_seq]; linarith
              refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ τ)
              have hmem_n0 : τ ∈ Set.Icc t_bot (t_seq n₀) := ⟨hτ_ioo.1.le, hτ_le_n⟩
              have heq_g0 : g_seq n₀ τ = ENNReal.ofReal (F_ind (joinTimeSpatial4 τ x')) :=
                Set.indicator_of_mem hmem_n0 _
              rw [← heq_g0]
              exact le_iSup (fun n => g_seq n τ) n₀
            · have h0 : ENNReal.ofReal (F_ind (joinTimeSpatial4 τ x')) = 0 := by
                simp [F_ind, Set.indicator_of_notMem hτ_ui]
              have hg0 : ∀ n : ℕ, g_seq n τ = 0 := fun n => by
                dsimp [g_seq]
                by_cases hm : τ ∈ Set.Icc t_bot (t_seq n)
                · rw [Set.indicator_of_mem hm, h0]
                · rw [Set.indicator_of_notMem hm]
              simp [h0, hg0]
          simp_rw [hsup_eq]
          rw [MeasureTheory.lintegral_iSup hg_meas hg_mono]
          refine iSup_le fun n => ?_
          rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
          have htn_Ix : t_seq n ∈ I_x := hdown (t_seq n) (ht_seq_in n)
          have hseg_n : ∀ τ ∈ Set.Icc t_bot (t_seq n), joinTimeSpatial4 τ x' ∈ W_col := by
            have hsub_n := htn_Ix.2.2.2
            have hs_eq : spatialProj4 (joinTimeSpatial4 (t_seq n) x') = x' := by
              ext j; fin_cases j <;> rfl
            have h0_eq : (joinTimeSpatial4 (t_seq n) x') 0 = t_seq n := rfl
            rwa [h0_eq, hs_eq] at hsub_n
          exact (hseg_mono_and_ftc x' (t_seq n) (ht_seq_in n).1.le hseg_n).2
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          have h0 : ∀ τ : ℝ, ENNReal.ofReal (F_ind (joinTimeSpatial4 τ x')) = 0 := by
            intro τ
            have hnot : joinTimeSpatial4 τ x' ∉ U_i_conn := fun h =>
              Set.notMem_empty τ (hne ▸ h.1)
            simp [F_ind, Set.indicator_of_notMem hnot]
          simp [h0]
      · rw [Set.indicator_of_notMem hxb]
        have h0 : ∀ τ : ℝ, ENNReal.ofReal (F_ind (joinTimeSpatial4 τ x')) = 0 := by
          intro τ
          have hnot : joinTimeSpatial4 τ x' ∉ U_i_conn := by
            intro h
            have hs_eq : spatialProj4 (joinTimeSpatial4 τ x') = x' := by ext j; fin_cases j <;> rfl
            exact hxb (hs_eq ▸ h.1.2.2.1)
          simp [F_ind, Set.indicator_of_notMem hnot]
        simp [h0]
    refine lt_of_le_of_lt (lintegral_mono hfiber_le) ?_
    rw [MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet,
      MeasureTheory.setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top MeasureTheory.measure_ball_lt_top
  -- 7. Verify all goals including `E₃` ray membership and compact slice support `K_supp ⊆ O_v`
  refine ⟨i, u_0, δ_u, θ_0, δ_y, τ_small, k_bound, x_c, r_sub, C_χy, E₃, χ_ug, U_i_conn,
    hδ_u_pos, hδ_y_pos, hτ_pos, hKk_τ_le, hr_sub_pos, hC_χy_nn, hu_box, hθ_box,
    hE₃_comp, hE₃_pos, inter_subset_right, hr_sub_in_Br, hUi_open, inter_subset_right,
    hΦ_Ui_open, hχ_cd, fun w => hyc_Icc (w - w_center), hχ_pd_Ui, ?_, hint_pd0, ?_⟩
  · -- `E₃` ray bounds, `U_i_conn` membership, and `χ_ug = 1` for `s_d ≤ 3 * τ_small / 8`
    intro x hx_E3 s_d hs_d
    have hx_E0 : x ∈ E₀ := hx_E3.1
    have hx_slice : x ∈ TubeSlice p₀ s_d := by
      rw [hE₀_eq] at hx_E0
      exact Set.mem_iInter.mp hx_E0.2 ⟨s_d, hs_d⟩
    obtain ⟨hw_U, hu_z, hv_z, hy_z, hbT_z, hv0_z, hv1_z, hv2_z, hv3_z, hvr_lo, hvr_hi⟩ :=
      (hSlice_props s_d hs_d).2 x hx_slice
    refine ⟨hw_U, ?_, hu_z, hv_z, hy_z, hbT_z, hv0_z, hv1_z, hv2_z, hv3_z, hvr_lo, hvr_hi⟩
    intro hs_short
    let w := joinTimeSpatial4 (B.f x - s_d) x
    have hsp_w : spatialProj4 w = x := by ext j; fin_cases j <;> rfl
    have hw0_eq : w 0 = B.f x - s_d := rfl
    have hx_cb3 : dist x x_c ≤ r_sub / 3 := Metric.mem_closedBall.mp hx_E3.2
    have hlip_x : |B.f x - B.f x_c| ≤ τ_small / 16 := by
      calc |B.f x - B.f x_c| = dist (B.f x) (B.f x_c) := (Real.dist_eq _ _).symm
        _ ≤ (B.L_lip : ℝ) * dist x x_c := B.hf_lip.dist_le_mul _ _
        _ ≤ (B.L_lip : ℝ) * r_sub :=
            mul_le_mul_of_nonneg_left (hx_cb3.trans (by linarith only [hr_sub_pos]))
              (NNReal.coe_nonneg B.L_lip)
        _ ≤ τ_small / 16 := by linarith only [hr_sub_lip, hr_sub_pos]
    have ht_gt_bot : t_bot < w 0 := by
      rw [hw0_eq]; dsimp [t_bot, s_bot]
      linarith [(abs_le.mp hlip_x).1, hs_short, hτ_pos]
    have hsp_ball : spatialProj4 w ∈ Metric.ball x_c r_sub := by
      rw [hsp_w, Metric.mem_ball]; linarith only [hx_cb3, hr_sub_pos]
    have hseg_w : ∀ τ ∈ Set.Icc t_bot (w 0), joinTimeSpatial4 τ (spatialProj4 w) ∈ W_col := by
      intro τ ⟨hτ_lo, hτ_hi⟩
      rw [hsp_w]
      let s_τ : ℝ := B.f x - τ
      have hs_τ_mem : s_τ ∈ Set.Ioc (0 : ℝ) τ_small := by
        refine ⟨by dsimp [s_τ]; linarith only [hτ_hi, hw0_eq, hs_d.1], ?_⟩
        dsimp [s_τ, t_bot, s_bot] at *
        linarith [(abs_le.mp hlip_x).2, hτ_lo, hτ_pos]
      have hx_sτ : x ∈ TubeSlice p₀ s_τ := by
        rw [hE₀_eq] at hx_E0
        exact Set.mem_iInter.mp hx_E0.2 ⟨s_τ, hs_τ_mem⟩
      have hw_τ_U := ((hSlice_props s_τ hs_τ_mem).2 x hx_sτ).1
      have hτ_eq : B.f x - s_τ = τ := by dsimp [s_τ]; ring
      rw [hτ_eq] at hw_τ_U
      exact Set.mem_iUnion.mpr ⟨i, hw_τ_U⟩
    have hw_Ui : w ∈ U_i_conn := ⟨⟨hw_U.1, ht_gt_bot, hsp_ball, hseg_w⟩, hw_U⟩
    have hχ_eq1 : χ_ug w = 1 := by
      refine hyc_one (w - w_center) ?_ ?_
      · change -(τ_small / 2) ≤ w 0 - B.f x_c
        rw [hw0_eq]; linarith [(abs_le.mp hlip_x).1, hs_short, hτ_pos]
      · rw [Metric.mem_ball, dist_zero_right]
        have hsp_sub : StrongCosmicCensorship.spatialProj4 (w - w_center) = x - x_c := by
          ext j; fin_cases j <;>
            simp [w, w_center, StrongCosmicCensorship.spatialProj4, joinTimeSpatial4]
        rw [hsp_sub, ← dist_eq_norm]
        linarith only [hx_cb3, hr_sub_pos]
    exact ⟨hw_Ui, hχ_eq1⟩
  · -- Compact slice support `K_supp ⊆ O_v` via compactness of `S²` & monotonicity of `u_col`, `v_col`
    intro bT_lo bT_hi v hv_mem Wb O_v hWb_box
    let S_nz : Set (ℝ × (ℝ × ℝ)) := {x ∈ O_v | Wb (mkNullVec4 x.1 v x.2) ≠ 0}
    let K_supp : Set (ℝ × (ℝ × ℝ)) := closure S_nz
    let Box_slice : Set (ℝ × (ℝ × ℝ)) :=
      Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ×ˢ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y)
    have hSnz_sub : S_nz ⊆ Box_slice := by
      rintro ⟨u_x, y_x⟩ ⟨⟨w, hw_Ui, hw_eq⟩, hnz⟩
      obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply u_x v y_x
      have hv_w : (collarTransitionPhi4 B H i w) 1 = v := by rw [hw_eq, m1]
      have hnz_w : Wb (collarTransitionPhi4 B H i w) ≠ 0 := by rwa [hw_eq]
      obtain ⟨hu_w, hy_w⟩ := hWb_box w hw_Ui hv_w hnz_w
      dsimp only at hw_eq hu_w hy_w
      rw [hw_eq, m0] at hu_w
      rw [hw_eq, m2, m3] at hy_w
      exact ⟨hu_w, hy_w⟩
    have hBox_comp : IsCompact Box_slice := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hK_comp : IsCompact K_supp :=
      hBox_comp.of_isClosed_subset isClosed_closure
        (closure_minimal hSnz_sub hBox_comp.isClosed)
    refine ⟨K_supp, hK_comp, ?_, fun x hx hnot =>
      by_contra fun hnz => hnot (subset_closure ⟨hx, hnz⟩)⟩
    -- Show `K_supp ⊆ O_v`: every cluster point in `closure S_nz` stays inside `O_v`
    intro x_lim hx_lim
    obtain ⟨x_seq, hx_seq_Snz, hx_seq_tend⟩ := mem_closure_iff_seq_limit.mp hx_lim
    have hx_lim_box : x_lim ∈ Box_slice :=
      (closure_minimal hSnz_sub hBox_comp.isClosed) hx_lim
    let z_lim : Vec4 := mkNullVec4 x_lim.1 v x_lim.2
    have hz_lim_tgt : z_lim ∈ (collarChart4 H i).target := by
      obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply x_lim.1 v x_lim.2
      have hu4 : x_lim.1 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
        ⟨by linarith only [hx_lim_box.1.1, hδ_u_pos], by linarith only [hx_lim_box.1.2, hδ_u_pos]⟩
      have hv_ioo : v ∈ Set.Ioo (-H.δ₀) 0 :=
        ⟨by linarith only [hv_mem.1, H.hδ₀_pos], hv_mem.2⟩
      have hy_tgt : angProj4 z_lim ∈ (H.e_chart i).target := by
        refine hθ_box ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        have heq_a : angProj4 z_lim = prodToVec2 x_lim.2 := by
          ext A; fin_cases A <;> simp [z_lim, angProj4, prodToVec2, m2, m3]
        rw [heq_a]
        calc ‖prodToVec2 x_lim.2 - prodToVec2 θ_0‖
            ≤ 2 * dist x_lim.2 θ_0 := norm_prodToVec2_sub_le _ _
          _ ≤ 2 * ((3 / 2 : ℝ) * δ_y) :=
              mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx_lim_box.2) zero_le_two
          _ ≤ 8 * δ_y := by linarith only [hδ_y_pos]
      exact ⟨m0.symm ▸ hu_box hu4, m1.symm ▸ hv_ioo, hy_tgt⟩
    let w_seq : ℕ → Vec4 := fun n => Φ_inv (mkNullVec4 (x_seq n).1 v (x_seq n).2)
    have hw_seq_Ui : ∀ n : ℕ, w_seq n ∈ U_i_conn ∧ Φ (w_seq n) = mkNullVec4 (x_seq n).1 v (x_seq n).2 := by
      intro n
      rcases (hx_seq_Snz n).1 with ⟨w, hw_Ui, hw_eq⟩
      have hinv_eq : w_seq n = w := by dsimp [w_seq, Φ_inv]; rw [← hw_eq]; exact hleft w hw_Ui.2
      exact ⟨hinv_eq.symm ▸ hw_Ui, by rw [hinv_eq]; exact hw_eq⟩
    have hw_seq_box : ∀ n : ℕ, w_seq n ∈ underGraphBox4 B :=
      fun n => underGraphOpen4_subset_box B (hw_seq_Ui n).1.1.1
    obtain ⟨w_lim, hw_lim_box, φ_sub, hφ_mono, hw_sub_tend⟩ :=
      (isCompact_underGraphBox4 B).tendsto_subseq hw_seq_box
    -- Cutoffs keep `w_lim 0 ≥ B.f x_c - 5 * τ_small / 8 > t_bot` and `spatialProj4 w_lim ∈ closedBall x_c (3 * r_sub / 4)`
    have hχ_nz : ∀ n : ℕ, χ_ug (w_seq n) ≠ 0 := by
      intro n h0
      have hWb0 : Wb (mkNullVec4 (x_seq n).1 v (x_seq n).2) = 0 := by
        rw [← (hw_seq_Ui n).2]
        dsimp only [Wb, sphBoxedWeightW4, Φ]
        rw [hleft (w_seq n) (hw_seq_Ui n).1.2, h0]; ring
      exact (hx_seq_Snz n).2 hWb0
    have hw_seq_supp : ∀ n : ℕ,
        B.f x_c - 5 * τ_small / 8 ≤ (w_seq n) 0 ∧
        spatialProj4 (w_seq n) ∈ Metric.closedBall x_c (3 * r_sub / 4) := by
      intro n
      obtain ⟨h0_gt, hsp_cb⟩ := hyc_supp (w_seq n - w_center) (hχ_nz n)
      have h0 : (w_seq n - w_center) 0 = (w_seq n) 0 - B.f x_c := rfl
      have hsp_eq : StrongCosmicCensorship.spatialProj4 (w_seq n - w_center) =
          spatialProj4 (w_seq n) - x_c := by
        ext j; fin_cases j <;>
          simp [w_center, StrongCosmicCensorship.spatialProj4, spatialProj4, joinTimeSpatial4]
      rw [h0] at h0_gt
      rw [Metric.mem_closedBall, dist_zero_right, hsp_eq, ← dist_eq_norm] at hsp_cb
      exact ⟨by linarith only [h0_gt], Metric.mem_closedBall.mpr hsp_cb⟩
    have hw_lim_t_ge : B.f x_c - 5 * τ_small / 8 ≤ w_lim 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp hw_sub_tend)
        (Eventually.of_forall fun n => (hw_seq_supp (φ_sub n)).1)
    have hw_lim_t_gt_bot : t_bot < w_lim 0 := by
      dsimp [t_bot, s_bot]; linarith only [hw_lim_t_ge, hτ_pos]
    have hw_lim_sp_cb : spatialProj4 w_lim ∈ Metric.closedBall x_c (3 * r_sub / 4) :=
      Metric.isClosed_closedBall.mem_of_tendsto
        ((AsymptoticallyKasnerInextendibility.continuous_spatialProj4.tendsto w_lim).comp hw_sub_tend)
        (Eventually.of_forall fun n => (hw_seq_supp (φ_sub n)).2)
    have hw_lim_sp_b : spatialProj4 w_lim ∈ Metric.ball x_c r_sub :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hw_lim_sp_cb) (by linarith only [hr_sub_pos])
    have hw_lim_sp_Br : spatialProj4 w_lim ∈ Metric.ball (0 : Vec3) B.r :=
      hr_sub_in_Br (Metric.ball_subset_closedBall hw_lim_sp_b)
    -- `B.c.symm w_lim = ι ((collarChart4 H i).symm z_lim)` excludes `w_lim 0 = B.f (spatialProj4 w_lim)`
    let q_lim : M := (collarChart4 H i).symm z_lim
    have hq_lim_src : q_lim ∈ (collarChart4 H i).source :=
      (collarChart4 H i).map_target hz_lim_tgt
    let ι_v_fn : (ℝ × (ℝ × ℝ)) → Vec4 := fun p => mkNullVec4 p.1 v p.2
    have hι_v_cont : Continuous ι_v_fn :=
      continuous_mkNullVec4.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hz_sub_tend : Tendsto (fun n => mkNullVec4 (x_seq (φ_sub n)).1 v (x_seq (φ_sub n)).2)
        atTop (nhds z_lim) :=
      (hι_v_cont.tendsto x_lim).comp (hx_seq_tend.comp hφ_mono.tendsto_atTop)
    have hι_lim : ι q_lim = B.c.symm w_lim := by
      have hlhs : Tendsto (fun n => B.c.symm (w_seq (φ_sub n))) atTop (nhds (B.c.symm w_lim)) :=
        (B.c.symm.continuousOn.continuousAt
          (B.c.open_target.mem_nhds (underGraphBox4_subset_target B hw_lim_box))).tendsto.comp hw_sub_tend
      have hrhs : Tendsto (fun n => ι ((collarChart4 H i).symm
          (mkNullVec4 (x_seq (φ_sub n)).1 v (x_seq (φ_sub n)).2))) atTop (nhds (ι q_lim)) := by
        refine (hc0.smooth_emb.continuous.tendsto q_lim).comp ?_
        exact ((collarChart4 H i).symm.continuousOn.continuousAt
          ((collarChart4 H i).open_target.mem_nhds hz_lim_tgt)).tendsto.comp hz_sub_tend
      have heq_n : ∀ n : ℕ,
          B.c.symm (w_seq (φ_sub n)) =
            ι ((collarChart4 H i).symm (mkNullVec4 (x_seq (φ_sub n)).1 v (x_seq (φ_sub n)).2)) := by
        intro n
        rcases (hw_seq_Ui (φ_sub n)).1.2.2 with ⟨q_n, hqn_src, hι_qn⟩
        have hΦ_qn : Φ (w_seq (φ_sub n)) = collarChart4 H i q_n := by
          dsimp only [Φ]
          exact (hΦ_eq_q _ (hw_seq_Ui (φ_sub n)).1.2 q_n hι_qn).2
        rw [← (hw_seq_Ui (φ_sub n)).2, hΦ_qn, (collarChart4 H i).left_inv hqn_src, hι_qn]
      exact tendsto_nhds_unique hrhs (hlhs.congr heq_n)
    have hw_lim_le_f : w_lim 0 ≤ B.f (spatialProj4 w_lim) :=
      le_of_tendsto_of_tendsto
        (((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp hw_sub_tend)
        (((B.hf_lip.continuous.comp
          AsymptoticallyKasnerInextendibility.continuous_spatialProj4).tendsto w_lim).comp hw_sub_tend)
        (Eventually.of_forall fun n => (hw_seq_Ui (φ_sub n)).1.1.1.2.2.le)
    have hw_lim_lt_f : w_lim 0 < B.f (spatialProj4 w_lim) := by
      refine lt_of_le_of_ne hw_lim_le_f fun heq_f => ?_
      have hw_eta : joinTimeSpatial4 (B.f (spatialProj4 w_lim)) (spatialProj4 w_lim) = w_lim := by
        rw [← heq_f]; exact joinTimeSpatial4_eta_local w_lim
      exact B.hgraph_exit (spatialProj4 w_lim) hw_lim_sp_Br ⟨q_lim, by rw [hw_eta, hι_lim]⟩
    have hw_lim_gt_ε : -B.ε₀ < w_lim 0 := by
      have hbot_ug := (hbot_on_ball (spatialProj4 w_lim) (Metric.ball_subset_closedBall hw_lim_sp_b)).1.1
      have hb0 : (bot_map (spatialProj4 w_lim)) 0 = t_bot := rfl
      linarith [hbot_ug.2.1, hb0, hw_lim_t_gt_bot]
    have hw_lim_U : w_lim ∈ collarUnderGraphOpen4 B H i :=
      ⟨⟨hw_lim_sp_Br, hw_lim_gt_ε, hw_lim_lt_f⟩, ⟨q_lim, hq_lim_src, hι_lim⟩⟩
    have hΦ_w_lim : Φ w_lim = z_lim := by
      dsimp only [Φ]
      rw [(hΦ_eq_q w_lim hw_lim_U q_lim hι_lim).2, (collarChart4 H i).right_inv hz_lim_tgt]
    -- Compactness of `[u_0 - 2 δ_u, u_0 + 2 δ_u] × [-(7 H.δ₀ / 16), v] × S²` keeps `[t_bot, w_lim 0]` in `W_col`
    have hw_lim_seg : ∀ τ ∈ Set.Icc t_bot (w_lim 0),
        joinTimeSpatial4 τ (spatialProj4 w_lim) ∈ W_col := by
      intro τ ⟨hτ_lo, hτ_hi⟩
      let K_uv : Set Vec2 :=
        (EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∩
        (EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Set.Icc (-(7 * H.δ₀ / 16)) v
      have hKuv_eq : K_uv = (fun p : ℝ × ℝ => prodToVec2 p) ''
          (Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ×ˢ Set.Icc (-(7 * H.δ₀ / 16)) v) := by
        ext uv
        constructor
        · intro ⟨h0, h1⟩
          refine ⟨(uv 0, uv 1), ⟨h0, h1⟩, ?_⟩
          ext A; fin_cases A <;> rfl
        · rintro ⟨⟨u', v'⟩, ⟨h0, h1⟩, rfl⟩
          exact ⟨h0, h1⟩
      have hKuv_comp : IsCompact K_uv := by
        rw [hKuv_eq]
        have hcont_p2 : Continuous (fun p : ℝ × ℝ => prodToVec2 p) :=
          (LipschitzWith.of_dist_le_mul (K := 2) fun θ₁ θ₂ => by
            rw [dist_eq_norm, NNReal.coe_ofNat]; exact norm_prodToVec2_sub_le θ₁ θ₂).continuous
        exact (isCompact_Icc.prod isCompact_Icc).image hcont_p2
      have hKuv_sub : K_uv ×ˢ (Set.univ : Set S2) ⊆
          {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0} ×ˢ Set.univ := by
        rintro ⟨uv, ϑ⟩ ⟨⟨h0, h1⟩, _⟩
        change u_0 - 2 * δ_u ≤ uv 0 ∧ uv 0 ≤ u_0 + 2 * δ_u at h0
        change -(7 * H.δ₀ / 16) ≤ uv 1 ∧ uv 1 ≤ v at h1
        have hu4 : uv 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
          ⟨by linarith only [h0.1, hδ_u_pos], by linarith only [h0.2, hδ_u_pos]⟩
        exact ⟨⟨hu_box hu4, ⟨by linarith [h1.1, H.hδ₀_pos], lt_of_le_of_lt h1.2 hv_mem.2⟩⟩, trivial⟩
      let K_M : Set M := (fun p : Vec2 × S2 => H.Φ (p.1 0) (p.1 1) p.2) '' (K_uv ×ˢ Set.univ)
      have hKM_comp : IsCompact K_M :=
        (hKuv_comp.prod isCompact_univ).image_of_continuousOn
          (H.hΦ_smooth.continuousOn.mono hKuv_sub)
      have hKM_sub_col : K_M ⊆ H.collarSet := by
        rintro _ ⟨⟨uv, ϑ⟩, hmem, rfl⟩
        obtain ⟨⟨hu_ioo, hv_ioo⟩, _⟩ := hKuv_sub hmem
        exact H.hΦ_mem (uv 0) hu_ioo (uv 1) hv_ioo ϑ
      let L_col : Set M_ext := ι '' K_M
      have hLcol_closed : IsClosed L_col := (hKM_comp.image hc0.smooth_emb.continuous).isClosed
      let τ_n : ℕ → ℝ := fun n => min τ ((w_seq (φ_sub n)) 0)
      have hτ_n_tend : Tendsto τ_n atTop (nhds τ) := by
        have hw0_t : Tendsto (fun n => (w_seq (φ_sub n)) 0) atTop (nhds (w_lim 0)) :=
          ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp hw_sub_tend
        have hmin_t := (tendsto_const_nhds (x := τ)).min hw0_t
        rwa [min_eq_left hτ_hi] at hmin_t
      have hseg_n_tend : Tendsto (fun n => joinTimeSpatial4 (τ_n n) (spatialProj4 (w_seq (φ_sub n))))
          atTop (nhds (joinTimeSpatial4 τ (spatialProj4 w_lim))) :=
        (AsymptoticallyKasnerInextendibility.joinTimeSpatialCLE4.continuous.tendsto _).comp
          (hτ_n_tend.prodMk_nhds
            ((AsymptoticallyKasnerInextendibility.continuous_spatialProj4.tendsto w_lim).comp
              hw_sub_tend))
      have hlim_box : joinTimeSpatial4 τ (spatialProj4 w_lim) ∈ underGraphBox4 B := by
        rw [mem_underGraphBox4_iff]
        have hs : spatialProj4 (joinTimeSpatial4 τ (spatialProj4 w_lim)) = spatialProj4 w_lim := by
          ext j; fin_cases j <;> rfl
        have h0 : (joinTimeSpatial4 τ (spatialProj4 w_lim)) 0 = τ := rfl
        have hbot_ug := (hbot_on_ball (spatialProj4 w_lim) (Metric.ball_subset_closedBall hw_lim_sp_b)).1.1
        have hb0 : (bot_map (spatialProj4 w_lim)) 0 = t_bot := rfl
        have hf_hi := (B.hf_bounds (spatialProj4 w_lim) (Metric.ball_subset_closedBall hw_lim_sp_Br)).2
        exact ⟨⟨by rw [h0]; linarith [hbot_ug.2.1, hb0, hτ_lo],
          by rw [h0]; linarith [hτ_hi, hw_lim_lt_f, hf_hi, B.hε₀_pos]⟩,
          hs.symm ▸ Metric.ball_subset_closedBall hw_lim_sp_Br⟩
      have hcsymm_tend : Tendsto
          (fun n => B.c.symm (joinTimeSpatial4 (τ_n n) (spatialProj4 (w_seq (φ_sub n)))))
          atTop (nhds (B.c.symm (joinTimeSpatial4 τ (spatialProj4 w_lim)))) :=
        (B.c.symm.continuousOn.continuousAt
          (B.c.open_target.mem_nhds (underGraphBox4_subset_target B hlim_box))).tendsto.comp hseg_n_tend
      have hmem_Lcol : ∀ n : ℕ,
          B.c.symm (joinTimeSpatial4 (τ_n n) (spatialProj4 (w_seq (φ_sub n)))) ∈ L_col := by
        intro n
        let wn := w_seq (φ_sub n)
        let xn := spatialProj4 wn
        have hwn_Ui := (hw_seq_Ui (φ_sub n)).1
        have hτn_mem : τ_n n ∈ Set.Icc t_bot (wn 0) :=
          ⟨le_min hτ_lo hwn_Ui.1.2.1.le, min_le_right _ _⟩
        obtain ⟨hmono_n, _⟩ := hseg_mono_and_ftc xn (wn 0) hwn_Ui.1.2.1.le hwn_Ui.1.2.2.2
        obtain ⟨hu_lo_n, hu_hi_n, hv_lo_n, hv_hi_n⟩ := hmono_n (τ_n n) hτn_mem
        have hwn_eta : joinTimeSpatial4 (wn 0) xn = wn := joinTimeSpatial4_eta_local wn
        have hx_bot_W := hbot_on_ball xn (Metric.ball_subset_closedBall hwn_Ui.1.2.2.1)
        obtain ⟨hu_bot_eq, hv_bot_eq⟩ := huv_col_chart i (bot_map xn) hx_bot_W.1
        obtain ⟨hu_top_eq, hv_top_eq⟩ := huv_col_chart i wn hwn_Ui.2
        change u_col (bot_map xn) = (Φ (bot_map xn)) 0 at hu_bot_eq
        change v_col (bot_map xn) = (Φ (bot_map xn)) 1 at hv_bot_eq
        change u_col wn = (Φ wn) 0 at hu_top_eq
        change v_col wn = (Φ wn) 1 at hv_top_eq
        rw [hwn_eta] at hu_hi_n hv_hi_n
        have htop_box := hSnz_sub (hx_seq_Snz (φ_sub n))
        obtain ⟨m0_n, m1_n, _, _⟩ := mkNullVec4_apply (x_seq (φ_sub n)).1 v (x_seq (φ_sub n)).2
        have hΦ0_n : (Φ wn) 0 = (x_seq (φ_sub n)).1 := by rw [(hw_seq_Ui (φ_sub n)).2, m0_n]
        have hΦ1_n : (Φ wn) 1 = v := by rw [(hw_seq_Ui (φ_sub n)).2, m1_n]
        have hwn_τ_W : joinTimeSpatial4 (τ_n n) xn ∈ W_col := hwn_Ui.1.2.2.2 (τ_n n) hτn_mem
        rcases (hW_col_iff _).mp hwn_τ_W with ⟨_, hex_q⟩
        let qn := Classical.choose hex_q
        obtain ⟨hqn_col, hι_qn⟩ := Classical.choose_spec hex_q
        have hu_qn : H.u_coord qn = u_col (joinTimeSpatial4 (τ_n n) xn) := by
          dsimp only [u_col]; simp only [hex_q, ↓reduceDIte]; rfl
        have hv_qn : H.v_coord qn = v_col (joinTimeSpatial4 (τ_n n) xn) := by
          dsimp only [v_col]; simp only [hex_q, ↓reduceDIte]; rfl
        refine ⟨qn, ⟨(prodToVec2 (H.u_coord qn, H.v_coord qn), H.ϑ_coord qn), ?_, ?_⟩, hι_qn⟩
        · refine ⟨⟨?_, ?_⟩, trivial⟩
          · change H.u_coord qn ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u)
            rw [hu_qn]
            exact ⟨by linarith [hu_lo_n, hu_bot_eq, hx_bot_W.2.1.1, hδ_u_pos],
              by linarith [hu_hi_n, hu_top_eq, hΦ0_n, htop_box.1.2]⟩
          · change H.v_coord qn ∈ Set.Icc (-(7 * H.δ₀ / 16)) v
            rw [hv_qn]
            exact ⟨by linarith [hv_lo_n, hv_bot_eq, hx_bot_W.2.2.1],
              by linarith [hv_hi_n, hv_top_eq, hΦ1_n]⟩
        · exact (H.hΦ_right_inv qn hqn_col).2.2
      rcases hLcol_closed.mem_of_tendsto hcsymm_tend (Eventually.of_forall hmem_Lcol) with
        ⟨q_τ, hq_τ_KM, hι_qτ⟩
      rw [hW_col_iff]
      have hs : spatialProj4 (joinTimeSpatial4 τ (spatialProj4 w_lim)) = spatialProj4 w_lim := by
        ext j; fin_cases j <;> rfl
      have h0 : (joinTimeSpatial4 τ (spatialProj4 w_lim)) 0 = τ := rfl
      have hbot_ug := (hbot_on_ball (spatialProj4 w_lim) (Metric.ball_subset_closedBall hw_lim_sp_b)).1.1
      have hb0 : (bot_map (spatialProj4 w_lim)) 0 = t_bot := rfl
      exact ⟨⟨hs.symm ▸ hw_lim_sp_Br, by rw [h0]; linarith [hbot_ug.2.1, hb0, hτ_lo],
        by rw [h0, hs]; linarith [hτ_hi, hw_lim_lt_f]⟩, q_τ, hKM_sub_col hq_τ_KM, hι_qτ⟩
    exact ⟨w_lim, ⟨⟨hw_lim_U.1, hw_lim_t_gt_bot, hw_lim_sp_b, hw_lim_seg⟩, hw_lim_U⟩, hΦ_w_lim⟩

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
