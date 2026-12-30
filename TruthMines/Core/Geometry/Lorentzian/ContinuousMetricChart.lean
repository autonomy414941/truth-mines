module

public import TruthMines.Core.Geometry.Lorentzian.ContinuousMetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous Lorentzian extension charts

Coordinate continuity and the actual pullback of a smooth maximal-atlas
chart along a proper continuous Lorentzian extension. Smooth local inversion
uses the genuine differential of the isometric embedding, whose injectivity
follows from the nondegenerate interior metric.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle Classical
open scoped Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian.C0ExtensionChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
local notation "I₀" => 𝓘(ℝ,E)

theorem chartComponents_continuousOn
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace E M_ext] [IsManifold I₀ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric I₀ M_ext)
    (c : OpenPartialHomeomorph M_ext E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M_ext)
    {ι : Type*} (b : ι → E) (i j : ι) :
    ContinuousOn (fun y => g_ext.chartComponents c b y i j) c.target := by
  intro y hy
  have hp : c.symm y ∈ c.source := c.map_target hy
  have hform : ContMDiffAt I₀ ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun q => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q (g_ext.form q)) (c.symm y) :=
    (contMDiff_zero_iff.mpr g_ext.continuous_form).contMDiffAt
  have hfi : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent 0
      (fun q => TotalSpace.mk' E q (AtlasChart.field c (b i) q)) (c.symm y) :=
    (AtlasChart.field_smooth c hc (b i) hp).of_le zero_le
  have hfj : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent 0
      (fun q => TotalSpace.mk' E q (AtlasChart.field c (b j) q)) (c.symm y) :=
    (AtlasChart.field_smooth c hc (b j) hp).of_le zero_le
  have hpair : ContMDiffAt I₀ ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) 0
      (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M_ext ℝ) q
        (g_ext.form q (AtlasChart.field c (b i) q)
          (AtlasChart.field c (b j) q))) (c.symm y) :=
    hform.clm_bundle_apply₂ hfi hfj
  have hsec : ContMDiffAt I₀ 𝓘(ℝ, ℝ) 0
      (fun q => g_ext.form q (AtlasChart.field c (b i) q)
        (AtlasChart.field c (b j) q)) (c.symm y) :=
    (Bundle.contMDiffAt_section (c.symm y)).mp hpair
  have hsymm : ContMDiffAt I₀ I₀ 0 c.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc hy).of_le zero_le
  exact (hsec.comp y hsymm).continuousAt.continuousWithinAt

omit [CompleteSpace E] in
/-- Any injective continuous linear endomorphism on `E` is a `ContinuousLinearEquiv`. -/
private theorem continuousLinearEquiv_of_injective (L : E →L[ℝ] E)
    (hinj : Function.Injective L) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = L := by
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, by ext v; rfl⟩

/-- Auxiliary inverse map `y ↦ ι⁻¹(c.symm y)` on `c.target ∩ (c.symm ⁻¹' range ι)`. -/
def pullbackChartInvFun
    {M : Type*} {M_ext : Type*} [TopologicalSpace M_ext] (ι : M → M_ext)
    (c : OpenPartialHomeomorph M_ext E) (x_def : M) (y : E) : M :=
  if h : ∃ x : M, ι x = c.symm y then Classical.choose h else x_def

lemma contMDiffAt_pullbackChartInvFun
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₀ ∞ M]
    {g : LorentzianMetric I₀ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace E M_ext] [IsManifold I₀ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric I₀ M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension g g_ext ι)
    (c : OpenPartialHomeomorph M_ext E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M_ext)
    (x_def : M) {y₀ : E}
    (hy₀ : y₀ ∈ c.target ∩ (c.symm ⁻¹' Set.range ι)) :
    ContMDiffAt I₀ I₀ ∞ (pullbackChartInvFun ι c x_def) y₀ := by
  have hex₀ : ∃ x : M, ι x = c.symm y₀ := hy₀.2
  let x₀ : M := Classical.choose hex₀
  have hx₀_eq : ι x₀ = c.symm y₀ := Classical.choose_spec hex₀
  have hx₀_src : ι x₀ ∈ c.source := hx₀_eq ▸ c.map_target hy₀.1
  have hy₀_eq : c (ι x₀) = y₀ := by rw [hx₀_eq, c.right_inv hy₀.1]
  let d₀ := chartAt E x₀
  have hd₀ : d₀ ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀_d : x₀ ∈ d₀.source := mem_chart_source E x₀
  let z₀ : E := d₀ x₀
  have hz₀_t : z₀ ∈ d₀.target := d₀.map_source hx₀_d
  let Φ : E → E := fun z => c (ι (d₀.symm z))
  have hd₀_symm_z₀ : d₀.symm z₀ = x₀ := d₀.left_inv hx₀_d
  have hΦ_z₀ : Φ z₀ = y₀ := by simp [Φ, hd₀_symm_z₀, hy₀_eq]
  have hΦ_smooth_m : ContMDiffAt I₀ I₀ ∞ Φ z₀ := by
    have h1 : ContMDiffAt I₀ I₀ ∞ d₀.symm z₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas hd₀ hz₀_t
    have h2 : ContMDiffAt I₀ I₀ ∞ ι (d₀.symm z₀) :=
      hd₀_symm_z₀ ▸ h_ext.smooth_emb.contMDiffAt
    have h3 : ContMDiffAt I₀ I₀ ∞ c (ι (d₀.symm z₀)) :=
      contMDiffAt_of_mem_maximalAtlas hc (by rw [hd₀_symm_z₀]; exact hx₀_src)
    exact h3.comp z₀ (h2.comp z₀ h1)
  have hΦ_smooth : ContDiffAt ℝ ∞ Φ z₀ := hΦ_smooth_m.contDiffAt
  have hinj_Φ : Function.Injective (fderiv ℝ Φ z₀) := by
    let x₁ : M := d₀.symm z₀
    have hx₁_d : x₁ ∈ d₀.source := d₀.map_target hz₀_t
    have hx₁_src : ι x₁ ∈ c.source := by dsimp [x₁]; rw [hd₀_symm_z₀]; exact hx₀_src
    have h1 : MDifferentiableAt I₀ I₀ d₀.symm z₀ :=
      (contMDiffAt_symm_of_mem_maximalAtlas hd₀ hz₀_t).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I₀ I₀ ι x₁ :=
      h_ext.smooth_emb.contMDiffAt.mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt I₀ I₀ c (ι x₁) :=
      (contMDiffAt_of_mem_maximalAtlas hc hx₁_src).mdifferentiableAt (by simp)
    have hmf_eq : mfderiv I₀ I₀ Φ z₀ =
        (mfderiv I₀ I₀ c (ι x₁)).comp
          ((mfderiv I₀ I₀ ι x₁).comp (mfderiv I₀ I₀ d₀.symm z₀)) := by
      have hcomp1 : MDifferentiableAt I₀ I₀ (fun z => ι (d₀.symm z)) z₀ := h2.comp z₀ h1
      have hcomp2 : mfderiv I₀ I₀ (fun z => ι (d₀.symm z)) z₀ =
          (mfderiv I₀ I₀ ι x₁).comp (mfderiv I₀ I₀ d₀.symm z₀) :=
        mfderiv_comp z₀ h2 h1
      change mfderiv I₀ I₀ (c ∘ fun z => ι (d₀.symm z)) z₀ = _
      rw [mfderiv_comp z₀ h3 hcomp1, hcomp2]
    have hinj_d : Function.Injective (mfderiv I₀ I₀ d₀.symm z₀) := by
      intro u v huv
      have hd_at : MDifferentiableAt I₀ I₀ d₀ x₁ :=
        (contMDiffAt_of_mem_maximalAtlas hd₀ hx₁_d).mdifferentiableAt (by simp)
      have hcomp : mfderiv I₀ I₀ (d₀ ∘ d₀.symm) z₀ =
          (mfderiv I₀ I₀ d₀ x₁).comp (mfderiv I₀ I₀ d₀.symm z₀) :=
        mfderiv_comp z₀ hd_at h1
      have hev : d₀ ∘ d₀.symm =ᶠ[𝓝 z₀] id := by
        filter_upwards [d₀.open_target.mem_nhds hz₀_t] with z hz
        exact d₀.right_inv hz
      have hid : mfderiv I₀ I₀ (d₀ ∘ d₀.symm) z₀ =
          ContinuousLinearMap.id ℝ (TangentSpace I₀ z₀) := by
        rw [hev.mfderiv_eq, mfderiv_id]
        ext w
        rfl
      have hval : (mfderiv I₀ I₀ (d₀ ∘ d₀.symm) z₀) u =
          (mfderiv I₀ I₀ (d₀ ∘ d₀.symm) z₀) v := by
        rw [hcomp]
        exact congrArg (mfderiv I₀ I₀ d₀ x₁) huv
      rw [hid] at hval
      exact hval
    have hinj_ι : Function.Injective (mfderiv I₀ I₀ ι x₁) := by
      intro u v huv
      have hsub : mfderiv I₀ I₀ ι x₁ (u - v) = 0 := by simp [map_sub, huv]
      have hform0 : g.form x₁ (u - v) = 0 := by
        apply ContinuousLinearMap.ext
        intro w
        rw [← h_ext.isometry x₁ (u - v) w, hsub]
        simp
      have huv0 : u - v = 0 := g.nondegenerate x₁ (by rw [hform0, map_zero])
      exact sub_eq_zero.mp huv0
    have hinj_c : Function.Injective (mfderiv I₀ I₀ c (ι x₁)) :=
      (AtlasChart.deriv_invertible c hc hx₁_src).injective
    intro u v huv
    have hm : (mfderiv I₀ I₀ Φ z₀) u = (mfderiv I₀ I₀ Φ z₀) v := by
      rwa [mfderiv_eq_fderiv]
    rw [hmf_eq] at hm
    exact hinj_d (hinj_ι (hinj_c hm))
  obtain ⟨e_Φ, he_Φ⟩ := continuousLinearEquiv_of_injective (fderiv ℝ Φ z₀) hinj_Φ
  have hfderiv_Φ : HasFDerivAt Φ (e_Φ : E →L[ℝ] E) z₀ := by
    rw [he_Φ]
    exact (hΦ_smooth.differentiableAt (by simp)).hasFDerivAt
  let R := hΦ_smooth.toOpenPartialHomeomorph Φ hfderiv_Φ (by simp)
  have hR_src : z₀ ∈ R.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_smooth hfderiv_Φ (by simp)
  have hR_t : y₀ ∈ R.target := by
    rw [← hΦ_z₀]
    exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target hΦ_smooth hfderiv_Φ (by simp)
  have hR_symm_y₀ : R.symm y₀ = z₀ := by
    rw [← hΦ_z₀]
    exact R.left_inv hR_src
  have hR_symm_smooth : ContDiffAt ℝ ∞ R.symm y₀ := by
    have hloc : ContDiffAt ℝ ∞ (hΦ_smooth.localInverse hfderiv_Φ (by simp)) (Φ z₀) :=
      hΦ_smooth.to_localInverse hfderiv_Φ (by simp)
    have heq_symm : (hΦ_smooth.localInverse hfderiv_Φ (by simp)) = R.symm :=
      rfl
    rwa [heq_symm, hΦ_z₀] at hloc
  let U_z : Set E := R.source ∩ (d₀.target ∩ (d₀.symm ⁻¹' (ι ⁻¹' c.source)))
  have hU_z_open : IsOpen U_z :=
    R.open_source.inter
      (d₀.continuousOn_symm.isOpen_inter_preimage d₀.open_target
        (c.open_source.preimage h_ext.smooth_emb.continuous))
  have hz₀_Uz : z₀ ∈ U_z := ⟨hR_src, hz₀_t, by rw [Set.mem_preimage, hd₀_symm_z₀]; exact hx₀_src⟩
  have hnhds : R.target ∩ (R.symm ⁻¹' U_z) ∩ c.target ∈ 𝓝 y₀ :=
    Filter.inter_mem
      (Filter.inter_mem (R.open_target.mem_nhds hR_t)
        (hR_symm_smooth.continuousAt.preimage_mem_nhds
          (hU_z_open.mem_nhds (hR_symm_y₀.symm ▸ hz₀_Uz))))
      (c.open_target.mem_nhds hy₀.1)
  have hev : pullbackChartInvFun ι c x_def =ᶠ[𝓝 y₀] fun y => d₀.symm (R.symm y) := by
    filter_upwards [hnhds] with y ⟨⟨hyR, hyU⟩, _hyc⟩
    let x : M := d₀.symm (R.symm y)
    have hx_src : ι x ∈ c.source := hyU.2.2
    have hΦ_apply : c (ι x) = y := by
      change Φ (R.symm y) = y
      exact R.right_inv hyR
    have hι_eq : ι x = c.symm y := by
      rw [← hΦ_apply, c.left_inv hx_src]
    have hex : ∃ x' : M, ι x' = c.symm y := ⟨x, hι_eq⟩
    dsimp [pullbackChartInvFun]
    simp only [hex, ↓reduceDIte]
    exact h_ext.injective ((Classical.choose_spec hex).trans hι_eq.symm)
  have hcomp_smooth : ContMDiffAt I₀ I₀ ∞ (fun y => d₀.symm (R.symm y)) y₀ :=
    (hR_symm_y₀.symm ▸ contMDiffAt_symm_of_mem_maximalAtlas hd₀ hz₀_t).comp y₀
      hR_symm_smooth.contMDiffAt
  exact hcomp_smooth.congr_of_eventuallyEq hev

/-- Maximal-atlas pullback chart `c ∘ ι` on `M` associated to an extension chart `c` on `M_ext`. -/
def pullbackChart
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₀ ∞ M]
    {g : LorentzianMetric I₀ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace E M_ext] [IsManifold I₀ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric I₀ M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension g g_ext ι)
    (c : OpenPartialHomeomorph M_ext E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M_ext)
    (x_def : M) : OpenPartialHomeomorph M E where
  toFun x := c (ι x)
  invFun := pullbackChartInvFun ι c x_def
  source := ι ⁻¹' c.source
  target := c.target ∩ (c.symm ⁻¹' Set.range ι)
  map_source' x hx := ⟨c.map_source hx, by rw [Set.mem_preimage, c.left_inv hx]; exact ⟨x, rfl⟩⟩
  map_target' y hy := by
    have hex : ∃ x : M, ι x = c.symm y := hy.2
    dsimp [pullbackChartInvFun]
    simp only [hex, ↓reduceDIte]; rw [Set.mem_preimage, Classical.choose_spec hex]
    exact c.map_target hy.1
  left_inv' x hx := by
    have hex : ∃ x' : M, ι x' = c.symm (c (ι x)) := by
      rw [c.left_inv hx]; exact ⟨x, rfl⟩
    dsimp [pullbackChartInvFun]
    simp only [hex, ↓reduceDIte]
    apply h_ext.injective
    rw [Classical.choose_spec hex, c.left_inv hx]
  right_inv' y hy := by
    have hex : ∃ x : M, ι x = c.symm y := hy.2
    dsimp [pullbackChartInvFun]
    simp only [hex, ↓reduceDIte]; rw [Classical.choose_spec hex, c.right_inv hy.1]
  open_source := c.open_source.preimage h_ext.smooth_emb.continuous
  open_target := c.continuousOn_symm.isOpen_inter_preimage c.open_target
    h_ext.isOpenMap.isOpen_range
  continuousOn_toFun := c.continuousOn.comp h_ext.smooth_emb.continuous.continuousOn fun _ hx => hx
  continuousOn_invFun y hy :=
    (contMDiffAt_pullbackChartInvFun h_ext c hc x_def hy).continuousAt.continuousWithinAt

lemma pullbackChart_mem_maximalAtlas
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₀ ∞ M]
    {g : LorentzianMetric I₀ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace E M_ext] [IsManifold I₀ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric I₀ M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension g g_ext ι)
    (c : OpenPartialHomeomorph M_ext E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M_ext)
    (x_def : M) :
    pullbackChart h_ext c hc x_def ∈ IsManifold.maximalAtlas I₀ ∞ M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    exact ((contMDiffAt_of_mem_maximalAtlas hc hx).comp x
      h_ext.smooth_emb.contMDiffAt).contMDiffWithinAt
  · intro y hy
    exact (contMDiffAt_pullbackChartInvFun h_ext c hc x_def hy).contMDiffWithinAt

lemma pullbackChart_symm_ι
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₀ ∞ M]
    {g : LorentzianMetric I₀ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace E M_ext] [IsManifold I₀ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric I₀ M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension g g_ext ι)
    (c : OpenPartialHomeomorph M_ext E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M_ext)
    (x_def : M) {y : E} (hy : y ∈ (pullbackChart h_ext c hc x_def).target) :
    ι ((pullbackChart h_ext c hc x_def).symm y) = c.symm y := by
  have hex : ∃ x : M, ι x = c.symm y := hy.2
  change ι (pullbackChartInvFun ι c x_def y) = c.symm y
  dsimp [pullbackChartInvFun]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

lemma mfderiv_ι_field_pullbackChart
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₀ ∞ M]
    {g : LorentzianMetric I₀ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace E M_ext] [IsManifold I₀ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric I₀ M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension g g_ext ι)
    (c : OpenPartialHomeomorph M_ext E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M_ext)
    (x_def : M) {x : M} (hx : x ∈ (pullbackChart h_ext c hc x_def).source) (u : E) :
    mfderiv I₀ I₀ ι x (AtlasChart.field (pullbackChart h_ext c hc x_def) u x) =
      AtlasChart.field c u (ι x) := by
  let cp := pullbackChart h_ext c hc x_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₀ ∞ M :=
    pullbackChart_mem_maximalAtlas h_ext c hc x_def
  have hx_c : ι x ∈ c.source := hx
  apply (AtlasChart.deriv_invertible c hc hx_c).injective
  have hpush_c : mfderiv I₀ I₀ c (ι x) (AtlasChart.field c u (ι x)) = u :=
    AtlasChart.push_field c hc u hx_c
  have hcomp_diff : mfderiv I₀ I₀ cp x =
      (mfderiv I₀ I₀ c (ι x)).comp (mfderiv I₀ I₀ ι x) :=
    mfderiv_comp x
      ((contMDiffAt_of_mem_maximalAtlas hc hx_c).mdifferentiableAt (by simp))
      (h_ext.smooth_emb.contMDiffAt.mdifferentiableAt (by simp))
  have hpush_cp : mfderiv I₀ I₀ cp x (AtlasChart.field cp u x) = u :=
    AtlasChart.push_field cp hcp u hx
  rw [hcomp_diff] at hpush_cp
  exact hpush_cp.trans hpush_c.symm

/-- The actual everywhere-defined affine-coordinate change, centered at `z₀`. -/
def affineCoordinateChange (A : E ≃L[ℝ] E) (z₀ : E) : OpenPartialHomeomorph E E :=
  ((Homeomorph.subRight z₀).trans A.toHomeomorph).toOpenPartialHomeomorph

end TruthMines.Core.Geometry.Lorentzian.C0ExtensionChart
