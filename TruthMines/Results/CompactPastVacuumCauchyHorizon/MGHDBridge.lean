module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.Statement
public import TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Choquet-Bruhat--Geroch MGHD Bridge for 4D Vacuum Strong Cosmic Censorship

Connects the frozen flagship specification `TruthMines.Results.CompactPastVacuumCauchyHorizon.Statement`
to the unconditional 4D Choquet-Bruhat--Geroch Maximal Globally Hyperbolic Development (MGHD)
theorem in `TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment`:

1. `AsymptoticallyFlatStructure3.nonempty`: every smooth 3-manifold `S` carrying an
   asymptotically flat end structure `E` (`1 ≤ E.numEnds`) is nonempty.
2. `toGHDevelopment4` / `isMaximalGloballyHyperbolicVacuumDevelopment4_of_mghd`: translates
   between `GHDevelopment` / `IsMaximalDevelopment` in `TruthMines.Core.Geometry.Lorentzian.MGHD`
   and `IsMaximalGloballyHyperbolicVacuumDevelopment4` in `StrongCosmicCensorship.Statement`.
3. `exists_maximalGloballyHyperbolicVacuumDevelopment4`: unconditionally proves the MGHD
   existence half of `HasC0W12InextendibleMaximalVacuumDevelopment4 D` for every smooth
   vacuum initial data set `D`.
4. `isFutureC0W12LocExtendible4_iff_of_mghd4` and
   `hasC0W12InextendibleMaximalVacuumDevelopment4_iff`: proves diffeomorphism invariance of
   `IsFutureC0W12LocExtendible4` across all maximal developments of `D`, reducing
   `HasC0W12InextendibleMaximalVacuumDevelopment4 D` identically to
   `¬ IsFutureC0W12LocExtendible4 D_max.metric D_max.orient` on a single MGHD `D_max`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD hiding Vec4
open TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment
open TruthMines.VacuumTrappedSurfaces.CoordinateGaussian

local notation "I₃" => 𝓘(ℝ, Vec3)
local notation "I₄" => 𝓘(ℝ, Vec4)

/-- Every 3-manifold carrying an `AsymptoticallyFlatStructure3` (`1 ≤ numEnds`) is nonempty. -/
theorem AsymptoticallyFlatStructure3.nonempty
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) : Nonempty S := by
  let a₀ : Fin E.numEnds := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one E.one_le_numEnds⟩
  let e₀ : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let x₀ : Vec3 := (E.R₀ + 1) • e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hpos : 0 < E.R₀ + 1 := by linarith [E.hR₀_pos]
  have hx₀_norm : E.R₀ < ‖x₀‖ := by
    rw [show ‖x₀‖ = |E.R₀ + 1| * ‖e₀‖ by simp [x₀, norm_smul], abs_of_pos hpos, he₀, mul_one]
    linarith
  have hx₀_tgt : x₀ ∈ (E.endChart a₀).target := by
    rw [E.endChart_target a₀]; exact hx₀_norm
  exact ⟨(E.endChart a₀).symm x₀⟩

/-- Package an `IsGloballyHyperbolicVacuumDevelopment4` as a `GHDevelopment`. -/
def toGHDevelopment4
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {D : VacuumInitialData Vec3 S}
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {m : SpacelikeMarking g Vec3 S}
    (h : IsGloballyHyperbolicVacuumDevelopment4 D g T m) :
    GHDevelopment.{0, 0, 0, 0} D Vec4 where
  M := M
  metric := g
  vacuum := h.is_vacuum
  orient := T
  marking := m
  future_normal := h.future_normal
  first_form := h.induced_metric_eq
  second_form := h.second_form_eq
  achronal := h.achronal_slice
  cauchy := h.cauchy_slice
  stronglyCausal := h.strongly_causal
  compactDiamonds := h.compact_diamonds

/-- Unpack a `GHDevelopment` into `IsGloballyHyperbolicVacuumDevelopment4`. -/
theorem ofGHDevelopment4
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {D : VacuumInitialData Vec3 S}
    (G : GHDevelopment.{0, 0, 0, 0} D Vec4) :
    IsGloballyHyperbolicVacuumDevelopment4 D G.metric G.orient G.marking where
  is_vacuum := G.vacuum
  strongly_causal := G.stronglyCausal
  compact_diamonds := G.compactDiamonds
  cauchy_slice := G.cauchy
  achronal_slice := G.achronal
  future_normal := G.future_normal
  induced_metric_eq := G.first_form
  second_form_eq := G.second_form

/-- Any Choquet-Bruhat--Geroch `IsMaximalDevelopment` satisfies
`IsMaximalGloballyHyperbolicVacuumDevelopment4` in `Statement.lean`. -/
theorem isMaximalGloballyHyperbolicVacuumDevelopment4_of_mghd
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S] [Nonempty S]
    {D : VacuumInitialData Vec3 S}
    {D_max : GHDevelopment.{0, 0, 0, 0} D Vec4}
    (hmax : IsMaximalDevelopment.{0, 0, 0, 0, 0} D_max) :
    IsMaximalGloballyHyperbolicVacuumDevelopment4 D D_max.metric D_max.orient D_max.marking where
  toDevelopment := ofGHDevelopment4 D_max
  maximal := fun M' ts' ht2 hsc hconn cs' hman g' T' m' hdev' => by
    let _ : TopologicalSpace M' := ts'
    let _ : ChartedSpace Vec4 M' := cs'
    let D' : GHDevelopment.{0, 0, 0, 0} D Vec4 := toGHDevelopment4 hdev'
    obtain ⟨ψ, hψ, _⟩ := choquet_bruhat_geroch_mghd_extends hmax D'
    let e := hψ.openEmbedding.toOpenPartialHomeomorph ψ
    have he_src : e.source = Set.univ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
    have he_coe : (e : M' → D_max.M) = ψ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
    have hsm : ContMDiff I₄ I₄ ∞ ψ := fun x => by
      have := hψ.isometry.1.contMDiffAt (e.open_source.mem_nhds (he_src ▸ mem_univ x))
      rwa [he_coe] at this
    refine ⟨ψ, hsm, hψ.openEmbedding.injective, hψ.openEmbedding.isOpenMap, ?_, ?_, ?_⟩
    · intro x u v
      have h := hψ.isometry.2.2 x (he_src ▸ mem_univ x) u v
      rwa [he_coe] at h
    · intro x
      have h := hψ.preserves_orient x (he_src ▸ mem_univ x)
      rwa [he_coe] at h
    · exact hψ.fixes_marking

/-- **Unconditional MGHD Existence for the Flagship Specification**:
Every smooth connected Hausdorff second-countable nonempty 3-manifold carrying smooth vacuum
initial data `D` admits a 4D Maximal Globally Hyperbolic Einstein Vacuum Development satisfying
`IsMaximalGloballyHyperbolicVacuumDevelopment4`. -/
theorem exists_maximalGloballyHyperbolicVacuumDevelopment4
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [Nonempty S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (D : VacuumInitialData Vec3 S) :
    ∃ (M : Type) (ts : TopologicalSpace M),
      letI : TopologicalSpace M := ts
      ∃ (_ : T2Space M) (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
        (cs : ChartedSpace Vec4 M),
        letI : ChartedSpace Vec4 M := cs
        ∃ (_ : IsManifold I₄ ∞ M)
          (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
          (m : SpacelikeMarking g Vec3 S),
          IsMaximalGloballyHyperbolicVacuumDevelopment4 D g T m := by
  obtain ⟨D_max, hmax⟩ := choquet_bruhat_geroch_mghd_exists D
  exact ⟨D_max.M, D_max.top, D_max.t2, D_max.secondCountable, D_max.connected,
    D_max.charted, D_max.manifold, D_max.metric, D_max.orient, D_max.marking,
    isMaximalGloballyHyperbolicVacuumDevelopment4_of_mghd hmax⟩

/-- Any smooth, injective, open map `f : M₁ → M₂` between smooth 4D Lorentzian manifolds that
pulls back `g₂` to `g₁` has smooth inverse on its open range, hence defines a `IsLocalIsometry`. -/
theorem isLocalIsometry_of_smooth_open_injective4
    {M₁ : Type*} [TopologicalSpace M₁] [Nonempty M₁] [ChartedSpace Vec4 M₁] [IsManifold I₄ ∞ M₁]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace Vec4 M₂] [IsManifold I₄ ∞ M₂]
    (g₁ : LorentzianMetric I₄ M₁) (g₂ : LorentzianMetric I₄ M₂)
    {f : M₁ → M₂} (hsm : ContMDiff I₄ I₄ ∞ f)
    (hinj : Function.Injective f) (hopen : IsOpenMap f)
    (hiso : ∀ (x : M₁) (u v : TangentSpace I₄ x),
      g₂.form (f x) (mfderiv I₄ I₄ f x u) (mfderiv I₄ I₄ f x v) = g₁.form x u v) :
    let h_oe := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hsm.continuous hinj hopen
    g₁.IsLocalIsometry g₂ (h_oe.toOpenPartialHomeomorph f) := by
  intro h_oe
  let e := h_oe.toOpenPartialHomeomorph f
  have he_coe : (e : M₁ → M₂) = f := rfl
  refine ⟨fun x _ => (he_coe ▸ hsm x).contMDiffWithinAt, ?_, fun x _ u v => by
    rw [he_coe]; exact hiso x u v⟩
  intro y₀ hy₀
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy₀
  obtain ⟨x₀, rfl⟩ := hy₀
  let d₀ := chartAt Vec4 x₀
  have hd₀ : d₀ ∈ IsManifold.maximalAtlas I₄ ∞ M₁ := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀_d : x₀ ∈ d₀.source := mem_chart_source Vec4 x₀
  let z₀ : Vec4 := d₀ x₀
  have hz₀_t : z₀ ∈ d₀.target := d₀.map_source hx₀_d
  have hd₀_symm_z₀ : d₀.symm z₀ = x₀ := d₀.left_inv hx₀_d
  let c := chartAt Vec4 (f x₀)
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M₂ := IsManifold.chart_mem_maximalAtlas (f x₀)
  have hfx₀_c : f x₀ ∈ c.source := mem_chart_source Vec4 (f x₀)
  let w₀ : Vec4 := c (f x₀)
  have hw₀_t : w₀ ∈ c.target := c.map_source hfx₀_c
  let Φ : Vec4 → Vec4 := fun z => c (f (d₀.symm z))
  have hΦ_z₀ : Φ z₀ = w₀ := by simp [Φ, hd₀_symm_z₀, w₀]
  have hΦ_smooth : ContDiffAt ℝ ∞ Φ z₀ := by
    have h1 : ContMDiffAt I₄ I₄ ∞ d₀.symm z₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas hd₀ hz₀_t
    have h2 : ContMDiffAt I₄ I₄ ∞ f (d₀.symm z₀) :=
      hd₀_symm_z₀ ▸ hsm.contMDiffAt
    have h3 : ContMDiffAt I₄ I₄ ∞ c (f (d₀.symm z₀)) :=
      contMDiffAt_of_mem_maximalAtlas hc (by rw [hd₀_symm_z₀]; exact hfx₀_c)
    exact (h3.comp z₀ (h2.comp z₀ h1)).contDiffAt
  have hinj_Φ : Function.Injective (fderiv ℝ Φ z₀) := by
    let x₁ : M₁ := d₀.symm z₀
    have hx₁_d : x₁ ∈ d₀.source := d₀.map_target hz₀_t
    have hx₁_c : f x₁ ∈ c.source := by dsimp [x₁]; rw [hd₀_symm_z₀]; exact hfx₀_c
    have h1 : MDifferentiableAt I₄ I₄ d₀.symm z₀ :=
      (contMDiffAt_symm_of_mem_maximalAtlas hd₀ hz₀_t).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I₄ I₄ f x₁ := (hsm x₁).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt I₄ I₄ c (f x₁) :=
      (contMDiffAt_of_mem_maximalAtlas hc hx₁_c).mdifferentiableAt (by simp)
    have hmf_eq : mfderiv I₄ I₄ Φ z₀ =
        (mfderiv I₄ I₄ c (f x₁)).comp
          ((mfderiv I₄ I₄ f x₁).comp (mfderiv I₄ I₄ d₀.symm z₀)) := by
      have h12 : MDifferentiableAt I₄ I₄ (f ∘ (d₀.symm : Vec4 → M₁)) z₀ := h2.comp z₀ h1
      have hc1 := mfderiv_comp z₀ h3 h12
      have hc2 := mfderiv_comp z₀ h2 h1
      exact hc1.trans (congrArg (ContinuousLinearMap.comp (mfderiv I₄ I₄ c (f x₁))) hc2)
    have hinj_d : Function.Injective (mfderiv I₄ I₄ d₀.symm z₀) := by
      intro u v huv
      have hd_at : MDifferentiableAt I₄ I₄ d₀ x₁ :=
        (contMDiffAt_of_mem_maximalAtlas hd₀ hx₁_d).mdifferentiableAt (by simp)
      have hev : ((d₀ : M₁ → Vec4) ∘ (d₀.symm : Vec4 → M₁)) =ᶠ[𝓝 z₀] id := by
        filter_upwards [d₀.open_target.mem_nhds hz₀_t] with z hz
        exact d₀.right_inv hz
      have hval : (mfderiv I₄ I₄ ((d₀ : M₁ → Vec4) ∘ (d₀.symm : Vec4 → M₁)) z₀) u =
          (mfderiv I₄ I₄ ((d₀ : M₁ → Vec4) ∘ (d₀.symm : Vec4 → M₁)) z₀) v :=
        (mfderiv_comp_apply z₀ hd_at h1 u).trans
          ((congrArg (mfderiv I₄ I₄ d₀ x₁) huv).trans (mfderiv_comp_apply z₀ hd_at h1 v).symm)
      rwa [hev.mfderiv_eq, mfderiv_id] at hval
    have hinj_f : Function.Injective (mfderiv I₄ I₄ f x₁) := by
      intro u v huv
      have hsub : mfderiv I₄ I₄ f x₁ (u - v) = 0 := by simp [map_sub, huv]
      have hform0 : g₁.form x₁ (u - v) = 0 := by
        ext w; rw [← hiso x₁ (u - v) w, hsub]; simp
      exact sub_eq_zero.mp (g₁.nondegenerate x₁ (by rw [hform0, map_zero]))
    have hinj_c : Function.Injective (mfderiv I₄ I₄ c (f x₁)) := by
      obtain ⟨J, hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hx₁_c
      intro u v huv
      apply J.injective
      change J.toContinuousLinearMap u = J.toContinuousLinearMap v
      rwa [hJ]
    intro u v huv
    have hm : (mfderiv I₄ I₄ Φ z₀) u = (mfderiv I₄ I₄ Φ z₀) v := by
      rwa [mfderiv_eq_fderiv]
    rw [hmf_eq] at hm
    exact hinj_d (hinj_f (hinj_c hm))
  have hbij : Function.Bijective (fderiv ℝ Φ z₀).toLinearMap :=
    ⟨hinj_Φ, LinearMap.injective_iff_surjective.mp hinj_Φ⟩
  let e_Φ : Vec4 ≃L[ℝ] Vec4 :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hfderiv_Φ : HasFDerivAt Φ (e_Φ : Vec4 →L[ℝ] Vec4) z₀ :=
    (hΦ_smooth.differentiableAt (by simp)).hasFDerivAt
  let R := hΦ_smooth.toOpenPartialHomeomorph Φ hfderiv_Φ (by simp)
  have hR_src : z₀ ∈ R.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_smooth hfderiv_Φ (by simp)
  have hR_t : w₀ ∈ R.target := by
    rw [← hΦ_z₀]
    exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target hΦ_smooth hfderiv_Φ (by simp)
  have hR_symm_w₀ : R.symm w₀ = z₀ := by rw [← hΦ_z₀]; exact R.left_inv hR_src
  have hR_symm_smooth : ContDiffAt ℝ ∞ R.symm w₀ := by
    have hloc := hΦ_smooth.to_localInverse hfderiv_Φ (by simp)
    rwa [hΦ_z₀] at hloc
  let U_z : Set Vec4 := R.source ∩ (d₀.target ∩ (d₀.symm ⁻¹' (f ⁻¹' c.source)))
  have hU_z_open : IsOpen U_z :=
    R.open_source.inter
      (d₀.continuousOn_symm.isOpen_inter_preimage d₀.open_target
        (c.open_source.preimage hsm.continuous))
  have hz₀_Uz : z₀ ∈ U_z := ⟨hR_src, hz₀_t, by rw [mem_preimage, hd₀_symm_z₀]; exact hfx₀_c⟩
  have hw_nhds : R.target ∩ (R.symm ⁻¹' U_z) ∩ c.target ∈ 𝓝 w₀ :=
    Filter.inter_mem
      (Filter.inter_mem (R.open_target.mem_nhds hR_t)
        (hR_symm_smooth.continuousAt.preimage_mem_nhds
          (hU_z_open.mem_nhds (hR_symm_w₀.symm ▸ hz₀_Uz))))
      (c.open_target.mem_nhds hw₀_t)
  have hc_cont : ContinuousAt c (f x₀) :=
    (contMDiffAt_of_mem_maximalAtlas hc hfx₀_c).continuousAt
  have hy_nhds : c.source ∩ (c ⁻¹' (R.target ∩ (R.symm ⁻¹' U_z) ∩ c.target)) ∈ 𝓝 (f x₀) :=
    Filter.inter_mem (c.open_source.mem_nhds hfx₀_c) (hc_cont.preimage_mem_nhds hw_nhds)
  have hev : (e.symm : M₂ → M₁) =ᶠ[𝓝 (f x₀)] fun y => d₀.symm (R.symm (c y)) := by
    filter_upwards [hy_nhds] with y ⟨hyc, ⟨hyR, hyU⟩, _⟩
    let x : M₁ := d₀.symm (R.symm (c y))
    have hfx_c : f x ∈ c.source := hyU.2.2
    have hΦ_apply : c (f x) = c y := R.right_inv hyR
    have hfx_eq : f x = y := c.injOn hfx_c hyc hΦ_apply
    have hyt : y ∈ e.target := by
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨x, hfx_eq⟩
    apply hinj
    rw [show f (e.symm y) = e (e.symm y) from (congrFun he_coe (e.symm y)).symm,
      e.right_inv hyt, hfx_eq]
  have hcomp_smooth : ContMDiffAt I₄ I₄ ∞ (fun y => d₀.symm (R.symm (c y))) (f x₀) :=
    ((hR_symm_w₀.symm ▸ contMDiffAt_symm_of_mem_maximalAtlas hd₀ hz₀_t).comp (f x₀)
      (hR_symm_smooth.contMDiffAt.comp (f x₀)
        (contMDiffAt_of_mem_maximalAtlas hc hfx₀_c)))
  exact (hcomp_smooth.congr_of_eventuallyEq hev).contMDiffWithinAt

/-- A smooth isometric time-orientation-preserving self-map `f : G.M → G.M` of a 4D globally
hyperbolic development `G` fixing `G.marking.map` automatically preserves the chosen future unit
normal `G.marking.normal`. -/
theorem fixes_normal_of_self_marking4
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {D : VacuumInitialData Vec3 S}
    (G : GHDevelopment.{0, 0, 0, 0} D Vec4)
    {f : G.M → G.M} (hsm : ContMDiff I₄ I₄ ∞ f)
    (hiso : ∀ (x : G.M) (u v : TangentSpace I₄ x),
      G.metric.form (f x) (mfderiv I₄ I₄ f x u) (mfderiv I₄ I₄ f x v) = G.metric.form x u v)
    (hori : ∀ x : G.M,
      G.metric.form (f x) (G.orient.field (f x)) (mfderiv I₄ I₄ f x (G.orient.field x)) < 0)
    (hmark : ∀ s : S, f (G.marking.map s) = G.marking.map s) (s : S) :
    mfderiv I₄ I₄ f (G.marking.map s) (G.marking.normal s) = (G.marking.normal s : Vec4) := by
  let p : G.M := G.marking.map s
  have hfp : f p = p := hmark s
  let N₀ : TangentSpace I₄ p := G.marking.normal s
  let L : TangentSpace I₄ p →L[ℝ] TangentSpace I₄ (f p) := mfderiv I₄ I₄ f p
  let N₁ : TangentSpace I₄ p := (L N₀ : Vec4)
  let dm : TangentSpace I₃ s →L[ℝ] TangentSpace I₄ p := mfderiv I₃ I₄ G.marking.map s
  have hdm_fix : ∀ u : TangentSpace I₃ s, (L (dm u) : Vec4) = (dm u : Vec4) := fun u => by
    have hdf : MDifferentiableAt I₄ I₄ f p := (hsm p).mdifferentiableAt (by simp)
    have hdm_diff : MDifferentiableAt I₃ I₄ G.marking.map s :=
      G.marking.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hch : mfderiv I₃ I₄ (f ∘ G.marking.map) s u = L (dm u) :=
      mfderiv_comp_apply s hdf hdm_diff u
    have heq_comp : f ∘ G.marking.map = G.marking.map := funext hmark
    have hch2 : (mfderiv I₃ I₄ (f ∘ G.marking.map) s u : Vec4) = (dm u : Vec4) := by
      rw [heq_comp]
    exact (congrArg (fun v : TangentSpace I₄ (f p) => (v : Vec4)) hch).symm.trans hch2
  have hiso_p : ∀ u v : TangentSpace I₄ p,
      G.metric.form p (L u : Vec4) (L v : Vec4) = G.metric.form p u v := by
    intro u v
    have h0 := hiso p u v
    have hcg : ∀ {q₁ q₂ : G.M}, q₁ = q₂ → ∀ (a b : Vec4),
        G.metric.form q₁ a b = G.metric.form q₂ a b := by
      rintro _ _ rfl _ _; rfl
    exact (hcg hfp.symm (L u) (L v)).trans h0
  let Φ : ℝ × Vec3 →ₗ[ℝ] TangentSpace I₄ p :=
    { toFun := fun cu => cu.1 • N₀ + dm cu.2
      map_add' := fun a b => by simp [add_smul]; abel
      map_smul' := fun r a => by simp [mul_smul, smul_add] }
  have hinj_Φ : Function.Injective Φ := by
    intro a b hab
    have hzero : Φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    let c := (a - b).1
    let u := (a - b).2
    have hcu : c • N₀ + dm u = 0 := hzero
    have hpairN : G.metric.form p N₀ (c • N₀ + dm u) = 0 := by rw [hcu, map_zero]
    have horth_u : G.metric.form p N₀ (dm u) = 0 := G.marking.orth s u
    have hunit : G.metric.form p N₀ N₀ = -1 := G.marking.unit s
    have hc0 : c = 0 := by
      have : c * (-1) + 0 = 0 := by
        simpa [map_add, map_smul, smul_eq_mul, hunit, horth_u] using hpairN
      linarith
    have hdmu0 : dm u = 0 := by simpa [hc0] using hcu
    have hu0 : u = 0 := by
      by_contra hne
      have hpos : 0 < G.metric.form p (dm u) (dm u) := G.marking.spacelike s u hne
      rw [hdmu0, map_zero] at hpos
      exact lt_irrefl 0 hpos
    exact sub_eq_zero.mp (Prod.ext hc0 hu0)
  have hdim : Module.finrank ℝ (ℝ × Vec3) = Module.finrank ℝ (TangentSpace I₄ p) := by
    change Module.finrank ℝ (ℝ × Vec3) = Module.finrank ℝ Vec4
    simp [Module.finrank_prod]
  have hsurj_Φ : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj_Φ
  obtain ⟨⟨c, u⟩, hcu⟩ := hsurj_Φ N₁
  have hN₁_decomp : N₁ = c • N₀ + dm u := hcu.symm
  have hN₁_orth : G.metric.form p N₁ (dm u) = 0 := by
    have h1 : (dm u : TangentSpace I₄ p) = (L (dm u) : Vec4) := (hdm_fix u).symm
    change G.metric.form p (L N₀ : Vec4) (dm u) = 0
    rw [h1, hiso_p N₀ (dm u)]
    exact G.marking.orth s u
  have hu0 : u = 0 := by
    have hguu : G.metric.form p (dm u) (dm u) = 0 := by
      have h1 : G.metric.form p (c • N₀ + dm u) (dm u) = 0 := by
        rwa [← hN₁_decomp]
      have horth_u : G.metric.form p N₀ (dm u) = 0 := G.marking.orth s u
      simpa [map_add, map_smul, smul_eq_mul, horth_u] using h1
    by_contra hne
    have hpos : 0 < G.metric.form p (dm u) (dm u) := G.marking.spacelike s u hne
    linarith
  have hN₁_smul : N₁ = c • N₀ := by simpa [hu0] using hN₁_decomp
  have hN₁_unit : G.metric.form p N₁ N₁ = -1 :=
    (hiso_p N₀ N₀).trans (G.marking.unit s)
  have hcsq : c ^ 2 = 1 := by
    have hunit : G.metric.form p N₀ N₀ = -1 := G.marking.unit s
    have : c * (c * (-1)) = -1 := by
      simpa [hN₁_smul, map_smul, smul_eq_mul, hunit] using hN₁_unit
    nlinarith
  let Tp : TangentSpace I₄ p := G.orient.field p
  have hLTp_tl : G.metric.form p (L Tp : Vec4) (L Tp : Vec4) < 0 :=
    (hiso_p Tp Tp).trans_lt (G.orient.timelike p)
  have hTp_LTp : G.metric.form p (L Tp : Vec4) Tp < 0 := by
    rw [G.metric.symmetric p (L Tp : Vec4) Tp]
    have h0 := hori p
    have hcg : ∀ {q₁ q₂ : G.M}, q₁ = q₂ → ∀ (a : Vec4),
        G.metric.form q₁ (G.orient.field q₁) a =
          G.metric.form q₂ (G.orient.field q₂) a := by
      rintro _ _ rfl _; rfl
    exact (hcg hfp.symm (L Tp)).trans_lt h0
  have hLTp_N₁ : G.metric.form p (L Tp : Vec4) N₁ < 0 :=
    (hiso_p Tp N₀).trans_lt (G.future_normal s)
  have hN₁_nz : N₁ ≠ 0 := by
    intro hz; rw [hz, map_zero] at hN₁_unit; norm_num at hN₁_unit
  have hTp_N₁ : G.metric.form p Tp N₁ < 0 :=
    G.metric.pair_neg_of_future hLTp_tl (G.orient.timelike p) hTp_LTp
      ⟨hN₁_unit.le.trans (by norm_num), hLTp_N₁.le⟩ hN₁_nz
  have hc_pos : 0 < c := by
    have hfn : G.metric.form p Tp N₀ < 0 := G.future_normal s
    have : c * G.metric.form p Tp N₀ < 0 := by
      simpa [hN₁_smul, map_smul, smul_eq_mul] using hTp_N₁
    nlinarith
  have hc1 : c = 1 := by nlinarith
  have hres : (L N₀ : Vec4) = (G.marking.normal s : Vec4) := by
    simpa [N₁, N₀, hc1] using hN₁_smul
  exact hres

/-- Every `IsMaximalGloballyHyperbolicVacuumDevelopment4` is globally Cauchy-fixing isometric to
any Choquet-Bruhat--Geroch `IsMaximalDevelopment`. -/
theorem isCauchyFixingIsometry_of_maximal4
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S] [Nonempty S]
    {D : VacuumInitialData Vec3 S}
    {D_max : GHDevelopment.{0, 0, 0, 0} D Vec4}
    (hmax : IsMaximalDevelopment.{0, 0, 0, 0, 0} D_max)
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
    [ConnectedSpace M'] [ChartedSpace Vec4 M'] [IsManifold I₄ ∞ M']
    {g' : LorentzianMetric I₄ M'} {T' : TimeOrientation g'}
    {m' : SpacelikeMarking g' Vec3 S}
    (hmax' : IsMaximalGloballyHyperbolicVacuumDevelopment4 D g' T' m') :
    ∃ ι : M' → D_max.M, IsCauchyFixingIsometry (toGHDevelopment4 hmax'.toDevelopment) D_max ι := by
  let D' : GHDevelopment.{0, 0, 0, 0} D Vec4 := toGHDevelopment4 hmax'.toDevelopment
  obtain ⟨ι, hι, _⟩ := choquet_bruhat_geroch_mghd_extends hmax D'
  obtain ⟨ψ, hψ_sm, hψ_inj, hψ_open, hψ_iso, hψ_ori, hψ_mark⟩ :=
    hmax'.maximal D_max.M D_max.top D_max.t2 D_max.secondCountable D_max.connected
      D_max.charted D_max.manifold D_max.metric D_max.orient D_max.marking
      (ofGHDevelopment4 D_max)
  let e_ι := hι.openEmbedding.toOpenPartialHomeomorph ι
  have he_src : e_ι.source = Set.univ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have he_coe : (e_ι : M' → D_max.M) = ι :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
  have hι_sm : ContMDiff I₄ I₄ ∞ ι := fun x => by
    have := hι.isometry.1.contMDiffAt (e_ι.open_source.mem_nhds (he_src ▸ mem_univ x))
    rwa [he_coe] at this
  let f : D_max.M → D_max.M := ι ∘ ψ
  have hf_sm : ContMDiff I₄ I₄ ∞ f := hι_sm.comp hψ_sm
  have hf_inj : Function.Injective f := hι.openEmbedding.injective.comp hψ_inj
  have hf_open : IsOpenMap f := hι.openEmbedding.isOpenMap.comp hψ_open
  have hf_iso_pt : ∀ (x : D_max.M) (u v : TangentSpace I₄ x),
      D_max.metric.form (f x) (mfderiv I₄ I₄ f x u) (mfderiv I₄ I₄ f x v) =
        D_max.metric.form x u v := fun x u v => by
    have hd_ι : MDifferentiableAt I₄ I₄ ι (ψ x) := (hι_sm (ψ x)).mdifferentiableAt (by simp)
    have hd_ψ : MDifferentiableAt I₄ I₄ ψ x := (hψ_sm x).mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply x hd_ι hd_ψ u, mfderiv_comp_apply x hd_ι hd_ψ v]
    have h1 := hι.isometry.2.2 (ψ x) (he_src ▸ mem_univ _)
      (mfderiv I₄ I₄ ψ x u) (mfderiv I₄ I₄ ψ x v)
    rw [he_coe] at h1
    exact h1.trans (hψ_iso x u v)
  have hf_ori_pt : ∀ x : D_max.M,
      D_max.metric.form (f x) (D_max.orient.field (f x))
        (mfderiv I₄ I₄ f x (D_max.orient.field x)) < 0 := fun x => by
    have hd_ι : MDifferentiableAt I₄ I₄ ι (ψ x) := (hι_sm (ψ x)).mdifferentiableAt (by simp)
    have hd_ψ : MDifferentiableAt I₄ I₄ ψ x := (hψ_sm x).mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply x hd_ι hd_ψ]
    let vψ := mfderiv I₄ I₄ ψ x (D_max.orient.field x)
    have hvψ_tl : g'.form (ψ x) vψ vψ < 0 :=
      (hψ_iso x _ _).trans_lt (D_max.orient.timelike x)
    have hT'_tl : D_max.metric.form (f x)
        (mfderiv I₄ I₄ ι (ψ x) (T'.field (ψ x)))
        (mfderiv I₄ I₄ ι (ψ x) (T'.field (ψ x))) < 0 := by
      have h := hι.isometry.2.2 (ψ x) (he_src ▸ mem_univ _) (T'.field (ψ x)) (T'.field (ψ x))
      rw [he_coe] at h
      exact h.trans_lt (T'.timelike (ψ x))
    have hT'_T : D_max.metric.form (f x)
        (mfderiv I₄ I₄ ι (ψ x) (T'.field (ψ x)))
        (D_max.orient.field (f x)) < 0 := by
      rw [D_max.metric.symmetric]
      have h := hι.preserves_orient (ψ x) (he_src ▸ mem_univ _)
      rwa [he_coe] at h
    have hv_tl : D_max.metric.form (f x)
        (mfderiv I₄ I₄ ι (ψ x) vψ) (mfderiv I₄ I₄ ι (ψ x) vψ) < 0 := by
      have h := hι.isometry.2.2 (ψ x) (he_src ▸ mem_univ _) vψ vψ
      rw [he_coe] at h
      exact h.trans_lt hvψ_tl
    have hT'_v : D_max.metric.form (f x)
        (mfderiv I₄ I₄ ι (ψ x) (T'.field (ψ x)))
        (mfderiv I₄ I₄ ι (ψ x) vψ) < 0 := by
      have h := hι.isometry.2.2 (ψ x) (he_src ▸ mem_univ _) (T'.field (ψ x)) vψ
      rw [he_coe] at h
      exact h.trans_lt (hψ_ori x)
    have hv_nz : mfderiv I₄ I₄ ι (ψ x) vψ ≠ 0 := by
      intro hz; rw [hz, map_zero] at hv_tl; exact lt_irrefl 0 hv_tl
    exact D_max.metric.pair_neg_of_future hT'_tl (D_max.orient.timelike (f x)) hT'_T
      ⟨hv_tl.le, hT'_v.le⟩ hv_nz
  have hf_mark : ∀ s : S, f (D_max.marking.map s) = D_max.marking.map s := fun s =>
    (congrArg ι (hψ_mark s)).trans (hι.fixes_marking s)
  let _ : Nonempty D_max.M := D_max.nonempty
  let h_oe := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hf_sm.continuous hf_inj hf_open
  have hf_emb : IsCauchyFixingEmbedding D_max D_max f :=
    { openEmbedding := h_oe
      isometry := isLocalIsometry_of_smooth_open_injective4 D_max.metric D_max.metric
        hf_sm hf_inj hf_open hf_iso_pt
      preserves_orient := fun x _ => by
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
        exact hf_ori_pt x
      fixes_marking := hf_mark
      fixes_normal := fixes_normal_of_self_marking4 D_max hf_sm hf_iso_pt hf_ori_pt hf_mark }
  have hdim : Module.finrank ℝ (ℝ × Vec3) = Module.finrank ℝ Vec4 := by
    simp [Module.finrank_prod]
  have hfid : f = _root_.id :=
    IsCauchyFixingEmbedding.unique hdim hf_emb (IsCauchyFixingEmbedding.id D_max)
  exact ⟨ι, hι, fun y => ⟨ψ y, congrFun hfid y⟩⟩

/-- Transfer `IsFutureC0W12LocExtendible4` across a global `IsCauchyFixingIsometry`. -/
theorem isFutureC0W12LocExtendible4_of_isometry4
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {D : VacuumInitialData Vec3 S}
    {D₁ D₂ : GHDevelopment.{0, 0, 0, 0} D Vec4}
    {ϕ : D₁.M → D₂.M} (hϕ : IsCauchyFixingIsometry D₁ D₂ ϕ)
    (hext : IsFutureC0W12LocExtendible4 D₂.metric D₂.orient) :
    IsFutureC0W12LocExtendible4 D₁.metric D₁.orient := by
  obtain ⟨ψ, _hψ, hleft, hright⟩ := IsCauchyFixingIsometry.symm hϕ
  obtain ⟨M_ext, ts, ht2, hsc, hconn, cs, hman, g_ext, ι, hprop, p_ext, hp_ext⟩ := hext
  let _ : TopologicalSpace M_ext := ts
  let _ : ChartedSpace Vec4 M_ext := cs
  let e_ϕ := hϕ.1.openEmbedding.toOpenPartialHomeomorph ϕ
  have he_src : e_ϕ.source = Set.univ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have he_coe : (e_ϕ : D₁.M → D₂.M) = ϕ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
  have hϕ_sm : ContMDiff I₄ I₄ ∞ ϕ := fun x => by
    have := hϕ.1.isometry.1.contMDiffAt (e_ϕ.open_source.mem_nhds (he_src ▸ mem_univ x))
    rwa [he_coe] at this
  let ι₁ : D₁.M → M_ext := ι ∘ ϕ
  have hrange_eq : Set.range ι₁ = Set.range ι := by
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨ϕ x, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨ψ y, by simp [ι₁, hright y]⟩
  have hprop₁ : IsProperC0W12LocExtension4 D₁.metric g_ext ι₁ :=
    { smooth_emb := hprop.smooth_emb.comp hϕ_sm
      injective := hprop.injective.comp hϕ.1.openEmbedding.injective
      isOpenMap := hprop.isOpenMap.comp hϕ.1.openEmbedding.isOpenMap
      proper_range := by rw [hrange_eq]; exact hprop.proper_range
      isometry := fun x u v => by
        have hd_ι := (hprop.smooth_emb (ϕ x)).mdifferentiableAt (by simp)
        have hd_ϕ := (hϕ_sm x).mdifferentiableAt (by simp)
        rw [mfderiv_comp_apply x hd_ι hd_ϕ u, mfderiv_comp_apply x hd_ι hd_ϕ v]
        dsimp only [ι₁, Function.comp_apply]
        rw [hprop.isometry (ϕ x)]
        have h := hϕ.1.isometry.2.2 x (he_src ▸ mem_univ x) u v
        rwa [he_coe] at h
      weak_w12 := hprop.weak_w12 }
  refine ⟨M_ext, ts, ht2, hsc, hconn, cs, hman, g_ext, ι₁, hprop₁, p_ext, ?_⟩
  obtain ⟨hp_not, γ, hγ_sm, hγ1, hγ_tl, hγ_in⟩ := hp_ext
  refine ⟨by rwa [hrange_eq], γ, hγ_sm, hγ1, hγ_tl, fun s hs => ?_⟩
  obtain ⟨y, hy_eq, hy_fut⟩ := hγ_in s hs
  let x : D₁.M := ψ y
  have hϕx : ϕ x = y := hright y
  refine ⟨x, by simp [ι₁, hϕx, hy_eq], ?_⟩
  have hd_ι := (hprop.smooth_emb (ϕ x)).mdifferentiableAt (by simp)
  have hd_ϕ := (hϕ_sm x).mdifferentiableAt (by simp)
  rw [show mfderiv I₄ I₄ ι₁ x (D₁.orient.field x) =
      mfderiv I₄ I₄ ι (ϕ x) (mfderiv I₄ I₄ ϕ x (D₁.orient.field x)) from
    mfderiv_comp_apply x hd_ι hd_ϕ (D₁.orient.field x)]
  have hy_eq_ϕ : ι (ϕ x) = γ s := by rwa [hϕx]
  have hy_fut_ϕ : g_ext.form (ι (ϕ x))
      (mfderiv I₄ I₄ ι (ϕ x) (D₂.orient.field (ϕ x)))
      (curveVelocity (I := I₄) γ s) < 0 := by rwa [hϕx]
  -- pull back `curveVelocity γ s` to `D₂.M` at `ϕ x` using the inverse of `mfderiv ι`?
  -- Even simpler: work directly on `(TangentSpace I₄ (ι (ϕ x)), g_ext.form (ι (ϕ x)))`!
  let u_T₂ := mfderiv I₄ I₄ ι (ϕ x) (D₂.orient.field (ϕ x))
  let u_T₁ := mfderiv I₄ I₄ ι (ϕ x) (mfderiv I₄ I₄ ϕ x (D₁.orient.field x))
  let v_γ := curveVelocity (I := I₄) γ s
  have hu_T₂_tl : g_ext.form (ι (ϕ x)) u_T₂ u_T₂ < 0 := by
    rw [hprop.isometry]; exact D₂.orient.timelike (ϕ x)
  have hu_T₁_tl : g_ext.form (ι (ϕ x)) u_T₁ u_T₁ < 0 := by
    rw [hprop.isometry]
    have h := hϕ.1.isometry.2.2 x (he_src ▸ mem_univ x) (D₁.orient.field x) (D₁.orient.field x)
    rw [he_coe] at h
    exact h.trans_lt (D₁.orient.timelike x)
  have hu_pair : g_ext.form (ι (ϕ x)) u_T₂ u_T₁ < 0 := by
    rw [hprop.isometry]
    have h := hϕ.1.preserves_orient x (he_src ▸ mem_univ x)
    rwa [he_coe] at h
  have hv_tl : g_ext.form (γ s) v_γ v_γ < 0 := hγ_tl s ⟨hs.1, hs.2.le⟩
  -- Same-cone negativity for continuous Lorentzian metric at `γ s = ι (ϕ x)`:
  have hsame : ∀ (q : M_ext) (a b c : TangentSpace I₄ q),
      g_ext.form q a a < 0 → g_ext.form q b b < 0 → g_ext.form q c c < 0 →
      g_ext.form q a b < 0 → g_ext.form q a c < 0 → g_ext.form q b c < 0 := by
    intro q a b c ha hb hc hab hac
    have hperp_pos : ∀ w : TangentSpace I₄ q, w ≠ 0 → g_ext.form q a w = 0 → 0 < g_ext.form q w w := by
      intro w hw haw
      obtain ⟨t₀, _, ht₀⟩ := g_ext.index_one q
      have ha0 : a ≠ 0 := fun hz => by simp [hz] at ha
      have hat₀ : g_ext.form q t₀ a ≠ 0 := fun hz => (not_lt_of_gt ha) (ht₀ a hz ha0)
      let κ := g_ext.form q t₀ w / g_ext.form q t₀ a
      let z := w - κ • a
      have htz : g_ext.form q t₀ z = 0 := by
        simp [z, κ, smul_eq_mul, div_mul_cancel₀ _ hat₀]
      have haz : g_ext.form q a z = -(κ * g_ext.form q a a) := by
        simp [z, haw, smul_eq_mul]
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, map_zero, eq_comm, neg_eq_zero] at haz
        have hκ0 := (mul_eq_zero.mp haz).resolve_right ha.ne
        exact hw (by simpa [z, hκ0] using h0)
      have hzz : g_ext.form q z z = g_ext.form q w w + κ ^ 2 * g_ext.form q a a := by
        simp [z, smul_eq_mul, haw, g_ext.symmetric q w a]; ring
      have hp := ht₀ z htz hz0
      nlinarith [sq_nonneg κ]
    let α := g_ext.form q a b / g_ext.form q a a
    let β := g_ext.form q a c / g_ext.form q a a
    have hα : 0 < α := div_pos_of_neg_of_neg hab ha
    have hβ : 0 < β := div_pos_of_neg_of_neg hac ha
    let wb := b - α • a
    let wc := c - β • a
    have hawb : g_ext.form q a wb = 0 := by simp [wb, α, smul_eq_mul, div_mul_cancel₀ _ ha.ne]
    have hawc : g_ext.form q a wc = 0 := by simp [wc, β, smul_eq_mul, div_mul_cancel₀ _ ha.ne]
    have hwb_nn : g_ext.form q wb wb < α ^ 2 * (-g_ext.form q a a) := by
      have : g_ext.form q b b = g_ext.form q wb wb + α ^ 2 * g_ext.form q a a := by
        have hb_eq : b = wb + α • a := by simp [wb]
        conv_lhs => rw [hb_eq]
        simp [hawb, g_ext.symmetric q wb a, smul_eq_mul]; ring
      linarith
    have hwc_nn : g_ext.form q wc wc < β ^ 2 * (-g_ext.form q a a) := by
      have : g_ext.form q c c = g_ext.form q wc wc + β ^ 2 * g_ext.form q a a := by
        have hc_eq : c = wc + β • a := by simp [wc]
        conv_lhs => rw [hc_eq]
        simp [hawc, g_ext.symmetric q wc a, smul_eq_mul]; ring
      linarith
    have hcomb_orth : g_ext.form q a (β • wb - α • wc) = 0 := by
      simp [hawb, hawc, smul_eq_mul]
    have hcomb_nn : 0 ≤ g_ext.form q (β • wb - α • wc) (β • wb - α • wc) := by
      by_cases hz : β • wb - α • wc = 0
      · simp [hz]
      · exact (hperp_pos _ hz hcomb_orth).le
    have hcomb_eq : g_ext.form q (β • wb - α • wc) (β • wb - α • wc) =
        β ^ 2 * g_ext.form q wb wb - 2 * α * β * g_ext.form q wb wc +
          α ^ 2 * g_ext.form q wc wc := by
      simp [g_ext.symmetric q wc wb, smul_eq_mul]; ring
    have hprod_eq : g_ext.form q b c = g_ext.form q wb wc + α * β * g_ext.form q a a := by
      have hb_eq : b = wb + α • a := by simp [wb]
      have hc_eq : c = wc + β • a := by simp [wc]
      conv_lhs => rw [hb_eq, hc_eq]
      simp [hawb, hawc, g_ext.symmetric q wb a, smul_eq_mul]; ring
    have h1 : β ^ 2 * g_ext.form q wb wb < α ^ 2 * β ^ 2 * (-g_ext.form q a a) := by
      calc β ^ 2 * g_ext.form q wb wb
          < β ^ 2 * (α ^ 2 * (-g_ext.form q a a)) :=
            mul_lt_mul_of_pos_left hwb_nn (sq_pos_of_pos hβ)
        _ = α ^ 2 * β ^ 2 * (-g_ext.form q a a) := by ring
    have h2 : α ^ 2 * g_ext.form q wc wc < α ^ 2 * β ^ 2 * (-g_ext.form q a a) := by
      calc α ^ 2 * g_ext.form q wc wc
          < α ^ 2 * (β ^ 2 * (-g_ext.form q a a)) :=
            mul_lt_mul_of_pos_left hwc_nn (sq_pos_of_pos hα)
        _ = α ^ 2 * β ^ 2 * (-g_ext.form q a a) := by ring
    have hexp : 2 * α * β * g_ext.form q b c =
        2 * α * β * g_ext.form q wb wc - 2 * (α ^ 2 * β ^ 2 * (-g_ext.form q a a)) := by
      rw [hprod_eq]; ring
    have hcomb_eq' : g_ext.form q (β • wb - α • wc) (β • wb - α • wc) =
        β ^ 2 * g_ext.form q wb wb - (2 * α * β * g_ext.form q wb wc) +
          α ^ 2 * g_ext.form q wc wc := by
      rw [hcomb_eq]
    have h2αβ_pos : 0 < 2 * α * β := by positivity
    have hprod_mul : 2 * α * β * g_ext.form q b c < 0 := by
      linarith [hcomb_nn, hcomb_eq', hexp, h1, h2]
    exact neg_of_mul_neg_right hprod_mul h2αβ_pos.le
  have hcg : ∀ {q₁ q₂ : M_ext} (hq : q₁ = q₂) (a b : Vec4),
      g_ext.form q₁ a b < 0 → g_ext.form q₂ a b < 0 := by
    rintro _ _ rfl _ _ h; exact h
  exact hsame (ι (ϕ x)) u_T₂ u_T₁ v_γ hu_T₂_tl hu_T₁_tl (hcg hy_eq_ϕ.symm _ _ hv_tl)
    hu_pair hy_fut_ϕ

/-- **Exact Flagship Reduction Theorem**:
For any smooth vacuum initial data set `D` on a connected Hausdorff second-countable nonempty
smooth 3-manifold `S` and any Choquet-Bruhat--Geroch maximal globally hyperbolic development
`D_max` of `D`, `HasC0W12InextendibleMaximalVacuumDevelopment4 D` holds **if and only if**
`¬ IsFutureC0W12LocExtendible4 D_max.metric D_max.orient`. -/
theorem hasC0W12InextendibleMaximalVacuumDevelopment4_iff
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [Nonempty S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {D : VacuumInitialData Vec3 S}
    {D_max : GHDevelopment.{0, 0, 0, 0} D Vec4}
    (hmax : IsMaximalDevelopment.{0, 0, 0, 0, 0} D_max) :
    HasC0W12InextendibleMaximalVacuumDevelopment4 D ↔
      ¬ IsFutureC0W12LocExtendible4 D_max.metric D_max.orient := by
  constructor
  · intro h
    exact h.2 D_max.M D_max.top D_max.t2 D_max.secondCountable D_max.connected
      D_max.charted D_max.manifold D_max.metric D_max.orient D_max.marking
      (isMaximalGloballyHyperbolicVacuumDevelopment4_of_mghd hmax)
  · intro hnot
    refine ⟨exists_maximalGloballyHyperbolicVacuumDevelopment4 D, ?_⟩
    intro M' ts' ht2 hsc hconn cs' hman g' T' m' hmax' hext'
    let _ : TopologicalSpace M' := ts'
    let _ : ChartedSpace Vec4 M' := cs'
    obtain ⟨ι, hι⟩ := isCauchyFixingIsometry_of_maximal4 hmax hmax'
    obtain ⟨ψ, hψ, _, _⟩ := IsCauchyFixingIsometry.symm hι
    exact hnot (isFutureC0W12LocExtendible4_of_isometry4 hψ hext')

end TruthMines.Results.CompactPastVacuumCauchyHorizon
