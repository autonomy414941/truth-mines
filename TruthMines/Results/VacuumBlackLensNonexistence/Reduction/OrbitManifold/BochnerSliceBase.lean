module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.EquivariantExp
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivariant Normal-Slice Foundations & Horizon Bochner Charts (Seam C1)

Provides the shared geometric infrastructure for Bochner slice charts on both `S.H` and `S.SliceInt`:

1. **Local diffeomorphism helper (`local_diffeo_of_bijective_mfderiv`)** and **continuity of
   isotropy differentials (`continuousAt_mfderiv_isotropy`)**.
2. **Rationality of 1D torus stabilizers (`exists_primitive_of_closed_subgroup_line`)** and
   **Bézout complement (`exists_bezout_complement`)**.
3. **Unified compactness tube lemma (`equivariant_tube_injectivity`)** establishing equivariant
   slice-tube injectivity modulo `Stab(q₀)` for regular orbits, open axes, and horizon poles.
4. **Axial Killing generators on `S.SliceInt` (`ΦSlice₁, ΦSlice₂`) and `S.H` (`ΦH₁, ΦH₂`)**.
5. **Horizon Bochner slice charts (`HorizonRegularChart`, `HorizonPoleChart`)**:
   - Every regular point on `S.H` has trivial stabilizer `(2πℤ)²` and a free `T² × (-δ, δ)` tube.
   - Every pole on `S.H` has exact stabilizer `S¹_v + (2πℤ)²` for a primitive `v : ℤ × ℤ`, an
     isolated pole orbit, and an orthogonal polar normal-exponential slice chart with `π`-rotation
     reflection.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Matrix Set Topology
open scoped Classical ContDiff Manifold

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction
open TruthMines.Results.WeylBlackLens

attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

noncomputable section

/-! ## Section 1: Local Diffeomorphisms, Isotropy Continuity, Rationality & Tube Lemma -/

section SlicePrimitives

/-- Helper: a smooth map `f : E → N` on an open set `s` between finite-dimensional smooth
manifolds of equal dimension with bijective `mfderiv f x₀` restricts to a smooth diffeomorphism
on a small ball `ball x₀ η ⊆ s`. -/
theorem local_diffeo_of_bijective_mfderiv
    {E F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → N} {s : Set E} {x₀ : E}
    (hs_open : IsOpen s) (hx₀ : x₀ ∈ s)
    (hf_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s)
    (hf_bij : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x₀)) :
    ∃ (η : ℝ) (U : Set N) (g : N → E),
      0 < η ∧ Metric.ball x₀ η ⊆ s ∧ IsOpen U ∧ f x₀ ∈ U ∧
      f '' Metric.ball x₀ η = U ∧
      Set.InjOn f (Metric.ball x₀ η) ∧
      (∀ x ∈ Metric.ball x₀ η, g (f x) = x) ∧
      (∀ y ∈ U, f (g y) = y) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f (Metric.ball x₀ η) ∧
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g U ∧
      (∀ x ∈ Metric.ball x₀ η, Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) := by
  let c := chartAt F (f x₀)
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ N := IsManifold.chart_mem_maximalAtlas (f x₀)
  have hx₀c : f x₀ ∈ c.source := mem_chart_source F (f x₀)
  let W : Set E := s ∩ f ⁻¹' c.source
  have hW_open : IsOpen W := hf_sm.continuousOn.isOpen_inter_preimage hs_open c.open_source
  have hx₀W : x₀ ∈ W := ⟨hx₀, hx₀c⟩
  let φ : E → F := fun x => c (f x)
  have hf_at : ∀ x ∈ W, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := fun x hx =>
    hf_sm.contMDiffAt (hs_open.mem_nhds hx.1)
  have hc_at : ∀ x ∈ W, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (c : N → F) (f x) := fun x hx =>
    contMDiffAt_of_mem_maximalAtlas hc hx.2
  have hφ_at : ∀ x ∈ W, ContDiffAt ℝ ∞ φ x := fun x hx =>
    contMDiffAt_iff_contDiffAt.mp ((hc_at x hx).comp x (hf_at x hx))
  have hφ_sm : ContDiffAt ℝ ∞ φ x₀ := hφ_at x₀ hx₀W
  have hφ_bij : Function.Bijective (fderiv ℝ φ x₀) := by
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, F))
      x₀ ((hc_at x₀ hx₀W).mdifferentiableAt (by simp)) ((hf_at x₀ hx₀W).mdifferentiableAt (by simp))
    have hfd : fderiv ℝ φ x₀ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x₀ :=
      (mfderiv_eq_fderiv (f := φ) (x := x₀)).symm
    rw [hfd]
    change Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ((c : N → F) ∘ f) x₀)
    rw [hcomp]
    have hinv := AtlasChart.deriv_invertible c hc hx₀c
    have hc_bij : Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (c : N → F) (f x₀)) :=
      ⟨hinv.injective, hinv.surjective⟩
    exact hc_bij.comp hf_bij
  let L : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ φ x₀).toLinearMap hφ_bij).toContinuousLinearEquiv
  have hfd_L : HasFDerivAt φ (L : E →L[ℝ] F) x₀ :=
    (hφ_sm.differentiableAt (by simp)).hasFDerivAt
  have hstr : HasStrictFDerivAt φ (L : E →L[ℝ] F) x₀ :=
    hφ_sm.hasStrictFDerivAt' hfd_L (by simp)
  let e : OpenPartialHomeomorph E F := hstr.toOpenPartialHomeomorph φ
  have hx₀_e : x₀ ∈ e.source := hstr.mem_toOpenPartialHomeomorph_source
  -- Continuous invertibility of `fderiv ℝ φ x` near `x₀` via `‖eL ∘ dφ_x - id‖ < 1`
  have hdet_ev : ∀ᶠ x in 𝓝 x₀, Function.Bijective (fderiv ℝ φ x) := by
    let eL : F ≃L[ℝ] E := L.symm
    have hcont_d : ContinuousAt (fun x => eL.toContinuousLinearMap.comp (fderiv ℝ φ x)) x₀ :=
      (ContinuousLinearMap.compL ℝ E F E eL.toContinuousLinearMap).continuous.continuousAt.comp
        (hφ_sm.continuousAt_fderiv (by simp))
    have hid : eL.toContinuousLinearMap.comp (fderiv ℝ φ x₀) = ContinuousLinearMap.id ℝ E := by
      ext v
      have h1 : fderiv ℝ φ x₀ v = L v := by rw [hfd_L.fderiv]; rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h1, eL]
      exact L.symm_apply_apply v
    have hball : ∀ᶠ x in 𝓝 x₀,
        ‖eL.toContinuousLinearMap.comp (fderiv ℝ φ x) - ContinuousLinearMap.id ℝ E‖ < 1 := by
      have h := hcont_d.eventually (Metric.isOpen_ball.mem_nhds
        (show eL.toContinuousLinearMap.comp (fderiv ℝ φ x₀) ∈
          Metric.ball (ContinuousLinearMap.id ℝ E) 1 by rw [hid]; exact Metric.mem_ball_self zero_lt_one))
      filter_upwards [h] with x hx
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    filter_upwards [hball] with x hx
    have hinj : Function.Injective (fderiv ℝ φ x) := fun a b hab => by
      by_contra hne
      have hnz : a - b ≠ 0 := sub_ne_zero.mpr hne
      have h0 : (eL.toContinuousLinearMap.comp (fderiv ℝ φ x)) (a - b) = 0 := by
        simp [map_sub, hab]
      have hle : ‖(eL.toContinuousLinearMap.comp (fderiv ℝ φ x) - ContinuousLinearMap.id ℝ E) (a - b)‖ ≤
          ‖eL.toContinuousLinearMap.comp (fderiv ℝ φ x) - ContinuousLinearMap.id ℝ E‖ * ‖a - b‖ :=
        ContinuousLinearMap.le_opNorm _ _
      simp only [_root_.sub_apply, h0, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at hle
      have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hnz
      nlinarith
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  have hmem_eW : ∀ᶠ x in 𝓝 x₀, x ∈ e.source ∧ x ∈ W :=
    (e.open_source.inter hW_open).mem_nhds ⟨hx₀_e, hx₀W⟩
  have hall : ∀ᶠ x in 𝓝 x₀, (x ∈ e.source ∧ x ∈ W) ∧ Function.Bijective (fderiv ℝ φ x) :=
    hmem_eW.and hdet_ev
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hall
  have hball_sub_src : Metric.ball x₀ η ⊆ e.source := fun x hx => (hη_sub hx).1.1
  have hball_sub_W : Metric.ball x₀ η ⊆ W := fun x hx => (hη_sub hx).1.2
  have hball_sub_s : Metric.ball x₀ η ⊆ s := fun x hx => (hball_sub_W hx).1
  let V : Set F := e '' Metric.ball x₀ η
  have hV_open : IsOpen V := e.isOpen_image_of_subset_source Metric.isOpen_ball hball_sub_src
  let U : Set N := c.source ∩ c ⁻¹' V
  have hU_open : IsOpen U := c.continuousOn_toFun.isOpen_inter_preimage c.open_source hV_open
  have hfx₀_U : f x₀ ∈ U := ⟨hx₀c, ⟨x₀, Metric.mem_ball_self hη_pos, rfl⟩⟩
  have himg : f '' Metric.ball x₀ η = U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hball_sub_W hx).2, ⟨x, hx, rfl⟩⟩
    · rintro ⟨hyc, ⟨x, hx, hxy⟩⟩
      refine ⟨x, hx, c.injOn (hball_sub_W hx).2 hyc hxy⟩
  have hinj : Set.InjOn f (Metric.ball x₀ η) := fun x₁ hx₁ x₂ hx₂ h12 =>
    e.injOn (hball_sub_src hx₁) (hball_sub_src hx₂) (congrArg c h12)
  let g : N → E := fun y => e.symm (c y)
  have hleft : ∀ x ∈ Metric.ball x₀ η, g (f x) = x := fun x hx =>
    e.left_inv (hball_sub_src hx)
  have hright : ∀ y ∈ U, f (g y) = y := fun y hy => by
    rw [← himg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hleft x hx]
  have hf_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f (Metric.ball x₀ η) := hf_sm.mono hball_sub_s
  have hg_on : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g U := fun y hy => by
    rw [← himg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hφ_x : ContDiffAt ℝ ∞ φ x := hφ_at x (hball_sub_W hx)
    have hbij_x : Function.Bijective (fderiv ℝ φ x) := (hη_sub hx).2
    let Lx : E ≃L[ℝ] F :=
      (LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap hbij_x).toContinuousLinearEquiv
    have hfd_x : HasFDerivAt φ (Lx : E →L[ℝ] F) x :=
      (hφ_x.differentiableAt (by simp)).hasFDerivAt
    have hev_inv : e.symm =ᶠ[𝓝 (φ x)] hφ_x.localInverse hfd_x (by simp) := by
      have hx_e : x ∈ e.source := hball_sub_src hx
      have h1 : ∀ᶠ z in 𝓝 (φ x), z ∈ e.target :=
        e.open_target.mem_nhds (by simpa [e] using e.map_source hx_e)
      have h2 : ∀ᶠ z in 𝓝 (φ x), φ (hφ_x.localInverse hfd_x (by simp) z) = z :=
        (hφ_x.hasStrictFDerivAt' hfd_x (by simp)).eventually_right_inverse
      have h3 : ∀ᶠ z in 𝓝 (φ x), hφ_x.localInverse hfd_x (by simp) z ∈ e.source :=
        (hφ_x.to_localInverse hfd_x (by simp)).continuousAt.eventually
          (by
            rw [hφ_x.localInverse_apply_image hfd_x (by simp)]
            exact e.open_source.mem_nhds hx_e)
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      have h4 : e (hφ_x.localInverse hfd_x (by simp) z) = z := hz2
      calc e.symm z = e.symm (e (hφ_x.localInverse hfd_x (by simp) z)) := by rw [h4]
        _ = hφ_x.localInverse hfd_x (by simp) z := e.left_inv hz3
    have he_at : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm (c (f x)) :=
      contMDiffAt_iff_contDiffAt.mpr
        ((hφ_x.to_localInverse hfd_x (by simp)).congr_of_eventuallyEq hev_inv)
    exact (he_at.comp (f x) (hc_at x (hball_sub_W hx))).contMDiffWithinAt
  have hbij_all : ∀ x ∈ Metric.ball x₀ η, Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) := by
    intro x hx
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, F))
      x ((hc_at x (hball_sub_W hx)).mdifferentiableAt (by simp))
      ((hf_at x (hball_sub_W hx)).mdifferentiableAt (by simp))
    have hfd : fderiv ℝ φ x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x :=
      (mfderiv_eq_fderiv (f := φ) (x := x)).symm
    have hφ_b : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ((c : N → F) ∘ f) x) := by
      change Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)
      rw [← hfd]; exact (hη_sub hx).2
    rw [hcomp] at hφ_b
    have hinj_f : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) := fun a b hab =>
      hφ_b.1 (congrArg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (c : N → F) (f x)) hab)
    exact ⟨hinj_f, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj_f⟩
  exact ⟨η, U, g, hη_pos, hball_sub_s, hU_open, hfx₀_U, himg, hinj, hleft, hright, hf_on, hg_on, hbij_all⟩

/-- Helper: `mfderiv` of `f : E → N` bijective everywhere on an open set `D` implies `f '' D` is open. -/
theorem isOpen_image_of_bijective_mfderiv
    {E F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → N} {D : Set E} (hD_open : IsOpen D)
    (hf_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f D)
    (hf_bij : ∀ x ∈ D, Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    IsOpen (f '' D) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxD, rfl⟩
  obtain ⟨ηx, Ux, gx, hηx_pos, hball_sub, hUx_open, hfx_Ux, _, _, hleft, hright, _, hgx_sm, _⟩ :=
    local_diffeo_of_bijective_mfderiv hdim hD_open hxD hf_sm (hf_bij x hxD)
  let W : Set N := Ux ∩ gx ⁻¹' Metric.ball x ηx
  have hW_open : IsOpen W := hgx_sm.continuousOn.isOpen_inter_preimage hUx_open Metric.isOpen_ball
  have hfx_W : f x ∈ W := ⟨hfx_Ux, by
    rw [Set.mem_preimage, hleft x (Metric.mem_ball_self hηx_pos)]
    exact Metric.mem_ball_self hηx_pos⟩
  refine Filter.mem_of_superset (hW_open.mem_nhds hfx_W) fun y ⟨hyU, hyB⟩ => ?_
  exact ⟨gx y, hball_sub hyB, hright y hyU⟩

/-- Continuity of the isotropy differential `x ↦ mfderiv (act x) q₀ v` along a smooth family
fixing `q₀`. -/
theorem continuousAt_mfderiv_isotropy
    {P E N : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (act : P → N → N)
    (hsm : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : P × N => act z.1 z.2))
    {q₀ : N} {x₀ : P}
    (hfix : ∀ x : P, act x q₀ = q₀)
    (v : TangentSpace 𝓘(ℝ, E) q₀) :
    ContinuousAt (fun x : P => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (act x) q₀ v : E)) x₀ := by
  let c := chartAt E q₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N := IsManifold.chart_mem_maximalAtlas q₀
  have hq₀c : q₀ ∈ c.source := mem_chart_source E q₀
  let F : P × E → E := fun z => c (act z.1 (c.symm z.2))
  let W : Set (P × E) := {z : P × E | z.2 ∈ c.target ∧ act z.1 (c.symm z.2) ∈ c.source}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {z : P × E | z.2 ∈ c.target} := c.open_target.preimage continuous_snd
    have hcont_act : ContinuousOn (fun z : P × E => act z.1 (c.symm z.2)) {z : P × E | z.2 ∈ c.target} :=
      hsm.continuous.comp_continuousOn
        (continuous_fst.continuousOn.prodMk (c.continuousOn_invFun.comp continuous_snd.continuousOn (fun _ hz => hz)))
    exact hcont_act.isOpen_inter_preimage h1 c.open_source
  have hmem_W : ∀ x : P, (x, c q₀) ∈ W := fun x =>
    ⟨c.map_source hq₀c, by rw [c.left_inv hq₀c, hfix x]; exact hq₀c⟩
  have hF_cd_at : ∀ z ∈ W, ContDiffAt ℝ ∞ F z := fun z hz => by
    have hc_symm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c.symm : E → N) z.2 :=
      contMDiffAt_symm_of_mem_maximalAtlas hc hz.1
    have hlift : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) ∞
        (fun w : P × E => (w.1, c.symm w.2)) z :=
      contMDiffAt_fst.prodMk (hc_symm.comp z contMDiffAt_snd)
    have hact_lift : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun w : P × E => act w.1 (c.symm w.2)) z :=
      hsm.contMDiffAt.comp z hlift
    have hc_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c : N → E) (act z.1 (c.symm z.2)) :=
      contMDiffAt_of_mem_maximalAtlas hc hz.2
    have hF_m : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F z :=
      hc_at.comp z hact_lift
    have h := (contMDiffAt_iff.mp hF_m).2
    simpa [extChartAt, contDiffWithinAt_univ, Function.comp_def] using h
  have hF_cd : ContDiffAt ℝ ∞ F (x₀, c q₀) := hF_cd_at (x₀, c q₀) (hmem_W x₀)
  have hfd_cont : ContinuousAt (fun x : P => fderiv ℝ F (x, c q₀) (0, v)) x₀ := by
    have hcur : ContinuousAt (fun x : P => (x, c q₀)) x₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h1 : ContinuousAt (fun x : P => fderiv ℝ F (x, c q₀)) x₀ :=
      ContinuousAt.comp (g := fderiv ℝ F) (f := fun x : P => (x, c q₀))
        (hF_cd.continuousAt_fderiv (by simp)) hcur
    exact (ContinuousLinearMap.apply ℝ E (0, v)).continuous.continuousAt.comp h1
  have heq : ∀ x : P, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (act x) q₀ v : E) =
      fderiv ℝ F (x, c q₀) (0, v) := fun x => by
    have hact_x_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (act x) :=
      hsm.comp ((contMDiff_const (c := x)).prodMk contMDiff_id)
    have hmd_x : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (act x) q₀ :=
      hact_x_sm.mdifferentiable (by simp) q₀
    have hwr : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) q₀ (act x) = fun u => F (x, u) := by
      funext u
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, hfix x, c, F]
      rfl
    have hmf_eq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (act x) q₀ v : E) =
        fderiv ℝ (fun u => F (x, u)) (c q₀) v := by
      rw [mfderiv]
      simp only [hmd_x, ↓reduceIte]
      have hrg : Set.range (𝓘(ℝ, E) : E → E) = Set.univ := by simp
      rw [hwr, hrg, fderivWithin_univ]
      rfl
    have hcomp : HasFDerivAt (fun u => F (x, u))
        ((fderiv ℝ F (x, c q₀)).comp (ContinuousLinearMap.inr ℝ P E)) (c q₀) := by
      have h1 : HasFDerivAt F (fderiv ℝ F (x, c q₀)) (x, c q₀) :=
        ((hF_cd_at (x, c q₀) (hmem_W x)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun u : E => (x, u)) (ContinuousLinearMap.inr ℝ P E) (c q₀) :=
        (hasFDerivAt_const x (c q₀)).prodMk (hasFDerivAt_id (c q₀))
      exact h1.comp (c q₀) h2
    rw [hmf_eq, hcomp.fderiv]
    rfl
  exact hfd_cont.congr (Filter.Eventually.of_forall fun x => (heq x).symm)

/-- Bézout complement for any primitive integer vector `v ∈ ℤ²`:
there exists `u ∈ ℤ²` with `v.1 * u.2 - v.2 * u.1 = 1`. -/
theorem exists_bezout_complement (v : ℤ × ℤ) (hv : PrimitiveLatticeVec v) :
    ∃ u : ℤ × ℤ, v.1 * u.2 - v.2 * u.1 = 1 := by
  refine ⟨(-Int.gcdB v.1 v.2, Int.gcdA v.1 v.2), ?_⟩
  have h := Int.gcd_eq_gcd_ab v.1 v.2
  have hg : Int.gcd v.1 v.2 = 1 := hv
  rw [hg] at h
  push_cast at h
  linarith

/-- Rationality of 1D torus stabilizers: if a proper closed `2π`-periodic additive subgroup
`K ⊆ ℝ × ℝ` contains a real line `{t • (c₁, c₂) | t ∈ ℝ}` with `(c₁, c₂) ≠ (0, 0)`, then that
line is spanned by a primitive integer vector `v ∈ ℤ²`. -/
theorem exists_primitive_of_closed_subgroup_line
    (K : Set (ℝ × ℝ))
    (hK_closed : IsClosed K)
    (hK_zero : (0, 0) ∈ K)
    (hK_add : ∀ x y, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_neg : ∀ x, x ∈ K → -x ∈ K)
    (hK_per1 : (2 * Real.pi, 0) ∈ K)
    (hK_per2 : (0, 2 * Real.pi) ∈ K)
    (hK_proper : K ≠ Set.univ)
    {c₁ c₂ : ℝ} (hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hK_line : ∀ t : ℝ, (t * c₁, t * c₂) ∈ K) :
    ∃ v : ℤ × ℤ, PrimitiveLatticeVec v ∧
      c₁ * (v.2 : ℝ) = c₂ * (v.1 : ℝ) ∧
      ∀ t : ℝ, (t * (v.1 : ℝ), t * (v.2 : ℝ)) ∈ K := by
  have hK_zsmul : ∀ (n : ℤ) (x : ℝ × ℝ), x ∈ K → ((n : ℝ) * x.1, (n : ℝ) * x.2) ∈ K := by
    intro n x hx
    have hnat : ∀ k : ℕ, ((k : ℝ) * x.1, (k : ℝ) * x.2) ∈ K := by
      intro k
      induction k with
      | zero => simpa using hK_zero
      | succ k ih =>
        have h1 := hK_add _ _ ih hx
        convert h1 using 1
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
    cases n with
    | ofNat k => exact hnat k
    | negSucc k =>
      have h1 := hK_neg _ (hnat (k + 1))
      convert h1 using 1
      ext <;> simp only [Int.cast_negSucc, Prod.fst_neg, Prod.snd_neg] <;> push_cast <;> ring
  have hK_per : ∀ m n : ℤ, ((m : ℝ) * (2 * Real.pi), (n : ℝ) * (2 * Real.pi)) ∈ K := fun m n => by
    have h1 := hK_zsmul m (2 * Real.pi, 0) hK_per1
    have h2 := hK_zsmul n (0, 2 * Real.pi) hK_per2
    have h3 := hK_add _ _ h1 h2
    simpa using h3
  by_cases hc1 : c₁ = 0
  · have hc2 : c₂ ≠ 0 := hc_ne.resolve_left (not_not.mpr hc1)
    refine ⟨(0, 1), by simp [PrimitiveLatticeVec], by simp [hc1], fun t => ?_⟩
    simpa [hc1, div_mul_cancel₀ _ hc2] using hK_line (t / c₂)
  by_cases hc2 : c₂ = 0
  · refine ⟨(1, 0), by simp [PrimitiveLatticeVec], by simp [hc2], fun t => ?_⟩
    simpa [hc2, div_mul_cancel₀ _ hc1] using hK_line (t / c₁)
  -- Both `c₁ ≠ 0` and `c₂ ≠ 0`. Show `(c₁, c₂)` has rational slope!
  by_cases hrat : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ) * c₂ = (b : ℝ) * c₁
  · obtain ⟨a, b, hab_ne, hab_eq⟩ := hrat
    let g : ℕ := Int.gcd a b
    have hg_pos : 0 < g := by
      rcases hab_ne with ha | hb
      · exact Int.gcd_pos_of_ne_zero_left b ha
      · exact Int.gcd_pos_of_ne_zero_right a hb
    have hg_ne : (g : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hg_pos.ne'
    have hg_r : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    obtain ⟨v₁, hv₁⟩ := Int.gcd_dvd_left a b
    obtain ⟨v₂, hv₂⟩ := Int.gcd_dvd_right a b
    have hprim : PrimitiveLatticeVec (v₁, v₂) := by
      change Int.gcd v₁ v₂ = 1
      have h1 : g * Int.gcd v₁ v₂ = g := by
        calc g * Int.gcd v₁ v₂ = (g : ℤ).natAbs * Int.gcd v₁ v₂ := by simp
          _ = Int.gcd ((g : ℤ) * v₁) ((g : ℤ) * v₂) := (Int.gcd_mul_left (g : ℤ) v₁ v₂).symm
          _ = Int.gcd a b := by rw [← hv₁, ← hv₂]
          _ = g := rfl
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using h1)
    have hslope : c₁ * (v₂ : ℝ) = c₂ * (v₁ : ℝ) := by
      have ha_r : (a : ℝ) = (g : ℝ) * (v₁ : ℝ) := by exact_mod_cast hv₁
      have hb_r : (b : ℝ) = (g : ℝ) * (v₂ : ℝ) := by exact_mod_cast hv₂
      rw [ha_r, hb_r] at hab_eq
      exact mul_left_cancel₀ hg_r (by linarith)
    refine ⟨(v₁, v₂), hprim, hslope, fun t => ?_⟩
    have h1 := hK_line (t * (v₁ : ℝ) / c₁)
    have hfst : t * (v₁ : ℝ) / c₁ * c₁ = t * (v₁ : ℝ) := div_mul_cancel₀ _ hc1
    have hsnd : t * (v₁ : ℝ) / c₁ * c₂ = t * (v₂ : ℝ) := by
      field_simp [hc1]; linear_combination -t * hslope
    rwa [hfst, hsnd] at h1
  · exfalso
    push Not at hrat
    let α : ℝ := c₂ / c₁
    -- For every `ε > 0`, find `δ ≠ 0` with `|δ| < ε` and `(0, δ) ∈ K` via pigeonhole.
    have hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, δ ≠ 0 ∧ |δ| < ε ∧ (0, δ) ∈ K := by
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / ε)
      have hN_pos : 0 < N := by
        have hpos : 0 < 2 * Real.pi / ε := div_pos (by linarith [Real.pi_pos]) hε
        exact_mod_cast hpos.trans hN
      have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      let f : Fin (N + 1) → Fin N := fun k =>
        ⟨Nat.floor (Int.fract ((k.1 : ℝ) * α) * N), by
          have hfr : Int.fract ((k.1 : ℝ) * α) < 1 := Int.fract_lt_one _
          have hmul : Int.fract ((k.1 : ℝ) * α) * N < (N : ℝ) := by nlinarith
          exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hNr.le)).mpr hmul⟩
      have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
      obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hfl_eq : Nat.floor (Int.fract ((k₁.1 : ℝ) * α) * N) =
          Nat.floor (Int.fract ((k₂.1 : ℝ) * α) * N) := congrArg Fin.val hfeq
      have hdiff_fr : |Int.fract ((k₁.1 : ℝ) * α) - Int.fract ((k₂.1 : ℝ) * α)| < 1 / (N : ℝ) := by
        have h1lo := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((k₁.1 : ℝ) * α)) hNr.le)
        have h1hi := Nat.lt_floor_add_one (Int.fract ((k₁.1 : ℝ) * α) * N)
        have h2lo := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((k₂.1 : ℝ) * α)) hNr.le)
        have h2hi := Nat.lt_floor_add_one (Int.fract ((k₂.1 : ℝ) * α) * N)
        rw [hfl_eq] at h1lo h1hi
        rw [abs_lt]
        constructor
        · rw [← neg_div, div_lt_iff₀ hNr]; linarith
        · rw [lt_div_iff₀ hNr]; linarith
      let a : ℤ := (k₁.1 : ℤ) - (k₂.1 : ℤ)
      let b : ℤ := ⌊(k₁.1 : ℝ) * α⌋ - ⌊(k₂.1 : ℝ) * α⌋
      have ha_ne : a ≠ 0 := by
        intro h0
        have : (k₁.1 : ℤ) = (k₂.1 : ℤ) := sub_eq_zero.mp h0
        exact hne (Fin.ext (by exact_mod_cast this))
      let δ : ℝ := ((a : ℝ) * α - (b : ℝ)) * (2 * Real.pi)
      have hδ_ne : δ ≠ 0 := by
        intro h0
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        have h1 : (a : ℝ) * α = (b : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h2pi)
        have h2 : (a : ℝ) * c₂ = (b : ℝ) * c₁ := by
          dsimp only [α] at h1
          have := congrArg (· * c₁) h1
          rwa [mul_assoc, div_mul_cancel₀ _ hc1] at this
        exact hrat a b (Or.inl ha_ne) h2
      have hδ_lt : |δ| < ε := by
        have hfr_id : (a : ℝ) * α - (b : ℝ) =
            Int.fract ((k₁.1 : ℝ) * α) - Int.fract ((k₂.1 : ℝ) * α) := by
          simp only [a, b, Int.fract]; push_cast; ring
        have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
        rw [show δ = (Int.fract ((k₁.1 : ℝ) * α) - Int.fract ((k₂.1 : ℝ) * α)) * (2 * Real.pi)
          by rw [← hfr_id], abs_mul, abs_of_pos h2pi_pos]
        have h1 : |Int.fract ((k₁.1 : ℝ) * α) - Int.fract ((k₂.1 : ℝ) * α)| * (2 * Real.pi) <
            (1 / (N : ℝ)) * (2 * Real.pi) :=
          mul_lt_mul_of_pos_right hdiff_fr h2pi_pos
        have h2 : (1 / (N : ℝ)) * (2 * Real.pi) < ε := by
          rw [one_div_mul_eq_div, div_lt_iff₀ hNr]
          have := (div_lt_iff₀ hε).mp hN
          linarith
        exact h1.trans h2
      have hδ_mem : (0, δ) ∈ K := by
        have hL := hK_line ((a : ℝ) * (2 * Real.pi) / c₁)
        have hP := hK_neg _ (hK_per a b)
        have hsum := hK_add _ _ hL hP
        convert hsum using 1
        ext
        · dsimp only [Prod.fst_add, Prod.fst_neg]
          rw [div_mul_cancel₀ _ hc1]; ring
        · dsimp only [Prod.snd_add, Prod.snd_neg, δ, α]
          field_simp [hc1]; ring
      exact ⟨δ, hδ_ne, hδ_lt, hδ_mem⟩
    -- Hence `K` is dense in `ℝ × ℝ`, so `K = univ`, contradiction!
    apply hK_proper
    rw [Set.eq_univ_iff_forall]
    intro p
    rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ_ne, hδ_lt, hδ_mem⟩ := hsmall ε hε
    let m : ℤ := ⌊(p.2 - p.1 * α) / δ⌋
    let q : ℝ × ℝ := (p.1, p.1 * α + (m : ℝ) * δ)
    have hq_mem : q ∈ K := by
      have hL := hK_line (p.1 / c₁)
      have hM := hK_zsmul m (0, δ) hδ_mem
      have hsum := hK_add _ _ hL hM
      convert hsum using 1
      ext
      · simp [q, div_mul_cancel₀ _ hc1]
      · simp [q, α]; field_simp [hc1]
    refine ⟨q, hq_mem, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simp [q, hε], ?_⟩
    rw [Real.dist_eq]
    have hfl_lo : (m : ℝ) ≤ (p.2 - p.1 * α) / δ := Int.floor_le _
    have hfl_hi : (p.2 - p.1 * α) / δ < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hrem : |p.2 - q.2| ≤ |δ| := by
      dsimp only [q]
      have hdiff : p.2 - (p.1 * α + (m : ℝ) * δ) = ((p.2 - p.1 * α) / δ - (m : ℝ)) * δ := by
        field_simp [hδ_ne]; ring
      rw [hdiff, abs_mul]
      have hfrac_nonneg : 0 ≤ (p.2 - p.1 * α) / δ - (m : ℝ) := by linarith
      have hfrac_le : (p.2 - p.1 * α) / δ - (m : ℝ) ≤ 1 := by linarith
      rw [abs_of_nonneg hfrac_nonneg]
      nlinarith [abs_nonneg δ]
    exact lt_of_le_of_lt hrem hδ_lt

/-- Integer `2π`-periodicity for any bi-periodic action `ℝ → ℝ → N → N`. -/
theorem periodic_z_action {N : Type*} (act : ℝ → ℝ → N → N)
    (hper1 : ∀ θ₁ θ₂ q, act (θ₁ + 2 * Real.pi) θ₂ q = act θ₁ θ₂ q)
    (hper2 : ∀ θ₁ θ₂ q, act θ₁ (θ₂ + 2 * Real.pi) q = act θ₁ θ₂ q)
    (m n : ℤ) (θ₁ θ₂ : ℝ) (q : N) :
    act (θ₁ + m * (2 * Real.pi)) (θ₂ + n * (2 * Real.pi)) q = act θ₁ θ₂ q := by
  have h1 : ∀ (k : ℤ) (a b : ℝ), act (a + k * (2 * Real.pi)) b q = act a b q := by
    intro k
    induction k using Int.induction_on with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      have heq : a + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (a + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [heq, hper1, ih]
    | pred k ih =>
      intro a b
      have heq : a + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          a + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper1, heq, ih]
  have h2 : ∀ (k : ℤ) (a b : ℝ), act a (b + k * (2 * Real.pi)) q = act a b q := by
    intro k
    induction k using Int.induction_on with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      have heq : b + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (b + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [heq, hper2, ih]
    | pred k ih =>
      intro a b
      have heq : b + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          b + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper2, heq, ih]
  rw [h1, h2]

/-- Unified compactness tube lemma for a continuous `2π`-periodic `U(1)²`-action on a Hausdorff
space `N`: local transverse injectivity implies global tube injectivity modulo `Stab(q₀)`. -/
theorem equivariant_tube_injectivity
    {N V : Type*} [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (act : ℝ → ℝ → N → N)
    (hact_cont : Continuous (fun p : (ℝ × ℝ) × N => act p.1.1 p.1.2 p.2))
    (_hact_zero : ∀ q, act 0 0 q = q)
    (hact_add : ∀ a₁ a₂ b₁ b₂ q, act (a₁ + b₁) (a₂ + b₂) q = act a₁ a₂ (act b₁ b₂ q))
    (hact_per1 : ∀ θ₁ θ₂ q, act (θ₁ + 2 * Real.pi) θ₂ q = act θ₁ θ₂ q)
    (hact_per2 : ∀ θ₁ θ₂ q, act θ₁ (θ₂ + 2 * Real.pi) q = act θ₁ θ₂ q)
    (q₀ : N)
    (sliceMap : V → N) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hslice_cont : ContinuousOn sliceMap (Metric.ball 0 r₀))
    (hslice_zero : sliceMap 0 = q₀)
    (hslice_inj : Set.InjOn sliceMap (Metric.ball 0 r₀))
    (R : ℝ → ℝ → V → V)
    (hR_norm : ∀ θ₁ θ₂ w, act θ₁ θ₂ q₀ = q₀ → ‖R θ₁ θ₂ w‖ = ‖w‖)
    (hR_equiv : ∀ θ₁ θ₂ w, act θ₁ θ₂ q₀ = q₀ → w ∈ Metric.ball 0 r₀ →
      act θ₁ θ₂ (sliceMap w) = sliceMap (R θ₁ θ₂ w))
    (η : ℝ) (hη_pos : 0 < η) (hη_le : η ≤ r₀)
    (hlocal : ∀ x₁ x₂ : ℝ, |x₁| < η → |x₂| < η →
      ∀ w w' : V, w ∈ Metric.ball 0 η → w' ∈ Metric.ball 0 η →
        act x₁ x₂ (sliceMap w) = sliceMap w' → act x₁ x₂ q₀ = q₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧
      ∀ (θ₁ θ₂ : ℝ) (w w' : V), w ∈ Metric.ball 0 δ → w' ∈ Metric.ball 0 δ →
        act θ₁ θ₂ (sliceMap w) = sliceMap w' →
        act θ₁ θ₂ q₀ = q₀ ∧ R θ₁ θ₂ w = w' := by
  have hper_z := periodic_z_action act hact_per1 hact_per2
  -- Reduce any `(θ₁, θ₂)` modulo `(2πℤ)²` into `[0, 2π]²`
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let K : Set (ℝ × ℝ) := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ (g : ℝ × ℝ) (w w' : V),
      g ∈ K ∧ w ∈ Metric.ball 0 (min η (1 / ((n : ℝ) + 1))) ∧
      w' ∈ Metric.ball 0 (min η (1 / ((n : ℝ) + 1))) ∧
      act g.1 g.2 (sliceMap w) = sliceMap w' ∧ act g.1 g.2 q₀ ≠ q₀ := by
    intro n
    let δn : ℝ := min η (1 / ((n : ℝ) + 1))
    have hδn_pos : 0 < δn := lt_min hη_pos (by positivity)
    have hδn_le : δn ≤ η := min_le_left _ _
    obtain ⟨θ₁, θ₂, w, w', hw, hw', heq, hbad⟩ := hno δn hδn_pos hδn_le
    have hnotfix : act θ₁ θ₂ q₀ ≠ q₀ := by
      intro hfix
      apply hbad hfix
      have hw_r : w ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball (hδn_le.trans hη_le) hw
      have hw'_r : w' ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball (hδn_le.trans hη_le) hw'
      have hRw_r : R θ₁ θ₂ w ∈ Metric.ball 0 r₀ := by
        rw [Metric.mem_ball, dist_zero_right, hR_norm θ₁ θ₂ w hfix]
        simpa [Metric.mem_ball, dist_zero_right] using hw_r
      exact hslice_inj hRw_r hw'_r ((hR_equiv θ₁ θ₂ w hfix hw_r).symm.trans heq)
    let m₁ : ℤ := ⌊θ₁ / (2 * Real.pi)⌋
    let m₂ : ℤ := ⌊θ₂ / (2 * Real.pi)⌋
    let g₁ : ℝ := θ₁ - (m₁ : ℝ) * (2 * Real.pi)
    let g₂ : ℝ := θ₂ - (m₂ : ℝ) * (2 * Real.pi)
    have hg_K : (g₁, g₂) ∈ K := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have := Int.floor_le (θ₁ / (2 * Real.pi))
        have := (le_div_iff₀ h2pi_pos).mp this; dsimp only [g₁, m₁]; linarith
      · have := Int.lt_floor_add_one (θ₁ / (2 * Real.pi))
        have := (div_lt_iff₀ h2pi_pos).mp this; dsimp only [g₁, m₁]; linarith
      · have := Int.floor_le (θ₂ / (2 * Real.pi))
        have := (le_div_iff₀ h2pi_pos).mp this; dsimp only [g₂, m₂]; linarith
      · have := Int.lt_floor_add_one (θ₂ / (2 * Real.pi))
        have := (div_lt_iff₀ h2pi_pos).mp this; dsimp only [g₂, m₂]; linarith
    have hact_eq : ∀ q : N, act g₁ g₂ q = act θ₁ θ₂ q := fun q => by
      have h1 := hper_z (-m₁) (-m₂) θ₁ θ₂ q
      have hg1 : θ₁ + ((-m₁ : ℤ) : ℝ) * (2 * Real.pi) = g₁ := by dsimp only [g₁]; push_cast; ring
      have hg2 : θ₂ + ((-m₂ : ℤ) : ℝ) * (2 * Real.pi) = g₂ := by dsimp only [g₂]; push_cast; ring
      rwa [hg1, hg2] at h1
    exact ⟨(g₁, g₂), w, w', hg_K, hw, hw', by rwa [hact_eq], by rwa [hact_eq]⟩
  choose g w w' hgK hw hw' heq hnotfix using hex
  obtain ⟨g₀, _, φ, hφ_mono, hφ_tend⟩ := hK_comp.isSeqCompact hgK
  have hw_tend : Tendsto (fun k => w (φ k)) atTop (𝓝 (0 : V)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk => ?_⟩
    have h1 : dist (w (φ k)) 0 < min η (1 / (((φ k : ℕ) : ℝ) + 1)) := hw (φ k)
    have h2 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
    have h3 : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (h3.trans hN.le))
  have hw'_tend : Tendsto (fun k => w' (φ k)) atTop (𝓝 (0 : V)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk => ?_⟩
    have h1 : dist (w' (φ k)) 0 < min η (1 / (((φ k : ℕ) : ℝ) + 1)) := hw' (φ k)
    have h2 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
    have h3 : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (h3.trans hN.le))
  have hslice_at0 : ContinuousAt sliceMap 0 :=
    hslice_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  have hsl_w : Tendsto (fun k => sliceMap (w (φ k))) atTop (𝓝 q₀) := by
    rw [← hslice_zero]; exact hslice_at0.tendsto.comp hw_tend
  have hsl_w' : Tendsto (fun k => sliceMap (w' (φ k))) atTop (𝓝 q₀) := by
    rw [← hslice_zero]; exact hslice_at0.tendsto.comp hw'_tend
  have hact_tend : Tendsto (fun k => act (g (φ k)).1 (g (φ k)).2 (sliceMap (w (φ k))))
      atTop (𝓝 (act g₀.1 g₀.2 q₀)) :=
    (hact_cont.continuousAt (x := (g₀, q₀))).tendsto.comp (hφ_tend.prodMk_nhds hsl_w)
  have hact_tend' : Tendsto (fun k => act (g (φ k)).1 (g (φ k)).2 (sliceMap (w (φ k))))
      atTop (𝓝 q₀) := by
    simpa only [heq] using hsl_w'
  have hg₀_fix : act g₀.1 g₀.2 q₀ = q₀ := tendsto_nhds_unique hact_tend hact_tend'
  -- Pick `k` large so `|g(φ k) - g₀| < η`
  have hg_ev : ∀ᶠ k in atTop, |(g (φ k)).1 - g₀.1| < η ∧ |(g (φ k)).2 - g₀.2| < η := by
    have h1 := (continuous_fst.continuousAt.tendsto.comp hφ_tend).eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos (x := g₀.1)))
    have h2 := (continuous_snd.continuousAt.tendsto.comp hφ_tend).eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos (x := g₀.2)))
    filter_upwards [h1, h2] with k hk1 hk2
    exact ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hk1,
      by simpa [Metric.mem_ball, Real.dist_eq] using hk2⟩
  obtain ⟨k, hk1, hk2⟩ := hg_ev.exists
  let x₁ : ℝ := (g (φ k)).1 - g₀.1
  let x₂ : ℝ := (g (φ k)).2 - g₀.2
  have hwk_η : w (φ k) ∈ Metric.ball 0 η :=
    Metric.ball_subset_ball (min_le_left _ _) (hw (φ k))
  have hw'k_η : w' (φ k) ∈ Metric.ball 0 η :=
    Metric.ball_subset_ball (min_le_left _ _) (hw' (φ k))
  have hwk_r : w (φ k) ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball hη_le hwk_η
  let yk : V := R g₀.1 g₀.2 (w (φ k))
  have hyk_η : yk ∈ Metric.ball 0 η := by
    rw [Metric.mem_ball, dist_zero_right, hR_norm g₀.1 g₀.2 _ hg₀_fix]
    simpa [Metric.mem_ball, dist_zero_right] using hwk_η
  have hx_eq : act x₁ x₂ (sliceMap yk) = sliceMap (w' (φ k)) := by
    dsimp only [yk]
    rw [← hR_equiv g₀.1 g₀.2 (w (φ k)) hg₀_fix hwk_r, ← hact_add]
    have h1 : x₁ + g₀.1 = (g (φ k)).1 := sub_add_cancel _ _
    have h2 : x₂ + g₀.2 = (g (φ k)).2 := sub_add_cancel _ _
    rw [h1, h2]
    exact heq (φ k)
  have hx_fix : act x₁ x₂ q₀ = q₀ := hlocal x₁ x₂ hk1 hk2 yk (w' (φ k)) hyk_η hw'k_η hx_eq
  have hgk_fix : act (g (φ k)).1 (g (φ k)).2 q₀ = q₀ := by
    have h1 : (g (φ k)).1 = x₁ + g₀.1 := (sub_add_cancel _ _).symm
    have h2 : (g (φ k)).2 = x₂ + g₀.2 := (sub_add_cancel _ _).symm
    rw [h1, h2, hact_add, hg₀_fix, hx_fix]
  exact hnotfix (φ k) hgk_fix

end SlicePrimitives

/-! ## Section 2: Intrinsic Axial Killing Fields on `S.SliceInt` and `S.H` -/

section AxialGenerators

/-- First axial Killing vector field on the interior slice `S.SliceInt`. -/
def ΦSlice₁ (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    TangentSpace 𝓘(ℝ, Coord4) q :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun θ => axialSlice S θ 0 q) 0 (1 : ℝ)

/-- Second axial Killing vector field on the interior slice `S.SliceInt`. -/
def ΦSlice₂ (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    TangentSpace 𝓘(ℝ, Coord4) q :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun θ => axialSlice S 0 θ q) 0 (1 : ℝ)

theorem mfderiv_sliceMarking_ΦSlice₁ (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q (ΦSlice₁ S q) =
      S.Φ₁ (S.sliceMarking.map q) := by
  have hcomp_fun : (S.sliceMarking.map ∘ fun θ => axialSlice S θ 0 q) =
      fun θ => S.axialFlow θ 0 (S.sliceMarking.map q) := by
    funext θ; exact sliceMarking_axialSlice S θ 0 q
  have hmd1 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map
      ((fun θ => axialSlice S θ 0 q) 0) :=
    S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun θ => axialSlice S θ 0 q) 0 :=
    ((axialSlice_smooth S).comp
      ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable (by simp) 0
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord5))
    (0 : ℝ) hmd1 hmd2 (1 : ℝ)
  rw [hcomp_fun, axialSlice_zero] at hc
  rw [S.Φ₁_gen]
  exact hc.symm

theorem mfderiv_sliceMarking_ΦSlice₂ (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q (ΦSlice₂ S q) =
      S.Φ₂ (S.sliceMarking.map q) := by
  have hcomp_fun : (S.sliceMarking.map ∘ fun θ => axialSlice S 0 θ q) =
      fun θ => S.axialFlow 0 θ (S.sliceMarking.map q) := by
    funext θ; exact sliceMarking_axialSlice S 0 θ q
  have hmd1 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map
      ((fun θ => axialSlice S 0 θ q) 0) :=
    S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun θ => axialSlice S 0 θ q) 0 :=
    ((axialSlice_smooth S).comp
      ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable (by simp) 0
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord5))
    (0 : ℝ) hmd1 hmd2 (1 : ℝ)
  rw [hcomp_fun, axialSlice_zero] at hc
  rw [S.Φ₂_gen]
  exact hc.symm

theorem mfderiv_sliceMarking_inj (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    Function.Injective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q) := by
  intro u v huv
  have hsub : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  by_contra hne
  have hnz : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos := gSlice_pos S q hnz
  have hzero : (gSlice S).form q (u - v) (u - v) = 0 := by
    change S.g.form (S.sliceMarking.map q)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q (u - v))
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q (u - v)) = 0
    rw [hsub, map_zero]
  linarith

theorem mfderiv_axialSlice_ΦSlice₁ (S : SmoothVacuumBlackHoleExterior)
    (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q (ΦSlice₁ S q) =
      ΦSlice₁ S (axialSlice S θ₁ θ₂ q) := by
  apply mfderiv_sliceMarking_inj S (axialSlice S θ₁ θ₂ q)
  have hmd_ax : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q :=
    ((axialSlice_smooth S).comp
      (((contMDiff_const (c := θ₁)).prodMk (contMDiff_const (c := θ₂))).prodMk contMDiff_id)).mdifferentiable
      (by simp) q
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord5))
    q (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) hmd_ax (ΦSlice₁ S q)
  have hfun : (S.sliceMarking.map ∘ axialSlice S θ₁ θ₂) =
      S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map := by
    funext p; exact sliceMarking_axialSlice S θ₁ θ₂ p
  rw [← hcomp, hfun,
    mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) q) (ΦSlice₁ S q),
    mfderiv_sliceMarking_ΦSlice₁, mfderiv_axialFlow_Φ₁, mfderiv_sliceMarking_ΦSlice₁,
    sliceMarking_axialSlice]

theorem mfderiv_axialSlice_ΦSlice₂ (S : SmoothVacuumBlackHoleExterior)
    (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q (ΦSlice₂ S q) =
      ΦSlice₂ S (axialSlice S θ₁ θ₂ q) := by
  apply mfderiv_sliceMarking_inj S (axialSlice S θ₁ θ₂ q)
  have hmd_ax : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q :=
    ((axialSlice_smooth S).comp
      (((contMDiff_const (c := θ₁)).prodMk (contMDiff_const (c := θ₂))).prodMk contMDiff_id)).mdifferentiable
      (by simp) q
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord5))
    q (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) hmd_ax (ΦSlice₂ S q)
  have hfun : (S.sliceMarking.map ∘ axialSlice S θ₁ θ₂) =
      S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map := by
    funext p; exact sliceMarking_axialSlice S θ₁ θ₂ p
  rw [← hcomp, hfun,
    mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) q) (ΦSlice₂ S q),
    mfderiv_sliceMarking_ΦSlice₂, mfderiv_axialFlow_Φ₂, mfderiv_sliceMarking_ΦSlice₂,
    sliceMarking_axialSlice]

theorem mfderiv_axialSlice_lincomb (S : SmoothVacuumBlackHoleExterior)
    (c₁ c₂ : ℝ) (q : S.SliceInt) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun t => axialSlice S (c₁ * t) (c₂ * t) q) 0 (1 : ℝ) =
      c₁ • ΦSlice₁ S q + c₂ • ΦSlice₂ S q := by
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord4) ∞
      (fun p : ℝ × ℝ => axialSlice S p.1 p.2 q) :=
    (axialSlice_smooth S).comp (contMDiff_id.prodMk (contMDiff_const (c := q)))
  have hcur : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun t : ℝ => (c₁ * t, c₂ * t)) :=
    (contDiff_const.mul contDiff_id).contMDiff.prodMk (contDiff_const.mul contDiff_id).contMDiff
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
    (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ) (hsm.mdifferentiable (by simp) _) (hcur.mdifferentiable (by simp) 0)
    (1 : ℝ)
  have hvel : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (c₁ * t, c₂ * t)) 0 (1 : ℝ) =
      (c₁, c₂) := by
    have h1 : HasFDerivAt (fun t : ℝ => (c₁ * t, c₂ * t))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (c₁, c₂)) 0 := by
      have ha : HasFDerivAt (fun t : ℝ => c₁ * t) (c₁ • ContinuousLinearMap.id ℝ ℝ) 0 :=
        (hasFDerivAt_id 0).const_mul c₁
      have hb : HasFDerivAt (fun t : ℝ => c₂ * t) (c₂ • ContinuousLinearMap.id ℝ ℝ) 0 :=
        (hasFDerivAt_id 0).const_mul c₂
      convert ha.prodMk hb using 1
      ext <;> simp
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (c₁ * t, c₂ * t)) 0
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (c₁, c₂)) := by
      rw [← modelWithCornersSelf_prod]; exact h1.hasMFDerivAt
    rw [h2.mfderiv]
    change (1 : ℝ) • (c₁, c₂) = (c₁, c₂)
    exact one_smul ℝ _
  have h10 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord4)
      (fun p : ℝ × ℝ => axialSlice S p.1 p.2 q) (0, 0) ((1 : ℝ), (0 : ℝ)) = ΦSlice₁ S q := by
    have hcur1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => (t, (0 : ℝ))) :=
      contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ)))
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ) (hsm.mdifferentiable (by simp) _)
      (hcur1.mdifferentiable (by simp) 0) (1 : ℝ)
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (t, (0 : ℝ))) 0 (1 : ℝ) =
        ((1 : ℝ), (0 : ℝ)) := by
      have hfd : HasFDerivAt (fun t : ℝ => (t, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
        (hasFDerivAt_id 0).prodMk (hasFDerivAt_const 0 0)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (t, (0 : ℝ))) 0
          (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
        rw [← modelWithCornersSelf_prod]; exact hfd.hasMFDerivAt
      rw [h2.mfderiv]; rfl
    rw [hv] at hc
    exact hc.symm
  have h01 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord4)
      (fun p : ℝ × ℝ => axialSlice S p.1 p.2 q) (0, 0) ((0 : ℝ), (1 : ℝ)) = ΦSlice₂ S q := by
    have hcur2 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => ((0 : ℝ), t)) :=
      (contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ) (hsm.mdifferentiable (by simp) _)
      (hcur2.mdifferentiable (by simp) 0) (1 : ℝ)
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => ((0 : ℝ), t)) 0 (1 : ℝ) =
        ((0 : ℝ), (1 : ℝ)) := by
      have hfd : HasFDerivAt (fun t : ℝ => ((0 : ℝ), t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
        (hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id 0)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => ((0 : ℝ), t)) 0
          (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
        rw [← modelWithCornersSelf_prod]; exact hfd.hasMFDerivAt
      rw [h2.mfderiv]; rfl
    rw [hv] at hc
    exact hc.symm
  have hdecomp : ((c₁, c₂) : ℝ × ℝ) = c₁ • ((1 : ℝ), (0 : ℝ)) + c₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4)
      ((fun p : ℝ × ℝ => axialSlice S p.1 p.2 q) ∘ fun t : ℝ => (c₁ * t, c₂ * t)) 0 (1 : ℝ) = _
  rw [hcomp, hvel]
  have h00 : (c₁ * 0, c₂ * 0) = ((0 : ℝ), (0 : ℝ)) := by simp
  rw [h00, hdecomp, map_add, map_smul, map_smul, h10, h01]

theorem sliceMarking_mem_regularExterior_iff (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    S.sliceMarking.map q ∈ regularExterior S ↔
      ∀ c : Fin 2 → ℝ, c 0 • ΦSlice₁ S q + c 1 • ΦSlice₂ S q = 0 → c = 0 := by
  have hmem_ext : S.sliceMarking.map q ∈ S.exterior := by
    have h := Set.mem_range_self (f := S.sliceMarking.map) q
    rw [S.sliceMarking_range] at h; exact h.2
  constructor
  · intro hreg c hc
    apply hreg.2 c
    have h1 := congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q) hc
    rw [map_add, map_smul, map_smul, map_zero,
      mfderiv_sliceMarking_ΦSlice₁, mfderiv_sliceMarking_ΦSlice₂] at h1
    exact h1
  · intro hlin
    refine ⟨hmem_ext, fun c hc => hlin c ?_⟩
    apply mfderiv_sliceMarking_inj S q
    rw [map_add, map_smul, map_smul, map_zero,
      mfderiv_sliceMarking_ΦSlice₁, mfderiv_sliceMarking_ΦSlice₂]
    exact hc

theorem sliceMarking_mem_axisCorners_iff (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    S.sliceMarking.map q ∈ axisCorners S ↔ ΦSlice₁ S q = 0 ∧ ΦSlice₂ S q = 0 := by
  have hmem_sl : S.sliceMarking.map q ∈ S.slice := by
    have h := Set.mem_range_self (f := S.sliceMarking.map) q
    rw [S.sliceMarking_range] at h; exact h.1
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨mfderiv_sliceMarking_inj S q (by rw [mfderiv_sliceMarking_ΦSlice₁, map_zero, h1]),
      mfderiv_sliceMarking_inj S q (by rw [mfderiv_sliceMarking_ΦSlice₂, map_zero, h2])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hmem_sl, ?_, ?_⟩
    · rw [← mfderiv_sliceMarking_ΦSlice₁, h1, map_zero]
    · rw [← mfderiv_sliceMarking_ΦSlice₂, h2, map_zero]

theorem axialSlice_fix_of_lincomb_zero (S : SmoothVacuumBlackHoleExterior)
    {c₁ c₂ : ℝ} {q : S.SliceInt} (h0 : c₁ • ΦSlice₁ S q + c₂ • ΦSlice₂ S q = 0) (t : ℝ) :
    axialSlice S (c₁ * t) (c₂ * t) q = q := by
  apply S.sliceMarking.embedded.isEmbedding.injective
  rw [sliceMarking_axialSlice]
  have hfl : ∀ s, S.axialFlow (c₁ * s) (c₂ * s) (S.sliceMarking.map q) = S.sliceMarking.map q := by
    have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
        (fun z : ℝ × S.M => S.axialFlow (c₁ * z.1) (c₂ * z.1) z.2) :=
      S.axial_smooth.comp
        ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
          ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd)
    have hgen : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (fun s => S.axialFlow (c₁ * s) (c₂ * s) (S.sliceMarking.map q)) 0 (1 : ℝ) = 0 := by
      have hfun : (fun s => S.axialFlow (c₁ * s) (c₂ * s) (S.sliceMarking.map q)) =
          S.sliceMarking.map ∘ fun s => axialSlice S (c₁ * s) (c₂ * s) q := by
        funext s; exact (sliceMarking_axialSlice S (c₁ * s) (c₂ * s) q).symm
      have hcur_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4)
          (fun s => axialSlice S (c₁ * s) (c₂ * s) q) 0 :=
        ((axialSlice_smooth S).comp
          ((((contDiff_const.mul contDiff_id).contMDiff.prodMk
            (contDiff_const.mul contDiff_id).contMDiff).prodMk (contMDiff_const (c := q))))).mdifferentiable
          (by simp) 0
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord5))
        (0 : ℝ) (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) hcur_md (1 : ℝ)
      rw [hfun] at ⊢
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
          (S.sliceMarking.map ∘ fun s => axialSlice S (c₁ * s) (c₂ * s) q) 0 (1 : ℝ) = 0
      rw [hcomp]
      have hq0 : (fun s => axialSlice S (c₁ * s) (c₂ * s) q) 0 = q := by simp [axialSlice_zero]
      have hv0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun s => axialSlice S (c₁ * s) (c₂ * s) q) 0 (1 : ℝ) = 0 := by
        rw [mfderiv_axialSlice_lincomb, h0]
      change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map
          ((fun s => axialSlice S (c₁ * s) (c₂ * s) q) 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun s => axialSlice S (c₁ * s) (c₂ * s) q) 0 (1 : ℝ)) = 0
      rw [hv0, map_zero]
    exact flow_fix_of_generator_zero S (fun s p => S.axialFlow (c₁ * s) (c₂ * s) p)
      hsm (fun p => by simp [S.axial_zero])
      (fun a b p => by simp only [mul_add, S.axial_add]) hgen
  exact hfl t

/-- First axial Killing vector field on the horizon cross-section `S.H`. -/
def ΦH₁ (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    TangentSpace 𝓘(ℝ, Vec3) q :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun θ => axialH S θ 0 q) 0 (1 : ℝ)

/-- Second axial Killing vector field on the horizon cross-section `S.H`. -/
def ΦH₂ (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    TangentSpace 𝓘(ℝ, Vec3) q :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun θ => axialH S 0 θ q) 0 (1 : ℝ)

theorem mfderiv_horizonEmb_ΦH₁ (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q (ΦH₁ S q) =
      S.Φ₁ (S.horizonEmb q) := by
  have hcomp_fun : (S.horizonEmb ∘ fun θ => axialH S θ 0 q) =
      fun θ => S.axialFlow θ 0 (S.horizonEmb q) := by
    funext θ; exact horizonEmb_axialH S θ 0 q
  have hmd1 : MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb
      ((fun θ => axialH S θ 0 q) 0) :=
    (horizonEmb_contMDiff S).mdifferentiable (by simp) _
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun θ => axialH S θ 0 q) 0 :=
    ((axialH_smooth S).comp
      ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable (by simp) 0
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Coord5))
    (0 : ℝ) hmd1 hmd2 (1 : ℝ)
  rw [hcomp_fun, axialH_zero] at hc
  rw [S.Φ₁_gen]
  exact hc.symm

theorem mfderiv_horizonEmb_ΦH₂ (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q (ΦH₂ S q) =
      S.Φ₂ (S.horizonEmb q) := by
  have hcomp_fun : (S.horizonEmb ∘ fun θ => axialH S 0 θ q) =
      fun θ => S.axialFlow 0 θ (S.horizonEmb q) := by
    funext θ; exact horizonEmb_axialH S 0 θ q
  have hmd1 : MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb
      ((fun θ => axialH S 0 θ q) 0) :=
    (horizonEmb_contMDiff S).mdifferentiable (by simp) _
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun θ => axialH S 0 θ q) 0 :=
    ((axialH_smooth S).comp
      ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable (by simp) 0
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Coord5))
    (0 : ℝ) hmd1 hmd2 (1 : ℝ)
  rw [hcomp_fun, axialH_zero] at hc
  rw [S.Φ₂_gen]
  exact hc.symm

theorem mfderiv_horizonEmb_inj (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    Function.Injective (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q) := by
  intro u v huv
  have hsub : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  by_contra hne
  have hnz : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos := gH_pos S q hnz
  have hzero : (gH S).form q (u - v) (u - v) = 0 := by
    change S.g.form (S.horizonEmb q)
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q (u - v))
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q (u - v)) = 0
    rw [hsub, map_zero]
  linarith

theorem mfderiv_axialH_ΦH₁ (S : SmoothVacuumBlackHoleExterior)
    (θ₁ θ₂ : ℝ) (q : S.H) :
    mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q (ΦH₁ S q) =
      ΦH₁ S (axialH S θ₁ θ₂ q) := by
  apply mfderiv_horizonEmb_inj S (axialH S θ₁ θ₂ q)
  have hmd_ax : MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q :=
    ((axialH_smooth S).comp
      (((contMDiff_const (c := θ₁)).prodMk (contMDiff_const (c := θ₂))).prodMk contMDiff_id)).mdifferentiable
      (by simp) q
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Coord5))
    q ((horizonEmb_contMDiff S).mdifferentiable (by simp) _) hmd_ax (ΦH₁ S q)
  have hfun : (S.horizonEmb ∘ axialH S θ₁ θ₂) = S.axialFlow θ₁ θ₂ ∘ S.horizonEmb := by
    funext p; exact horizonEmb_axialH S θ₁ θ₂ p
  rw [← hcomp, hfun,
    mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      ((horizonEmb_contMDiff S).mdifferentiable (by simp) q) (ΦH₁ S q),
    mfderiv_horizonEmb_ΦH₁, mfderiv_axialFlow_Φ₁, mfderiv_horizonEmb_ΦH₁, horizonEmb_axialH]

theorem mfderiv_axialH_ΦH₂ (S : SmoothVacuumBlackHoleExterior)
    (θ₁ θ₂ : ℝ) (q : S.H) :
    mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q (ΦH₂ S q) =
      ΦH₂ S (axialH S θ₁ θ₂ q) := by
  apply mfderiv_horizonEmb_inj S (axialH S θ₁ θ₂ q)
  have hmd_ax : MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q :=
    ((axialH_smooth S).comp
      (((contMDiff_const (c := θ₁)).prodMk (contMDiff_const (c := θ₂))).prodMk contMDiff_id)).mdifferentiable
      (by simp) q
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Coord5))
    q ((horizonEmb_contMDiff S).mdifferentiable (by simp) _) hmd_ax (ΦH₂ S q)
  have hfun : (S.horizonEmb ∘ axialH S θ₁ θ₂) = S.axialFlow θ₁ θ₂ ∘ S.horizonEmb := by
    funext p; exact horizonEmb_axialH S θ₁ θ₂ p
  rw [← hcomp, hfun,
    mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      ((horizonEmb_contMDiff S).mdifferentiable (by simp) q) (ΦH₂ S q),
    mfderiv_horizonEmb_ΦH₂, mfderiv_axialFlow_Φ₂, mfderiv_horizonEmb_ΦH₂, horizonEmb_axialH]

theorem mfderiv_axialH_lincomb (S : SmoothVacuumBlackHoleExterior)
    (c₁ c₂ : ℝ) (q : S.H) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => axialH S (c₁ * t) (c₂ * t) q) 0 (1 : ℝ) =
      c₁ • ΦH₁ S q + c₂ • ΦH₂ S q := by
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec3) ∞
      (fun p : ℝ × ℝ => axialH S p.1 p.2 q) :=
    (axialH_smooth S).comp (contMDiff_id.prodMk (contMDiff_const (c := q)))
  have hcur : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun t : ℝ => (c₁ * t, c₂ * t)) :=
    (contDiff_const.mul contDiff_id).contMDiff.prodMk (contDiff_const.mul contDiff_id).contMDiff
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
    (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ) (hsm.mdifferentiable (by simp) _) (hcur.mdifferentiable (by simp) 0)
    (1 : ℝ)
  have hvel : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (c₁ * t, c₂ * t)) 0 (1 : ℝ) =
      (c₁, c₂) := by
    have h1 : HasFDerivAt (fun t : ℝ => (c₁ * t, c₂ * t))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (c₁, c₂)) 0 := by
      have ha : HasFDerivAt (fun t : ℝ => c₁ * t) (c₁ • ContinuousLinearMap.id ℝ ℝ) 0 :=
        (hasFDerivAt_id 0).const_mul c₁
      have hb : HasFDerivAt (fun t : ℝ => c₂ * t) (c₂ • ContinuousLinearMap.id ℝ ℝ) 0 :=
        (hasFDerivAt_id 0).const_mul c₂
      convert ha.prodMk hb using 1; ext <;> simp
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (c₁ * t, c₂ * t)) 0
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (c₁, c₂)) := by
      rw [← modelWithCornersSelf_prod]; exact h1.hasMFDerivAt
    rw [h2.mfderiv]
    change (1 : ℝ) • (c₁, c₂) = (c₁, c₂)
    exact one_smul ℝ _
  have h10 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec3)
      (fun p : ℝ × ℝ => axialH S p.1 p.2 q) (0, 0) ((1 : ℝ), (0 : ℝ)) = ΦH₁ S q := by
    have hcur1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => (t, (0 : ℝ))) :=
      contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ)))
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ) (hsm.mdifferentiable (by simp) _)
      (hcur1.mdifferentiable (by simp) 0) (1 : ℝ)
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (t, (0 : ℝ))) 0 (1 : ℝ) =
        ((1 : ℝ), (0 : ℝ)) := by
      have hfd : HasFDerivAt (fun t : ℝ => (t, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
        (hasFDerivAt_id 0).prodMk (hasFDerivAt_const 0 0)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (t, (0 : ℝ))) 0
          (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
        rw [← modelWithCornersSelf_prod]; exact hfd.hasMFDerivAt
      rw [h2.mfderiv]; rfl
    rw [hv] at hc; exact hc.symm
  have h01 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec3)
      (fun p : ℝ × ℝ => axialH S p.1 p.2 q) (0, 0) ((0 : ℝ), (1 : ℝ)) = ΦH₂ S q := by
    have hcur2 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => ((0 : ℝ), t)) :=
      (contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ) (hsm.mdifferentiable (by simp) _)
      (hcur2.mdifferentiable (by simp) 0) (1 : ℝ)
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => ((0 : ℝ), t)) 0 (1 : ℝ) =
        ((0 : ℝ), (1 : ℝ)) := by
      have hfd : HasFDerivAt (fun t : ℝ => ((0 : ℝ), t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
        (hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id 0)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => ((0 : ℝ), t)) 0
          (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
        rw [← modelWithCornersSelf_prod]; exact hfd.hasMFDerivAt
      rw [h2.mfderiv]; rfl
    rw [hv] at hc; exact hc.symm
  have hdecomp : ((c₁, c₂) : ℝ × ℝ) = c₁ • ((1 : ℝ), (0 : ℝ)) + c₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3)
      ((fun p : ℝ × ℝ => axialH S p.1 p.2 q) ∘ fun t : ℝ => (c₁ * t, c₂ * t)) 0 (1 : ℝ) = _
  rw [hcomp, hvel]
  have h00 : (c₁ * 0, c₂ * 0) = ((0 : ℝ), (0 : ℝ)) := by simp
  rw [h00, hdecomp, map_add, map_smul, map_smul, h10, h01]

theorem horizon_ΦH_not_both_zero (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    ΦH₁ S q ≠ 0 ∨ ΦH₂ S q ≠ 0 := by
  by_contra h
  push Not at h
  exact horizon_no_fixed_point S q
    ⟨by rw [← mfderiv_horizonEmb_ΦH₁, h.1, map_zero],
     by rw [← mfderiv_horizonEmb_ΦH₂, h.2, map_zero]⟩

theorem axialH_fix_of_lincomb_zero (S : SmoothVacuumBlackHoleExterior)
    {c₁ c₂ : ℝ} {q : S.H} (h0 : c₁ • ΦH₁ S q + c₂ • ΦH₂ S q = 0) (t : ℝ) :
    axialH S (c₁ * t) (c₂ * t) q = q := by
  apply horizonEmb_inj S
  rw [horizonEmb_axialH]
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun z : ℝ × S.M => S.axialFlow (c₁ * z.1) (c₂ * z.1) z.2) :=
    S.axial_smooth.comp
      ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd)
  have hgen : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
      (fun s => S.axialFlow (c₁ * s) (c₂ * s) (S.horizonEmb q)) 0 (1 : ℝ) = 0 := by
    have hfun : (fun s => S.axialFlow (c₁ * s) (c₂ * s) (S.horizonEmb q)) =
        S.horizonEmb ∘ fun s => axialH S (c₁ * s) (c₂ * s) q := by
      funext s; exact (horizonEmb_axialH S (c₁ * s) (c₂ * s) q).symm
    have hcur_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3)
        (fun s => axialH S (c₁ * s) (c₂ * s) q) 0 :=
      ((axialH_smooth S).comp
        ((((contDiff_const.mul contDiff_id).contMDiff.prodMk
          (contDiff_const.mul contDiff_id).contMDiff).prodMk (contMDiff_const (c := q))))).mdifferentiable
        (by simp) 0
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Coord5))
      (0 : ℝ) ((horizonEmb_contMDiff S).mdifferentiable (by simp) _) hcur_md (1 : ℝ)
    rw [hfun]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (S.horizonEmb ∘ fun s => axialH S (c₁ * s) (c₂ * s) q) 0 (1 : ℝ) = 0
    rw [hcomp]
    have hv0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun s => axialH S (c₁ * s) (c₂ * s) q) 0 (1 : ℝ) = 0 := by
      rw [mfderiv_axialH_lincomb, h0]
    change mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb
        ((fun s => axialH S (c₁ * s) (c₂ * s) q) 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun s => axialH S (c₁ * s) (c₂ * s) q) 0 (1 : ℝ)) = 0
    rw [hv0, map_zero]
  exact flow_fix_of_generator_zero S (fun s p => S.axialFlow (c₁ * s) (c₂ * s) p)
    hsm (fun p => by simp [S.axial_zero])
    (fun a b p => by simp only [mul_add, S.axial_add]) hgen t

/-- A point `q : S.H` is regular on the horizon iff `ΦH₁ q, ΦH₂ q` are linearly independent. -/
def IsRegularH (S : SmoothVacuumBlackHoleExterior) (q : S.H) : Prop :=
  ∀ c : Fin 2 → ℝ, c 0 • ΦH₁ S q + c 1 • ΦH₂ S q = 0 → c = 0

theorem isRegularH_iff_ambient (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    IsRegularH S q ↔
      ∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ (S.horizonEmb q) + c 1 • S.Φ₂ (S.horizonEmb q) = 0 → c = 0 := by
  constructor
  · intro h c hc
    apply h c
    apply mfderiv_horizonEmb_inj S q
    rw [map_add, map_smul, map_smul, map_zero, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂]
    exact hc
  · intro h c hc
    apply h c
    have h1 := congrArg (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q) hc
    rw [map_add, map_smul, map_smul, map_zero, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂] at h1
    exact h1

theorem isRegularH_axialH (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {q : S.H}
    (hq : IsRegularH S q) : IsRegularH S (axialH S θ₁ θ₂ q) := by
  intro c hc
  apply hq c
  have hinv := (gH S).mfderiv_isInvertible_of_metric_isometry (gH S) (axialH S θ₁ θ₂) rfl
    (fun p u v => (axialH_isom S θ₁ θ₂ p u v).symm) q
  apply hinv.injective
  rw [map_add, map_smul, map_smul, map_zero, mfderiv_axialH_ΦH₁, mfderiv_axialH_ΦH₂]
  exact hc

/-- Orthonormal-basis matrix expansion for a linear endomorphism `L` on a finite-dimensional real
space equipped with a symmetric bilinear form `B`. Avoids all `Finsupp` / `Pi.single` boilerplate. -/
theorem orthonormal_matrix_properties {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ} [Nonempty (Fin n)] (hdim : Module.finrank ℝ V = n)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB_symm : ∀ x y, B x y = B y x)
    (eb : Fin n → V) (heb_on : ∀ i j : Fin n, B (eb i) (eb j) = if i = j then 1 else 0)
    (L : V →ₗ[ℝ] V) :
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B (eb i) (L (eb j))
    (∀ v : V, v = ∑ i : Fin n, B (eb i) v • eb i) ∧
    (∀ j : Fin n, L (eb j) = ∑ i : Fin n, M i j • eb i) ∧
    M.det = LinearMap.det L ∧
    ((∀ x y, B (L x) (L y) = B x y) → Mᵀ * M = 1) := by
  have heb_li : LinearIndependent ℝ eb := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h1 := congrArg (B (eb i)) hc
    rw [map_sum, map_zero] at h1
    simp only [map_smul, smul_eq_mul, heb_on, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  let bas : Module.Basis (Fin n) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank heb_li (by simp [hdim])
  have hbas_eq : ∀ i, bas i = eb i := fun i => by simp [bas]
  have hcoeff : ∀ (v : V) (i : Fin n), B (eb i) v = bas.repr v i := fun v i => by
    conv_lhs => rw [(bas.sum_repr v).symm]
    rw [map_sum]
    simp only [hbas_eq, map_smul, smul_eq_mul, heb_on, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hexpand : ∀ v : V, v = ∑ i : Fin n, B (eb i) v • eb i := fun v => by
    conv_lhs => rw [(bas.sum_repr v).symm]
    refine Finset.sum_congr rfl fun i _ => by rw [hbas_eq i, hcoeff]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B (eb i) (L (eb j))
  have hM_eq : M = LinearMap.toMatrix bas bas L := by
    ext i j
    simp only [M, Matrix.of_apply, LinearMap.toMatrix_apply, hbas_eq j, hcoeff]
  refine ⟨hexpand, fun j => hexpand (L (eb j)), ?_, fun hL_isom => ?_⟩
  · change M.det = LinearMap.det L
    rw [hM_eq, LinearMap.det_toMatrix]
  · ext i j
    have h1 : B (L (eb i)) (L (eb j)) = ∑ k : Fin n, M k i * M k j := by
      conv_lhs => rw [hexpand (L (eb j))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, hB_symm (L (eb i)) (eb k), mul_comm]; rfl
    rw [Matrix.mul_apply, Matrix.one_apply, ← heb_on i j, ← hL_isom (eb i) (eb j), h1]
    simp [M, Matrix.transpose_apply]

/-- Non-dependent isotropy differential of `axialSlice S θ₁ θ₂` at `q₀ : S.SliceInt`. -/
def axialSliceIsoCLM (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q₀ : S.SliceInt) :
    TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) q₀ :=
  mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀

theorem axialSliceIsoCLM_isom (S : SmoothVacuumBlackHoleExterior) {θ₁ θ₂ : ℝ} {q₀ : S.SliceInt}
    (hfix : axialSlice S θ₁ θ₂ q₀ = q₀) (u v : TangentSpace 𝓘(ℝ, Coord4) q₀) :
    (gSlice S).form q₀ (axialSliceIsoCLM S θ₁ θ₂ q₀ u) (axialSliceIsoCLM S θ₁ θ₂ q₀ v) =
      (gSlice S).form q₀ u v := by
  have h := axialSlice_isom S θ₁ θ₂ q₀ u v
  change (gSlice S).form (axialSlice S θ₁ θ₂ q₀) (axialSliceIsoCLM S θ₁ θ₂ q₀ u)
      (axialSliceIsoCLM S θ₁ θ₂ q₀ v) = (gSlice S).form q₀ u v at h
  rwa [hfix] at h

theorem axialSliceIsoCLM_zero (S : SmoothVacuumBlackHoleExterior) (q₀ : S.SliceInt) :
    axialSliceIsoCLM S 0 0 q₀ = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) := by
  have hfun : axialSlice S 0 0 = id := funext (axialSlice_zero S)
  ext v; change (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S 0 0) q₀ v : Coord4) = v
  rw [hfun, mfderiv_id]; rfl

theorem axialSliceIsoCLM_period_z (S : SmoothVacuumBlackHoleExterior) (m n : ℤ)
    (θ₁ θ₂ : ℝ) (q₀ : S.SliceInt) :
    axialSliceIsoCLM S (θ₁ + m * (2 * Real.pi)) (θ₂ + n * (2 * Real.pi)) q₀ =
      axialSliceIsoCLM S θ₁ θ₂ q₀ := by
  have hfun : axialSlice S (θ₁ + m * (2 * Real.pi)) (θ₂ + n * (2 * Real.pi)) = axialSlice S θ₁ θ₂ :=
    funext fun q => periodic_z_action (axialSlice S) (axialSlice_period₁ S) (axialSlice_period₂ S) m n θ₁ θ₂ q
  ext v
  change (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
      (axialSlice S (θ₁ + m * (2 * Real.pi)) (θ₂ + n * (2 * Real.pi))) q₀ v : Coord4) =
    (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ v : Coord4)
  rw [hfun]

theorem axialSliceIsoCLM_comp (S : SmoothVacuumBlackHoleExterior) {a₁ a₂ b₁ b₂ : ℝ} {q₀ : S.SliceInt}
    (hb : axialSlice S b₁ b₂ q₀ = q₀) :
    axialSliceIsoCLM S (a₁ + b₁) (a₂ + b₂) q₀ =
      (axialSliceIsoCLM S a₁ a₂ q₀).comp (axialSliceIsoCLM S b₁ b₂ q₀) := by
  have hfun : axialSlice S (a₁ + b₁) (a₂ + b₂) = axialSlice S a₁ a₂ ∘ axialSlice S b₁ b₂ :=
    funext fun q => axialSlice_add S a₁ a₂ b₁ b₂ q
  have hmd_a : ∀ p, MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S a₁ a₂) p := fun p =>
    ((axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
      (by simp) p
  have hmd_b : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S b₁ b₂) q₀ :=
    ((axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
      (by simp) q₀
  have hc := mfderiv_comp (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4))
    q₀ (hmd_a (axialSlice S b₁ b₂ q₀)) hmd_b
  ext v
  have hcv := congrArg (fun L => (L v : Coord4)) hc
  change (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S (a₁ + b₁) (a₂ + b₂)) q₀ v : Coord4) =
    (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S a₁ a₂) q₀
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S b₁ b₂) q₀ v) : Coord4)
  rw [hfun]
  have haux : ∀ {p : S.SliceInt} (hp : p = q₀) (w : Coord4),
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S a₁ a₂) p w : Coord4) =
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S a₁ a₂) q₀ w : Coord4) := by
    rintro _ rfl _; rfl
  exact hcv.trans (haux hb _)

theorem axialSliceIsoCLM_det (S : SmoothVacuumBlackHoleExterior) {θ₁ θ₂ : ℝ} {q₀ : S.SliceInt}
    (hfix : axialSlice S θ₁ θ₂ q₀ = q₀) :
    LinearMap.det (axialSliceIsoCLM S θ₁ θ₂ q₀).toLinearMap = 1 :=
  det_axialSlice_isotropy_eq_one S hfix

theorem axialSliceIsoCLM_ΦSlice₁ (S : SmoothVacuumBlackHoleExterior) {θ₁ θ₂ : ℝ} {q₀ : S.SliceInt}
    (hfix : axialSlice S θ₁ θ₂ q₀ = q₀) :
    axialSliceIsoCLM S θ₁ θ₂ q₀ (ΦSlice₁ S q₀) = ΦSlice₁ S q₀ := by
  have h := mfderiv_axialSlice_ΦSlice₁ S θ₁ θ₂ q₀
  have haux : ∀ {p : S.SliceInt} (hp : p = q₀) (x : TangentSpace 𝓘(ℝ, Coord4) p),
      x = ΦSlice₁ S p → (x : Coord4) = (ΦSlice₁ S q₀ : Coord4) := by
    rintro _ rfl x hx; exact hx
  exact haux hfix _ h

theorem axialSliceIsoCLM_ΦSlice₂ (S : SmoothVacuumBlackHoleExterior) {θ₁ θ₂ : ℝ} {q₀ : S.SliceInt}
    (hfix : axialSlice S θ₁ θ₂ q₀ = q₀) :
    axialSliceIsoCLM S θ₁ θ₂ q₀ (ΦSlice₂ S q₀) = ΦSlice₂ S q₀ := by
  have h := mfderiv_axialSlice_ΦSlice₂ S θ₁ θ₂ q₀
  have haux : ∀ {p : S.SliceInt} (hp : p = q₀) (x : TangentSpace 𝓘(ℝ, Coord4) p),
      x = ΦSlice₂ S p → (x : Coord4) = (ΦSlice₂ S q₀ : Coord4) := by
    rintro _ rfl x hx; exact hx
  exact haux hfix _ h

theorem axialSlice_fix_tangent_imp_period' (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} {q₀ : S.SliceInt} (hfix : axialSlice S θ₁ θ₂ q₀ = q₀)
    (hid : ∀ v, axialSliceIsoCLM S θ₁ θ₂ q₀ v = v) :
    ∃ m n : ℤ, θ₁ = m * (2 * Real.pi) ∧ θ₂ = n * (2 * Real.pi) := by
  have hd : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ =
      hfix ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) := by
    have haux : ∀ {p : S.SliceInt} (hp : p = q₀)
        (L : TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) p),
        (∀ v : Coord4, (L v : Coord4) = v) →
        L = hp ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) := by
      rintro _ rfl L hL; ext v; exact hL v
    exact haux hfix _ hid
  obtain ⟨m, n, hm, hn⟩ := axialSlice_fix_tangent_imp_period S hfix hd
  exact ⟨m, n, by rw [hm, mul_comm], by rw [hn, mul_comm]⟩

/-- Non-dependent isotropy differential of `axialH S θ₁ θ₂` at `q₀ : S.H`. -/
def axialHIsoCLM (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q₀ : S.H) :
    TangentSpace 𝓘(ℝ, Vec3) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) q₀ :=
  mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q₀

theorem axialHIsoCLM_isom (S : SmoothVacuumBlackHoleExterior) {θ₁ θ₂ : ℝ} {q₀ : S.H}
    (hfix : axialH S θ₁ θ₂ q₀ = q₀) (u v : TangentSpace 𝓘(ℝ, Vec3) q₀) :
    (gH S).form q₀ (axialHIsoCLM S θ₁ θ₂ q₀ u) (axialHIsoCLM S θ₁ θ₂ q₀ v) =
      (gH S).form q₀ u v := by
  have h := axialH_isom S θ₁ θ₂ q₀ u v
  change (gH S).form (axialH S θ₁ θ₂ q₀) (axialHIsoCLM S θ₁ θ₂ q₀ u)
      (axialHIsoCLM S θ₁ θ₂ q₀ v) = (gH S).form q₀ u v at h
  rwa [hfix] at h

theorem axialHIsoCLM_zero (S : SmoothVacuumBlackHoleExterior) (q₀ : S.H) :
    axialHIsoCLM S 0 0 q₀ = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q₀) := by
  have hfun : axialH S 0 0 = id := funext (axialH_zero S)
  ext v; change (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S 0 0) q₀ v : Vec3) = v
  rw [hfun, mfderiv_id]; rfl

theorem axialHIsoCLM_period_z (S : SmoothVacuumBlackHoleExterior) (m n : ℤ)
    (θ₁ θ₂ : ℝ) (q₀ : S.H) :
    axialHIsoCLM S (θ₁ + m * (2 * Real.pi)) (θ₂ + n * (2 * Real.pi)) q₀ =
      axialHIsoCLM S θ₁ θ₂ q₀ := by
  have hfun : axialH S (θ₁ + m * (2 * Real.pi)) (θ₂ + n * (2 * Real.pi)) = axialH S θ₁ θ₂ :=
    funext fun q => periodic_z_action (axialH S) (axialH_period₁ S) (axialH_period₂ S) m n θ₁ θ₂ q
  ext v
  change (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3)
      (axialH S (θ₁ + m * (2 * Real.pi)) (θ₂ + n * (2 * Real.pi))) q₀ v : Vec3) =
    (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q₀ v : Vec3)
  rw [hfun]

theorem axialHIsoCLM_comp (S : SmoothVacuumBlackHoleExterior) {a₁ a₂ b₁ b₂ : ℝ} {q₀ : S.H}
    (hb : axialH S b₁ b₂ q₀ = q₀) :
    axialHIsoCLM S (a₁ + b₁) (a₂ + b₂) q₀ =
      (axialHIsoCLM S a₁ a₂ q₀).comp (axialHIsoCLM S b₁ b₂ q₀) := by
  have hfun : axialH S (a₁ + b₁) (a₂ + b₂) = axialH S a₁ a₂ ∘ axialH S b₁ b₂ :=
    funext fun q => axialH_add S a₁ a₂ b₁ b₂ q
  have hmd_a : ∀ p, MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S a₁ a₂) p := fun p =>
    ((axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
      (by simp) p
  have hmd_b : MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S b₁ b₂) q₀ :=
    ((axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
      (by simp) q₀
  have hc := mfderiv_comp (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3))
    q₀ (hmd_a (axialH S b₁ b₂ q₀)) hmd_b
  ext v
  have hcv := congrArg (fun L => (L v : Vec3)) hc
  change (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S (a₁ + b₁) (a₂ + b₂)) q₀ v : Vec3) =
    (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S a₁ a₂) q₀
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S b₁ b₂) q₀ v) : Vec3)
  rw [hfun]
  have haux : ∀ {p : S.H} (hp : p = q₀) (w : Vec3),
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S a₁ a₂) p w : Vec3) =
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S a₁ a₂) q₀ w : Vec3) := by
    rintro _ rfl _; rfl
  exact hcv.trans (haux hb _)

theorem axialHIsoCLM_det (S : SmoothVacuumBlackHoleExterior) {θ₁ θ₂ : ℝ} {q₀ : S.H}
    (hfix : axialH S θ₁ θ₂ q₀ = q₀) :
    LinearMap.det (axialHIsoCLM S θ₁ θ₂ q₀).toLinearMap = 1 :=
  det_axialH_isotropy_eq_one S hfix

theorem axialHIsoCLM_ΦH₁ (S : SmoothVacuumBlackHoleExterior) {θ₁ θ₂ : ℝ} {q₀ : S.H}
    (hfix : axialH S θ₁ θ₂ q₀ = q₀) :
    axialHIsoCLM S θ₁ θ₂ q₀ (ΦH₁ S q₀) = ΦH₁ S q₀ := by
  have h := mfderiv_axialH_ΦH₁ S θ₁ θ₂ q₀
  have haux : ∀ {p : S.H} (hp : p = q₀) (x : TangentSpace 𝓘(ℝ, Vec3) p),
      x = ΦH₁ S p → (x : Vec3) = (ΦH₁ S q₀ : Vec3) := by
    rintro _ rfl x hx; exact hx
  exact haux hfix _ h

theorem axialHIsoCLM_ΦH₂ (S : SmoothVacuumBlackHoleExterior) {θ₁ θ₂ : ℝ} {q₀ : S.H}
    (hfix : axialH S θ₁ θ₂ q₀ = q₀) :
    axialHIsoCLM S θ₁ θ₂ q₀ (ΦH₂ S q₀) = ΦH₂ S q₀ := by
  have h := mfderiv_axialH_ΦH₂ S θ₁ θ₂ q₀
  have haux : ∀ {p : S.H} (hp : p = q₀) (x : TangentSpace 𝓘(ℝ, Vec3) p),
      x = ΦH₂ S p → (x : Vec3) = (ΦH₂ S q₀ : Vec3) := by
    rintro _ rfl x hx; exact hx
  exact haux hfix _ h

theorem axialH_fix_tangent_imp_period' (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} {q₀ : S.H} (hfix : axialH S θ₁ θ₂ q₀ = q₀)
    (hid : ∀ v, axialHIsoCLM S θ₁ θ₂ q₀ v = v) :
    ∃ m n : ℤ, θ₁ = m * (2 * Real.pi) ∧ θ₂ = n * (2 * Real.pi) := by
  have hd : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q₀ =
      hfix ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q₀) := by
    have haux : ∀ {p : S.H} (hp : p = q₀)
        (L : TangentSpace 𝓘(ℝ, Vec3) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) p),
        (∀ v : Vec3, (L v : Vec3) = v) →
        L = hp ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q₀) := by
      rintro _ rfl L hL; ext v; exact hL v
    exact haux hfix _ hid
  obtain ⟨m, n, hm, hn⟩ := axialH_fix_tangent_imp_period S hfix hd
  exact ⟨m, n, by rw [hm, mul_comm], by rw [hn, mul_comm]⟩

end AxialGenerators

/-! ## Section 3: Horizon Bochner Slice Charts (Regular & Polar) -/

section HorizonBochnerCharts

/-- For fixed `q₀ : S.H`, the fiber exponential `v ↦ exp_{q₀}(v)` is globally `C^∞` on `Vec3`. -/
theorem contMDiff_exp_H_fiber (S : SmoothVacuumBlackHoleExterior) (q₀ : S.H) :
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞
      (fun v : Vec3 => exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ v)) := by
  have hdom : ∀ v : Vec3, TotalSpace.mk' Vec3 q₀ v ∈ exponentialDomain (DH S) (DH_smooth S) := fun v => by
    change (1 : ℝ) ∈ geodesicTimeDomain (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ v)
    rw [geodesicComplete_H S]; trivial
  have hsec : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3 × Vec3) ∞
      (fun v : Vec3 => (TotalSpace.mk' Vec3 q₀ v : TangentBundle 𝓘(ℝ, Vec3) S.H)) := by
    intro v₀
    let u₀ : TangentBundle 𝓘(ℝ, Vec3) S.H := TotalSpace.mk' Vec3 q₀ v₀
    let tc := chartAt (Vec3 × Vec3) u₀
    have hq₀c : q₀ ∈ (chartAt Vec3 q₀).source := mem_chart_source Vec3 q₀
    have hmem : ∀ v : Vec3, TotalSpace.mk' Vec3 q₀ v ∈ tc.source := fun v =>
      (tangent_chart_source u₀ (TotalSpace.mk' Vec3 q₀ v)).mpr hq₀c
    let L : Vec3 →L[ℝ] Vec3 := mvfderiv 𝓘(ℝ, Vec3) (chartAt Vec3 q₀) q₀
    have hval : ∀ v : Vec3, tc (TotalSpace.mk' Vec3 q₀ v) = (chartAt Vec3 q₀ q₀, L v) := fun v =>
      tangent_chart_formula u₀ (TotalSpace.mk' Vec3 q₀ v) hq₀c
    have hlin : ContDiff ℝ ∞ (fun v : Vec3 => (chartAt Vec3 q₀ q₀, L v)) :=
      contDiff_const.prodMk L.contDiff
    have hcont : ContinuousAt
        (fun v : Vec3 => (TotalSpace.mk' Vec3 q₀ v : TangentBundle 𝓘(ℝ, Vec3) S.H)) v₀ := by
      have hmap : (fun v : Vec3 => (TotalSpace.mk' Vec3 q₀ v : TangentBundle 𝓘(ℝ, Vec3) S.H)) =
          fun v => tc.symm (chartAt Vec3 q₀ q₀, L v) := by
        funext v; rw [← hval v, tc.left_inv (hmem v)]
      rw [hmap]
      have htgt : (chartAt Vec3 q₀ q₀, L v₀) ∈ tc.target := by
        rw [← hval v₀]; exact tc.map_source (hmem v₀)
      exact ContinuousAt.comp (g := tc.symm) (f := fun v : Vec3 => (chartAt Vec3 q₀ q₀, L v))
        (tc.continuousOn_invFun.continuousAt (tc.open_target.mem_nhds htgt))
        hlin.continuous.continuousAt
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    have hfun : (fun v : Vec3 => extChartAt 𝓘(ℝ, Vec3 × Vec3) (TotalSpace.mk' Vec3 q₀ v₀)
        (TotalSpace.mk' Vec3 q₀ v : TangentBundle 𝓘(ℝ, Vec3) S.H)) =
        fun v => (chartAt Vec3 q₀ q₀, L v) := by
      funext v; exact hval v
    have hcd : ContDiffWithinAt ℝ ∞ (fun v : Vec3 => (chartAt Vec3 q₀ q₀, L v)) Set.univ v₀ :=
      hlin.contDiffAt.contDiffWithinAt
    simpa only [Function.comp_def, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, Set.range_id, hfun] using hcd
  exact (exponential_smooth (DH S) (DH_smooth S)).comp_contMDiff hsec hdom

/-- Every regular point `q₀ ∈ S.H` has trivial `U(1)²`-stabilizer `(2πℤ)²`: orientation-preserving
isometries in `SO(3)` fixing the 2D orbit tangent space must be the identity. -/
theorem horizon_regular_stab_trivial (S : SmoothVacuumBlackHoleExterior) {q₀ : S.H}
    (hreg : IsRegularH S q₀) {θ₁ θ₂ : ℝ} (hfix : axialH S θ₁ θ₂ q₀ = q₀) :
    ∃ m n : ℤ, θ₁ = m * (2 * Real.pi) ∧ θ₂ = n * (2 * Real.pi) := by
  apply axialH_fix_tangent_imp_period' S hfix
  let B : TangentSpace 𝓘(ℝ, Vec3) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) q₀ →L[ℝ] ℝ := (gH S).form q₀
  have hB_symm : ∀ x y, B x y = B y x := (gH S).symmetric q₀
  have hB_pos : ∀ v, v ≠ 0 → 0 < B v v := fun v hv => gH_pos S q₀ hv
  have hΦ1_ne : ΦH₁ S q₀ ≠ 0 := fun h0 => by
    have := hreg ![1, 0] (by simp [h0])
    have := congrFun this 0; norm_num at this
  let n1 : ℝ := Real.sqrt (B (ΦH₁ S q₀) (ΦH₁ S q₀))
  have hn1_pos : 0 < n1 := Real.sqrt_pos.mpr (hB_pos _ hΦ1_ne)
  let e₀ : TangentSpace 𝓘(ℝ, Vec3) q₀ := n1⁻¹ • ΦH₁ S q₀
  have he₀_norm : B e₀ e₀ = 1 := by
    simp only [e₀, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : n1 ^ 2 = (gH S).form q₀ (ΦH₁ S q₀) (ΦH₁ S q₀) :=
      Real.sq_sqrt (hB_pos _ hΦ1_ne).le
    rw [← hsq]; field_simp [hn1_pos.ne']
  let w₂ : TangentSpace 𝓘(ℝ, Vec3) q₀ := ΦH₂ S q₀ - B (ΦH₂ S q₀) e₀ • e₀
  have hw₂_ne : w₂ ≠ 0 := fun h0 => by
    have hcomb : (-(B (ΦH₂ S q₀) e₀ * n1⁻¹)) • ΦH₁ S q₀ + (1 : ℝ) • ΦH₂ S q₀ = 0 := by
      have : ΦH₂ S q₀ - (B (ΦH₂ S q₀) e₀ * n1⁻¹) • ΦH₁ S q₀ = 0 := by
        simpa only [w₂, e₀, smul_smul] using h0
      rw [one_smul, neg_smul]; abel_nf at this ⊢; exact this
    have := hreg ![-(B (ΦH₂ S q₀) e₀ * n1⁻¹), 1] (by simpa using hcomb)
    have := congrFun this 1; norm_num at this
  let n2 : ℝ := Real.sqrt (B w₂ w₂)
  have hn2_pos : 0 < n2 := Real.sqrt_pos.mpr (hB_pos _ hw₂_ne)
  let e₁ : TangentSpace 𝓘(ℝ, Vec3) q₀ := n2⁻¹ • w₂
  have he₁_norm : B e₁ e₁ = 1 := by
    simp only [e₁, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : n2 ^ 2 = B w₂ w₂ := Real.sq_sqrt (hB_pos _ hw₂_ne).le
    rw [← hsq]; field_simp [hn2_pos.ne']
  have he₀₁_orth : B e₀ e₁ = 0 := by
    have hw_orth : B e₀ w₂ = 0 := by
      simp only [w₂, B, map_sub, map_smul, smul_eq_mul]
      rw [(gH S).symmetric q₀ (ΦH₂ S q₀) e₀, he₀_norm]; ring
    simp only [e₁, B, map_smul, smul_eq_mul, hw_orth, mul_zero]
  let P_orth : TangentSpace 𝓘(ℝ, Vec3) q₀ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![B e₀ v, B e₁ v]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [B]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [B] }
  have hker_nt : ∃ w₃ : TangentSpace 𝓘(ℝ, Vec3) q₀, w₃ ≠ 0 ∧ B e₀ w₃ = 0 ∧ B e₁ w₃ = 0 := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective P_orth := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; by_contra hvn
      exact hno v hvn (congrFun hv 0) (congrFun hv 1)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hd1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) q₀) = 3 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3; simp
    have hd2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    omega
  obtain ⟨w₃, hw₃_ne, hw₃_0, hw₃_1⟩ := hker_nt
  let n3 : ℝ := Real.sqrt (B w₃ w₃)
  have hn3_pos : 0 < n3 := Real.sqrt_pos.mpr (hB_pos _ hw₃_ne)
  let e₂ : TangentSpace 𝓘(ℝ, Vec3) q₀ := n3⁻¹ • w₃
  let e : Fin 3 → TangentSpace 𝓘(ℝ, Vec3) q₀ := ![e₀, e₁, e₂]
  have he_on : ∀ i j : Fin 3, B (e i) (e j) = if i = j then 1 else 0 := by
    have he₂_norm : B e₂ e₂ = 1 := by
      simp only [e₂, B, map_smul, _root_.smul_apply, smul_eq_mul]
      have hsq : n3 ^ 2 = B w₃ w₃ := Real.sq_sqrt (hB_pos _ hw₃_ne).le
      rw [← hsq]; field_simp [hn3_pos.ne']
    have he₀₂ : B e₀ e₂ = 0 := by simp [e₂, B, hw₃_0]
    have he₁₂ : B e₁ e₂ = 0 := by simp [e₂, B, hw₃_1]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e, he₀_norm, he₁_norm, he₂_norm, he₀₁_orth, he₀₂, he₁₂,
        hB_symm e₁ e₀, hB_symm e₂ e₀, hB_symm e₂ e₁]
  let L := axialHIsoCLM S θ₁ θ₂ q₀
  have hL_isom : ∀ u v, B (L u) (L v) = B u v := axialHIsoCLM_isom S hfix
  have hL_e₀ : L e₀ = e₀ := by
    dsimp only [e₀, L]; rw [map_smul, axialHIsoCLM_ΦH₁ S hfix]
  have hL_e₁ : L e₁ = e₁ := by
    have hL_w₂ : L w₂ = w₂ := by
      dsimp only [w₂, L]; rw [map_sub, map_smul, axialHIsoCLM_ΦH₂ S hfix, hL_e₀]
    dsimp only [e₁]; rw [map_smul, hL_w₂]
  have hdim3 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) q₀) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3; simp
  obtain ⟨hexp, hL_sum, hA_det_eq, hA_orth_imp⟩ :=
    orthonormal_matrix_properties hdim3 B hB_symm e he_on L.toLinearMap
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => B (e i) (L (e j))
  have hA_orth : Aᵀ * A = 1 := hA_orth_imp hL_isom
  have hA_det : A.det = 1 := hA_det_eq.trans (axialHIsoCLM_det S hfix)
  have hA_fix0 : A *ᵥ (Pi.single (0 : Fin 3) (1 : ℝ)) = Pi.single 0 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change B (e i) (L e₀) = if i = 0 then 1 else 0
    rw [hL_e₀, show e₀ = e 0 from rfl, he_on i 0]
  have hA_fix1 : A *ᵥ (Pi.single (1 : Fin 3) (1 : ℝ)) = Pi.single 1 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change B (e i) (L e₁) = if i = 1 then 1 else 0
    rw [hL_e₁, show e₁ = e 1 from rfl, he_on i 1]
  have hA_one : A = 1 := so3_fix_two_orth_eq_one hA_orth hA_det hA_fix0 hA_fix1
  intro v
  conv_lhs => rw [hexp v]
  rw [map_sum]
  conv_rhs => rw [hexp v]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]; congr 1
  change L.toLinearMap (e j) = e j
  rw [hL_sum j]
  change ∑ i : Fin 3, A i j • e i = e j
  rw [hA_one]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Smooth normal slice chart around a regular point `q₀ ∈ S.H`:
`(θ₁, θ₂, r) ↦ axialH θ₁ θ₂ (sliceMap r)` gives a free `T² × (-δ, δ)` tube around `O(q₀)`. -/
structure HorizonRegularChart (S : SmoothVacuumBlackHoleExterior) (q₀ : S.H) where
  e_n : TangentSpace 𝓘(ℝ, Vec3) q₀
  e_n_unit : (gH S).form q₀ e_n e_n = 1
  e_n_orth₁ : (gH S).form q₀ e_n (ΦH₁ S q₀) = 0
  e_n_orth₂ : (gH S).form q₀ e_n (ΦH₂ S q₀) = 0
  δ : ℝ
  δ_pos : 0 < δ
  sliceMap : ℝ → S.H
  sliceMap_eq : ∀ r, sliceMap r =
    exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ (r • e_n))
  sliceMap_zero : sliceMap 0 = q₀
  sliceMap_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ sliceMap
  sliceMap_regular : ∀ r, |r| < δ → IsRegularH S (sliceMap r)
  tube_open : IsOpen {q : S.H | ∃ θ₁ θ₂ r : ℝ, |r| < δ ∧ axialH S θ₁ θ₂ (sliceMap r) = q}
  tube_inj : ∀ θ₁ θ₂ r r' : ℝ, |r| < δ → |r'| < δ →
    (axialH S θ₁ θ₂ (sliceMap r) = sliceMap r' ↔
      r = r' ∧ ∃ m n : ℤ, θ₁ = m * (2 * Real.pi) ∧ θ₂ = n * (2 * Real.pi))

theorem horizonRegularChart_exists (S : SmoothVacuumBlackHoleExterior) {q₀ : S.H}
    (hreg : IsRegularH S q₀) : Nonempty (HorizonRegularChart S q₀) := by
  let B := (gH S).form q₀
  have hB_pos : ∀ v, v ≠ 0 → 0 < B v v := fun v hv => gH_pos S q₀ hv
  -- Pick a unit normal vector `e_n` orthogonal to `ΦH₁ q₀` and `ΦH₂ q₀`
  let P_orth : TangentSpace 𝓘(ℝ, Vec3) q₀ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![B (ΦH₁ S q₀) v, B (ΦH₂ S q₀) v]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [B]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [B] }
  have hex_n : ∃ w : TangentSpace 𝓘(ℝ, Vec3) q₀, w ≠ 0 ∧ B (ΦH₁ S q₀) w = 0 ∧ B (ΦH₂ S q₀) w = 0 := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective P_orth := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; by_contra hvn
      exact hno v hvn (congrFun hv 0) (congrFun hv 1)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hd1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) q₀) = 3 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3; simp
    have hd2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    omega
  obtain ⟨w_n, hw_ne, hw_o1, hw_o2⟩ := hex_n
  let nn : ℝ := Real.sqrt (B w_n w_n)
  have hnn_pos : 0 < nn := Real.sqrt_pos.mpr (hB_pos _ hw_ne)
  let e_n : TangentSpace 𝓘(ℝ, Vec3) q₀ := nn⁻¹ • w_n
  have he_unit : B e_n e_n = 1 := by
    simp only [e_n, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : nn ^ 2 = B w_n w_n := Real.sq_sqrt (hB_pos _ hw_ne).le
    rw [← hsq]; field_simp [hnn_pos.ne']
  have he_o1 : B e_n (ΦH₁ S q₀) = 0 := by
    rw [(gH S).symmetric q₀ e_n (ΦH₁ S q₀)]; simp [e_n, B, hw_o1]
  have he_o2 : B e_n (ΦH₂ S q₀) = 0 := by
    rw [(gH S).symmetric q₀ e_n (ΦH₂ S q₀)]; simp [e_n, B, hw_o2]
  let sliceMap : ℝ → S.H := fun r =>
    exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ (r • e_n))
  have hslice_zero : sliceMap 0 = q₀ := by
    simpa [sliceMap] using (exponential_zero_and_derivative (DH S) (DH_smooth S) q₀).1
  let enV : Vec3 := e_n
  have hslice_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ sliceMap := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞
      ((fun v : Vec3 => exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ v)) ∘
        fun r : ℝ => r • enV)
    exact (contMDiff_exp_H_fiber S q₀).comp (contDiff_id.smul contDiff_const).contMDiff
  have hslice_deriv0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) sliceMap 0 (1 : ℝ) = e_n := by
    have hvel_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ (fun r : ℝ => r • enV) :=
      (contDiff_id.smul contDiff_const).contMDiff
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ)
      ((contMDiff_exp_H_fiber S q₀).mdifferentiable (by simp) _)
      (hvel_sm.mdifferentiable (by simp) 0) (1 : ℝ)
    rw [zero_smul] at hcomp
    have hlin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun r : ℝ => r • enV) 0 (1 : ℝ) = enV := by
      have hfd : HasFDerivAt (fun r : ℝ => r • enV) ((ContinuousLinearMap.id ℝ ℝ).smulRight enV) 0 :=
        (hasFDerivAt_id (0 : ℝ)).smul_const enV
      rw [hfd.hasMFDerivAt.mfderiv]
      change (1 : ℝ) • enV = enV
      exact one_smul ℝ _
    have hstep : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) sliceMap 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3)
          (fun v : Vec3 => exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ v)) 0 enV :=
      hcomp.trans (congrArg (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3)
        (fun v : Vec3 => exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ v)) 0) hlin)
    exact hstep.trans (congrArg (fun T => T enV) (exponential_zero_and_derivative (DH S) (DH_smooth S) q₀).2)
  -- Local diffeomorphism `F : (Fin 3 → ℝ) → S.H := fun x => axialH S (x 0) (x 1) (sliceMap (x 2))`
  let F : (Fin 3 → ℝ) → S.H := fun x => axialH S (x 0) (x 1) (sliceMap (x 2))
  have hF_sm : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) ∞ F := by
    change ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) ∞
      ((fun p : (ℝ × ℝ) × S.H => axialH S p.1.1 p.1.2 p.2) ∘
        fun x : Fin 3 → ℝ => ((x 0, x 1), sliceMap (x 2)))
    exact (axialH_smooth S).comp
      ((((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)).contMDiff).prodMk
        ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (1 : Fin 3)).contMDiff)).prodMk
        (hslice_sm.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)).contMDiff))
  have hF_d0 : ∀ i : Fin 3, mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single i 1) =
      match i with | 0 => ΦH₁ S q₀ | 1 => ΦH₂ S q₀ | 2 => e_n := by
    intro i
    have hcomp_ray : ∀ (v : Fin 3 → ℝ),
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 v =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t : ℝ => F (t • v)) 0 (1 : ℝ) := fun v => by
      let Lr : ℝ →L[ℝ] (Fin 3 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
      have hcomp := ((hF_sm.mdifferentiable (by simp) (Lr 0)).hasMFDerivAt.comp (0 : ℝ)
        Lr.hasFDerivAt.hasMFDerivAt).mfderiv
      have heq := congrArg (fun T => T (1 : ℝ)) hcomp
      have hR : ((mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F (Lr 0)).comp Lr) (1 : ℝ) =
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F (Lr 0) v := by
        change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F (Lr 0) ((1 : ℝ) • v) = _
        rw [one_smul]
      have haux : ∀ {x : Fin 3 → ℝ} (_ : x = 0),
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F x v =
            mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 v := by
        rintro _ rfl; rfl
      exact ((haux (map_zero Lr)).symm.trans hR.symm).trans heq.symm
    fin_cases i
    · change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single 0 1) = ΦH₁ S q₀
      have hfun : (fun t : ℝ => F (t • (Pi.single 0 1 : Fin 3 → ℝ))) = fun t => axialH S t 0 q₀ := by
        funext t; simp [F, hslice_zero]
      exact (hcomp_ray (Pi.single 0 1)).trans
        (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun)
    · change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single 1 1) = ΦH₂ S q₀
      have hfun : (fun t : ℝ => F (t • (Pi.single 1 1 : Fin 3 → ℝ))) = fun t => axialH S 0 t q₀ := by
        funext t; simp [F, hslice_zero]
      exact (hcomp_ray (Pi.single 1 1)).trans
        (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun)
    · change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single 2 1) = e_n
      have hfun : (fun t : ℝ => F (t • (Pi.single 2 1 : Fin 3 → ℝ))) = sliceMap := by
        funext t; simp [F, axialH_zero]
      exact (hcomp_ray (Pi.single 2 1)).trans
        ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun).trans hslice_deriv0)
  have hdim3 : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ Vec3 := by simp
  have hF_bij0 : Function.Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0) := by
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0) := by
      intro (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) huv
      suffices h : u - v = 0 from sub_eq_zero.mp h
      set d : Fin 3 → ℝ := u - v
      have hd0 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 d = 0 := by rw [map_sub, huv, sub_self]
      have hexp : d = d 0 • Pi.single 0 1 + d 1 • Pi.single 1 1 + d 2 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      rw [hexp, map_add, map_add, map_smul, map_smul, map_smul,
        hF_d0 0, hF_d0 1, hF_d0 2] at hd0
      have hd2 : d 2 = 0 := by
        have h1 := congrArg (B e_n) hd0
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, he_o1, he_o2, he_unit,
          mul_zero, mul_one, add_zero, zero_add] at h1
        exact h1
      rw [hd2, zero_smul, add_zero] at hd0
      have hc0 := hreg ![d 0, d 1] (by simpa using hd0)
      ext i; fin_cases i
      · exact congrFun hc0 0
      · exact congrFun hc0 1
      · exact hd2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim3).mp hinj⟩
  obtain ⟨η, _, _, hη_pos, _, _, _, _, hF_inj, _, _, _, _, hF_bij⟩ :=
    local_diffeo_of_bijective_mfderiv hdim3 isOpen_univ (Set.mem_univ 0) hF_sm.contMDiffOn hF_bij0
  -- Apply `equivariant_tube_injectivity` with `R = fun _ _ r => r` (since `Stab(q₀) = (2πℤ)²`)!
  have hslice_inj : Set.InjOn sliceMap (Metric.ball 0 η) := fun r₁ hr₁ r₂ hr₂ heq => by
    have hx₁ : (![0, 0, r₁] : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) η := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i <;> simp [hη_pos]
      simpa [Metric.mem_ball, Real.dist_eq] using hr₁
    have hx₂ : (![0, 0, r₂] : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) η := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i <;> simp [hη_pos]
      simpa [Metric.mem_ball, Real.dist_eq] using hr₂
    have hF_eq : F ![0, 0, r₁] = F ![0, 0, r₂] := by simpa [F, axialH_zero] using heq
    exact congrFun (hF_inj hx₁ hx₂ hF_eq) 2
  have hR_equiv : ∀ θ₁ θ₂ r, axialH S θ₁ θ₂ q₀ = q₀ → r ∈ Metric.ball 0 η →
      axialH S θ₁ θ₂ (sliceMap r) = sliceMap r := fun θ₁ θ₂ r hfix _ => by
    obtain ⟨m, n, rfl, rfl⟩ := horizon_regular_stab_trivial S hreg hfix
    simpa [axialH_zero] using
      periodic_z_action (axialH S) (axialH_period₁ S) (axialH_period₂ S) m n 0 0 (sliceMap r)
  have hlocal : ∀ x₁ x₂ : ℝ, |x₁| < η → |x₂| < η → ∀ r r' : ℝ,
      r ∈ Metric.ball 0 η → r' ∈ Metric.ball 0 η →
      axialH S x₁ x₂ (sliceMap r) = sliceMap r' → axialH S x₁ x₂ q₀ = q₀ := by
    intro x₁ x₂ hx₁ hx₂ r r' hr hr' heq
    have hp1 : (![x₁, x₂, r] : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) η := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · exact hx₁
      · exact hx₂
      · simpa [Metric.mem_ball, Real.dist_eq] using hr
    have hp2 : (![0, 0, r'] : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) η := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · simpa using hη_pos
      · simpa using hη_pos
      · simpa [Metric.mem_ball, Real.dist_eq] using hr'
    have hEq := hF_inj hp1 hp2 (by simpa [F, axialH_zero] using heq)
    have h1 : x₁ = 0 := congrFun hEq 0
    have h2 : x₂ = 0 := congrFun hEq 1
    rw [h1, h2, axialH_zero]
  obtain ⟨δ, hδ_pos, hδ_le, htube⟩ := equivariant_tube_injectivity (axialH S)
    (axialH_smooth S).continuous (axialH_zero S) (axialH_add S) (axialH_period₁ S)
    (axialH_period₂ S) q₀ sliceMap η hη_pos hslice_sm.continuous.continuousOn hslice_zero
    hslice_inj (fun _ _ r => r) (fun _ _ _ _ => rfl) hR_equiv η hη_pos le_rfl hlocal
  -- Regularity on `(-δ, δ)` follows from bijectivity of `mfderiv F ![0, 0, r]`!
  have hreg_on : ∀ r, |r| < δ → IsRegularH S (sliceMap r) := by
    intro r hr c hc
    have hmem : (![0, 0, r] : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) η := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i <;> simp [hη_pos]
      exact lt_of_lt_of_le hr hδ_le
    have hbij := hF_bij ![0, 0, r] hmem
    have hvec : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F ![0, 0, r] ![c 0, c 1, 0] =
        c 0 • ΦH₁ S (sliceMap r) + c 1 • ΦH₂ S (sliceMap r) := by
      have hcur : (F ∘ fun t : ℝ => (![0, 0, r] : Fin 3 → ℝ) + t • ![c 0, c 1, 0]) =
          fun t => axialH S (c 0 * t) (c 1 * t) (sliceMap r) := by
        funext t
        simp [F, mul_comm t]
      have hmd_c : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ)
          (fun t : ℝ => (![0, 0, r] : Fin 3 → ℝ) + t • ![c 0, c 1, 0]) 0 := by
        have hsm_c : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞
            (fun t : ℝ => (![0, 0, r] : Fin 3 → ℝ) + t • ![c 0, c 1, 0]) :=
          (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
        exact hsm_c.mdifferentiable (by simp) 0
      have hc1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ)
        (hF_sm.mdifferentiable (by simp) _) hmd_c (1 : ℝ)
      have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ)
          (fun t : ℝ => (![0, 0, r] : Fin 3 → ℝ) + t • ![c 0, c 1, 0]) 0 (1 : ℝ) = ![c 0, c 1, 0] := by
        have hfd0 : HasFDerivAt (fun t : ℝ => (![0, 0, r] : Fin 3 → ℝ) + t • ![c 0, c 1, 0])
            (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight (![c 0, c 1, 0] : Fin 3 → ℝ)) (0 : ℝ) :=
          (hasFDerivAt_const (![0, 0, r] : Fin 3 → ℝ) (0 : ℝ)).add
            ((hasFDerivAt_id (0 : ℝ)).smul_const (![c 0, c 1, 0] : Fin 3 → ℝ))
        rw [zero_add] at hfd0
        rw [hfd0.hasMFDerivAt.mfderiv]
        change (1 : ℝ) • (![c 0, c 1, 0] : Fin 3 → ℝ) = ![c 0, c 1, 0]
        exact one_smul ℝ _
      rw [hcur, zero_smul, add_zero] at hc1
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => axialH S (c 0 * t) (c 1 * t) (sliceMap r)) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F ![0, 0, r]
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun t : ℝ => (![0, 0, r] : Fin 3 → ℝ) + t • ![c 0, c 1, 0]) 0 (1 : ℝ)) at hc1
      rw [hvel] at hc1
      rw [← hc1, mfderiv_axialH_lincomb]
    have hzero : (![c 0, c 1, 0] : Fin 3 → ℝ) = (0 : Fin 3 → ℝ) :=
      hbij.1 (by rw [hvec, hc, map_zero])
    ext i; fin_cases i
    · exact congrFun hzero 0
    · exact congrFun hzero 1
  -- Openness of the `U(1)²`-tube: union of `axialH θ₁ θ₂ '' (F '' ball 0 δ)`!
  have htube_open : IsOpen {q : S.H | ∃ θ₁ θ₂ r : ℝ, |r| < δ ∧ axialH S θ₁ θ₂ (sliceMap r) = q} := by
    have hball_open : IsOpen (F '' Metric.ball (0 : Fin 3 → ℝ) δ) :=
      isOpen_image_of_bijective_mfderiv hdim3 Metric.isOpen_ball hF_sm.contMDiffOn
        (fun x hx => hF_bij x (Metric.ball_subset_ball hδ_le hx))
    have heq_set : {q : S.H | ∃ θ₁ θ₂ r : ℝ, |r| < δ ∧ axialH S θ₁ θ₂ (sliceMap r) = q} =
        ⋃ (p : ℝ × ℝ), axialHHomeo S p.1 p.2 '' (F '' Metric.ball (0 : Fin 3 → ℝ) δ) := by
      ext q
      constructor
      · rintro ⟨θ₁, θ₂, r, hr, rfl⟩
        refine Set.mem_iUnion.mpr ⟨(θ₁, θ₂), ⟨sliceMap r, ⟨![0, 0, r], ?_, by simp [F, axialH_zero]⟩, rfl⟩⟩
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_pos]
        intro i; fin_cases i <;> simp [hδ_pos, hr]
      · intro hq
        obtain ⟨⟨θ₁, θ₂⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hq
        refine ⟨θ₁ + x 0, θ₂ + x 1, x 2, ?_, by rw [axialH_add]; rfl⟩
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_pos] at hx
        exact hx 2
    rw [heq_set]
    exact isOpen_iUnion fun p => (axialHHomeo S p.1 p.2).isOpenMap _ hball_open
  refine ⟨⟨e_n, he_unit, he_o1, he_o2, δ, hδ_pos, sliceMap, fun _ => rfl, hslice_zero,
    hslice_sm, hreg_on, htube_open, fun θ₁ θ₂ r r' hr hr' => ?_⟩⟩
  constructor
  · intro heq
    have hr_b : r ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq] using hr
    have hr'_b : r' ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq] using hr'
    obtain ⟨hfix, hrr'⟩ := htube θ₁ θ₂ r r' hr_b hr'_b heq
    exact ⟨hrr', horizon_regular_stab_trivial S hreg hfix⟩
  · rintro ⟨rfl, m, n, rfl, rfl⟩
    have hfix : axialH S (m * (2 * Real.pi)) (n * (2 * Real.pi)) q₀ = q₀ := by
      simpa [axialH_zero] using
        periodic_z_action (axialH S) (axialH_period₁ S) (axialH_period₂ S) m n 0 0 q₀
    exact hR_equiv _ _ r hfix (by simpa [Metric.mem_ball, Real.dist_eq] using lt_of_lt_of_le hr hδ_le)

/-- 2D Euclidean rotation on `Plane = ℝ × ℝ` by angle `θ`. -/
def rotPlane (θ : ℝ) (w : Plane) : Plane :=
  (Real.cos θ * w.1 - Real.sin θ * w.2, Real.sin θ * w.1 + Real.cos θ * w.2)

theorem rotPlane_zero (w : Plane) : rotPlane 0 w = w := by
  ext <;> simp [rotPlane]

theorem rotPlane_add (a b : ℝ) (w : Plane) : rotPlane (a + b) w = rotPlane a (rotPlane b w) := by
  ext <;> simp only [rotPlane, Real.cos_add, Real.sin_add] <;> ring

theorem rotPlane_pi (w : Plane) : rotPlane Real.pi w = (-w.1, -w.2) := by
  ext <;> simp [rotPlane]

theorem rotPlane_sq_norm (θ : ℝ) (w : Plane) :
    (rotPlane θ w).1 ^ 2 + (rotPlane θ w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
  dsimp only [rotPlane]
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Smooth `U(1)²`-equivariant polar normal-exponential slice chart around a pole `q₀ ∈ S.H`. -/
structure HorizonPoleChart (S : SmoothVacuumBlackHoleExterior) (q₀ : S.H) (v : ℤ × ℤ) where
  v_prim : PrimitiveLatticeVec v
  u : ℤ × ℤ
  unimodular : v.1 * u.2 - v.2 * u.1 = 1
  v_vanish : (v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀ = 0
  u_nonzero : (u.1 : ℝ) • ΦH₁ S q₀ + (u.2 : ℝ) • ΦH₂ S q₀ ≠ 0
  e₁ : TangentSpace 𝓘(ℝ, Vec3) q₀
  e₂ : TangentSpace 𝓘(ℝ, Vec3) q₀
  e₁_unit : (gH S).form q₀ e₁ e₁ = 1
  e₂_unit : (gH S).form q₀ e₂ e₂ = 1
  e₁₂_orth : (gH S).form q₀ e₁ e₂ = 0
  e₁_orth₁ : (gH S).form q₀ e₁ (ΦH₁ S q₀) = 0
  e₁_orth₂ : (gH S).form q₀ e₁ (ΦH₂ S q₀) = 0
  e₂_orth₁ : (gH S).form q₀ e₂ (ΦH₁ S q₀) = 0
  e₂_orth₂ : (gH S).form q₀ e₂ (ΦH₂ S q₀) = 0
  rot_e₁ : ∀ θ : ℝ, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)) q₀ e₁ =
    Real.cos θ • e₁ + Real.sin θ • e₂
  rot_e₂ : ∀ θ : ℝ, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)) q₀ e₂ =
    (-Real.sin θ) • e₁ + Real.cos θ • e₂
  stab_iff : ∀ θ₁ θ₂ : ℝ, axialH S θ₁ θ₂ q₀ = q₀ ↔
    ∃ (θ : ℝ) (m n : ℤ), θ₁ = (v.1 : ℝ) * θ + m * (2 * Real.pi) ∧
      θ₂ = (v.2 : ℝ) * θ + n * (2 * Real.pi)
  δ : ℝ
  δ_pos : 0 < δ
  sliceMap : Plane → S.H
  sliceMap_eq : ∀ w : Plane, sliceMap w =
    exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ (w.1 • e₁ + w.2 • e₂))
  sliceMap_zero : sliceMap (0, 0) = q₀
  sliceMap_smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) ∞ sliceMap
  sliceMap_equiv : ∀ (θ : ℝ) (w : Plane),
    axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (sliceMap w) = sliceMap (rotPlane θ w)
  sliceMap_regular_iff : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 →
    (IsRegularH S (sliceMap w) ↔ w ≠ (0, 0))
  tube_open : IsOpen {q : S.H | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
    w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 ∧ axialH S θ₁ θ₂ (sliceMap w) = q}
  tube_inj : ∀ (θ₁ θ₂ : ℝ) (w w' : Plane),
    w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 → w'.1 ^ 2 + w'.2 ^ 2 < δ ^ 2 →
    (axialH S θ₁ θ₂ (sliceMap w) = sliceMap w' ↔
      ∃ (θ : ℝ) (m n : ℤ), θ₁ = (v.1 : ℝ) * θ + m * (2 * Real.pi) ∧
        θ₂ = (v.2 : ℝ) * θ + n * (2 * Real.pi) ∧ rotPlane θ w = w')

/-- Helper for `horizon_pole_isotropy`: extracts the primitive circle stabilizer `v`, Bézout
complement `u`, and `gH`-orthonormal basis `(e_u, f₁, f₂)` with `e_u ∝ u · ΦH`. -/
private theorem horizon_pole_frame (S : SmoothVacuumBlackHoleExterior) {q₀ : S.H}
    (hnotreg : ¬ IsRegularH S q₀) :
    ∃ (v u : ℤ × ℤ) (e_u f₁ f₂ : TangentSpace 𝓘(ℝ, Vec3) q₀),
      PrimitiveLatticeVec v ∧ v.1 * u.2 - v.2 * u.1 = 1 ∧
      (v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀ = 0 ∧
      (u.1 : ℝ) • ΦH₁ S q₀ + (u.2 : ℝ) • ΦH₂ S q₀ ≠ 0 ∧
      (∀ θ : ℝ, axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ = q₀) ∧
      (∃ nu : ℝ, 0 < nu ∧ e_u = nu⁻¹ • ((u.1 : ℝ) • ΦH₁ S q₀ + (u.2 : ℝ) • ΦH₂ S q₀)) ∧
      (∀ w, (gH S).form q₀ e_u w = 0 → (gH S).form q₀ w (ΦH₁ S q₀) = 0 ∧ (gH S).form q₀ w (ΦH₂ S q₀) = 0) ∧
      (∀ i j : Fin 3, (gH S).form q₀ (![e_u, f₁, f₂] i) (![e_u, f₁, f₂] j) = if i = j then 1 else 0) := by
  unfold IsRegularH at hnotreg
  push Not at hnotreg
  obtain ⟨c, hc_zero, hc_ne⟩ := hnotreg
  have hc_pair_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hc_ne; ext i; fin_cases i <;> [exact h.1; exact h.2]
  let K : Set (ℝ × ℝ) := {x : ℝ × ℝ | axialH S x.1 x.2 q₀ = q₀}
  have hK_closed : IsClosed K :=
    isClosed_eq ((axialH_smooth S).continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hK_zero : (0, 0) ∈ K := axialH_zero S q₀
  have hK_add : ∀ x y, x ∈ K → y ∈ K → x + y ∈ K := fun x y hx hy => by
    change axialH S (x.1 + y.1) (x.2 + y.2) q₀ = q₀
    rw [axialH_add, hy, hx]
  have hK_neg : ∀ x, x ∈ K → -x ∈ K := fun x hx => by
    change axialH S (-x.1) (-x.2) q₀ = q₀
    have h1 := axialH_add S (-x.1) (-x.2) x.1 x.2 q₀
    rw [neg_add_cancel, neg_add_cancel, axialH_zero, hx] at h1
    exact h1.symm
  have hK_per1 : (2 * Real.pi, 0) ∈ K := by
    change axialH S (2 * Real.pi) 0 q₀ = q₀
    simpa [axialH_zero] using axialH_period₁ S 0 0 q₀
  have hK_per2 : (0, 2 * Real.pi) ∈ K := by
    change axialH S 0 (2 * Real.pi) q₀ = q₀
    simpa [axialH_zero] using axialH_period₂ S 0 0 q₀
  have hK_proper : K ≠ Set.univ := by
    intro huniv
    have h1 : (fun θ => axialH S θ 0 q₀) = fun _ => q₀ := by
      funext θ; exact Set.eq_univ_iff_forall.mp huniv (θ, 0)
    have h2 : (fun θ => axialH S 0 θ q₀) = fun _ => q₀ := by
      funext θ; exact Set.eq_univ_iff_forall.mp huniv (0, θ)
    have hΦ1 : ΦH₁ S q₀ = 0 := by unfold ΦH₁; rw [h1, mfderiv_const]; rfl
    have hΦ2 : ΦH₂ S q₀ = 0 := by unfold ΦH₂; rw [h2, mfderiv_const]; rfl
    rcases horizon_ΦH_not_both_zero S q₀ with h | h <;> contradiction
  have hK_line : ∀ t : ℝ, (t * c 0, t * c 1) ∈ K := fun t => by
    change axialH S (t * c 0) (t * c 1) q₀ = q₀
    simpa only [mul_comm t] using axialH_fix_of_lincomb_zero S hc_zero t
  obtain ⟨v, hv_prim, _, hv_K⟩ := exists_primitive_of_closed_subgroup_line K hK_closed hK_zero
    hK_add hK_neg hK_per1 hK_per2 hK_proper hc_pair_ne hK_line
  obtain ⟨u, hunim⟩ := exists_bezout_complement v hv_prim
  have hv_fix : ∀ θ : ℝ, axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ = q₀ := fun θ => by
    have h := hv_K θ
    change axialH S (θ * (v.1 : ℝ)) (θ * (v.2 : ℝ)) q₀ = q₀ at h
    simpa only [mul_comm θ] using h
  have hv_van : (v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀ = 0 := by
    have h1 := mfderiv_axialH_lincomb S (v.1 : ℝ) (v.2 : ℝ) q₀
    have hconst : (fun t : ℝ => axialH S ((v.1 : ℝ) * t) ((v.2 : ℝ) * t) q₀) = fun _ => q₀ :=
      funext hv_fix
    rw [hconst, mfderiv_const] at h1
    exact h1.symm
  let Xu : TangentSpace 𝓘(ℝ, Vec3) q₀ := (u.1 : ℝ) • ΦH₁ S q₀ + (u.2 : ℝ) • ΦH₂ S q₀
  have hdet_r : (v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by exact_mod_cast hunim
  have hΦ1_Xu : ΦH₁ S q₀ = (-(v.2 : ℝ)) • Xu := by
    have hcoef : (u.2 : ℝ) * (v.1 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by linarith
    have h1 : (u.2 : ℝ) • ((v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀) - (v.2 : ℝ) • Xu = ΦH₁ S q₀ := by
      calc (u.2 : ℝ) • ((v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀) - (v.2 : ℝ) • Xu
          = ((u.2 : ℝ) * (v.1 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ)) • ΦH₁ S q₀ := by dsimp only [Xu]; module
        _ = ΦH₁ S q₀ := by rw [hcoef, one_smul]
    rw [← h1, hv_van, smul_zero, zero_sub, neg_smul]
  have hΦ2_Xu : ΦH₂ S q₀ = (v.1 : ℝ) • Xu := by
    have hcoef : (v.1 : ℝ) * (u.2 : ℝ) - (u.1 : ℝ) * (v.2 : ℝ) = 1 := by linarith
    have h2 : (v.1 : ℝ) • Xu - (u.1 : ℝ) • ((v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀) = ΦH₂ S q₀ := by
      calc (v.1 : ℝ) • Xu - (u.1 : ℝ) • ((v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀)
          = ((v.1 : ℝ) * (u.2 : ℝ) - (u.1 : ℝ) * (v.2 : ℝ)) • ΦH₂ S q₀ := by dsimp only [Xu]; module
        _ = ΦH₂ S q₀ := by rw [hcoef, one_smul]
    rw [← h2, hv_van, smul_zero, sub_zero]
  have hXu_ne : Xu ≠ 0 := by
    intro h0
    have hΦ1 : ΦH₁ S q₀ = 0 := by rw [hΦ1_Xu, h0, smul_zero]
    have hΦ2 : ΦH₂ S q₀ = 0 := by rw [hΦ2_Xu, h0, smul_zero]
    rcases horizon_ΦH_not_both_zero S q₀ with h | h <;> contradiction
  let B := (gH S).form q₀
  have hB_symm : ∀ x y, B x y = B y x := (gH S).symmetric q₀
  have hB_pos : ∀ w, w ≠ 0 → 0 < B w w := fun w hw => gH_pos S q₀ hw
  let nu : ℝ := Real.sqrt (B Xu Xu)
  have hnu_pos : 0 < nu := Real.sqrt_pos.mpr (hB_pos _ hXu_ne)
  let e_u : TangentSpace 𝓘(ℝ, Vec3) q₀ := nu⁻¹ • Xu
  have heu_unit : B e_u e_u = 1 := by
    simp only [e_u, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : nu ^ 2 = B Xu Xu := Real.sq_sqrt (hB_pos _ hXu_ne).le
    rw [← hsq]; field_simp [hnu_pos.ne']
  have hdim3 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) q₀) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3; simp
  let P_u : TangentSpace 𝓘(ℝ, Vec3) q₀ →ₗ[ℝ] ℝ :=
    { toFun := fun w => B e_u w, map_add' := fun a b => by simp [B], map_smul' := fun r a => by simp [B] }
  have hex_f1 : ∃ w₁ : TangentSpace 𝓘(ℝ, Vec3) q₀, w₁ ≠ 0 ∧ B e_u w₁ = 0 := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective P_u := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw; by_contra hwn; exact hno w hwn hw
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hd2 : Module.finrank ℝ ℝ = 1 := by simp
    omega
  obtain ⟨w₁, hw₁_ne, hw₁_o⟩ := hex_f1
  let n1 := Real.sqrt (B w₁ w₁)
  have hn1_pos : 0 < n1 := Real.sqrt_pos.mpr (hB_pos _ hw₁_ne)
  let f₁ : TangentSpace 𝓘(ℝ, Vec3) q₀ := n1⁻¹ • w₁
  have hf1_unit : B f₁ f₁ = 1 := by
    simp only [f₁, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : n1 ^ 2 = B w₁ w₁ := Real.sq_sqrt (hB_pos _ hw₁_ne).le
    rw [← hsq]; field_simp [hn1_pos.ne']
  have hf1_ou : B e_u f₁ = 0 := by simp [f₁, B, hw₁_o]
  let P_u1 : TangentSpace 𝓘(ℝ, Vec3) q₀ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w => ![B e_u w, B f₁ w]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [B]
      map_smul' := fun r a => by ext i; fin_cases i <;> simp [B] }
  have hex_f2 : ∃ w₂ : TangentSpace 𝓘(ℝ, Vec3) q₀, w₂ ≠ 0 ∧ B e_u w₂ = 0 ∧ B f₁ w₂ = 0 := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective P_u1 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw; by_contra hwn; exact hno w hwn (congrFun hw 0) (congrFun hw 1)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hd2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    omega
  obtain ⟨w₂, hw₂_ne, hw₂_ou, hw₂_o1⟩ := hex_f2
  let n2 := Real.sqrt (B w₂ w₂)
  have hn2_pos : 0 < n2 := Real.sqrt_pos.mpr (hB_pos _ hw₂_ne)
  let f₂ : TangentSpace 𝓘(ℝ, Vec3) q₀ := n2⁻¹ • w₂
  have hf2_unit : B f₂ f₂ = 1 := by
    simp only [f₂, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : n2 ^ 2 = B w₂ w₂ := Real.sq_sqrt (hB_pos _ hw₂_ne).le
    rw [← hsq]; field_simp [hn2_pos.ne']
  have hf2_ou : B e_u f₂ = 0 := by simp [f₂, B, hw₂_ou]
  have hf2_o1 : B f₁ f₂ = 0 := by simp [f₂, B, hw₂_o1]
  have heb_on : ∀ i j : Fin 3, B (![e_u, f₁, f₂] i) (![e_u, f₁, f₂] j) = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [heu_unit, hf1_unit, hf2_unit, hf1_ou, hf2_ou, hf2_o1,
        hB_symm f₁ e_u, hB_symm f₂ e_u, hB_symm f₂ f₁]
  have horth_Φ : ∀ w, B e_u w = 0 → B w (ΦH₁ S q₀) = 0 ∧ B w (ΦH₂ S q₀) = 0 := fun w hw => by
    have hXu_w : B Xu w = 0 := by
      have : nu⁻¹ * B Xu w = 0 := by simpa only [e_u, B, map_smul, _root_.smul_apply, smul_eq_mul] using hw
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hnu_pos.ne')
    rw [hΦ1_Xu, hΦ2_Xu, hB_symm w, hB_symm w]
    simp [B, hXu_w]
  exact ⟨v, u, e_u, f₁, f₂, hv_prim, hunim, hv_van, hXu_ne, hv_fix, ⟨nu, hnu_pos, rfl⟩, horth_Φ, heb_on⟩

/-- Isotropy classification at a non-regular point `q₀ ∈ S.H`: extracts the primitive circle
stabilizer `S¹_v`, a Bézout complement `u`, an orthonormal normal frame `(e₁, e₂)` on which `S¹_v`
acts by `rot2 θ`, and the exact stabilizer `Stab(q₀) = S¹_v + (2πℤ)²`. -/
private theorem horizon_pole_isotropy (S : SmoothVacuumBlackHoleExterior) {q₀ : S.H}
    (hnotreg : ¬ IsRegularH S q₀) :
    ∃ (v u : ℤ × ℤ) (e₁ e₂ : TangentSpace 𝓘(ℝ, Vec3) q₀),
      PrimitiveLatticeVec v ∧ v.1 * u.2 - v.2 * u.1 = 1 ∧
      (v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀ = 0 ∧
      (u.1 : ℝ) • ΦH₁ S q₀ + (u.2 : ℝ) • ΦH₂ S q₀ ≠ 0 ∧
      (gH S).form q₀ e₁ e₁ = 1 ∧ (gH S).form q₀ e₂ e₂ = 1 ∧ (gH S).form q₀ e₁ e₂ = 0 ∧
      (gH S).form q₀ e₁ (ΦH₁ S q₀) = 0 ∧ (gH S).form q₀ e₁ (ΦH₂ S q₀) = 0 ∧
      (gH S).form q₀ e₂ (ΦH₁ S q₀) = 0 ∧ (gH S).form q₀ e₂ (ΦH₂ S q₀) = 0 ∧
      (∀ θ : ℝ, axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ = q₀) ∧
      (∀ θ : ℝ, axialHIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ e₁ =
        Real.cos θ • e₁ + Real.sin θ • e₂) ∧
      (∀ θ : ℝ, axialHIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ e₂ =
        (-Real.sin θ) • e₁ + Real.cos θ • e₂) ∧
      (∀ θ₁ θ₂ : ℝ, axialH S θ₁ θ₂ q₀ = q₀ ↔
        ∃ (θ : ℝ) (m n : ℤ), θ₁ = (v.1 : ℝ) * θ + m * (2 * Real.pi) ∧
          θ₂ = (v.2 : ℝ) * θ + n * (2 * Real.pi)) := by
  obtain ⟨v, u, e_u, f₁, f₂, hv_prim, hunim, hv_van, hXu_ne, hv_fix, ⟨nu, _, heu_eq⟩, horth_Φ, heb_on⟩ :=
    horizon_pole_frame S hnotreg
  let B := (gH S).form q₀
  have hB_symm : ∀ x y, B x y = B y x := (gH S).symmetric q₀
  have hdim3 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) q₀) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3; simp
  let eb : Fin 3 → TangentSpace 𝓘(ℝ, Vec3) q₀ := ![e_u, f₁, f₂]
  have hf1_unit : B f₁ f₁ = 1 := by simpa [eb] using heb_on 1 1
  have hf2_unit : B f₂ f₂ = 1 := by simpa [eb] using heb_on 2 2
  have hf1_ou : B e_u f₁ = 0 := by simpa [eb] using heb_on 0 1
  have hf2_ou : B e_u f₂ = 0 := by simpa [eb] using heb_on 0 2
  have hf2_o1 : B f₁ f₂ = 0 := by simpa [eb] using heb_on 1 2
  -- Non-dependent `3 × 3` and `2 × 2` isotropy matrices via `axialHIsoCLM`!
  let M3_of : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun θ₁ θ₂ =>
    Matrix.of fun i j => B (eb i) (axialHIsoCLM S θ₁ θ₂ q₀ (eb j))
  let M2_of : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ₁ θ₂ =>
    Matrix.of fun i j => B (eb i.succ) (axialHIsoCLM S θ₁ θ₂ q₀ (eb j.succ))
  have hstab_mat : ∀ {θ₁ θ₂ : ℝ} (hfix : axialH S θ₁ θ₂ q₀ = q₀),
      M3_of θ₁ θ₂ = blockDiag12 (M2_of θ₁ θ₂) ∧
      (M2_of θ₁ θ₂)ᵀ * M2_of θ₁ θ₂ = 1 ∧ (M2_of θ₁ θ₂).det = 1 ∧
      (∀ v, v = ∑ i : Fin 3, B (eb i) v • eb i) ∧
      (∀ j : Fin 3, axialHIsoCLM S θ₁ θ₂ q₀ (eb j) = ∑ i : Fin 3, M3_of θ₁ θ₂ i j • eb i) := by
    intro θ₁ θ₂ hfix
    let L := axialHIsoCLM S θ₁ θ₂ q₀
    have hL_isom : ∀ x y, B (L x) (L y) = B x y := axialHIsoCLM_isom S hfix
    have hL_eu : L e_u = e_u := by
      rw [heu_eq]; dsimp only [L]
      rw [map_smul, map_add, map_smul, map_smul, axialHIsoCLM_ΦH₁ S hfix, axialHIsoCLM_ΦH₂ S hfix]
    obtain ⟨hexp, hL_sum, hM3_det_eq, hM3_orth_imp⟩ :=
      orthonormal_matrix_properties hdim3 B hB_symm eb heb_on L.toLinearMap
    have hM3_orth : (M3_of θ₁ θ₂)ᵀ * M3_of θ₁ θ₂ = 1 := hM3_orth_imp hL_isom
    have hM3_det : (M3_of θ₁ θ₂).det = 1 := hM3_det_eq.trans (axialHIsoCLM_det S hfix)
    have hcol0 : ∀ i : Fin 3, M3_of θ₁ θ₂ i 0 = if i = 0 then 1 else 0 := fun i => by
      change B (eb i) (L e_u) = _; rw [hL_eu]; exact heb_on i 0
    have hrow0 : ∀ j : Fin 3, M3_of θ₁ θ₂ 0 j = if j = 0 then 1 else 0 := fun j => by
      change B (eb 0) (L (eb j)) = _
      have he0 : eb 0 = e_u := rfl
      rw [he0, ← hL_eu, hL_isom, ← he0]; simpa [B, eb, eq_comm] using heb_on 0 j
    have hblock : M3_of θ₁ θ₂ = blockDiag12 (M2_of θ₁ θ₂) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag12, M2_of, M3_of, hcol0, hrow0]
    have hM2_orth : (M2_of θ₁ θ₂)ᵀ * M2_of θ₁ θ₂ = 1 := by
      ext i j
      have h1 := congrFun (congrFun hM3_orth i.succ) j.succ
      rw [hblock] at h1
      fin_cases i <;> fin_cases j <;>
        simpa [blockDiag12, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] using h1
    have hM2_det : (M2_of θ₁ θ₂).det = 1 := by
      rw [hblock] at hM3_det
      simpa [blockDiag12, Matrix.det_fin_three, Matrix.det_fin_two] using hM3_det
    exact ⟨hblock, hM2_orth, hM2_det, hexp, hL_sum⟩
  have hM2_add : ∀ {a₁ a₂ b₁ b₂ : ℝ}, axialH S a₁ a₂ q₀ = q₀ → axialH S b₁ b₂ q₀ = q₀ →
      M2_of (a₁ + b₁) (a₂ + b₂) = M2_of a₁ a₂ * M2_of b₁ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb
    have hA_sum := (hstab_mat ha).2.2.2.2
    have hB_sum := (hstab_mat hb).2.2.2.2
    have hM3_mul : M3_of (a₁ + b₁) (a₂ + b₂) = M3_of a₁ a₂ * M3_of b₁ b₂ := by
      ext i j
      change B (eb i) (axialHIsoCLM S (a₁ + b₁) (a₂ + b₂) q₀ (eb j)) = _
      rw [axialHIsoCLM_comp S hb, ContinuousLinearMap.comp_apply, hB_sum j, map_sum, map_sum,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
    have hbl_ab := (hstab_mat (by rw [axialH_add, hb, ha] : axialH S (a₁ + b₁) (a₂ + b₂) q₀ = q₀)).1
    have hbl_a := (hstab_mat ha).1
    have hbl_b := (hstab_mat hb).1
    rw [hbl_ab, hbl_a, hbl_b, blockDiag12_mul] at hM3_mul
    ext i j
    have hij := congrFun (congrFun hM3_mul i.succ) j.succ
    fin_cases i <;> fin_cases j <;> simpa [blockDiag12] using hij
  have hM2_faith : ∀ {θ₁ θ₂ : ℝ}, axialH S θ₁ θ₂ q₀ = q₀ → M2_of θ₁ θ₂ = 1 →
      ∃ m n : ℤ, θ₁ = m * (2 * Real.pi) ∧ θ₂ = n * (2 * Real.pi) := by
    intro θ₁ θ₂ hfix hM2_1
    apply axialH_fix_tangent_imp_period' S hfix
    obtain ⟨hbl, _, _, hexp, hsum⟩ := hstab_mat hfix
    have hM3_1 : M3_of θ₁ θ₂ = 1 := by rw [hbl, hM2_1, blockDiag12_one]
    intro w
    conv_lhs => rw [hexp w]
    rw [map_sum]
    conv_rhs => rw [hexp w]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; congr 1
    rw [hsum j, hM3_1]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  -- 1-parameter `SO(2)` representation `R2 θ = M2_of (v.1 * θ) (v.2 * θ)`
  let R2 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ => M2_of ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)
  have hR2_cont : Continuous R2 := by
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    rw [continuous_iff_continuousAt]; intro θ₀
    have hact_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3) ∞
        (fun z : ℝ × S.H => axialH S ((v.1 : ℝ) * z.1) ((v.2 : ℝ) * z.1) z.2) :=
      (axialH_smooth S).comp
        ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
          ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd)
    have hcm := continuousAt_mfderiv_isotropy (fun θ q => axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q)
      hact_sm hv_fix (eb j.succ) (x₀ := θ₀)
    exact ((gH S).form q₀ (eb i.succ)).continuous.continuousAt.comp hcm
  have hR2_so2 : ∀ θ, (R2 θ)ᵀ * R2 θ = 1 ∧ (R2 θ).det = 1 := fun θ =>
    ⟨(hstab_mat (hv_fix θ)).2.1, (hstab_mat (hv_fix θ)).2.2.1⟩
  have hR2_0 : R2 0 = 1 := by
    ext i j
    change B (eb i.succ) (axialHIsoCLM S ((v.1 : ℝ) * 0) ((v.2 : ℝ) * 0) q₀ (eb j.succ)) = _
    rw [mul_zero, mul_zero, axialHIsoCLM_zero, ContinuousLinearMap.id_apply, heb_on, Matrix.one_apply]
    simp [Fin.succ_inj]
  have hR2_add : ∀ a b, R2 (a + b) = R2 a * R2 b := fun a b => by
    dsimp only [R2]; rw [mul_add, mul_add]; exact hM2_add (hv_fix a) (hv_fix b)
  have hR2_per : R2 (2 * Real.pi) = 1 := by
    ext i j
    change B (eb i.succ) (axialHIsoCLM S ((v.1 : ℝ) * (2 * Real.pi)) ((v.2 : ℝ) * (2 * Real.pi)) q₀ (eb j.succ)) = _
    have hper := axialHIsoCLM_period_z S v.1 v.2 0 0 q₀
    simp only [zero_add] at hper
    rw [hper, axialHIsoCLM_zero, ContinuousLinearMap.id_apply, heb_on, Matrix.one_apply]
    simp [Fin.succ_inj]
  obtain ⟨k, hk⟩ := continuous_hom_so2_2pi_periodic R2 hR2_cont hR2_so2 hR2_0 hR2_add hR2_per
  have hk_ne : k ≠ 0 := by
    intro hk0
    let Mv : ℝ := |(v.1 : ℝ)| + |(v.2 : ℝ)| + 1
    have hMv_pos : 0 < Mv := by positivity
    let θ₀ : ℝ := Real.pi / Mv
    have hθ₀_pos : 0 < θ₀ := div_pos Real.pi_pos hMv_pos
    have hR1 : R2 θ₀ = 1 := by rw [hk θ₀, hk0]; simp [rot2_zero]
    obtain ⟨m, n, hm, hn⟩ := hM2_faith (hv_fix θ₀) hR1
    have hlt1 : |(v.1 : ℝ) * θ₀| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos hθ₀_pos]
      have hdiv : |(v.1 : ℝ)| / Mv < 1 := (div_lt_one hMv_pos).mpr (by dsimp only [Mv]; linarith [abs_nonneg (v.2 : ℝ)])
      have heq : |(v.1 : ℝ)| * (Real.pi / Mv) = (|(v.1 : ℝ)| / Mv) * Real.pi := by ring
      dsimp only [θ₀]; rw [heq]
      have h1 : (|(v.1 : ℝ)| / Mv) * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hdiv Real.pi_pos
      linarith [Real.pi_pos]
    have hlt2 : |(v.2 : ℝ) * θ₀| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos hθ₀_pos]
      have hdiv : |(v.2 : ℝ)| / Mv < 1 := (div_lt_one hMv_pos).mpr (by dsimp only [Mv]; linarith [abs_nonneg (v.1 : ℝ)])
      have heq : |(v.2 : ℝ)| * (Real.pi / Mv) = (|(v.2 : ℝ)| / Mv) * Real.pi := by ring
      dsimp only [θ₀]; rw [heq]
      have h1 : (|(v.2 : ℝ)| / Mv) * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hdiv Real.pi_pos
      linarith [Real.pi_pos]
    have hm0 : m = 0 := by
      by_contra h
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [hm, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hlt1
      have h2 : 1 * (2 * Real.pi) ≤ |(m : ℝ)| * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 (by linarith [Real.pi_pos])
      linarith
    have hn0 : n = 0 := by
      by_contra h
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [hn, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hlt2
      have h2 : 1 * (2 * Real.pi) ≤ |(n : ℝ)| * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 (by linarith [Real.pi_pos])
      linarith
    have hv1 : v.1 = 0 := by
      rw [hm0] at hm; simp only [Int.cast_zero, zero_mul, mul_eq_zero, Int.cast_eq_zero] at hm
      exact hm.resolve_right hθ₀_pos.ne'
    have hv2 : v.2 = 0 := by
      rw [hn0] at hn; simp only [Int.cast_zero, zero_mul, mul_eq_zero, Int.cast_eq_zero] at hn
      exact hn.resolve_right hθ₀_pos.ne'
    have hgp : Int.gcd v.1 v.2 = 1 := hv_prim
    rw [hv1, hv2] at hgp; norm_num at hgp
  have hk_pm : k = 1 ∨ k = -1 := by
    let θk : ℝ := 2 * Real.pi / (k : ℝ)
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
    have hRk : R2 θk = 1 := by
      rw [hk θk, show (k : ℝ) * θk = 1 * (2 * Real.pi) by dsimp only [θk]; field_simp [hkr]]
      exact (rot2_eq_one_iff _).mpr ⟨1, by simp⟩
    obtain ⟨m, n, hm, hn⟩ := hM2_faith (hv_fix θk) hRk
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hd1 : k ∣ v.1 := ⟨m, by
      have h1 : (v.1 : ℝ) * (2 * Real.pi) = ((k : ℝ) * (m : ℝ)) * (2 * Real.pi) := by
        have hmul : (v.1 : ℝ) * (2 * Real.pi / (k : ℝ)) * (k : ℝ) = (m : ℝ) * (2 * Real.pi) * (k : ℝ) :=
          congrArg (· * (k : ℝ)) hm
        rw [mul_assoc, div_mul_cancel₀ _ hkr] at hmul
        linear_combination hmul
      exact_mod_cast mul_right_cancel₀ h2pi_ne h1⟩
    have hd2 : k ∣ v.2 := ⟨n, by
      have h1 : (v.2 : ℝ) * (2 * Real.pi) = ((k : ℝ) * (n : ℝ)) * (2 * Real.pi) := by
        have hmul : (v.2 : ℝ) * (2 * Real.pi / (k : ℝ)) * (k : ℝ) = (n : ℝ) * (2 * Real.pi) * (k : ℝ) :=
          congrArg (· * (k : ℝ)) hn
        rw [mul_assoc, div_mul_cancel₀ _ hkr] at hmul
        linear_combination hmul
      exact_mod_cast mul_right_cancel₀ h2pi_ne h1⟩
    have hnat : k.natAbs ∣ Int.gcd v.1 v.2 := Int.dvd_gcd (Int.natAbs_dvd.mpr hd1) (Int.natAbs_dvd.mpr hd2)
    rw [show Int.gcd v.1 v.2 = 1 from hv_prim] at hnat
    exact Int.natAbs_eq_iff.mp (Nat.eq_one_of_dvd_one hnat)
  -- Orient `(e₁, e₂)` so `S¹_v` acts as `+rot2 θ`
  let e₁ : TangentSpace 𝓘(ℝ, Vec3) q₀ := f₁
  let e₂ : TangentSpace 𝓘(ℝ, Vec3) q₀ := if k = 1 then f₂ else -f₂
  have he₁_unit : B e₁ e₁ = 1 := hf1_unit
  have he₂_unit : B e₂ e₂ = 1 := by dsimp only [e₂]; split_ifs <;> simp [B, hf2_unit]
  have he₁₂_orth : B e₁ e₂ = 0 := by dsimp only [e₁, e₂]; split_ifs <;> simp [B, hf2_o1]
  have he₁_orth := horth_Φ e₁ hf1_ou
  have he₂_orth := horth_Φ e₂ (by dsimp only [e₂]; split_ifs <;> simp [B, hf2_ou])
  have hrot_f : ∀ θ : ℝ,
      axialHIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ f₁ =
        Real.cos ((k : ℝ) * θ) • f₁ + Real.sin ((k : ℝ) * θ) • f₂ ∧
      axialHIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ f₂ =
        (-Real.sin ((k : ℝ) * θ)) • f₁ + Real.cos ((k : ℝ) * θ) • f₂ := fun θ => by
    obtain ⟨hbl, _, _, _, hsum⟩ := hstab_mat (hv_fix θ)
    have h1 := hsum 1
    have h2 := hsum 2
    rw [hbl] at h1 h2
    change axialHIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ f₁ = _ at h1
    change axialHIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ f₂ = _ at h2
    have hR : M2_of ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) = rot2 ((k : ℝ) * θ) := hk θ
    rw [hR] at h1 h2
    exact ⟨by simpa [eb, Fin.sum_univ_three, blockDiag12, rot2] using h1,
      by simpa [eb, Fin.sum_univ_three, blockDiag12, rot2] using h2⟩
  have hrot_e₁ : ∀ θ : ℝ, axialHIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ e₁ =
      Real.cos θ • e₁ + Real.sin θ • e₂ := fun θ => by
    rcases hk_pm with hk1 | hkm1
    · simpa [e₁, e₂, hk1] using (hrot_f θ).1
    · have hne : k ≠ 1 := by omega
      simpa [e₁, e₂, hne, hkm1, Real.cos_neg, Real.sin_neg] using (hrot_f θ).1
  have hrot_e₂ : ∀ θ : ℝ, axialHIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ e₂ =
      (-Real.sin θ) • e₁ + Real.cos θ • e₂ := fun θ => by
    rcases hk_pm with hk1 | hkm1
    · simpa [e₁, e₂, hk1] using (hrot_f θ).2
    · have hne : k ≠ 1 := by omega
      have h2 := (hrot_f θ).2
      rw [hkm1] at h2
      simp only [e₁, e₂, hne, ↓reduceIte, map_neg, h2, Int.cast_neg, Int.cast_one, neg_one_mul,
        Real.sin_neg, Real.cos_neg, neg_neg, smul_neg]
      module
  -- Exact stabilizer `Stab(q₀) = S¹_v + (2πℤ)²`!
  have hstab_iff : ∀ θ₁ θ₂ : ℝ, axialH S θ₁ θ₂ q₀ = q₀ ↔
      ∃ (θ : ℝ) (m n : ℤ), θ₁ = (v.1 : ℝ) * θ + m * (2 * Real.pi) ∧
        θ₂ = (v.2 : ℝ) * θ + n * (2 * Real.pi) := by
    intro θ₁ θ₂
    constructor
    · intro hfix
      obtain ⟨_, hO, hD, _, _⟩ := hstab_mat hfix
      obtain ⟨α, hα⟩ := so2_eq_rot2 hO hD
      let θ : ℝ := if k = 1 then α else -α
      have hRθ : R2 θ = M2_of θ₁ θ₂ := by
        rw [hk θ, hα]
        rcases hk_pm with hk1 | hkm1
        · simp [θ, hk1]
        · simp [θ, hkm1]
      let ψ₁ := θ₁ - (v.1 : ℝ) * θ
      let ψ₂ := θ₂ - (v.2 : ℝ) * θ
      have hψ_fix : axialH S ψ₁ ψ₂ q₀ = q₀ := by
        have h1 : axialH S (-((v.1 : ℝ) * θ)) (-((v.2 : ℝ) * θ)) q₀ = q₀ := by
          simpa only [mul_neg] using hv_fix (-θ)
        rw [show ψ₁ = θ₁ + -((v.1 : ℝ) * θ) by ring, show ψ₂ = θ₂ + -((v.2 : ℝ) * θ) by ring,
          axialH_add, h1, hfix]
      have hM2_ψ : M2_of ψ₁ ψ₂ = 1 := by
        have h1 := hM2_add hψ_fix (hv_fix θ)
        rw [show ψ₁ + (v.1 : ℝ) * θ = θ₁ by ring, show ψ₂ + (v.2 : ℝ) * θ = θ₂ by ring] at h1
        have hR_eq : M2_of ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) = M2_of θ₁ θ₂ := hRθ
        rw [hR_eq] at h1
        have hOT : M2_of θ₁ θ₂ * (M2_of θ₁ θ₂)ᵀ = 1 := mul_eq_one_comm.mp hO
        calc M2_of ψ₁ ψ₂ = (M2_of ψ₁ ψ₂ * M2_of θ₁ θ₂) * (M2_of θ₁ θ₂)ᵀ := by
              rw [Matrix.mul_assoc, hOT, Matrix.mul_one]
          _ = M2_of θ₁ θ₂ * (M2_of θ₁ θ₂)ᵀ := by rw [← h1]
          _ = 1 := hOT
      obtain ⟨m, n, hm, hn⟩ := hM2_faith hψ_fix hM2_ψ
      exact ⟨θ, m, n, by dsimp only [ψ₁] at hm; linarith, by dsimp only [ψ₂] at hn; linarith⟩
    · rintro ⟨θ, m, n, rfl, rfl⟩
      rw [periodic_z_action (axialH S) (axialH_period₁ S) (axialH_period₂ S), hv_fix]
  exact ⟨v, u, e₁, e₂, hv_prim, hunim, hv_van, hXu_ne, he₁_unit, he₂_unit, he₁₂_orth,
    he₁_orth.1, he₁_orth.2, he₂_orth.1, he₂_orth.2, hv_fix, hrot_e₁, hrot_e₂, hstab_iff⟩

/-- Every non-regular point `q₀ ∈ S.H` admits a primitive circle stabilizer `S¹_v` and a smooth
`U(1)²`-equivariant polar normal-exponential slice chart `HorizonPoleChart S q₀ v`. -/
theorem horizonPoleChart_exists (S : SmoothVacuumBlackHoleExterior) {q₀ : S.H}
    (hnotreg : ¬ IsRegularH S q₀) :
    ∃ v : ℤ × ℤ, Nonempty (HorizonPoleChart S q₀ v) := by
  obtain ⟨v, u, e₁, e₂, hv_prim, hunim, hv_van, hXu_ne, he₁_unit, he₂_unit, he₁₂_orth,
    he₁_o1, he₁_o2, he₂_o1, he₂_o2, hv_fix, hrot_e₁, hrot_e₂, hstab_iff⟩ :=
    horizon_pole_isotropy S hnotreg
  let B := (gH S).form q₀
  have hB_symm : ∀ x y, B x y = B y x := (gH S).symmetric q₀
  have hB_pos : ∀ w, w ≠ 0 → 0 < B w w := fun w hw => gH_pos S q₀ hw
  let Xu : TangentSpace 𝓘(ℝ, Vec3) q₀ := (u.1 : ℝ) • ΦH₁ S q₀ + (u.2 : ℝ) • ΦH₂ S q₀
  let nu : ℝ := Real.sqrt (B Xu Xu)
  have hnu_pos : 0 < nu := Real.sqrt_pos.mpr (hB_pos _ hXu_ne)
  let e_u : TangentSpace 𝓘(ℝ, Vec3) q₀ := nu⁻¹ • Xu
  have heu_unit : B e_u e_u = 1 := by
    simp only [e_u, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : nu ^ 2 = B Xu Xu := Real.sq_sqrt (hB_pos _ hXu_ne).le
    rw [← hsq]; field_simp [hnu_pos.ne']
  have he1u : B e_u e₁ = 0 := by
    rw [hB_symm e_u e₁]; simp [e_u, Xu, B, he₁_o1, he₁_o2]
  have he2u : B e_u e₂ = 0 := by
    rw [hB_symm e_u e₂]; simp [e_u, Xu, B, he₂_o1, he₂_o2]
  -- Normal exponential polar slice `sliceMap : Plane → S.H` and tube injectivity!
  let sliceMap : Plane → S.H := fun w =>
    exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ (w.1 • e₁ + w.2 • e₂))
  have hdom_all : ∀ x, x ∈ exponentialDomain (DH S) (DH_smooth S) := fun x => by
    change (1 : ℝ) ∈ geodesicTimeDomain (DH S) (DH_smooth S) x
    rw [geodesicComplete_H S]; trivial
  have hslice_zero : sliceMap (0, 0) = q₀ := by
    simpa [sliceMap] using (exponential_zero_and_derivative (DH S) (DH_smooth S) q₀).1
  let e₁V : Vec3 := e₁
  let e₂V : Vec3 := e₂
  have hslice_sm : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) ∞ sliceMap := by
    change ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) ∞
      ((fun x : Vec3 => exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ x)) ∘
        fun z : Plane => z.1 • e₁V + z.2 • e₂V)
    exact (contMDiff_exp_H_fiber S q₀).comp
      ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)).contMDiff
  have hslice_equiv : ∀ (θ : ℝ) (w : Plane),
      axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (sliceMap w) = sliceMap (rotPlane θ w) := by
    intro θ w
    have hnat := (axialH_geodesic_naturality S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)).2.2.2
      (TotalSpace.mk' Vec3 q₀ (w.1 • e₁ + w.2 • e₂)) (hdom_all _)
    rw [← hnat]
    congr 1
    apply TotalSpace.ext
    · exact hv_fix θ
    · have hlin : axialHIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ (w.1 • e₁ + w.2 • e₂) =
          (rotPlane θ w).1 • e₁ + (rotPlane θ w).2 • e₂ := by
        rw [map_add, map_smul, map_smul, hrot_e₁ θ, hrot_e₂ θ]
        dsimp only [rotPlane]; module
      have hcast : ∀ (p : S.H) (hp : p = q₀) (x : TangentSpace 𝓘(ℝ, Vec3) p) (y : TangentSpace 𝓘(ℝ, Vec3) q₀),
          (x : Vec3) = (y : Vec3) → HEq x y := by
        rintro _ rfl x y hxy; exact heq_of_eq hxy
      exact hcast _ (hv_fix θ) _ _ hlin
  -- Local diffeomorphism `F : (Fin 3 → ℝ) → S.H := fun x => axialH S (u.1 * x 0) (u.2 * x 0) (sliceMap (x 1, x 2))`
  let F : (Fin 3 → ℝ) → S.H := fun x => axialH S ((u.1 : ℝ) * x 0) ((u.2 : ℝ) * x 0) (sliceMap (x 1, x 2))
  have hF_sm : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) ∞ F := by
    change ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) ∞
      ((fun p : (ℝ × ℝ) × S.H => axialH S p.1.1 p.1.2 p.2) ∘
        fun x : Fin 3 → ℝ => (((u.1 : ℝ) * x 0, (u.2 : ℝ) * x 0), sliceMap (x 1, x 2)))
    exact (axialH_smooth S).comp
      (((((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3))).contMDiff).prodMk
        ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3))).contMDiff))).prodMk
        (hslice_sm.comp
          ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (1 : Fin 3)).prodMk
            (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3))).contMDiff))
  have hslice_d0 : ∀ w : Plane, mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) sliceMap (0, 0) w = w.1 • e₁ + w.2 • e₂ := by
    intro w
    have hsm_lin : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) ∞ (fun z : Plane => z.1 • e₁V + z.2 • e₂V) :=
      ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)).contMDiff
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3)) ((0 : ℝ), (0 : ℝ))
      ((contMDiff_exp_H_fiber S q₀).mdifferentiable (by simp) _)
      (hsm_lin.mdifferentiable (by simp) ((0 : ℝ), (0 : ℝ))) w
    rw [show (0 : ℝ) • e₁V + (0 : ℝ) • e₂V = 0 by simp] at hcomp
    have hlin : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) (fun z : Plane => z.1 • e₁V + z.2 • e₂V) ((0 : ℝ), (0 : ℝ)) w =
        w.1 • e₁V + w.2 • e₂V := by
      let Llin : Plane →L[ℝ] Vec3 :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₁V + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₂V
      have hfd : HasFDerivAt (fun z : Plane => z.1 • e₁V + z.2 • e₂V) Llin ((0 : ℝ), (0 : ℝ)) :=
        Llin.hasFDerivAt
      rw [hfd.hasMFDerivAt.mfderiv]; rfl
    have hstep : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) sliceMap (0, 0) w =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3)
          (fun x : Vec3 => exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ x))
          0 (w.1 • e₁V + w.2 • e₂V) :=
      hcomp.trans (congrArg (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3)
        (fun x : Vec3 => exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ x)) 0) hlin)
    exact hstep.trans (congrArg (fun T => T (w.1 • e₁V + w.2 • e₂V))
      (exponential_zero_and_derivative (DH S) (DH_smooth S) q₀).2)
  have hF_d0 : ∀ i : Fin 3, mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single i 1) =
      match i with | 0 => Xu | 1 => e₁ | 2 => e₂ := by
    intro i
    have hcomp_ray : ∀ (v : Fin 3 → ℝ),
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 v =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t : ℝ => F (t • v)) 0 (1 : ℝ) := fun v => by
      let Lr : ℝ →L[ℝ] (Fin 3 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
      have hcomp := ((hF_sm.mdifferentiable (by simp) (Lr 0)).hasMFDerivAt.comp (0 : ℝ)
        Lr.hasFDerivAt.hasMFDerivAt).mfderiv
      have heq := congrArg (fun T => T (1 : ℝ)) hcomp
      have hR : ((mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F (Lr 0)).comp Lr) (1 : ℝ) =
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F (Lr 0) v := by
        change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F (Lr 0) ((1 : ℝ) • v) = _
        rw [one_smul]
      have haux : ∀ {x : Fin 3 → ℝ} (_ : x = 0),
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F x v =
            mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 v := by
        rintro _ rfl; rfl
      exact ((haux (map_zero Lr)).symm.trans hR.symm).trans heq.symm
    fin_cases i
    · change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single 0 1) = Xu
      have hfun : (fun t : ℝ => F (t • (Pi.single 0 1 : Fin 3 → ℝ))) =
          fun t => axialH S ((u.1 : ℝ) * t) ((u.2 : ℝ) * t) q₀ := by
        funext t; simp [F, hslice_zero]
      exact (hcomp_ray (Pi.single 0 1)).trans
        ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun).trans
          (mfderiv_axialH_lincomb S (u.1 : ℝ) (u.2 : ℝ) q₀))
    · change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single 1 1) = e₁
      let L1 : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
      have hfun : (fun t : ℝ => F (t • (Pi.single 1 1 : Fin 3 → ℝ))) = sliceMap ∘ L1 := by
        funext t; simp [F, L1, axialH_zero]
      have hcomp1 := ((hslice_sm.mdifferentiable (by simp) (L1 0)).hasMFDerivAt.comp (0 : ℝ)
        L1.hasFDerivAt.hasMFDerivAt).mfderiv
      have heq1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (sliceMap ∘ L1) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) sliceMap (0, 0) (1, 0) :=
        congrArg (fun T => T (1 : ℝ)) hcomp1
      exact (hcomp_ray (Pi.single 1 1)).trans
        ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun).trans
          (heq1.trans (by rw [hslice_d0]; simp)))
    · change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single 2 1) = e₂
      let L2 : ℝ →L[ℝ] Plane := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
      have hfun : (fun t : ℝ => F (t • (Pi.single 2 1 : Fin 3 → ℝ))) = sliceMap ∘ L2 := by
        funext t; simp [F, L2, axialH_zero]
      have hcomp2 := ((hslice_sm.mdifferentiable (by simp) (L2 0)).hasMFDerivAt.comp (0 : ℝ)
        L2.hasFDerivAt.hasMFDerivAt).mfderiv
      have heq2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (sliceMap ∘ L2) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) sliceMap (0, 0) (0, 1) :=
        congrArg (fun T => T (1 : ℝ)) hcomp2
      exact (hcomp_ray (Pi.single 2 1)).trans
        ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun).trans
          (heq2.trans (by rw [hslice_d0]; simp)))
  have hdim3 : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ Vec3 := by simp
  have hF_bij0 : Function.Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0) := by
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0) := by
      intro (x : Fin 3 → ℝ) (y : Fin 3 → ℝ) hxy
      suffices h : x - y = 0 from sub_eq_zero.mp h
      set d : Fin 3 → ℝ := x - y
      have hd0 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 d = 0 := by rw [map_sub, hxy, sub_self]
      have hexp : d = d 0 • Pi.single 0 1 + d 1 • Pi.single 1 1 + d 2 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      rw [hexp, map_add, map_add, map_smul, map_smul, map_smul,
        hF_d0 0, hF_d0 1, hF_d0 2] at hd0
      have hXu_eu : Xu = nu • e_u := by dsimp only [e_u]; rw [smul_smul, mul_inv_cancel₀ hnu_pos.ne', one_smul]
      have hd0' : (d 0 * nu) • e_u + d 1 • e₁ + d 2 • e₂ = 0 := by
        rw [hXu_eu, smul_smul] at hd0; exact hd0
      have h0 : d 0 * nu = 0 := by
        have h1 := congrArg (B e_u) hd0'
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, heu_unit, he1u, he2u,
          mul_one, mul_zero, add_zero] at h1; exact h1
      have h1 : d 1 = 0 := by
        have h := congrArg (B e₁) hd0'
        have heu1 : B e₁ e_u = 0 := by rw [hB_symm e₁ e_u]; exact he1u
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, heu1, he₁_unit, he₁₂_orth,
          mul_one, mul_zero, add_zero, zero_add] at h; exact h
      have h2 : d 2 = 0 := by
        have h := congrArg (B e₂) hd0'
        have heu2 : B e₂ e_u = 0 := by rw [hB_symm e₂ e_u]; exact he2u
        have he12 : B e₂ e₁ = 0 := by rw [hB_symm e₂ e₁]; exact he₁₂_orth
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, heu2, he12, he₂_unit,
          mul_one, mul_zero, add_zero, zero_add] at h; exact h
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right hnu_pos.ne'
      · exact h1
      · exact h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim3).mp hinj⟩
  obtain ⟨η, _, _, hη_pos, _, _, _, _, hF_inj, _, _, _, _, hF_bij⟩ :=
    local_diffeo_of_bijective_mfderiv hdim3 isOpen_univ (Set.mem_univ 0) hF_sm.contMDiffOn hF_bij0
  -- Use `V := EuclideanSpace ℝ (Fin 2)` so `‖rot w‖ = ‖w‖`!
  let toPlane : EuclideanSpace ℝ (Fin 2) → Plane := fun w => (w 0, w 1)
  let ofPlane : Plane → EuclideanSpace ℝ (Fin 2) := fun w => WithLp.toLp 2 ![w.1, w.2]
  have hnorm_euc : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  let slEuc : EuclideanSpace ℝ (Fin 2) → S.H := fun w => sliceMap (toPlane w)
  have hslEuc_inj : Set.InjOn slEuc (Metric.ball 0 η) := fun w₁ hw₁ w₂ hw₂ heq => by
    have hmem : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) η,
        (![0, w 0, w 1] : Fin 3 → ℝ) ∈ Metric.ball 0 η := fun w hw => by
      have hsq : w 0 ^ 2 + w 1 ^ 2 < η ^ 2 := by
        have hlt : ‖w‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hw
        rw [← hnorm_euc w]; exact sq_lt_sq' (by linarith [norm_nonneg w, hη_pos]) hlt
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · simpa using hη_pos
      · change |w 0| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w 1)]) hη_pos.le
      · change |w 1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w 0)]) hη_pos.le
    have hEq := hF_inj (hmem w₁ hw₁) (hmem w₂ hw₂) (by simpa [F, slEuc, toPlane, axialH_zero] using heq)
    ext i; fin_cases i
    · exact congrFun hEq 1
    · exact congrFun hEq 2
  let R_euc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun θ₁ θ₂ w =>
    if h : axialH S θ₁ θ₂ q₀ = q₀ then
      let θ := ((hstab_iff θ₁ θ₂).mp h).choose
      ofPlane (rotPlane θ (toPlane w))
    else w
  have hR_norm : ∀ θ₁ θ₂ w, axialH S θ₁ θ₂ q₀ = q₀ → ‖R_euc θ₁ θ₂ w‖ = ‖w‖ := fun θ₁ θ₂ w hfix => by
    simp only [R_euc, hfix, ↓reduceDIte]
    have hsq : ‖ofPlane (rotPlane ((hstab_iff θ₁ θ₂).mp hfix).choose (toPlane w))‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [hnorm_euc, hnorm_euc]
      simpa [ofPlane, toPlane] using rotPlane_sq_norm ((hstab_iff θ₁ θ₂).mp hfix).choose (toPlane w)
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  have hper_H : ∀ (a b : ℤ) (x y : ℝ) (q : S.H),
      axialH S (x + a * (2 * Real.pi)) (y + b * (2 * Real.pi)) q = axialH S x y q :=
    periodic_z_action (axialH S) (axialH_period₁ S) (axialH_period₂ S)
  have hR_equiv : ∀ θ₁ θ₂ w, axialH S θ₁ θ₂ q₀ = q₀ → w ∈ Metric.ball 0 η →
      axialH S θ₁ θ₂ (slEuc w) = slEuc (R_euc θ₁ θ₂ w) := fun θ₁ θ₂ w hfix _ => by
    simp only [R_euc, hfix, ↓reduceDIte]
    set θ := ((hstab_iff θ₁ θ₂).mp hfix).choose
    obtain ⟨m, n, h1, h2⟩ := ((hstab_iff θ₁ θ₂).mp hfix).choose_spec
    have hstep : ∀ (a b t : ℝ) (p q : ℤ),
        a = (v.1 : ℝ) * t + p * (2 * Real.pi) → b = (v.2 : ℝ) * t + q * (2 * Real.pi) →
        axialH S a b (slEuc w) = axialH S ((v.1 : ℝ) * t) ((v.2 : ℝ) * t) (slEuc w) := by
      rintro _ _ t p q rfl rfl; exact hper_H p q _ _ _
    rw [hstep θ₁ θ₂ θ m n h1 h2]
    simpa [slEuc, toPlane, ofPlane] using hslice_equiv θ (toPlane w)
  let C_uv : ℝ := |(v.1 : ℝ)| + |(v.2 : ℝ)| + 1
  have hC_pos : 0 < C_uv := by positivity
  let η' : ℝ := η / C_uv
  have hη'_pos : 0 < η' := div_pos hη_pos hC_pos
  have hη'_le : η' ≤ η := div_le_self hη_pos.le (by dsimp only [C_uv]; linarith [abs_nonneg (v.1 : ℝ), abs_nonneg (v.2 : ℝ)])
  have hlocal : ∀ x₁ x₂ : ℝ, |x₁| < η' → |x₂| < η' → ∀ w w' : EuclideanSpace ℝ (Fin 2),
      w ∈ Metric.ball 0 η' → w' ∈ Metric.ball 0 η' →
      axialH S x₁ x₂ (slEuc w) = slEuc w' → axialH S x₁ x₂ q₀ = q₀ := by
    intro x₁ x₂ hx₁ hx₂ w w' hw hw' heq
    have hdet_r : (v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by exact_mod_cast hunim
    let θ : ℝ := (u.2 : ℝ) * x₁ - (u.1 : ℝ) * x₂
    let β : ℝ := -(v.2 : ℝ) * x₁ + (v.1 : ℝ) * x₂
    have hx1_eq : x₁ = (u.1 : ℝ) * β + (v.1 : ℝ) * θ := by dsimp only [θ, β]; linear_combination -x₁ * hdet_r
    have hx2_eq : x₂ = (u.2 : ℝ) * β + (v.2 : ℝ) * θ := by dsimp only [θ, β]; linear_combination -x₂ * hdet_r
    have hβ_lt : |β| < η := by
      have h1 : |(v.2 : ℝ)| * |x₁| ≤ |(v.2 : ℝ)| * η' :=
        mul_le_mul_of_nonneg_left hx₁.le (abs_nonneg _)
      have h2 : |(v.1 : ℝ)| * |x₂| ≤ |(v.1 : ℝ)| * η' :=
        mul_le_mul_of_nonneg_left hx₂.le (abs_nonneg _)
      calc |β| ≤ |(v.2 : ℝ)| * |x₁| + |(v.1 : ℝ)| * |x₂| := by
            simpa [β, abs_mul, abs_neg] using abs_add_le (-(v.2 : ℝ) * x₁) ((v.1 : ℝ) * x₂)
        _ ≤ (|(v.2 : ℝ)| + |(v.1 : ℝ)|) * η' := by linarith
        _ < C_uv * η' := mul_lt_mul_of_pos_right (by dsimp only [C_uv]; linarith) hη'_pos
        _ = η := mul_div_cancel₀ η hC_pos.ne'
    let rw_p : Plane := rotPlane θ (toPlane w)
    have hrw_sq : rw_p.1 ^ 2 + rw_p.2 ^ 2 < η ^ 2 := by
      rw [rotPlane_sq_norm]
      have hlt : ‖w‖ < η := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hw) hη'_le
      have hsq : ‖w‖ ^ 2 < η ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, hη_pos]) hlt
      simpa only [toPlane, ← hnorm_euc w] using hsq
    have hp1 : (![β, rw_p.1, rw_p.2] : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) η := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · exact hβ_lt
      · change |rw_p.1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg rw_p.2]) hη_pos.le
      · change |rw_p.2| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg rw_p.1]) hη_pos.le
    have hp2 : (![0, w'.ofLp 0, w'.ofLp 1] : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) η := by
      have hlt : ‖w'‖ < η := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hw') hη'_le
      have hsq : w'.ofLp 0 ^ 2 + w'.ofLp 1 ^ 2 < η ^ 2 := by
        rw [← hnorm_euc w']
        exact sq_lt_sq' (by linarith [norm_nonneg w', hη_pos]) hlt
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · simpa using hη_pos
      · change |w'.ofLp 0| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w'.ofLp 1)]) hη_pos.le
      · change |w'.ofLp 1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w'.ofLp 0)]) hη_pos.le
    have hF_eq : F ![β, rw_p.1, rw_p.2] = F ![0, w'.ofLp 0, w'.ofLp 1] := by
      simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, axialH_zero]
      rw [← hslice_equiv θ (toPlane w), ← axialH_add, ← hx1_eq, ← hx2_eq]
      exact heq
    have hβ0 : β = 0 := congrFun (hF_inj hp1 hp2 hF_eq) 0
    rw [hx1_eq, hx2_eq, hβ0]; simp only [mul_zero, zero_add]; exact hv_fix θ
  have hslEuc_cont : ContinuousOn slEuc (Metric.ball 0 η) :=
    (hslice_sm.continuous.comp ((EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous)).continuousOn
  obtain ⟨δ, hδ_pos, hδ_le, htube⟩ := equivariant_tube_injectivity (axialH S)
    (axialH_smooth S).continuous (axialH_zero S) (axialH_add S) (axialH_period₁ S)
    (axialH_period₂ S) q₀ slEuc η hη_pos hslEuc_cont
    (by simp [slEuc, toPlane, hslice_zero]) hslEuc_inj R_euc hR_norm hR_equiv η' hη'_pos hη'_le hlocal
  have hδ_le_η : δ ≤ η := hδ_le.trans hη'_le
  have hreg_iff : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 → (IsRegularH S (sliceMap w) ↔ w ≠ (0, 0)) := by
    intro w hw
    constructor
    · intro hreg h0; rw [h0, hslice_zero] at hreg; exact hnotreg hreg
    · intro hne c hc
      have hdet_r : (v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by exact_mod_cast hunim
      let a : ℝ := -(v.2 : ℝ) * c 0 + (v.1 : ℝ) * c 1
      let b : ℝ := (u.2 : ℝ) * c 0 - (u.1 : ℝ) * c 1
      have hc0_eq : c 0 = (u.1 : ℝ) * a + (v.1 : ℝ) * b := by dsimp only [a, b]; linear_combination -(c 0) * hdet_r
      have hc1_eq : c 1 = (u.2 : ℝ) * a + (v.2 : ℝ) * b := by dsimp only [a, b]; linear_combination -(c 1) * hdet_r
      have hx_mem : (![0, w.1, w.2] : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) η := by
        have hsq : w.1 ^ 2 + w.2 ^ 2 < η ^ 2 :=
          lt_of_lt_of_le hw (sq_le_sq' (by linarith [hδ_pos, hη_pos]) hδ_le_η)
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
        intro i; fin_cases i
        · simpa using hη_pos
        · change |w.1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg w.2]) hη_pos.le
        · change |w.2| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg w.1]) hη_pos.le
      have hbij := hF_bij ![0, w.1, w.2] hx_mem
      let γ : ℝ → Fin 3 → ℝ := fun t => ![a * t, (rotPlane (b * t) w).1, (rotPlane (b * t) w).2]
      have hFγ : F ∘ γ = fun t => axialH S (c 0 * t) (c 1 * t) (sliceMap w) := by
        funext t
        simp only [Function.comp_apply, F, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [← hslice_equiv (b * t) w, ← axialH_add]
        have h1 : (u.1 : ℝ) * (a * t) + (v.1 : ℝ) * (b * t) = c 0 * t := by rw [hc0_eq]; ring
        have h2 : (u.2 : ℝ) * (a * t) + (v.2 : ℝ) * (b * t) = c 1 * t := by rw [hc1_eq]; ring
        rw [h1, h2]
      have hγ_d : HasDerivAt γ (![a, -b * w.2, b * w.1] : Fin 3 → ℝ) 0 := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa [γ] using (hasDerivAt_id (0 : ℝ)).const_mul a
        · have h1 : HasDerivAt (fun t : ℝ => Real.cos (b * t) * w.1 - Real.sin (b * t) * w.2)
              (-b * w.2) 0 := by
            have hd1 := ((hasDerivAt_id' (0 : ℝ)).const_mul b).cos.mul_const w.1
            have hd2 := ((hasDerivAt_id' (0 : ℝ)).const_mul b).sin.mul_const w.2
            simpa [mul_zero, Real.sin_zero, Real.cos_zero, neg_mul] using hd1.fun_sub hd2
          simpa [γ, rotPlane] using h1
        · have h2 : HasDerivAt (fun t : ℝ => Real.sin (b * t) * w.1 + Real.cos (b * t) * w.2)
              (b * w.1) 0 := by
            have hd1 := ((hasDerivAt_id' (0 : ℝ)).const_mul b).sin.mul_const w.1
            have hd2 := ((hasDerivAt_id' (0 : ℝ)).const_mul b).cos.mul_const w.2
            simpa [mul_zero, Real.sin_zero, Real.cos_zero] using hd1.fun_add hd2
          simpa [γ, rotPlane] using h2
      have hγ0 : γ 0 = ![0, w.1, w.2] := by ext i; fin_cases i <;> simp [γ, rotPlane]
      have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) γ 0 := hγ_d.differentiableAt.mdifferentiableAt
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ)
        (hF_sm.mdifferentiable (by simp) _) hmd_γ (1 : ℝ)
      have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) γ 0 (1 : ℝ) = ![a, -b * w.2, b * w.1] := by
        rw [hγ_d.hasFDerivAt.hasMFDerivAt.mfderiv]
        change (1 : ℝ) • (![a, -b * w.2, b * w.1] : Fin 3 → ℝ) = ![a, -b * w.2, b * w.1]
        exact one_smul ℝ _
      have h_lhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (F ∘ γ) 0 (1 : ℝ) = 0 :=
        (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hFγ).trans
          ((mfderiv_axialH_lincomb S (c 0) (c 1) (sliceMap w)).trans hc)
      have h_rhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (F ∘ γ) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F ![0, w.1, w.2] ![a, -b * w.2, b * w.1] := by
        refine hcomp.trans ?_
        rw [hγ0]
        exact congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F ![0, w.1, w.2]) hvel
      have hvec0 : (![a, -b * w.2, b * w.1] : Fin 3 → ℝ) = (0 : Fin 3 → ℝ) :=
        hbij.1 (h_rhs.symm.trans (h_lhs.trans (map_zero _).symm))
      have ha0 : a = 0 := congrFun hvec0 0
      have hb1 : -b * w.2 = 0 := congrFun hvec0 1
      have hb2 : b * w.1 = 0 := congrFun hvec0 2
      have hb0 : b = 0 := by
        by_contra hbn
        have hw1 : w.1 = 0 := (mul_eq_zero.mp hb2).resolve_left hbn
        have hw2 : w.2 = 0 := (mul_eq_zero.mp hb1).resolve_left (neg_ne_zero.mpr hbn)
        exact hne (Prod.ext hw1 hw2)
      ext i; fin_cases i
      · change c 0 = 0; rw [hc0_eq, ha0, hb0]; simp
      · change c 1 = 0; rw [hc1_eq, ha0, hb0]; simp
  have htube_open : IsOpen {q : S.H | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
      w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 ∧ axialH S θ₁ θ₂ (sliceMap w) = q} := by
    let D : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | |x 0| < δ ∧ x 1 ^ 2 + x 2 ^ 2 < δ ^ 2}
    have hD_open : IsOpen D :=
      (isOpen_lt ((continuous_apply (0 : Fin 3)).abs) continuous_const).inter
        (isOpen_lt (((continuous_apply (1 : Fin 3)).pow 2).add ((continuous_apply (2 : Fin 3)).pow 2))
          continuous_const)
    have hD_sub : D ⊆ Metric.ball (0 : Fin 3 → ℝ) η := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · exact lt_of_lt_of_le hx.1 hδ_le_η
      · change |x 1| < η
        exact lt_of_lt_of_le (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 2), hx.2]) hδ_pos.le) hδ_le_η
      · change |x 2| < η
        exact lt_of_lt_of_le (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 1), hx.2]) hδ_pos.le) hδ_le_η
    have hFD_open : IsOpen (F '' D) :=
      isOpen_image_of_bijective_mfderiv hdim3 hD_open hF_sm.contMDiffOn
        (fun x hx => hF_bij x (hD_sub hx))
    have heq_set : {q : S.H | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
        w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 ∧ axialH S θ₁ θ₂ (sliceMap w) = q} =
        ⋃ (p : ℝ × ℝ), axialHHomeo S p.1 p.2 '' (F '' D) := by
      ext q
      constructor
      · rintro ⟨θ₁, θ₂, w, hw, rfl⟩
        refine Set.mem_iUnion.mpr ⟨(θ₁, θ₂), ⟨sliceMap w, ⟨![0, w.1, w.2], ?_, by simp [F, axialH_zero]⟩, rfl⟩⟩
        exact ⟨by simp [hδ_pos], by simpa using hw⟩
      · intro hq
        obtain ⟨⟨θ₁, θ₂⟩, _, ⟨x, hxD, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hq
        exact ⟨θ₁ + (u.1 : ℝ) * x 0, θ₂ + (u.2 : ℝ) * x 0, (x 1, x 2), hxD.2, by rw [axialH_add]; rfl⟩
    rw [heq_set]
    exact isOpen_iUnion fun p => (axialHHomeo S p.1 p.2).isOpenMap _ hFD_open
  have htube_inj : ∀ (θ₁ θ₂ : ℝ) (w w' : Plane),
      w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 → w'.1 ^ 2 + w'.2 ^ 2 < δ ^ 2 →
      (axialH S θ₁ θ₂ (sliceMap w) = sliceMap w' ↔
        ∃ (θ : ℝ) (m n : ℤ), θ₁ = (v.1 : ℝ) * θ + m * (2 * Real.pi) ∧
          θ₂ = (v.2 : ℝ) * θ + n * (2 * Real.pi) ∧ rotPlane θ w = w') := by
    intro θ₁ θ₂ w w' hw hw'
    constructor
    · intro heq
      have hwb : ofPlane w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖ofPlane w‖ ^ 2 < δ ^ 2 := by rw [hnorm_euc]; simpa [ofPlane] using hw
        exact lt_of_pow_lt_pow_left₀ 2 hδ_pos.le hsq
      have hw'b : ofPlane w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖ofPlane w'‖ ^ 2 < δ ^ 2 := by rw [hnorm_euc]; simpa [ofPlane] using hw'
        exact lt_of_pow_lt_pow_left₀ 2 hδ_pos.le hsq
      obtain ⟨hfix, hRw⟩ := htube θ₁ θ₂ (ofPlane w) (ofPlane w') hwb hw'b
        (by simpa [slEuc, toPlane, ofPlane] using heq)
      simp only [R_euc, hfix, ↓reduceDIte] at hRw
      set θ := ((hstab_iff θ₁ θ₂).mp hfix).choose
      obtain ⟨m, n, h1, h2⟩ := ((hstab_iff θ₁ θ₂).mp hfix).choose_spec
      refine ⟨θ, m, n, h1, h2, ?_⟩
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hRw
      have h1' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hRw
      exact Prod.ext (by simpa [ofPlane, toPlane] using h0) (by simpa [ofPlane, toPlane] using h1')
    · rintro ⟨θ, m, n, rfl, rfl, rfl⟩
      rw [hper_H, hslice_equiv]
  exact ⟨v, ⟨⟨hv_prim, u, hunim, hv_van, hXu_ne, e₁, e₂, he₁_unit, he₂_unit, he₁₂_orth,
    he₁_o1, he₁_o2, he₂_o1, he₂_o2, hrot_e₁, hrot_e₂, hstab_iff,
    δ, hδ_pos, sliceMap, fun _ => rfl, hslice_zero, hslice_sm, hslice_equiv, hreg_iff,
    htube_open, htube_inj⟩⟩⟩

end HorizonBochnerCharts

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
