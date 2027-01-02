module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.RegularOrbitGram
public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalMetricChart
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChronologicalOpen
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chart-Level Vacuum Equations, Harmonic Area, and 5D Schur Complement

Connects the intrinsic 5D vacuum equation `S.vacuum` on `SmoothVacuumBlackHoleExterior` to
coordinate Ricci flatness `Coordinate.ricci (blockMetric c.q G) = 0` and `q`-harmonicity
`Δ_q y = 0` of the doubled area `y = 2 √(-det G)` on every `LocalCircularChart` of `c1.B_reg`,
together with flow invariance of `S.exterior`, `regularExterior S`, and `S.futureHorizon`,
the general 5D Schur complement pullback identity, and the 2D Hodge-star pullback law.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Matrix Set Topology Bundle
open scoped ContDiff Manifold Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## 1. Killing Fields, Gram Matrix, and Doubled Area -/

/-- Doubled area coordinate `y = 2 √(-det G)` on the spacetime `S.M`. -/
def yM (S : SmoothVacuumBlackHoleExterior) (p : S.M) : ℝ :=
  2 * Real.sqrt (-(S.killingGram p).det)

/-- Doubled area coordinate `y = 2 √(-det G)` on the regular orbit manifold `c1.B_reg`. -/
def yB (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) (b : c1.B_reg) : ℝ :=
  2 * Real.sqrt (-(c1.gramOnB b).det)

/-- The three Killing vector fields `![S.T, S.Φ₁, S.Φ₂]` indexed by `Fin 3`. -/
def killingVec (S : SmoothVacuumBlackHoleExterior) (i : Fin 3) (p : S.M) :
    TangentSpace 𝓘(ℝ, Coord5) p :=
  ![S.T p, S.Φ₁ p, S.Φ₂ p] i

theorem killingGram_apply (S : SmoothVacuumBlackHoleExterior) (p : S.M) (i j : Fin 3) :
    S.killingGram p i j = S.g.form p (killingVec S i p) (killingVec S j p) := rfl

theorem killingGram_symm (S : SmoothVacuumBlackHoleExterior) (p : S.M) :
    (S.killingGram p)ᵀ = S.killingGram p := by
  ext i j
  simp only [Matrix.transpose_apply, killingGram_apply]
  exact S.g.symmetric p _ _

private theorem contDiffAt_of_contMDiffAt_prod {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {x : E × F}
    (hf : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞ f x) :
    ContDiffAt ℝ ∞ f x := by
  have h := (contMDiffAt_iff.mp hf).2
  have heq : (extChartAt 𝓘(ℝ, G) (f x) ∘ f ∘ (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) x).symm) = f := by
    funext ⟨a, b⟩; rfl
  have h' : ContDiffWithinAt ℝ ∞ f Set.univ (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) x x) := by
    have h1 := h.congr (fun y _ => congrFun heq y) (congrFun heq _)
    simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h1
  exact contDiffWithinAt_univ.mp (by simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h')

private theorem triv_tangent_snd {M : Type*} [TopologicalSpace M] [ChartedSpace Coord5 M]
    [IsManifold 𝓘(ℝ, Coord5) ∞ M] {p₀ p : M} (hp : p ∈ (chartAt Coord5 p₀).source)
    (v : TangentSpace 𝓘(ℝ, Coord5) p) :
    (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p₀ (TotalSpace.mk' Coord5 p v)).2 =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (chartAt Coord5 p₀) p v := by
  have h1 := AtlasConnection.mvfderiv_chart_trivialization p₀ p hp
  have h2 := DFunLike.congr_fun h1 v
  have h3 : (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p₀).continuousLinearMapAt ℝ p v =
      (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p₀ (TotalSpace.mk' Coord5 p v)).2 :=
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hp v
  exact h3.symm.trans h2.symm

/-- Smoothness of the infinitesimal generator of a smooth 1-parameter flow `Φ : ℝ → M → M`
with `Φ 0 p = p`. -/
theorem flow_generator_smooth {M : Type*} [TopologicalSpace M] [ChartedSpace Coord5 M]
    [IsManifold 𝓘(ℝ, Coord5) ∞ M]
    {Φ : ℝ → M → M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ (fun x : ℝ × M => Φ x.1 x.2))
    (hΦ0 : ∀ p, Φ 0 p = p)
    {X : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) M}
    (hX : ∀ p, X p = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => Φ s p) 0 (1 : ℝ)) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p => TotalSpace.mk' Coord5 p (X p)) := by
  intro p₀
  let c := chartAt Coord5 p₀
  have hp₀_src : p₀ ∈ c.source := mem_chart_source Coord5 p₀
  have hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hΦ_at : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun x : ℝ × M => Φ x.1 x.2) (0, p₀) := hΦ (0, p₀)
  have hmem0 : Φ 0 p₀ ∈ c.source := by rw [hΦ0]; exact hp₀_src
  let W : Set (ℝ × M) := (fun x : ℝ × M => Φ x.1 x.2) ⁻¹' c.source
  have hW_open : IsOpen W := c.open_source.preimage hΦ.continuous
  obtain ⟨U_t, U_M, hU_t, hU_M, h0U_t, hp₀U_M, _⟩ :=
    isOpen_prod_iff.mp hW_open 0 p₀ hmem0
  let V : Set M := U_M ∩ c.source
  have hV_open : IsOpen V := hU_M.inter c.open_source
  have hp₀V : p₀ ∈ V := ⟨hp₀U_M, hp₀_src⟩
  let g_loc : ℝ × Coord5 → Coord5 := fun y => c (Φ y.1 (c.symm y.2))
  have hg_sm : ContDiffAt ℝ ∞ g_loc (0, c p₀) := by
    have hcsym : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c.symm (c p₀) :=
      contMDiffAt_symm_of_mem_maximalAtlas hc_atlas (c.map_source hp₀_src)
    have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (Φ 0 (c.symm (c p₀))) := by
      rw [hΦ0, c.left_inv hp₀_src]
      exact contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src
    have hprod_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
        (fun y : ℝ × Coord5 => Φ y.1 (c.symm y.2)) (0, c p₀) := by
      have hΦ' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
          (fun x : ℝ × M => Φ x.1 x.2) (0, c.symm (c p₀)) := by rwa [c.left_inv hp₀_src]
      exact hΦ'.comp (0, c p₀) (contMDiffAt_fst.prodMk (hcsym.comp (0, c p₀) contMDiffAt_snd))
    have hcomp3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ g_loc (0, c p₀) :=
      hc_at.comp (0, c p₀) hprod_sm
    exact contDiffAt_of_contMDiffAt_prod hcomp3
  have hg_deriv_sm : ContDiffAt ℝ ∞ (fun x : Coord5 => fderiv ℝ g_loc (0, x) (1, 0)) (c p₀) := by
    have hfd : ContDiffAt ℝ ∞ (fun y : ℝ × Coord5 => fderiv ℝ g_loc y) (0, c p₀) :=
      hg_sm.fderiv_right (m := ∞) (by simp)
    have hpair : ContDiffAt ℝ ∞ (fun x : Coord5 => ((0 : ℝ), x)) (c p₀) :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hfd.comp (c p₀) hpair).clm_apply contDiffAt_const
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hev : (fun p : M => (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p₀
      (TotalSpace.mk' Coord5 p (X p))).2) =ᶠ[𝓝 p₀]
      (fun p : M => fderiv ℝ g_loc (0, c p) (1, 0)) := by
    filter_upwards [hV_open.mem_nhds hp₀V] with p ⟨_, hpc⟩
    rw [triv_tangent_snd hpc (X p), hX p]
    have hcurve_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => Φ s p) 0 :=
      (hΦ (0, p)).mdifferentiableAt (by simp) |>.comp 0
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have hc_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (Φ 0 p) := by
      rw [hΦ0]
      exact (contMDiffAt_of_mem_maximalAtlas hc_atlas hpc).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp 0 hc_diff hcurve_diff
    have hval := DFunLike.congr_fun hcomp (1 : ℝ)
    rw [hΦ0] at hval
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => c (Φ s p)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => Φ s p) 0 (1 : ℝ)) at hval
    rw [← hval]
    have heq_s : (fun s : ℝ => c (Φ s p)) =ᶠ[𝓝 (0 : ℝ)] (fun s : ℝ => g_loc (s, c p)) := by
      filter_upwards [hU_t.mem_nhds h0U_t] with s _
      simp [g_loc, c.left_inv hpc]
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun s : ℝ => c (Φ s p)) 0 (1 : ℝ) = fderiv ℝ g_loc (0, c p) (1, 0)
    rw [heq_s.fderiv_eq]
    have hg_at_p : DifferentiableAt ℝ g_loc (0, c p) := by
      have hcsym : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c.symm (c p) :=
        contMDiffAt_symm_of_mem_maximalAtlas hc_atlas (c.map_source hpc)
      have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (Φ 0 (c.symm (c p))) := by
        rw [hΦ0, c.left_inv hpc]
        exact contMDiffAt_of_mem_maximalAtlas hc_atlas hpc
      have hprod_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
          (fun y : ℝ × Coord5 => Φ y.1 (c.symm y.2)) (0, c p) := by
        have hΦ' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
            (fun x : ℝ × M => Φ x.1 x.2) (0, c.symm (c p)) := by
          rw [c.left_inv hpc]; exact hΦ (0, p)
        exact hΦ'.comp (0, c p) (contMDiffAt_fst.prodMk (hcsym.comp (0, c p) contMDiffAt_snd))
      have hcomp3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ g_loc (0, c p) :=
        hc_at.comp (0, c p) hprod_sm
      exact (contDiffAt_of_contMDiffAt_prod hcomp3).differentiableAt (by simp)
    have hpair_d : HasFDerivAt (fun s : ℝ => (s, c p))
        (ContinuousLinearMap.inl ℝ ℝ Coord5) (0 : ℝ) :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (c p) (0 : ℝ))
    change fderiv ℝ (g_loc ∘ fun s : ℝ => (s, c p)) 0 (1 : ℝ) = _
    rw [(hg_at_p.hasFDerivAt.comp (0 : ℝ) hpair_d).fderiv]
    simp
  have htarget : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
      (fun p : M => fderiv ℝ g_loc (0, c p) (1, 0)) p₀ :=
    (contMDiffAt_iff_contDiffAt.mpr hg_deriv_sm).comp p₀
      (contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src)
  exact htarget.congr_of_eventuallyEq hev

theorem T_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p => TotalSpace.mk' Coord5 p (S.T p)) :=
  flow_generator_smooth S.station_smooth S.station_zero S.T_gen

theorem Φ₁_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p => TotalSpace.mk' Coord5 p (S.Φ₁ p)) := by
  refine flow_generator_smooth (Φ := fun θ p => S.axialFlow θ 0 p) ?_ S.axial_zero S.Φ₁_gen
  exact S.axial_smooth.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)

theorem Φ₂_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p => TotalSpace.mk' Coord5 p (S.Φ₂ p)) := by
  refine flow_generator_smooth (Φ := fun θ p => S.axialFlow 0 θ p) ?_ S.axial_zero S.Φ₂_gen
  exact S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)

theorem killingVec_smooth (S : SmoothVacuumBlackHoleExterior) (i : Fin 3) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p => TotalSpace.mk' Coord5 p (killingVec S i p)) := by
  fin_cases i
  · exact T_smooth S
  · exact Φ₁_smooth S
  · exact Φ₂_smooth S

theorem killingGram_smooth (S : SmoothVacuumBlackHoleExterior) (i j : Fin 3) :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun p => S.killingGram p i j) := by
  intro p
  have h : ContMDiffAt 𝓘(ℝ, Coord5) ((𝓘(ℝ, Coord5)).prod 𝓘(ℝ, ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial S.M ℝ) q
        (S.g.form q (killingVec S i q) (killingVec S j q))) p :=
    (S.g.smooth_form p).clm_bundle_apply₂ (killingVec_smooth S i p) (killingVec_smooth S j p)
  exact (Bundle.contMDiffAt_section p).mp h

theorem killingGram_comp_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : SmoothVacuumBlackHoleExterior) {U : Set E} {σ : E → S.M}
    (hσ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Coord5) ∞ σ U) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => S.killingGram (σ z) i j) U := by
  have h := (killingGram_smooth S i j).comp_contMDiffOn hσ
  rwa [contMDiffOn_iff_contDiffOn] at h

/-- Pushforward of `T, Φ₁, Φ₂` under `stationFlow s`. -/
theorem mfderiv_stationFlow_killingVec (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M)
    (i : Fin 3) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (killingVec S i p) =
      killingVec S i (S.stationFlow s p) := by
  have hst_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p :=
    (S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id) p).mdifferentiableAt (by simp)
  fin_cases i
  · change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.T p) = S.T (S.stationFlow s p)
    rw [S.T_gen p, S.T_gen (S.stationFlow s p)]
    have hcurv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p) 0 :=
      (S.station_smooth (0, p)).mdifferentiableAt (by simp) |>.comp 0
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have hcomp := mfderiv_comp (0 : ℝ) (by simpa [S.station_zero] using hst_diff) hcurv
    have hval := DFunLike.congr_fun hcomp (1 : ℝ)
    rw [S.station_zero] at hval
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow s (S.stationFlow t p)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p) 0 (1 : ℝ)) at hval
    rw [← hval]
    have hfun : (fun t => S.stationFlow s (S.stationFlow t p)) =
        (fun t => S.stationFlow t (S.stationFlow s p)) :=
      funext fun t => by simp [← S.station_add, add_comm]
    rw [hfun]
    rfl
  · change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.Φ₁ p) = S.Φ₁ (S.stationFlow s p)
    rw [S.Φ₁_gen p, S.Φ₁_gen (S.stationFlow s p)]
    have hcurv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ 0 p) 0 :=
      (S.axial_smooth ((0, 0), p)).mdifferentiableAt (by simp) |>.comp 0
        ((mdifferentiableAt_id.prodMk mdifferentiableAt_const).prodMk mdifferentiableAt_const)
    have hcomp := mfderiv_comp (0 : ℝ) (by simpa [S.axial_zero] using hst_diff) hcurv
    have hval := DFunLike.congr_fun hcomp (1 : ℝ)
    rw [S.axial_zero] at hval
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.stationFlow s (S.axialFlow θ 0 p)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ)) at hval
    rw [← hval]
    have hfun : (fun θ => S.stationFlow s (S.axialFlow θ 0 p)) =
        (fun θ => S.axialFlow θ 0 (S.stationFlow s p)) :=
      funext fun θ => S.flow_comm s θ 0 p
    rw [hfun]
    rfl
  · change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.Φ₂ p) = S.Φ₂ (S.stationFlow s p)
    rw [S.Φ₂_gen p, S.Φ₂_gen (S.stationFlow s p)]
    have hcurv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow 0 θ p) 0 :=
      (S.axial_smooth ((0, 0), p)).mdifferentiableAt (by simp) |>.comp 0
        ((mdifferentiableAt_const.prodMk mdifferentiableAt_id).prodMk mdifferentiableAt_const)
    have hcomp := mfderiv_comp (0 : ℝ) (by simpa [S.axial_zero] using hst_diff) hcurv
    have hval := DFunLike.congr_fun hcomp (1 : ℝ)
    rw [S.axial_zero] at hval
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.stationFlow s (S.axialFlow 0 θ p)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ)) at hval
    rw [← hval]
    have hfun : (fun θ => S.stationFlow s (S.axialFlow 0 θ p)) =
        (fun θ => S.axialFlow 0 θ (S.stationFlow s p)) :=
      funext fun θ => S.flow_comm s 0 θ p
    rw [hfun]
    rfl

/-- Pushforward of `T, Φ₁, Φ₂` under `axialFlow θ₁ θ₂`. -/
theorem mfderiv_axialFlow_killingVec (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M)
    (i : Fin 3) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (killingVec S i p) =
      killingVec S i (S.axialFlow θ₁ θ₂ p) := by
  have hax_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p :=
    (S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id) p).mdifferentiableAt (by simp)
  fin_cases i
  · change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.T p) =
      S.T (S.axialFlow θ₁ θ₂ p)
    rw [S.T_gen p, S.T_gen (S.axialFlow θ₁ θ₂ p)]
    have hcurv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p) 0 :=
      (S.station_smooth (0, p)).mdifferentiableAt (by simp) |>.comp 0
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have hcomp := mfderiv_comp (0 : ℝ) (by simpa [S.station_zero] using hax_diff) hcurv
    have hval := DFunLike.congr_fun hcomp (1 : ℝ)
    rw [S.station_zero] at hval
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.axialFlow θ₁ θ₂ (S.stationFlow t p)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p) 0 (1 : ℝ)) at hval
    rw [← hval]
    have hfun : (fun t => S.axialFlow θ₁ θ₂ (S.stationFlow t p)) =
        (fun t => S.stationFlow t (S.axialFlow θ₁ θ₂ p)) :=
      funext fun t => (S.flow_comm t θ₁ θ₂ p).symm
    rw [hfun]
    rfl
  · change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.Φ₁ p) =
      S.Φ₁ (S.axialFlow θ₁ θ₂ p)
    rw [S.Φ₁_gen p, S.Φ₁_gen (S.axialFlow θ₁ θ₂ p)]
    have hcurv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ 0 p) 0 :=
      (S.axial_smooth ((0, 0), p)).mdifferentiableAt (by simp) |>.comp 0
        ((mdifferentiableAt_id.prodMk mdifferentiableAt_const).prodMk mdifferentiableAt_const)
    have hcomp := mfderiv_comp (0 : ℝ) (by simpa [S.axial_zero] using hax_diff) hcurv
    have hval := DFunLike.congr_fun hcomp (1 : ℝ)
    rw [S.axial_zero] at hval
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ₁ θ₂ (S.axialFlow θ 0 p)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ)) at hval
    rw [← hval]
    have hfun : (fun θ => S.axialFlow θ₁ θ₂ (S.axialFlow θ 0 p)) =
        (fun θ => S.axialFlow θ 0 (S.axialFlow θ₁ θ₂ p)) :=
      funext fun θ => by simp [← S.axial_add, add_comm]
    rw [hfun]
    rfl
  · change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.Φ₂ p) =
      S.Φ₂ (S.axialFlow θ₁ θ₂ p)
    rw [S.Φ₂_gen p, S.Φ₂_gen (S.axialFlow θ₁ θ₂ p)]
    have hcurv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow 0 θ p) 0 :=
      (S.axial_smooth ((0, 0), p)).mdifferentiableAt (by simp) |>.comp 0
        ((mdifferentiableAt_const.prodMk mdifferentiableAt_id).prodMk mdifferentiableAt_const)
    have hcomp := mfderiv_comp (0 : ℝ) (by simpa [S.axial_zero] using hax_diff) hcurv
    have hval := DFunLike.congr_fun hcomp (1 : ℝ)
    rw [S.axial_zero] at hval
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ₁ θ₂ (S.axialFlow 0 θ p)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ)) at hval
    rw [← hval]
    have hfun : (fun θ => S.axialFlow θ₁ θ₂ (S.axialFlow 0 θ p)) =
        (fun θ => S.axialFlow 0 θ (S.axialFlow θ₁ θ₂ p)) :=
      funext fun θ => by simp [← S.axial_add, add_comm]
    rw [hfun]
    rfl

theorem killingGram_station (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    S.killingGram (S.stationFlow s p) = S.killingGram p := by
  ext i j
  simp only [killingGram_apply, ← mfderiv_stationFlow_killingVec S s p]
  exact S.station_isom s p _ _

theorem killingGram_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    S.killingGram (S.axialFlow θ₁ θ₂ p) = S.killingGram p := by
  ext i j
  simp only [killingGram_apply, ← mfderiv_axialFlow_killingVec S θ₁ θ₂ p]
  exact S.axial_isom θ₁ θ₂ p _ _

theorem yM_station (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    yM S (S.stationFlow s p) = yM S p := by
  simp [yM, killingGram_station]

theorem yM_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    yM S (S.axialFlow θ₁ θ₂ p) = yM S p := by
  simp [yM, killingGram_axial]

theorem killingGram_det_neg_of_regular (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) : (S.killingGram p).det < 0 :=
  (S.regular_orbit_gram p hp.1 hp.2).2

theorem killingGram_angular_pos_of_regular (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) :
    0 < S.killingGram p 1 1 ∧ 0 < WeylMap.angularDet (S.killingGram p) := by
  have hpos := (S.regular_orbit_gram p hp.1 hp.2).1
  have h11 : 0 < S.killingGram p 1 1 := by
    have h := hpos ![1, 0] (by intro h0; have := congrFun h0 0; norm_num at this)
    simpa [killingGram_apply, killingVec] using h
  have hquad : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      0 < a ^ 2 * S.killingGram p 1 1 + 2 * a * b * S.killingGram p 1 2 +
        b ^ 2 * S.killingGram p 2 2 := by
    intro a b hab
    have hne : (![a, b] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      rcases hab with ha | hb
      · exact ha (congrFun h0 0)
      · exact hb (congrFun h0 1)
    have h := hpos ![a, b] hne
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hlin : S.g.form p (a • S.Φ₁ p + b • S.Φ₂ p) (a • S.Φ₁ p + b • S.Φ₂ p) =
        a ^ 2 * S.killingGram p 1 1 + 2 * a * b * S.killingGram p 1 2 +
          b ^ 2 * S.killingGram p 2 2 := by
      simp only [map_add, map_smul, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, S.g.symmetric p (S.Φ₂ p) (S.Φ₁ p)]
      change a * (a * S.killingGram p 1 1 + b * S.killingGram p 1 2) +
        b * (a * S.killingGram p 1 2 + b * S.killingGram p 2 2) = _
      ring
    rwa [hlin] at h
  have hdet : 0 < WeylMap.angularDet (S.killingGram p) := by
    have hq := hquad (-(S.killingGram p 1 2)) (S.killingGram p 1 1) (Or.inr h11.ne')
    have heq : (-(S.killingGram p 1 2)) ^ 2 * S.killingGram p 1 1 +
        2 * (-(S.killingGram p 1 2)) * S.killingGram p 1 1 * S.killingGram p 1 2 +
        (S.killingGram p 1 1) ^ 2 * S.killingGram p 2 2 =
        S.killingGram p 1 1 * WeylMap.angularDet (S.killingGram p) := by
      unfold WeylMap.angularDet
      have hsym : S.killingGram p 2 1 = S.killingGram p 1 2 := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (killingGram_symm S p) 1) 2
      rw [hsym]; ring
    rw [heq] at hq
    exact (mul_pos_iff_of_pos_left h11).mp hq
  exact ⟨h11, hdet⟩

theorem yM_nonneg (S : SmoothVacuumBlackHoleExterior) (p : S.M) : 0 ≤ yM S p :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem yM_pos_of_regular (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) : 0 < yM S p :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (neg_pos.mpr (killingGram_det_neg_of_regular S hp)))

theorem yM_zero_of_not_regular (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : ¬ (∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ p + c 1 • S.Φ₂ p = 0 → c = 0)) :
    yM S p = 0 := by
  push Not at hp
  obtain ⟨c, hc_zero, hc_ne⟩ := hp
  have hv_ne : (![0, c 0, c 1] : Fin 3 → ℝ) ≠ 0 := by
    intro h0
    apply hc_ne
    ext i
    fin_cases i
    · simpa using congrFun h0 1
    · simpa using congrFun h0 2
  have hmul : S.killingGram p *ᵥ ![0, c 0, c 1] = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, killingGram_apply, killingVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, Pi.zero_apply]
    have hlin : S.g.form p (killingVec S i p) (c 0 • S.Φ₁ p + c 1 • S.Φ₂ p) = 0 := by
      rw [hc_zero, map_zero]
    simp only [map_add, map_smul, smul_eq_mul] at hlin
    have h1 : S.g.form p (killingVec S i p) (S.Φ₁ p) * c 0 +
        S.g.form p (killingVec S i p) (S.Φ₂ p) * c 1 = 0 := by linarith
    simpa [killingVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] using h1
  have hdet0 : (S.killingGram p).det = 0 := by
    by_contra hne
    have h1 := congrArg ((S.killingGram p)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hv_ne h1
  simp [yM, hdet0]

theorem yM_pos_iff_regular (S : SmoothVacuumBlackHoleExterior) {p : S.M} (hp : p ∈ S.exterior) :
    0 < yM S p ↔ p ∈ regularExterior S := by
  constructor
  · intro hpos
    refine ⟨hp, ?_⟩
    by_contra hnot
    linarith [yM_zero_of_not_regular S hnot]
  · exact yM_pos_of_regular S

theorem yM_eq_yB (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    {p : S.M} (hp : p ∈ regularExterior S) : yM S p = yB S c1 (c1.proj p) := by
  simp [yM, yB, c1.gramOnB_eq p hp]

theorem yB_pos (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) (b : c1.B_reg) :
    0 < yB S c1 b := by
  obtain ⟨p, hp, rfl⟩ := c1.proj_surj b
  rw [← yM_eq_yB S c1 hp]
  exact yM_pos_of_regular S hp

theorem yB_comp_chart_symm_eq (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (c : LocalCircularChart S c1.B_reg c1.proj) {z : Plane} (hz : z ∈ c.chart.target) :
    yB S c1 (c.chart.symm z) = WeylMap.doubledArea (fun u => S.killingGram (c.sec u)) z := by
  rw [← c.proj_sec z hz, ← yM_eq_yB S c1 (c.sec_mem z hz)]
  rfl

/-! ## 2. Openness and Flow Invariance of `S.exterior`, `regularExterior S`, and `S.futureHorizon` -/

theorem isOpen_exterior (S : SmoothVacuumBlackHoleExterior) : IsOpen S.exterior :=
  (S.timeOrient.isOpen_chronologicalPast _).inter (S.timeOrient.isOpen_chronologicalFuture _)

/-- In a Lorentzian metric, two strictly timelike vectors cannot be orthogonal. -/
theorem timelike_inner_ne_zero (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    {u v : TangentSpace 𝓘(ℝ, Coord5) p}
    (hu : S.g.form p u u < 0) (hv : S.g.form p v v < 0) :
    S.g.form p u v ≠ 0 := by
  intro h0
  obtain ⟨e, he, hpos⟩ := S.g.index_one p
  let a : ℝ := -S.g.form p e u
  let b : ℝ := -S.g.form p e v
  let u' := u - a • e
  let v' := v - b • e
  have hu'_orth : S.g.form p e u' = 0 := by simp [u', a, he]
  have hv'_orth : S.g.form p e v' = 0 := by simp [v', b, he]
  have hu_exp : S.g.form p u u = -a ^ 2 + S.g.form p u' u' := by
    have : u = a • e + u' := by simp [u']
    conv_lhs => rw [this]
    simp only [map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, he, hu'_orth, S.g.symmetric p u' e]
    ring
  have hv_exp : S.g.form p v v = -b ^ 2 + S.g.form p v' v' := by
    have : v = b • e + v' := by simp [v']
    conv_lhs => rw [this]
    simp only [map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, he, hv'_orth, S.g.symmetric p v' e]
    ring
  have huv_exp : S.g.form p u v = -a * b + S.g.form p u' v' := by
    have h1 : u = a • e + u' := by simp [u']
    have h2 : v = b • e + v' := by simp [v']
    conv_lhs => rw [h1, h2]
    simp only [map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, he, hu'_orth, hv'_orth, S.g.symmetric p u' e]
    ring
  have hu'_nonneg : 0 ≤ S.g.form p u' u' := by
    by_cases h : u' = 0
    · simp [h]
    · exact (hpos u' hu'_orth h).le
  have hv'_nonneg : 0 ≤ S.g.form p v' v' := by
    by_cases h : v' = 0
    · simp [h]
    · exact (hpos v' hv'_orth h).le
  have hcs : (S.g.form p u' v') ^ 2 ≤ S.g.form p u' u' * S.g.form p v' v' := by
    have hpoly : ∀ t : ℝ, 0 ≤ S.g.form p v' v' * t ^ 2 +
        2 * S.g.form p u' v' * t + S.g.form p u' u' := by
      intro t
      have horth : S.g.form p e (u' + t • v') = 0 := by simp [hu'_orth, hv'_orth]
      have hq : 0 ≤ S.g.form p (u' + t • v') (u' + t • v') := by
        by_cases h : u' + t • v' = 0
        · simp [h]
        · exact (hpos _ horth h).le
      simp only [map_add, map_smul, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, S.g.symmetric p v' u'] at hq
      linarith
    by_cases hv0 : S.g.form p v' v' = 0
    · by_contra hgt
      push Not at hgt
      have hne : S.g.form p u' v' ≠ 0 := by
        intro hz; rw [hz, hv0] at hgt; norm_num at hgt
      have := hpoly (-(S.g.form p u' u' + 1) / (2 * S.g.form p u' v'))
      rw [hv0] at this
      have hsimp : 2 * S.g.form p u' v' * (-(S.g.form p u' u' + 1) / (2 * S.g.form p u' v')) =
          -(S.g.form p u' u' + 1) := by field_simp [hne]
      linarith
    · have hvpos : 0 < S.g.form p v' v' := lt_of_le_of_ne hv'_nonneg (Ne.symm hv0)
      have := hpoly (-S.g.form p u' v' / S.g.form p v' v')
      have hmul := mul_nonneg hvpos.le this
      have hident : S.g.form p v' v' * (S.g.form p v' v' * (-S.g.form p u' v' / S.g.form p v' v') ^ 2 +
          2 * S.g.form p u' v' * (-S.g.form p u' v' / S.g.form p v' v') + S.g.form p u' u') =
          S.g.form p u' u' * S.g.form p v' v' - (S.g.form p u' v') ^ 2 := by
        field_simp [hvpos.ne']; ring
      rw [hident] at hmul
      linarith
  have ha2 : S.g.form p u' u' < a ^ 2 := by linarith
  have hb2 : S.g.form p v' v' < b ^ 2 := by linarith
  have hab : S.g.form p u' v' = a * b := by linarith
  have hprod : S.g.form p u' u' * S.g.form p v' v' < a ^ 2 * b ^ 2 := by
    nlinarith [ha2, hb2, hu'_nonneg, hv'_nonneg]
  rw [hab] at hcs
  have hsq_eq : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
  linarith

/-- A smooth 1-parameter family of Lorentzian isometries with `Φ 0 = id` preserves
future-directed timelike vectors. -/
theorem isometry_family_preserves_futureTimelike (S : SmoothVacuumBlackHoleExterior)
    {Φ : ℝ → S.M → S.M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ (fun x : ℝ × S.M => Φ x.1 x.2))
    (hΦ0 : ∀ p, Φ 0 p = p)
    (hisom : ∀ t p u v, S.g.form (Φ t p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ t) p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ t) p v) = S.g.form p u v)
    (t : ℝ) (p : S.M) {v : TangentSpace 𝓘(ℝ, Coord5) p}
    (hv_time : S.g.form p v v < 0)
    (hv_fut : S.g.form p (S.timeOrient.field p) v < 0) :
    S.g.form (Φ t p) (S.timeOrient.field (Φ t p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ t) p v) < 0 := by
  let f : ℝ → ℝ := fun s =>
    S.g.form (Φ s p) (S.timeOrient.field (Φ s p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) p v)
  have hf0 : f 0 < 0 := by
    dsimp only [f]
    have hid : Φ 0 = id := funext hΦ0
    rw [hid]
    simpa [mfderiv_id] using hv_fut
  have hf_ne : ∀ s : ℝ, f s ≠ 0 := fun s =>
    timelike_inner_ne_zero S (Φ s p) (S.timeOrient.timelike (Φ s p))
      (by rw [hisom s p v v]; exact hv_time)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro s₀
    let c₁ := chartAt Coord5 p
    let c₂ := chartAt Coord5 (Φ s₀ p)
    have hp₁ : p ∈ c₁.source := mem_chart_source Coord5 p
    have hΦs₀ : Φ s₀ p ∈ c₂.source := mem_chart_source Coord5 (Φ s₀ p)
    have hc₂_atlas : c₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
      IsManifold.chart_mem_maximalAtlas (Φ s₀ p)
    let W : Set ℝ := (fun s => Φ s p) ⁻¹' c₂.source
    have hW_open : IsOpen W := c₂.open_source.preimage
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const))
    have hs₀W : s₀ ∈ W := hΦs₀
    let g_loc : ℝ × Coord5 → Coord5 := fun y => c₂ (Φ y.1 (c₁.symm y.2))
    have hg_at : ContDiffAt ℝ ∞ g_loc (s₀, c₁ p) := by
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
          (fun y : ℝ × Coord5 => Φ y.1 (c₁.symm y.2)) (s₀, c₁ p) := by
        have hcsym : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c₁.symm (c₁ p) :=
          contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (c₁.map_source hp₁)
        have hΦ' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
            (fun x : ℝ × S.M => Φ x.1 x.2) (s₀, c₁.symm (c₁ p)) := by
          rw [c₁.left_inv hp₁]; exact hΦ (s₀, p)
        exact hΦ'.comp (s₀, c₁ p) (contMDiffAt_fst.prodMk (hcsym.comp (s₀, c₁ p) contMDiffAt_snd))
      have hc₂_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c₂ (Φ s₀ (c₁.symm (c₁ p))) := by
        rw [c₁.left_inv hp₁]
        exact contMDiffAt_of_mem_maximalAtlas hc₂_atlas hΦs₀
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ g_loc (s₀, c₁ p) :=
        hc₂_at.comp (s₀, c₁ p) h1
      exact contDiffAt_of_contMDiffAt_prod h2
    let v₀ : Coord5 := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₁ p v
    have hcurve_cont : ContinuousAt (fun s : ℝ => c₂ (Φ s p)) s₀ :=
      ContinuousAt.comp (f := fun s : ℝ => Φ s p) (g := c₂) (x := s₀)
        (c₂.continuousOn.continuousAt (c₂.open_source.mem_nhds hΦs₀))
        (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hZ_cont : ContinuousAt (fun s : ℝ =>
        (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (Φ s₀ p)
          (TotalSpace.mk' Coord5 (Φ s p) (S.timeOrient.field (Φ s p)))).2) s₀ := by
      have htot : ContinuousAt (fun s : ℝ =>
          TotalSpace.mk' Coord5 (Φ s p) (S.timeOrient.field (Φ s p))) s₀ :=
        ContinuousAt.comp (f := fun s : ℝ => Φ s p)
          (g := fun q : S.M => TotalSpace.mk' Coord5 q (S.timeOrient.field q)) (x := s₀)
          S.timeOrient.continuous.continuousAt
          (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
      let tr := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (Φ s₀ p)
      have hmem_tr : TotalSpace.mk' Coord5 (Φ s₀ p) (S.timeOrient.field (Φ s₀ p)) ∈ tr.source := by
        rw [tr.mem_source]; exact hΦs₀
      exact continuous_snd.continuousAt.comp
        (ContinuousAt.comp (g := tr)
          (f := fun s : ℝ => TotalSpace.mk' Coord5 (Φ s p) (S.timeOrient.field (Φ s p))) (x := s₀)
          (tr.continuousOn.continuousAt (tr.open_source.mem_nhds hmem_tr)) htot)
    have hV_cont : ContinuousAt (fun s : ℝ => fderiv ℝ g_loc (s, c₁ p) (0, v₀)) s₀ := by
      have hfd : ContinuousAt (fun y : ℝ × Coord5 => fderiv ℝ g_loc y) (s₀, c₁ p) :=
        (hg_at.fderiv_right (m := ∞) (by simp)).continuousAt
      have hcomp := ContinuousAt.comp (f := fun s : ℝ => (s, c₁ p))
        (g := fun y : ℝ × Coord5 => fderiv ℝ g_loc y) (x := s₀)
        hfd (continuousAt_id.prodMk continuousAt_const)
      exact hcomp.clm_apply continuousAt_const
    have hmet_cont : ContinuousAt (fun s : ℝ =>
        AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c₂ (c₂ (Φ s p))) s₀ := by
      have hsm := AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c₂ hc₂_atlas
      exact ContinuousAt.comp (f := fun s : ℝ => c₂ (Φ s p))
        (g := AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c₂) (x := s₀)
        (hsm.continuousOn.continuousAt (c₂.open_target.mem_nhds (c₂.map_source hΦs₀)))
        hcurve_cont
    have hrhs_cont : ContinuousAt (fun s : ℝ =>
        AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c₂ (c₂ (Φ s p))
          ((trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (Φ s₀ p)
            (TotalSpace.mk' Coord5 (Φ s p) (S.timeOrient.field (Φ s p)))).2)
          (fderiv ℝ g_loc (s, c₁ p) (0, v₀))) s₀ :=
      (hmet_cont.clm_apply hZ_cont).clm_apply hV_cont
    refine hrhs_cont.congr ?_
    filter_upwards [hW_open.mem_nhds hs₀W] with s hs
    have hmem_t : c₂ (Φ s p) ∈ c₂.target := c₂.map_source hs
    have htrivZ : (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (Φ s₀ p)
        (TotalSpace.mk' Coord5 (Φ s p) (S.timeOrient.field (Φ s p)))).2 =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p) (S.timeOrient.field (Φ s p)) :=
      triv_tangent_snd hs _
    have hderiv_eq : fderiv ℝ g_loc (s, c₁ p) (0, v₀) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) p v) := by
      have hΦs_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) p :=
        (hΦ.comp ((contMDiff_const (c := s)).prodMk contMDiff_id) p).mdifferentiableAt (by simp)
      have hc₂_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p) :=
        (contMDiffAt_of_mem_maximalAtlas hc₂_atlas hs).mdifferentiableAt (by simp)
      have hcsym_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₁.symm (c₁ p) :=
        (contMDiffAt_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas p)
          (c₁.map_source hp₁)).mdifferentiableAt (by simp)
      have hinv_v : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₁.symm (c₁ p) v₀ : Coord5) = (v : Coord5) := by
        have hcomp := mfderiv_comp p hcsym_diff
          ((contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas p) hp₁).mdifferentiableAt (by simp))
        have heq : c₁.symm ∘ c₁ =ᶠ[𝓝 p] id := by
          filter_upwards [c₁.open_source.mem_nhds hp₁] with q hq
          exact c₁.left_inv hq
        have h1 := DFunLike.congr_fun hcomp v
        rw [heq.mfderiv_eq, mfderiv_id] at h1
        exact h1.symm
      have hg_s : DifferentiableAt ℝ g_loc (s, c₁ p) := by
        have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
            (fun y : ℝ × Coord5 => Φ y.1 (c₁.symm y.2)) (s, c₁ p) := by
          have hcsym : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c₁.symm (c₁ p) :=
            contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (c₁.map_source hp₁)
          have hΦ' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
              (fun x : ℝ × S.M => Φ x.1 x.2) (s, c₁.symm (c₁ p)) := by
            rw [c₁.left_inv hp₁]; exact hΦ (s, p)
          exact hΦ'.comp (s, c₁ p) (contMDiffAt_fst.prodMk (hcsym.comp (s, c₁ p) contMDiffAt_snd))
        have hc₂_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c₂ (Φ s (c₁.symm (c₁ p))) := by
          rw [c₁.left_inv hp₁]
          exact contMDiffAt_of_mem_maximalAtlas hc₂_atlas hs
        have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ g_loc (s, c₁ p) :=
          hc₂_at.comp (s, c₁ p) h1
        exact (contDiffAt_of_contMDiffAt_prod h2).differentiableAt (by simp)
      have hinr : HasFDerivAt (fun x : Coord5 => (s, x))
          (ContinuousLinearMap.inr ℝ ℝ Coord5) (c₁ p) :=
        (hasFDerivAt_const s (c₁ p)).prodMk (hasFDerivAt_id (c₁ p))
      have hcomp_f := hg_s.hasFDerivAt.comp (c₁ p) hinr
      have hlhs : fderiv ℝ g_loc (s, c₁ p) (0, v₀) =
          fderiv ℝ (fun x => c₂ (Φ s (c₁.symm x))) (c₁ p) v₀ := by
        change _ = fderiv ℝ (g_loc ∘ fun x => (s, x)) (c₁ p) v₀
        rw [hcomp_f.fderiv]; simp
      rw [hlhs]
      have hcomp1 := mfderiv_comp (c₁ p)
        (by simpa [c₁.left_inv hp₁] using hc₂_diff.comp p hΦs_diff) hcsym_diff
      have hcomp2 := mfderiv_comp p hc₂_diff hΦs_diff
      have hval1 := DFunLike.congr_fun hcomp1 v₀
      rw [mfderiv_eq_fderiv] at hval1
      change fderiv ℝ (fun x => c₂ (Φ s (c₁.symm x))) (c₁ p) v₀ =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (c₂ ∘ Φ s) (c₁.symm (c₁ p))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₁.symm (c₁ p) v₀) at hval1
      rw [hval1]
      have hstep : ∀ (q : S.M), q = p →
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (c₂ ∘ Φ s) q
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₁.symm (c₁ p) v₀) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) p v) := by
        intro q hq; subst hq
        rw [hinv_v]
        exact DFunLike.congr_fun hcomp2 v
      exact hstep (c₁.symm (c₁ p)) (c₁.left_inv hp₁)
    rw [htrivZ, hderiv_eq]
    have hfield_eq : ∀ w : TangentSpace 𝓘(ℝ, Coord5) (Φ s p),
        AtlasChart.field c₂ (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p) w) (Φ s p) = w := by
      intro w
      apply (AtlasChart.deriv_invertible c₂ hc₂_atlas hs).injective
      exact AtlasChart.push_field c₂ hc₂_atlas (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p) w) hs
    have hmet_f : AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c₂ (c₂ (Φ s p))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p) (S.timeOrient.field (Φ s p)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) p v)) =
        S.g.form (Φ s p)
          (AtlasChart.field c₂ (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p) (S.timeOrient.field (Φ s p))) (Φ s p))
          (AtlasChart.field c₂ (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c₂ (Φ s p)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) p v)) (Φ s p)) := by
      unfold AtlasChart.metricInChart AtlasChart.field
      rw [c₂.left_inv hs]
      rfl
    rw [hmet_f, hfield_eq, hfield_eq]
  by_contra hnot
  push Not at hnot
  have hpos : 0 < f t := lt_of_le_of_ne hnot (hf_ne t).symm
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f t) := ⟨hf0.le, hpos.le⟩
  rcases le_total 0 t with h0t | ht0
  · obtain ⟨s, _, hs⟩ := intermediate_value_Icc h0t hf_cont.continuousOn h0_mem
    exact hf_ne s hs
  · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0 hf_cont.continuousOn h0_mem
    exact hf_ne s hs

theorem isometry_family_preserves_chronological (S : SmoothVacuumBlackHoleExterior)
    {Φ : ℝ → S.M → S.M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ (fun x : ℝ × S.M => Φ x.1 x.2))
    (hΦ0 : ∀ p, Φ 0 p = p)
    (hisom : ∀ t p u v, S.g.form (Φ t p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ t) p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ t) p v) = S.g.form p u v)
    (t : ℝ) {p q : S.M} (h : S.timeOrient.Chronological p q) :
    S.timeOrient.Chronological (Φ t p) (Φ t q) := by
  have hΦt_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (Φ t) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  induction h with
  | single hp =>
    obtain ⟨c, hc⟩ := hp
    refine Relation.TransGen.single ⟨{
      start := c.start
      finish := c.finish
      ordered := c.ordered
      curve := fun s => Φ t (c.curve s)
      start_eq := by rw [c.start_eq]
      finish_eq := by rw [c.finish_eq]
      smooth := fun s hs => (hΦt_sm (c.curve s)).comp s (c.smooth s hs) }, ?_⟩
    refine ⟨hΦt_sm.comp_contMDiffOn hc.1, fun s hs => ?_⟩
    obtain ⟨htime, hfut⟩ := hc.2 s hs
    have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => Φ t (c.curve u)) s =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ t) (c.curve s)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s) := by
      unfold curveVelocity
      have hcomp := mfderiv_comp s ((hΦt_sm (c.curve s)).mdifferentiableAt (by simp))
        ((c.smooth s hs).mdifferentiableAt (by simp))
      exact DFunLike.congr_fun hcomp (1 : ℝ)
    rw [hvel]
    exact ⟨by rw [hisom]; exact htime,
      isometry_family_preserves_futureTimelike S hΦ hΦ0 hisom t (c.curve s) htime hfut⟩
  | tail _ h ih =>
    exact ih.trans (Relation.TransGen.single (by
      obtain ⟨c, hc⟩ := h
      refine ⟨{
        start := c.start
        finish := c.finish
        ordered := c.ordered
        curve := fun s => Φ t (c.curve s)
        start_eq := by rw [c.start_eq]
        finish_eq := by rw [c.finish_eq]
        smooth := fun s hs => (hΦt_sm (c.curve s)).comp s (c.smooth s hs) }, ?_⟩
      refine ⟨hΦt_sm.comp_contMDiffOn hc.1, fun s hs => ?_⟩
      obtain ⟨htime, hfut⟩ := hc.2 s hs
      have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => Φ t (c.curve u)) s =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ t) (c.curve s)
            (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s) := by
        unfold curveVelocity
        have hcomp := mfderiv_comp s ((hΦt_sm (c.curve s)).mdifferentiableAt (by simp))
          ((c.smooth s hs).mdifferentiableAt (by simp))
        exact DFunLike.congr_fun hcomp (1 : ℝ)
      rw [hvel]
      exact ⟨by rw [hisom]; exact htime,
        isometry_family_preserves_futureTimelike S hΦ hΦ0 hisom t (c.curve s) htime hfut⟩))

theorem stationFlow_mem_endRegion (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ S.endRegion) : S.stationFlow s p ∈ S.endRegion := by
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨timeShift5 s x, ?_, S.endChart_station s x hx⟩
  simpa [endDomain, spatialRadius, timeShift5] using hx

theorem axialFlow_mem_endRegion (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ S.endRegion) : S.axialFlow θ₁ θ₂ p ∈ S.endRegion := by
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨axialRot5 θ₁ θ₂ x, ?_, S.endChart_axial θ₁ θ₂ x hx⟩
  have hr : spatialRadius (axialRot5 θ₁ θ₂ x) = spatialRadius x := by
    unfold spatialRadius axialRot5
    congr 1
    have h1 : (Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2) ^ 2 +
        (Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2) ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ₁]
    have h2 : (Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4) ^ 2 +
        (Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4) ^ 2 = x 3 ^ 2 + x 4 ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ₂]
    change (Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2) ^ 2 +
        (Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2) ^ 2 +
        (Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4) ^ 2 +
        (Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4) ^ 2 =
        x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2
    linarith
  simpa [endDomain, hr] using hx

theorem stationFlow_mem_exterior (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) : S.stationFlow s p ∈ S.exterior := by
  rcases hp with ⟨⟨q₁, hq₁, hc₁⟩, ⟨q₂, hq₂, hc₂⟩⟩
  refine ⟨⟨S.stationFlow s q₁, stationFlow_mem_endRegion S s hq₁,
      isometry_family_preserves_chronological S S.station_smooth S.station_zero S.station_isom s hc₁⟩,
    ⟨S.stationFlow s q₂, stationFlow_mem_endRegion S s hq₂,
      isometry_family_preserves_chronological S S.station_smooth S.station_zero S.station_isom s hc₂⟩⟩

theorem axialFlow_mem_exterior (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) : S.axialFlow θ₁ θ₂ p ∈ S.exterior := by
  have h1 : S.axialFlow θ₁ 0 p ∈ S.exterior := by
    let Φ₁ : ℝ → S.M → S.M := fun θ q => S.axialFlow θ 0 q
    have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ (fun x : ℝ × S.M => Φ₁ x.1 x.2) :=
      S.axial_smooth.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
    rcases hp with ⟨⟨q₁, hq₁, hc₁⟩, ⟨q₂, hq₂, hc₂⟩⟩
    exact ⟨⟨Φ₁ θ₁ q₁, axialFlow_mem_endRegion S θ₁ 0 hq₁,
        isometry_family_preserves_chronological S hsm S.axial_zero (fun θ => S.axial_isom θ 0) θ₁ hc₁⟩,
      ⟨Φ₁ θ₁ q₂, axialFlow_mem_endRegion S θ₁ 0 hq₂,
        isometry_family_preserves_chronological S hsm S.axial_zero (fun θ => S.axial_isom θ 0) θ₁ hc₂⟩⟩
  have h2 : S.axialFlow 0 θ₂ (S.axialFlow θ₁ 0 p) ∈ S.exterior := by
    let Φ₂ : ℝ → S.M → S.M := fun θ q => S.axialFlow 0 θ q
    have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ (fun x : ℝ × S.M => Φ₂ x.1 x.2) :=
      S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
    rcases h1 with ⟨⟨q₁, hq₁, hc₁⟩, ⟨q₂, hq₂, hc₂⟩⟩
    exact ⟨⟨Φ₂ θ₂ q₁, axialFlow_mem_endRegion S 0 θ₂ hq₁,
        isometry_family_preserves_chronological S hsm S.axial_zero (fun θ => S.axial_isom 0 θ) θ₂ hc₁⟩,
      ⟨Φ₂ θ₂ q₂, axialFlow_mem_endRegion S 0 θ₂ hq₂,
        isometry_family_preserves_chronological S hsm S.axial_zero (fun θ => S.axial_isom 0 θ) θ₂ hc₂⟩⟩
  simpa [← S.axial_add] using h2

theorem regularExterior_station (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ regularExterior S) : S.stationFlow s p ∈ regularExterior S := by
  refine ⟨stationFlow_mem_exterior S s hp.1, fun c hc => hp.2 c ?_⟩
  have hpush : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-s)) (S.stationFlow s p)
      (c 0 • S.Φ₁ (S.stationFlow s p) + c 1 • S.Φ₂ (S.stationFlow s p)) = 0 := by
    rw [hc, map_zero]
  simp only [map_add, map_smul] at hpush
  have hcancel : S.stationFlow (-s) (S.stationFlow s p) = p := by
    rw [← S.station_add, neg_add_cancel, S.station_zero]
  have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-s)) (S.stationFlow s p)
      (S.Φ₁ (S.stationFlow s p)) = S.Φ₁ p := by
    have h := mfderiv_stationFlow_killingVec S (-s) (S.stationFlow s p) 1
    exact h.trans (congrArg (fun q : S.M => (S.Φ₁ q : Coord5)) hcancel)
  have h2 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-s)) (S.stationFlow s p)
      (S.Φ₂ (S.stationFlow s p)) = S.Φ₂ p := by
    have h := mfderiv_stationFlow_killingVec S (-s) (S.stationFlow s p) 2
    exact h.trans (congrArg (fun q : S.M => (S.Φ₂ q : Coord5)) hcancel)
  rwa [h1, h2] at hpush

theorem regularExterior_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ regularExterior S) : S.axialFlow θ₁ θ₂ p ∈ regularExterior S := by
  refine ⟨axialFlow_mem_exterior S θ₁ θ₂ hp.1, fun c hc => hp.2 c ?_⟩
  have hpush : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow (-θ₁) (-θ₂)) (S.axialFlow θ₁ θ₂ p)
      (c 0 • S.Φ₁ (S.axialFlow θ₁ θ₂ p) + c 1 • S.Φ₂ (S.axialFlow θ₁ θ₂ p)) = 0 := by
    rw [hc, map_zero]
  simp only [map_add, map_smul] at hpush
  have hcancel : S.axialFlow (-θ₁) (-θ₂) (S.axialFlow θ₁ θ₂ p) = p := by
    rw [← S.axial_add, neg_add_cancel, neg_add_cancel, S.axial_zero]
  have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow (-θ₁) (-θ₂)) (S.axialFlow θ₁ θ₂ p)
      (S.Φ₁ (S.axialFlow θ₁ θ₂ p)) = S.Φ₁ p := by
    have h := mfderiv_axialFlow_killingVec S (-θ₁) (-θ₂) (S.axialFlow θ₁ θ₂ p) 1
    exact h.trans (congrArg (fun q : S.M => (S.Φ₁ q : Coord5)) hcancel)
  have h2 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow (-θ₁) (-θ₂)) (S.axialFlow θ₁ θ₂ p)
      (S.Φ₂ (S.axialFlow θ₁ θ₂ p)) = S.Φ₂ p := by
    have h := mfderiv_axialFlow_killingVec S (-θ₁) (-θ₂) (S.axialFlow θ₁ θ₂ p) 2
    exact h.trans (congrArg (fun q : S.M => (S.Φ₂ q : Coord5)) hcancel)
  rwa [h1, h2] at hpush

def axialFlow_homeomorph (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) :
    S.M ≃ₜ S.M where
  toFun := S.axialFlow θ₁ θ₂
  invFun := S.axialFlow (-θ₁) (-θ₂)
  left_inv p := by rw [← S.axial_add]; simp [S.axial_zero]
  right_inv p := by rw [← S.axial_add]; simp [S.axial_zero]
  continuous_toFun := (S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)).continuous
  continuous_invFun := (S.axial_smooth.comp ((contMDiff_const (c := (-θ₁, -θ₂))).prodMk contMDiff_id)).continuous

theorem axialFlow_mem_frontier_exterior (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ frontier S.exterior) : S.axialFlow θ₁ θ₂ p ∈ frontier S.exterior := by
  let h := axialFlow_homeomorph S θ₁ θ₂
  have himg : h '' S.exterior = S.exterior := by
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩; exact axialFlow_mem_exterior S θ₁ θ₂ hr
    · intro hq
      exact ⟨h.symm q, axialFlow_mem_exterior S (-θ₁) (-θ₂) hq, h.apply_symm_apply q⟩
  have hfr : h '' frontier S.exterior = frontier (h '' S.exterior) :=
    h.image_frontier S.exterior
  rw [himg] at hfr
  rw [← hfr]
  exact ⟨p, hp, rfl⟩

theorem axialFlow_mem_horizonEmb_range (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) :
    ∃ q' : S.H, S.axialFlow θ₁ θ₂ (S.horizonEmb q) = S.horizonEmb q' := by
  have hmem : S.horizonEmb q ∈ S.slice ∩ frontier S.exterior := by
    change S.horizonEmb q ∈ S.slice ∩ frontier (exteriorOf S.timeOrient S.endChart S.R_end)
    rw [← S.horizonEmb_range]; exact ⟨q, rfl⟩
  have hmem' : S.axialFlow θ₁ θ₂ (S.horizonEmb q) ∈ S.slice ∩ frontier (exteriorOf S.timeOrient S.endChart S.R_end) :=
    ⟨S.slice_axial θ₁ θ₂ _ hmem.1, axialFlow_mem_frontier_exterior S θ₁ θ₂ hmem.2⟩
  rw [← S.horizonEmb_range] at hmem'
  obtain ⟨q', hq'⟩ := hmem'
  exact ⟨q', hq'.symm⟩

/-- On the future event horizon `S.futureHorizon`, the Killing horizon generator
`K_H = T + Ω₁ Φ₁ + Ω₂ Φ₂` is orthogonal to `(T, Φ₁, Φ₂)`, so `![1, Ω₁, Ω₂]` lies in
`ker (S.killingGram p)` and `yM S p = 0`. -/
theorem killingGram_horizon_kernel (S : SmoothVacuumBlackHoleExterior) (x : HorizonCylinder S.H) :
    S.killingGram (S.horizon.map x) *ᵥ ![1, S.Ω₁, S.Ω₂] = 0 := by
  rcases x with ⟨t₀, q₀⟩
  let x : HorizonCylinder S.H := (t₀, q₀)
  let p := S.horizon.map x
  let _ : ChartedSpace (ℝ × Vec3) (ℝ × S.H) := prodChartedSpace ℝ ℝ Vec3 S.H
  have hT_tan : S.T p ∈ S.horizon.tangent x := by
    refine ⟨(1, 0), ?_⟩
    -- Derivative along `s ↦ S.horizon.map (t₀ + s, q₀) = S.stationFlow s p`
    have hcurve : (fun s : ℝ => S.horizon.map (t₀ + s, q₀)) = fun s => S.stationFlow s p := by
      funext s
      dsimp only [p, x]
      rw [S.horizon_map_eq, S.horizon_map_eq, ← S.station_add, add_comm]
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => S.horizon.map (t₀ + s, q₀)) 0 (1 : ℝ) =
        S.T p := by
      rw [hcurve]; exact (S.T_gen p).symm
    have hpath : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞ (fun s : ℝ => ((t₀ + s, q₀) : HorizonCylinder S.H)) 0 := by
      have hpr : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) ∞
          (fun s : ℝ => ((t₀ + s, q₀) : HorizonCylinder S.H)) 0 :=
        (contMDiffAt_const.add contMDiffAt_id).prodMk contMDiffAt_const
      rw [modelWithCornersSelf_prod]
      exact hpr
    have hcomp := mfderiv_comp (0 : ℝ)
      (by simpa [x] using (S.horizon.embedded.contMDiff x).mdifferentiableAt (by simp))
      (hpath.mdifferentiableAt (by simp))
    have hpath_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun s : ℝ => ((t₀ + s, q₀) : HorizonCylinder S.H)) (0 : ℝ)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = ((1 : ℝ), (0 : Vec3)) := by
      have hpr_d : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (fun s : ℝ => ((t₀ + s, q₀) : HorizonCylinder S.H)) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t₀ + s) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)),
           mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun _ : ℝ => q₀) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) := by
        have h := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3))
          (f := fun s : ℝ => t₀ + s) (g := fun _ : ℝ => q₀) (x := (0 : ℝ))
          (((hasDerivAt_id' (0 : ℝ)).const_add t₀).differentiableAt.mdifferentiableAt)
          mdifferentiableAt_const
        exact DFunLike.congr_fun h ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      have hadd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t₀ + s) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (1 : ℝ) := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun s : ℝ => t₀ + s) (0 : ℝ) (1 : ℝ) = 1
        rw [((hasDerivAt_id' (0 : ℝ)).const_add t₀).hasFDerivAt.fderiv]; simp
      have hconst : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun _ : ℝ => q₀) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (0 : Vec3) := by
        rw [mfderiv_const]; rfl
      rw [hadd, hconst] at hpr_d
      rw [modelWithCornersSelf_prod]
      exact hpr_d
    have hval := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => S.horizon.map ((t₀ + s, q₀) : HorizonCylinder S.H)) (0 : ℝ)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map ((t₀ + 0, q₀) : HorizonCylinder S.H)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun s : ℝ => ((t₀ + s, q₀) : HorizonCylinder S.H)) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at hval
    rw [hpath_d] at hval
    have hstep : ∀ (t' : ℝ), t' = t₀ →
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map ((t', q₀) : HorizonCylinder S.H) ((1 : ℝ), (0 : Vec3)) =
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map x ((1 : ℝ), (0 : Vec3)) := by
      rintro _ rfl; rfl
    exact ((hstep (t₀ + 0) (add_zero t₀)).symm.trans hval.symm).trans h1
  have haxial_tan : ∀ (a₁ a₂ : ℝ),
      a₁ • S.Φ₁ p + a₂ • S.Φ₂ p ∈ S.horizon.tangent x := by
    intro a₁ a₂
    -- The axial flow preserves `Set.range S.horizon.map`, so the smooth curve
    -- `θ ↦ S.axialFlow (a₁ * θ) (a₂ * θ) p` lifts smoothly through the embedding `S.horizon.map`!
    have hcurve_range : ∀ θ : ℝ, S.axialFlow (a₁ * θ) (a₂ * θ) p ∈ Set.range S.horizon.map := by
      intro θ
      obtain ⟨q', hq'⟩ := axialFlow_mem_horizonEmb_range S (a₁ * θ) (a₂ * θ) q₀
      refine ⟨(t₀, q'), ?_⟩
      dsimp only [p, x]
      rw [S.horizon_map_eq, S.horizon_map_eq, ← hq', S.flow_comm]
    -- Lift the curve through the smooth embedding `S.horizon.embedded`
    let γ : ℝ → S.M := fun θ => S.axialFlow (a₁ * θ) (a₂ * θ) p
    have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ :=
      S.axial_smooth.comp ((((contDiff_const.mul contDiff_id).contMDiff).prodMk
        ((contDiff_const.mul contDiff_id).contMDiff)).prodMk contMDiff_const)
    let lift : ℝ → HorizonCylinder S.H := fun θ =>
      Classical.choose (hcurve_range θ)
    have hlift_spec : ∀ θ, S.horizon.map (lift θ) = γ θ :=
      fun θ => Classical.choose_spec (hcurve_range θ)
    have hlift0 : lift 0 = x := by
      apply S.horizon.embedded.isEmbedding.injective
      rw [hlift_spec 0]
      simp [γ, S.axial_zero, p]
    have hlift_cont : Continuous lift := by
      refine S.horizon.embedded.isEmbedding.continuous_iff.mpr ?_
      have hcomp_eq : S.horizon.map ∘ lift = γ := funext hlift_spec
      rw [hcomp_eq]; exact hγ_sm.continuous
    have hlift_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞ lift (0 : ℝ) := by
      have himm := S.horizon.embedded.isImmersion.isImmersionAt x
      have heq := himm.writtenInCharts
      have hev_eq : lift =ᶠ[𝓝 (0 : ℝ)]
          fun θ => himm.domChart.symm (himm.equiv.symm (himm.codChart (γ θ))).1 := by
        have hmem_dom : lift ⁻¹' himm.domChart.source ∈ 𝓝 (0 : ℝ) :=
          hlift_cont.continuousAt.preimage_mem_nhds
            (himm.domChart.open_source.mem_nhds (by rw [hlift0]; exact himm.mem_domChart_source))
        filter_upwards [hmem_dom] with θ hθ
        have htgt : himm.domChart (lift θ) ∈ (himm.domChart.extend 𝓘(ℝ, ℝ × Vec3)).target := by
          simpa [OpenPartialHomeomorph.extend_target] using himm.domChart.map_source hθ
        have h1 : himm.codChart (γ θ) = himm.equiv (himm.domChart (lift θ), (0 : himm.complement)) := by
          have h := heq htgt
          simpa [Function.comp_def, OpenPartialHomeomorph.extend_coe,
            OpenPartialHomeomorph.extend_coe_symm, himm.domChart.left_inv hθ, hlift_spec θ] using h
        rw [h1, himm.equiv.symm_apply_apply]
        exact (himm.domChart.left_inv hθ).symm
      have hdom_symm : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ∞ himm.domChart.symm (himm.domChart x) :=
        (contMDiffOn_symm_of_mem_maximalAtlas himm.domChart_mem_maximalAtlas).contMDiffAt
          (himm.domChart.open_target.mem_nhds (himm.domChart.map_source himm.mem_domChart_source))
      have hcod : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ himm.codChart (γ 0) := by
        have hγ0 : γ 0 = S.horizon.map x := by simp [γ, S.axial_zero, p]
        rw [hγ0]
        exact contMDiffAt_of_mem_maximalAtlas himm.codChart_mem_maximalAtlas himm.mem_codChart_source
      have hproj : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × Vec3) ∞ (fun w : Coord5 => (himm.equiv.symm w).1) :=
        ((ContinuousLinearMap.fst ℝ (ℝ × Vec3) himm.complement).comp
          himm.equiv.symm.toContinuousLinearMap).contDiff.contMDiff
      have hval0 : (himm.equiv.symm (himm.codChart (γ 0))).1 = himm.domChart x := by
        have htgt : himm.domChart x ∈ (himm.domChart.extend 𝓘(ℝ, ℝ × Vec3)).target := by
          simpa [OpenPartialHomeomorph.extend_target] using himm.domChart.map_source himm.mem_domChart_source
        have h := heq htgt
        have hγ0 : γ 0 = S.horizon.map x := by simp [γ, S.axial_zero, p]
        rw [hγ0]
        have h1 : himm.codChart (S.horizon.map x) =
            himm.equiv (himm.domChart x, (0 : himm.complement)) := by
          simpa [Function.comp_def, OpenPartialHomeomorph.extend_coe,
            OpenPartialHomeomorph.extend_coe_symm, himm.domChart.left_inv himm.mem_domChart_source] using h
        rw [h1, himm.equiv.symm_apply_apply]
      have hcomp_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞
          (fun θ => himm.domChart.symm (himm.equiv.symm (himm.codChart (γ θ))).1) (0 : ℝ) := by
        have hinner : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞
            (fun θ => (himm.equiv.symm (himm.codChart (γ θ))).1) (0 : ℝ) :=
          (hproj _).comp (0 : ℝ) (hcod.comp (0 : ℝ) (hγ_sm (0 : ℝ)))
        rw [← hval0] at hdom_symm
        exact hdom_symm.comp (0 : ℝ) hinner
      exact hcomp_sm.congr_of_eventuallyEq hev_eq
    refine ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) lift (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)), ?_⟩
    have hcomp := mfderiv_comp (0 : ℝ)
      ((S.horizon.embedded.contMDiff (lift 0)).mdifferentiableAt (by simp))
      (hlift_sm.mdifferentiableAt (by simp))
    have hval := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    have hγ_eq : S.horizon.map ∘ lift = γ := funext hlift_spec
    rw [hγ_eq, hlift0] at hval
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map x
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) lift (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at hval
    change mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map x
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) lift (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) =
      a₁ • S.Φ₁ p + a₂ • S.Φ₂ p
    rw [← hval]
    -- Compute `mfderiv γ 0 1 = a₁ • S.Φ₁ p + a₂ • S.Φ₂ p`
    let g2 : ℝ × ℝ → S.M := fun u => S.axialFlow u.1 u.2 p
    have hg2_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) g2 (0, 0) :=
      ((S.axial_smooth.comp (contMDiff_id.prodMk contMDiff_const)) (0, 0)).mdifferentiableAt (by simp)
    have hpair_diff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun θ : ℝ => (a₁ * θ, a₂ * θ)) (0 : ℝ) :=
      ((((contDiffAt_const (c := a₁) (x := (0 : ℝ))).mul
          (contDiffAt_id (𝕜 := ℝ) (x := (0 : ℝ)))).contMDiffAt (n := ∞)).prodMk
        (((contDiffAt_const (c := a₂) (x := (0 : ℝ))).mul
          (contDiffAt_id (𝕜 := ℝ) (x := (0 : ℝ)))).contMDiffAt (n := ∞))).mdifferentiableAt (by simp)
    have hpair_d : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun θ : ℝ => (a₁ * θ, a₂ * θ)) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (a₁, a₂) := by
      have hm1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => a₁ * θ) (0 : ℝ) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_mul a₁).differentiableAt.mdifferentiableAt
      have hm2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => a₂ * θ) (0 : ℝ) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_mul a₂).differentiableAt.mdifferentiableAt
      have hpr := DFunLike.congr_fun
        (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) hm1 hm2)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => a₁ * θ) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = a₁ := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun θ : ℝ => a₁ * θ) (0 : ℝ) (1 : ℝ) = a₁
        rw [((hasDerivAt_id' (0 : ℝ)).const_mul a₁).hasFDerivAt.fderiv]; simp
      have hd2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => a₂ * θ) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = a₂ := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun θ : ℝ => a₂ * θ) (0 : ℝ) (1 : ℝ) = a₂
        rw [((hasDerivAt_id' (0 : ℝ)).const_mul a₂).hasFDerivAt.fderiv]; simp
      exact hpr.trans (Prod.ext hd1 hd2)
    have hcomp2 := mfderiv_comp (0 : ℝ) (by simpa using hg2_diff) hpair_diff
    have hval2 := DFunLike.congr_fun hcomp2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) g2 (a₁ * 0, a₂ * 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun θ : ℝ => (a₁ * θ, a₂ * θ)) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at hval2
    rw [hpair_d] at hval2
    have hstep2 : ∀ (q : ℝ × ℝ), q = (0, 0) →
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) g2 q (a₁, a₂) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) g2 (0, 0) (a₁, a₂) := by
      intro q hq; subst hq; rfl
    rw [hval2, hstep2 (a₁ * 0, a₂ * 0) (by simp)]
    have hsplit : ((a₁, a₂) : ℝ × ℝ) = a₁ • ((1 : ℝ), (0 : ℝ)) + a₂ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul]
    have he1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) g2 (0, 0) (1, 0) = S.Φ₁ p := by
      rw [S.Φ₁_gen p]
      have hinl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun θ : ℝ => (θ, (0 : ℝ))) (0 : ℝ) :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have hc := mfderiv_comp (0 : ℝ) (f := fun θ : ℝ => (θ, (0 : ℝ))) (g := g2) hg2_diff hinl
      have hinl_d : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun θ : ℝ => (θ, (0 : ℝ))) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (1, 0) := by
        have hpr := DFunLike.congr_fun
          (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
            (f := fun θ : ℝ => θ) (g := fun _ : ℝ => (0 : ℝ)) (x := (0 : ℝ))
            mdifferentiableAt_id mdifferentiableAt_const)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
        have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => θ) (0 : ℝ)
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (1 : ℝ) := by
          change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (1 : ℝ)
          rw [mfderiv_id]; rfl
        have hd2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) (0 : ℝ)
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (0 : ℝ) := by
          rw [mfderiv_const]; rfl
        exact hpr.trans (Prod.ext hd1 hd2)
      have hval3 := DFunLike.congr_fun hc ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow θ 0 p) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) g2 (0, 0)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun θ : ℝ => (θ, (0 : ℝ))) (0 : ℝ)
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at hval3
      rw [hinl_d] at hval3
      exact hval3.symm
    have he2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) g2 (0, 0) (0, 1) = S.Φ₂ p := by
      rw [S.Φ₂_gen p]
      have hinr : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun θ : ℝ => ((0 : ℝ), θ)) (0 : ℝ) :=
        mdifferentiableAt_const.prodMk mdifferentiableAt_id
      have hc := mfderiv_comp (0 : ℝ) (f := fun θ : ℝ => ((0 : ℝ), θ)) (g := g2) hg2_diff hinr
      have hinr_d : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun θ : ℝ => ((0 : ℝ), θ)) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (0, 1) := by
        have hpr := DFunLike.congr_fun
          (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
            (f := fun _ : ℝ => (0 : ℝ)) (g := fun θ : ℝ => θ) (x := (0 : ℝ))
            mdifferentiableAt_const mdifferentiableAt_id)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
        have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) (0 : ℝ)
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (0 : ℝ) := by
          rw [mfderiv_const]; rfl
        have hd2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => θ) (0 : ℝ)
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (1 : ℝ) := by
          change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (1 : ℝ)
          rw [mfderiv_id]; rfl
        exact hpr.trans (Prod.ext hd1 hd2)
      have hval3 := DFunLike.congr_fun hc ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow 0 θ p) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) g2 (0, 0)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun θ : ℝ => ((0 : ℝ), θ)) (0 : ℝ)
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at hval3
      rw [hinr_d] at hval3
      exact hval3.symm
    rw [he1, he2]
  have hΦ₁_tan : S.Φ₁ p ∈ S.horizon.tangent x := by
    simpa using haxial_tan 1 0
  have hΦ₂_tan : S.Φ₂ p ∈ S.horizon.tangent x := by
    simpa using haxial_tan 0 1
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, killingGram_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply]
  have hlin : S.g.form p (killingVec S i p) (S.horizon.generator p) =
      S.g.form p (killingVec S i p) (S.T p) * 1 +
      S.g.form p (killingVec S i p) (S.Φ₁ p) * S.Ω₁ +
      S.g.form p (killingVec S i p) (S.Φ₂ p) * S.Ω₂ := by
    rw [S.horizon_generator_eq p]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have horth : S.g.form p (S.horizon.generator p) (killingVec S i p) = 0 := by
    refine (S.horizon.tangent_iff_normal x (killingVec S i p)).mp ?_
    fin_cases i
    · exact hT_tan
    · exact hΦ₁_tan
    · exact hΦ₂_tan
  rw [S.g.symmetric] at horth
  change S.g.form p (killingVec S i p) (S.T p) * 1 +
      S.g.form p (killingVec S i p) (S.Φ₁ p) * S.Ω₁ +
      S.g.form p (killingVec S i p) (S.Φ₂ p) * S.Ω₂ = 0
  linarith

theorem yM_eq_zero_on_futureHorizon (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ S.futureHorizon) : yM S p = 0 := by
  change p ∈ futureHorizonOf S.timeOrient S.endChart S.R_end at hp
  rw [← S.horizon_range] at hp
  obtain ⟨x, rfl⟩ := hp
  have hker := killingGram_horizon_kernel S x
  have hv_ne : (![1, S.Ω₁, S.Ω₂] : Fin 3 → ℝ) ≠ 0 := by
    intro h0; have := congrFun h0 0; norm_num at this
  have hdet0 : (S.killingGram (S.horizon.map x)).det = 0 := by
    by_contra hne
    have h1 := congrArg ((S.killingGram (S.horizon.map x))⁻¹ *ᵥ ·) hker
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hv_ne h1
  simp [yM, hdet0]

/-! ## 3. Local Inverse Function Theorem on Smooth 5-Manifolds -/

/-- Any smooth map `F : Coord5 → M` with bijective differential at `x₀ ∈ U` admits an
`OpenPartialHomeomorph M Coord5` in the maximal smooth atlas of `M` whose inverse equals `F`
on an open neighborhood of `x₀`. -/
theorem exists_chart_of_local_diffeo {M : Type*} [TopologicalSpace M] [ChartedSpace Coord5 M]
    [IsManifold 𝓘(ℝ, Coord5) ∞ M]
    {U : Set Coord5} (hU : IsOpen U) {F : Coord5 → M}
    (hF : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F U)
    {x₀ : Coord5} (hx₀ : x₀ ∈ U)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x₀)) :
    ∃ c : OpenPartialHomeomorph M Coord5,
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ M ∧
      F x₀ ∈ c.source ∧ x₀ ∈ c.target ∧ c.target ⊆ U ∧
      ∀ x ∈ c.target, c.symm x = F x := by
  let e := chartAt Coord5 (F x₀)
  have he_atlas : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (F x₀)
  have hFx₀ : F x₀ ∈ e.source := mem_chart_source Coord5 (F x₀)
  have hF_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F x₀ :=
    hF.contMDiffAt (hU.mem_nhds hx₀)
  let V : Set Coord5 := U ∩ F ⁻¹' e.source
  have hV_open : IsOpen V := hF.continuousOn.isOpen_inter_preimage hU e.open_source
  have hx₀V : x₀ ∈ V := ⟨hx₀, hFx₀⟩
  let g : Coord5 → Coord5 := e ∘ F
  have hg_at : ContDiffAt ℝ ∞ g x₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ g x₀ :=
      (contMDiffAt_of_mem_maximalAtlas he_atlas hFx₀).comp x₀ hF_at
    rwa [contMDiffAt_iff_contDiffAt] at h1
  have hg_deriv : ∀ v : Coord5, fderiv ℝ g x₀ v =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x₀)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x₀ v) := by
    intro v
    have hc := mfderiv_comp x₀
      ((contMDiffAt_of_mem_maximalAtlas he_atlas hFx₀).mdifferentiableAt (by simp))
      (hF_at.mdifferentiableAt (by simp))
    have hval := DFunLike.congr_fun hc v
    rw [mfderiv_eq_fderiv] at hval
    exact hval
  have hg_bij : Function.Bijective (fderiv ℝ g x₀) := by
    have hfun : (fderiv ℝ g x₀ : Coord5 → Coord5) =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x₀)) ∘
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x₀) := funext hg_deriv
    rw [hfun]
    obtain ⟨C, hC⟩ := AtlasConnection.mvfderiv_chart_isInvertible e he_atlas hFx₀
    have he_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x₀)) := by
      have : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x₀) : Coord5 → Coord5) = (C : Coord5 → Coord5) := by
        ext v; exact (DFunLike.congr_fun hC v).symm
      rw [this]; exact C.bijective
    exact he_bij.comp hbij
  have hg_on : ContDiffOn ℝ ∞ g V := by
    have h1 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ g V :=
      (contMDiffOn_of_mem_maximalAtlas he_atlas).comp (hF.mono inter_subset_left) inter_subset_right
    exact contMDiffOn_iff_contDiffOn.mp h1
  let J : Coord5 → Matrix (Fin 5) (Fin 5) ℝ := fun x =>
    Matrix.of fun i j => fderiv ℝ g x (Pi.single j 1) i
  have hJ_mulVec : ∀ x v, J x *ᵥ v = fderiv ℝ g x v := by
    intro x v
    ext i
    have hv_sum : v = ∑ j : Fin 5, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv_sum]
    rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, Finset.sum_apply, map_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hJ_det_cont : ContinuousOn (fun x => (J x).det) V := by
    have hfd_cont : ContinuousOn (fderiv ℝ g) V := fun x hx =>
      ((hg_on.contDiffAt (hV_open.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
    have hent : ∀ i j : Fin 5, ContinuousOn (fun x => J x i j) V := by
      intro i j
      exact (continuous_apply i).comp_continuousOn
        ((ContinuousLinearMap.apply ℝ Coord5 (Pi.single j 1)).continuous.comp_continuousOn hfd_cont)
    simp_rw [Matrix.det_apply]
    exact continuousOn_finsetSum _ fun σ _ =>
      (continuousOn_finsetProd _ fun i _ => hent (σ i) i).const_smul (Equiv.Perm.sign σ)
  have hJ_det0 : (J x₀).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rw [hJ_mulVec x₀ v] at hv_mul
    exact hv_ne (hg_bij.1 (by rwa [map_zero]))
  let W_inv : Set Coord5 := V ∩ (fun x => (J x).det) ⁻¹' {0}ᶜ
  have hW_inv_open : IsOpen W_inv :=
    hJ_det_cont.isOpen_inter_preimage hV_open isOpen_compl_singleton
  have hx₀_W_inv : x₀ ∈ W_inv := ⟨hx₀V, hJ_det0⟩
  let L : Coord5 ≃L[ℝ] Coord5 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ g x₀)
      (LinearMap.ker_eq_bot.mpr hg_bij.1) (LinearMap.range_eq_top.mpr hg_bij.2)
  have hhas : HasFDerivAt g (L : Coord5 →L[ℝ] Coord5) x₀ :=
    (hg_at.differentiableAt (by simp)).hasFDerivAt
  let ψ₀ := hg_at.toOpenPartialHomeomorph g hhas (by simp)
  have hx₀ψ₀ : x₀ ∈ ψ₀.source := hg_at.mem_toOpenPartialHomeomorph_source hhas (by simp)
  let W : Set Coord5 := ψ₀.source ∩ W_inv
  have hW_open : IsOpen W := ψ₀.open_source.inter hW_inv_open
  let ψW : OpenPartialHomeomorph Coord5 Coord5 := ψ₀.restrOpen W hW_open
  have hx₀ψW : x₀ ∈ ψW.source := ⟨hx₀ψ₀, hx₀ψ₀, hx₀_W_inv⟩
  have hψW_sub : ψW.target ⊆ e.target := by
    intro y hy
    have hmem : ψW.symm y ∈ ψW.source := ψW.map_target hy
    have hVmem : ψW.symm y ∈ V := hmem.2.2.1
    have heq : ψW (ψW.symm y) = y := ψW.right_inv hy
    change e (F (ψW.symm y)) = y at heq
    rw [← heq]
    exact e.map_source hVmem.2
  let c : OpenPartialHomeomorph M Coord5 := e.trans ψW.symm
  have hc_source : F x₀ ∈ c.source := by
    refine ⟨hFx₀, ?_⟩
    change e (F x₀) ∈ ψW.target
    have : ψW x₀ = e (F x₀) := rfl
    rw [← this]
    exact ψW.map_source hx₀ψW
  have hc_target : x₀ ∈ c.target := ⟨hx₀ψW, hψW_sub (ψW.map_source hx₀ψW)⟩
  have hc_target_sub : c.target ⊆ U := fun _ hx => hx.1.2.2.1.1
  have hc_symm : ∀ x ∈ c.target, c.symm x = F x := by
    intro x hx
    change e.symm (e (F x)) = F x
    exact e.left_inv hx.1.2.2.1.2
  have hc_symm_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c.symm c.target :=
    (hF.mono hc_target_sub).congr hc_symm
  have hc_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c c.source := by
    have hψW_symm_sm : ContDiffOn ℝ ∞ ψW.symm ψW.target := by
      intro y hy
      let x := ψW.symm y
      have hx_src : x ∈ ψW.source := ψW.map_target hy
      have hx_W : x ∈ W_inv := hx_src.2.2
      have hgx : g x = y := ψW.right_inv hy
      have hg_x : ContDiffAt ℝ ∞ g x := hg_on.contDiffAt (hV_open.mem_nhds hx_W.1)
      have hker_x : LinearMap.ker (fderiv ℝ g x).toLinearMap = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro v hv
        have hmul : J x *ᵥ v = 0 := by rw [hJ_mulVec]; exact hv
        have h1 := congrArg ((J x)⁻¹ *ᵥ ·) hmul
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx_W.2),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have hbij_x : Function.Bijective (fderiv ℝ g x) :=
        ⟨LinearMap.ker_eq_bot.mp hker_x,
         LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker_x)⟩
      let L_x : Coord5 ≃L[ℝ] Coord5 :=
        ContinuousLinearEquiv.ofBijective (fderiv ℝ g x)
          hker_x (LinearMap.range_eq_top.mpr hbij_x.2)
      have hhas_x : HasFDerivAt g (L_x : Coord5 →L[ℝ] Coord5) x :=
        (hg_x.differentiableAt (by simp)).hasFDerivAt
      let ψ_x := hg_x.toOpenPartialHomeomorph g hhas_x (by simp)
      have hinv_x : ContDiffAt ℝ ∞ ψ_x.symm (g x) := hg_x.to_localInverse hhas_x (by simp)
      have hx_ψx : x ∈ ψ_x.source := hg_x.mem_toOpenPartialHomeomorph_source hhas_x (by simp)
      have hgx_tgt : g x ∈ ψ_x.target := ψ_x.map_source hx_ψx
      have hsym_gx : ψ_x.symm (g x) = x := ψ_x.left_inv hx_ψx
      have hev_inv : ψW.symm =ᶠ[𝓝 y] ψ_x.symm := by
        rw [← hgx]
        have hpre : ψ_x.symm ⁻¹' ψW.source ∈ 𝓝 (g x) :=
          (ψ_x.continuousOn_symm.continuousAt (ψ_x.open_target.mem_nhds hgx_tgt)).preimage_mem_nhds
            (ψW.open_source.mem_nhds (by rwa [hsym_gx]))
        filter_upwards [ψ_x.open_target.mem_nhds hgx_tgt, hpre] with y' hy'_t hy'_src
        have hgy' : ψW (ψ_x.symm y') = y' := ψ_x.right_inv hy'_t
        calc ψW.symm y' = ψW.symm (ψW (ψ_x.symm y')) := by rw [hgy']
          _ = ψ_x.symm y' := ψW.left_inv hy'_src
      rw [hgx] at hinv_x
      exact (hinv_x.congr_of_eventuallyEq hev_inv).contDiffWithinAt
    have h1 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ ψW.symm ψW.target :=
      contMDiffOn_iff_contDiffOn.mpr hψW_symm_sm
    have h2 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ e c.source :=
      (contMDiffOn_of_mem_maximalAtlas he_atlas).mono (fun _ hp => hp.1)
    exact h1.comp h2 (fun _ hp => hp.2)
  have hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c hc_sm hc_symm_sm
  exact ⟨c, hc_atlas, hc_source, hc_target, hc_target_sub, hc_symm⟩

theorem isOpen_regularExterior (S : SmoothVacuumBlackHoleExterior) :
    IsOpen (regularExterior S) := by
  have hdet_cont : Continuous (fun p : S.M => (S.killingGram p).det) := by
    simp_rw [Matrix.det_fin_three]
    have hc := fun i j => (killingGram_smooth S i j).continuous
    fun_prop
  have heq : regularExterior S = S.exterior ∩ (fun p : S.M => (S.killingGram p).det) ⁻¹' Set.Iio 0 := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
    constructor
    · intro hp; exact ⟨hp.1, killingGram_det_neg_of_regular S hp⟩
    · rintro ⟨hp_ext, hdet⟩
      refine ⟨hp_ext, ?_⟩
      by_contra hnot
      have hy0 := yM_zero_of_not_regular S hnot
      have hypos : 0 < yM S p := mul_pos (by norm_num) (Real.sqrt_pos.mpr (neg_pos.mpr hdet))
      linarith
  rw [heq]
  exact (isOpen_exterior S).inter (isOpen_Iio.preimage hdet_cont)

/-! ## 4. Smoothness and Derivatives of `circularChartMap` -/

theorem circularChartMap_smooth (S : SmoothVacuumBlackHoleExterior) {U : Set Plane}
    {sec : Plane → S.M} (hsec : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ sec U) :
    ContMDiffOn 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) ∞ (circularChartMap S sec)
      (WeylMap.liftPlane ⁻¹' U) := by
  have hsec_comp : ContMDiffOn 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) ∞ (fun v => sec (WeylMap.liftPlane v))
      (WeylMap.liftPlane ⁻¹' U) :=
    hsec.comp (WeylMap.liftPlane.contDiff.contMDiff.contMDiffOn) (fun _ hv => hv)
  have hproj : ∀ s : Slot, ContMDiff 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Slot → ℝ => v s) :=
    fun s => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) s).contDiff.contMDiff
  have hax : ContMDiffOn 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) ∞
      (fun v => S.axialFlow (v (.inr 1)) (v (.inr 2)) (sec (WeylMap.liftPlane v)))
      (WeylMap.liftPlane ⁻¹' U) :=
    S.axial_smooth.comp_contMDiffOn
      ((((hproj (.inr 1)).contMDiffOn.prodMk (hproj (.inr 2)).contMDiffOn)).prodMk hsec_comp)
  exact S.station_smooth.comp_contMDiffOn ((hproj (.inr 0)).contMDiffOn.prodMk hax)

theorem circularChartMap_deriv_inr (S : SmoothVacuumBlackHoleExterior) {U : Set Plane}
    (hU : IsOpen U) {sec : Plane → S.M}
    (hsec : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ sec U)
    {v : Slot → ℝ} (hv : WeylMap.liftPlane v ∈ U) (k : Fin 3) :
    mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S sec) v (Pi.single (.inr k) 1) =
      killingVec S k (circularChartMap S sec v) := by
  have hsm := circularChartMap_smooth S hsec
  have hopen : IsOpen (WeylMap.liftPlane ⁻¹' U) := hU.preimage WeylMap.liftPlane.continuous
  have hdiff : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S sec) v :=
    (hsm.contMDiffAt (hopen.mem_nhds hv)).mdifferentiableAt (by simp)
  have hline : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Slot → ℝ)
      (fun s : ℝ => v + s • Pi.single (Sum.inr k) (1 : ℝ)) (0 : ℝ) :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single (Sum.inr k) (1 : ℝ))).const_add v).differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp (0 : ℝ) (by simpa using hdiff) hline
  have hline_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Slot → ℝ)
      (fun s : ℝ => v + s • Pi.single (Sum.inr k) (1 : ℝ)) (0 : ℝ)
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = Pi.single (Sum.inr k) 1 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun s : ℝ => v + s • Pi.single (Sum.inr k) (1 : ℝ)) (0 : ℝ) (1 : ℝ) =
      Pi.single (Sum.inr k) 1
    have h1 := (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single (Sum.inr k) (1 : ℝ))).const_add v).hasFDerivAt
    rw [h1.fderiv]; simp
  have hv0 : v + (0 : ℝ) • Pi.single (Sum.inr k) (1 : ℝ) = v := by simp
  have hstep : ∀ (w : Slot → ℝ), w = v →
      mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S sec) w (Pi.single (Sum.inr k) 1) =
      mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S sec) v (Pi.single (Sum.inr k) 1) := by
    rintro _ rfl; rfl
  have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
      (fun s : ℝ => circularChartMap S sec (v + s • Pi.single (Sum.inr k) (1 : ℝ))) (0 : ℝ)
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S sec) v (Pi.single (Sum.inr k) 1) := by
    have h := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (fun s : ℝ => circularChartMap S sec (v + s • Pi.single (Sum.inr k) (1 : ℝ))) (0 : ℝ)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S sec) (v + (0 : ℝ) • Pi.single (Sum.inr k) (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Slot → ℝ) (fun s : ℝ => v + s • Pi.single (Sum.inr k) (1 : ℝ)) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at h
    rw [hline_d] at h
    exact h.trans (hstep _ hv0)
  rw [← hval]
  fin_cases k
  · dsimp only [killingVec]
    rw [S.T_gen (circularChartMap S sec v)]
    have hfun : (fun s : ℝ => circularChartMap S sec (v + s • Pi.single (Sum.inr (0 : Fin 3)) (1 : ℝ))) =
        (fun s : ℝ => S.stationFlow s (circularChartMap S sec v)) := by
      funext s
      unfold circularChartMap
      simp [S.station_add, add_comm]
    exact congrArg (fun f : ℝ → S.M =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) hfun
  · dsimp only [killingVec]
    rw [S.Φ₁_gen (circularChartMap S sec v)]
    have hfun : (fun s : ℝ => circularChartMap S sec (v + s • Pi.single (Sum.inr (1 : Fin 3)) (1 : ℝ))) =
        (fun s : ℝ => S.axialFlow s 0 (circularChartMap S sec v)) := by
      funext s
      unfold circularChartMap
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, S.flow_comm]
      rw [← S.axial_add]
      simp [add_comm]
    exact congrArg (fun f : ℝ → S.M =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) hfun
  · dsimp only [killingVec]
    rw [S.Φ₂_gen (circularChartMap S sec v)]
    have hfun : (fun s : ℝ => circularChartMap S sec (v + s • Pi.single (Sum.inr (2 : Fin 3)) (1 : ℝ))) =
        (fun s : ℝ => S.axialFlow 0 s (circularChartMap S sec v)) := by
      funext s
      unfold circularChartMap
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, S.flow_comm]
      rw [← S.axial_add]
      simp [add_comm]
    exact congrArg (fun f : ℝ → S.M =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) hfun

/-! ## 5. Intrinsic `S.vacuum` → Coordinate `Ric = 0` → `Δ_q y = 0` -/

/-- Canonical basis of `Coord5` indexed by `Slot = Fin 2 ⊕ Fin 3` via `slotToCoord5`. -/
def slotBasis5 : Module.Basis Slot ℝ Coord5 :=
  (Pi.basisFun ℝ Slot).map slotToCoord5.toLinearEquiv

theorem slotBasis5_apply (s : Slot) : slotBasis5 s = slotToCoord5 (Pi.single s 1) := by
  simp [slotBasis5, Pi.basisFun_apply]

theorem slotBasis5_repr (x : Coord5) (s : Slot) :
    slotBasis5.repr x s = slotToCoord5.symm x s := by
  simp [slotBasis5]

theorem fderiv_slotBasis5 {f : Coord5 → ℝ} {x : Coord5} (hf : DifferentiableAt ℝ f x) (s : Slot) :
    fderiv ℝ f x (slotBasis5 s) =
      Coordinate.partialAlong WeylMap.slotBasis s (f ∘ slotToCoord5) (slotToCoord5.symm x) := by
  rw [slotBasis5_apply]
  unfold Coordinate.partialAlong WeylMap.slotBasis
  have hf' : DifferentiableAt ℝ f (slotToCoord5 (slotToCoord5.symm x)) := by
    rwa [slotToCoord5.apply_symm_apply]
  have hcomp := (hf'.hasFDerivAt.comp (slotToCoord5.symm x) slotToCoord5.hasFDerivAt).fderiv
  have heq : slotToCoord5 (slotToCoord5.symm x) = x := slotToCoord5.apply_symm_apply x
  rw [heq] at hcomp
  rw [hcomp, ContinuousLinearMap.comp_apply]
  rfl

theorem lc_metric_pullback_v (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc : LocalCircularChart S c1.B_reg c1.proj) {v : Slot → ℝ}
    (hv : WeylMap.liftPlane v ∈ lc.chart.target) (a b : Slot) :
    S.g.form (circularChartMap S lc.sec v)
      (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v (Pi.single a 1))
      (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v (Pi.single b 1)) =
      WeylMap.blockMetric lc.q (fun w => S.killingGram (lc.sec w)) (WeylMap.liftPlane v) a b := by
  have hv_eq : (fun s => match s with
      | .inl 0 => (WeylMap.liftPlane v).1 | .inl 1 => (WeylMap.liftPlane v).2
      | .inr 0 => v (.inr 0) | .inr 1 => v (.inr 1) | .inr 2 => v (.inr 2)) = v := by
    funext s; rcases s with u | u <;> fin_cases u <;> rfl
  have hpb := lc.metric_pullback (WeylMap.liftPlane v) hv (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) a b
  dsimp only at hpb
  have hstep : ∀ (w : Slot → ℝ), w = v →
      S.g.form (circularChartMap S lc.sec w)
        (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) w (Pi.single a 1))
        (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) w (Pi.single b 1)) =
      S.g.form (circularChartMap S lc.sec v)
        (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v (Pi.single a 1))
        (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v (Pi.single b 1)) := by
    rintro _ rfl; rfl
  exact (hstep _ hv_eq).symm.trans hpb

/-- Intrinsic vacuum `S.vacuum` implies coordinate Ricci flatness of the block metric
`WeylMap.blockMetric lc.q (S.killingGram ∘ lc.sec)` on every `LocalCircularChart lc`. -/
theorem localCircularChart_ricci_zero (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc : LocalCircularChart S c1.B_reg c1.proj) {z₀ : Plane} (hz₀ : z₀ ∈ lc.chart.target)
    (i j : Slot) :
    Coordinate.ricci
      (Coordinate.riemann rate
        (Coordinate.christoffel rate (WeylMap.blockMetric lc.q (fun u => S.killingGram (lc.sec u)))))
      z₀ i j = 0 := by
  obtain ⟨D, hmet, htor, hreg, hric_zero⟩ := S.vacuum
  let G : Plane → Mat := fun u => S.killingGram (lc.sec u)
  let M : Plane → Matrix Slot Slot ℝ := WeylMap.blockMetric lc.q G
  let M5 : (Slot → ℝ) → Matrix Slot Slot ℝ := fun v => M (WeylMap.liftPlane v)
  let F : Coord5 → S.M := fun x => circularChartMap S lc.sec (slotToCoord5.symm x)
  let U₅ : Set Coord5 := (WeylMap.liftPlane ∘ slotToCoord5.symm) ⁻¹' lc.chart.target
  have hU₅_open : IsOpen U₅ :=
    lc.chart.open_target.preimage (WeylMap.liftPlane.continuous.comp slotToCoord5.symm.continuous)
  let v₀ : Slot → ℝ := fun s => match s with
    | .inl 0 => z₀.1 | .inl 1 => z₀.2 | .inr 0 => 0 | .inr 1 => 0 | .inr 2 => 0
  let x₀ : Coord5 := slotToCoord5 v₀
  have hv₀_lift : WeylMap.liftPlane v₀ = z₀ := by
    ext <;> rfl
  have hx₀_U₅ : x₀ ∈ U₅ := by
    change WeylMap.liftPlane (slotToCoord5.symm (slotToCoord5 v₀)) ∈ lc.chart.target
    rwa [slotToCoord5.symm_apply_apply, hv₀_lift]
  have hF_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F U₅ :=
    (circularChartMap_smooth S lc.sec_smooth).comp
      slotToCoord5.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  have hF_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x₀) := by
    have hv₀_mem : WeylMap.liftPlane (slotToCoord5.symm x₀) ∈ lc.chart.target := by
      rw [slotToCoord5.symm_apply_apply, hv₀_lift]; exact hz₀
    have hcomp := mfderiv_comp x₀
      (((circularChartMap_smooth S lc.sec_smooth).contMDiffAt
        ((lc.chart.open_target.preimage WeylMap.liftPlane.continuous).mem_nhds
          hv₀_mem)).mdifferentiableAt (by simp))
      (slotToCoord5.symm.contDiff.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
    have hF_eq : F = circularChartMap S lc.sec ∘ slotToCoord5.symm := rfl
    rw [hF_eq, hcomp]
    have h1 : Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5)
        (circularChartMap S lc.sec) (slotToCoord5.symm x₀)) := by
      have hsym : slotToCoord5.symm x₀ = v₀ := slotToCoord5.symm_apply_apply v₀
      rw [hsym]
      exact lc.local_diffeo z₀ hz₀ 0 0 0
    have h2 : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Slot → ℝ) slotToCoord5.symm x₀) := by
      have hfun : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Slot → ℝ) slotToCoord5.symm x₀ : Coord5 → Slot → ℝ) =
          (slotToCoord5.symm : Coord5 → Slot → ℝ) := by
        ext w; rw [mfderiv_eq_fderiv]; exact DFunLike.congr_fun slotToCoord5.symm.fderiv w
      rw [hfun]
      exact slotToCoord5.symm.bijective
    exact h1.comp h2
  obtain ⟨c, hc_atlas, _, hx₀_tgt, hc_sub, hc_symm⟩ :=
    exists_chart_of_local_diffeo hU₅_open hF_sm hx₀_U₅ hF_bij
  -- Basic properties of `M` on `lc.chart.target`
  have hG_sm : ∀ a b, ContDiffOn ℝ ∞ (fun u => G u a b) lc.chart.target :=
    fun a b => killingGram_comp_smooth S lc.sec_smooth a b
  have hG_symm : ∀ u ∈ lc.chart.target, (G u)ᵀ = G u :=
    fun u _ => killingGram_symm S (lc.sec u)
  have hG_det_neg : ∀ u ∈ lc.chart.target, (G u).det < 0 :=
    fun u hu => killingGram_det_neg_of_regular S (lc.sec_mem u hu)
  have hM_symm : ∀ u ∈ lc.chart.target, (M u)ᵀ = M u := by
    intro u hu
    ext a b
    cases a with
    | inl a => cases b with
      | inl b => simpa [M, WeylMap.blockMetric] using (lc.q_pos u hu).symm |> fun h =>
          congrFun (congrFun h a) b
      | inr b => simp [M, WeylMap.blockMetric]
    | inr a => cases b with
      | inl b => simp [M, WeylMap.blockMetric]
      | inr b =>
        simp [M, WeylMap.blockMetric]
        exact congrFun (congrFun (hG_symm u hu) a) b
  have hM_det : ∀ u ∈ lc.chart.target, (M u).det ≠ 0 := by
    intro u hu
    have hdet : (M u).det = (lc.q u).det * (G u).det := by
      simp [M, WeylMap.blockMetric]
    rw [hdet]
    exact mul_ne_zero (lc.q_pos u hu).det_ne_zero (hG_det_neg u hu).ne
  have hM_sm : ∀ a b, ContDiffOn ℝ 2 (fun u => M u a b) lc.chart.target := by
    intro a b
    cases a with
    | inl a => cases b with
      | inl b => exact (lc.q_smooth a b).of_le (by simp)
      | inr b => exact contDiffOn_const
    | inr a => cases b with
      | inl b => exact contDiffOn_const
      | inr b => exact (hG_sm a b).of_le (by simp)
  -- Identify `AtlasChart.metricInChart S.g c x (slotBasis5 a) (slotBasis5 b)` with `M5 (slotToCoord5.symm x) a b`
  have hmet_eq : ∀ x ∈ c.target, ∀ a b : Slot,
      AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c x (slotBasis5 a) (slotBasis5 b) =
        M5 (slotToCoord5.symm x) a b := by
    intro x hx a b
    change S.g.form (c.symm x) (AtlasChart.field c (slotBasis5 a) (c.symm x))
      (AtlasChart.field c (slotBasis5 b) (c.symm x)) = _
    rw [AtlasChart.field_eq_inverse_derivative c hc_atlas hx,
      AtlasChart.field_eq_inverse_derivative c hc_atlas hx]
    have hev : c.symm =ᶠ[𝓝 x] F := by
      filter_upwards [c.open_target.mem_nhds hx] with y hy
      exact hc_symm y hy
    have hmf : ∀ s : Slot, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm x (slotBasis5 s) =
        mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec)
          (slotToCoord5.symm x) (Pi.single s 1) := by
      intro s
      rw [hev.mfderiv_eq, slotBasis5_apply]
      have hcomp := mfderiv_comp x
        (((circularChartMap_smooth S lc.sec_smooth).contMDiffAt
          ((lc.chart.open_target.preimage WeylMap.liftPlane.continuous).mem_nhds
            (hc_sub hx))).mdifferentiableAt (by simp))
        (slotToCoord5.symm.contDiff.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
      have hF_eq : F = circularChartMap S lc.sec ∘ slotToCoord5.symm := rfl
      rw [hF_eq, hcomp, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, slotToCoord5.symm.fderiv]
      dsimp only [tangentSpaceCast, tangentSpaceCastModel, NormedSpace.fromTangentSpace]
      simp; rfl
    rw [hmf a, hmf b, hc_symm x hx]
    exact lc_metric_pullback_v S c1 lc (hc_sub hx) a b
  -- Identify `AtlasChart.connectionCoefficient slotBasis5 c D (c.symm x)` with `Coordinate.christoffel`
  have hΓ_eq : ∀ x ∈ c.target, ∀ σ a b : Slot,
      AtlasChart.connectionCoefficient slotBasis5 c D (c.symm x) σ a b =
        Coordinate.christoffel (Coordinate.partialAlong WeylMap.slotBasis) M5
          (slotToCoord5.symm x) σ a b := by
    intro x hx σ a b
    have hp : c.symm x ∈ c.source := c.map_target hx
    let v := slotToCoord5.symm x
    have hv_tgt : WeylMap.liftPlane v ∈ lc.chart.target := hc_sub hx
    have hdet : (M5 v).det ≠ 0 := hM_det _ hv_tgt
    have hsym : (M5 v)ᵀ = M5 v := hM_symm _ hv_tgt
    let Γ_int : Slot → ℝ := fun τ => AtlasChart.connectionCoefficient slotBasis5 c D (c.symm x) τ a b
    let Γ_coord : Slot → ℝ := fun τ =>
      Coordinate.christoffel (Coordinate.partialAlong WeylMap.slotBasis) M5 v τ a b
    have hvec_eq : ∀ k : Slot, (M5 v *ᵥ Γ_int) k = (M5 v *ᵥ Γ_coord) k := by
      intro k
      have hkos := S.g.toPseudoRiemannianMetric.koszul D hmet htor (c.symm x)
        (AtlasChart.field c (slotBasis5 a))
        (AtlasChart.field c (slotBasis5 b))
        (AtlasChart.field c (slotBasis5 k))
        (AtlasChart.field_mdifferentiable c hc_atlas _ hp)
        (AtlasChart.field_mdifferentiable c hc_atlas _ hp)
        (AtlasChart.field_mdifferentiable c hc_atlas _ hp)
      rw [AtlasChart.field_bracket c hc_atlas _ _ hp,
          AtlasChart.field_bracket c hc_atlas _ _ hp,
          AtlasChart.field_bracket c hc_atlas _ _ hp] at hkos
      simp only [map_zero, _root_.zero_apply, sub_zero, add_zero] at hkos
      have hrate : ∀ l m n : Slot,
          S.g.toPseudoRiemannianMetric.metricRate
            (AtlasChart.field c (slotBasis5 l))
            (AtlasChart.field c (slotBasis5 m))
            (AtlasChart.field c (slotBasis5 n)) (c.symm x) =
          Coordinate.partialAlong WeylMap.slotBasis l (fun u => M5 u m n) v := by
        intro l m n
        rw [AtlasChart.metricRate_chart S.g.toPseudoRiemannianMetric c hc_atlas hx]
        let P := (ContinuousLinearMap.apply ℝ ℝ (slotBasis5 n)).comp
          (ContinuousLinearMap.apply ℝ (Coord5 →L[ℝ] ℝ) (slotBasis5 m))
        have hmd := ((AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc_atlas).contDiffAt
          (c.open_target.mem_nhds hx)).differentiableAt (by simp)
        have hf_eq : fderiv ℝ (AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c) x
            (slotBasis5 l) (slotBasis5 m) (slotBasis5 n) =
            fderiv ℝ (fun y => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c y
              (slotBasis5 m) (slotBasis5 n)) x (slotBasis5 l) :=
          (DFunLike.congr_fun (P.hasFDerivAt.comp x hmd.hasFDerivAt).fderiv (slotBasis5 l)).symm
        rw [hf_eq]
        have hev_m : (fun y => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c y
            (slotBasis5 m) (slotBasis5 n)) =ᶠ[𝓝 x] (fun y => M5 (slotToCoord5.symm y) m n) := by
          filter_upwards [c.open_target.mem_nhds hx] with y hy
          exact hmet_eq y hy m n
        rw [hev_m.fderiv_eq]
        have hd_m : DifferentiableAt ℝ (fun y => M5 (slotToCoord5.symm y) m n) x := by
          have hd_orig : DifferentiableAt ℝ (P ∘ AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c) x :=
            (P.hasFDerivAt.comp x hmd.hasFDerivAt).differentiableAt
          exact hd_orig.congr_of_eventuallyEq hev_m.symm
        have hfs := fderiv_slotBasis5 hd_m l
        simpa [Function.comp_def, v] using hfs
      rw [hrate a b k, hrate b k a, hrate k a b] at hkos
      have hlhs : S.g.form (c.symm x)
          (D (AtlasChart.field c (slotBasis5 b)) (c.symm x) (AtlasChart.field c (slotBasis5 a) (c.symm x)))
          (AtlasChart.field c (slotBasis5 k) (c.symm x)) = (M5 v *ᵥ Γ_int) k := by
        set w := D (AtlasChart.field c (slotBasis5 b)) (c.symm x) (AtlasChart.field c (slotBasis5 a) (c.symm x))
        obtain ⟨bt, hbt, hrepr⟩ := AtlasChart.tangentBasis_of_chart slotBasis5 c hc_atlas hp
        have hw_sum : w = ∑ τ : Slot, Γ_int τ • AtlasChart.field c (slotBasis5 τ) (c.symm x) := by
          conv_lhs => rw [← bt.sum_repr w]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [hbt τ]
          congr 1
          have hr := hrepr w τ
          simpa [Γ_int, AtlasChart.connectionCoefficient, AtlasConnection.coordinateVelocity,
            CurvatureOperator.along, w] using hr
        conv_lhs => rw [hw_sum]
        rw [map_sum]
        simp only [FunLike.coe_sum, Finset.sum_apply, map_smul,
          _root_.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hpair : S.g.form (c.symm x) (AtlasChart.field c (slotBasis5 τ) (c.symm x))
            (AtlasChart.field c (slotBasis5 k) (c.symm x)) = M5 v τ k := hmet_eq x hx τ k
        rw [hpair]
        have hs : M5 v τ k = M5 v k τ := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsym k) τ
        rw [hs]; ring
      rw [hlhs] at hkos
      have hcoord : (M5 v *ᵥ Γ_coord) k =
          (1 / 2 : ℝ) * (Coordinate.partialAlong WeylMap.slotBasis a (fun u => M5 u b k) v +
            Coordinate.partialAlong WeylMap.slotBasis b (fun u => M5 u k a) v -
            Coordinate.partialAlong WeylMap.slotBasis k (fun u => M5 u a b) v) := by
        have hinv : M5 v * (M5 v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
        have hsym_p : ∀ m n : Slot,
            Coordinate.partialAlong WeylMap.slotBasis b (fun u => M5 u m n) v =
            Coordinate.partialAlong WeylMap.slotBasis b (fun u => M5 u n m) v := by
          intro m n
          refine Coordinate.partialAlong_congr_nhds WeylMap.slotBasis ?_ b
          filter_upwards [(lc.chart.open_target.preimage WeylMap.liftPlane.continuous).mem_nhds hv_tgt] with u hu
          simpa [Matrix.transpose_apply] using congrFun (congrFun (hM_symm _ hu) n) m
        simp only [Matrix.mulVec, dotProduct, Γ_coord, Coordinate.christoffel]
        calc ∑ τ : Slot, M5 v k τ * ((1 / 2 : ℝ) * ∑ l : Slot, (M5 v)⁻¹ τ l *
                (Coordinate.partialAlong WeylMap.slotBasis a (fun u => M5 u b l) v +
                 Coordinate.partialAlong WeylMap.slotBasis b (fun u => M5 u a l) v -
                 Coordinate.partialAlong WeylMap.slotBasis l (fun u => M5 u a b) v))
            = (1 / 2 : ℝ) * ∑ l : Slot, (∑ τ : Slot, M5 v k τ * (M5 v)⁻¹ τ l) *
                (Coordinate.partialAlong WeylMap.slotBasis a (fun u => M5 u b l) v +
                 Coordinate.partialAlong WeylMap.slotBasis b (fun u => M5 u a l) v -
                 Coordinate.partialAlong WeylMap.slotBasis l (fun u => M5 u a b) v) := by
              simp_rw [mul_left_comm (M5 v k _) (1 / 2 : ℝ), ← Finset.mul_sum]
              congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun τ _ => by ring
          _ = (1 / 2 : ℝ) * ∑ l : Slot, (if k = l then (1 : ℝ) else 0) *
                (Coordinate.partialAlong WeylMap.slotBasis a (fun u => M5 u b l) v +
                 Coordinate.partialAlong WeylMap.slotBasis b (fun u => M5 u a l) v -
                 Coordinate.partialAlong WeylMap.slotBasis l (fun u => M5 u a b) v) := by
              congr 1; refine Finset.sum_congr rfl fun l _ => ?_
              have hkl : ∑ τ : Slot, M5 v k τ * (M5 v)⁻¹ τ l = if k = l then 1 else 0 := by
                simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv k) l
              rw [hkl]
          _ = (1 / 2 : ℝ) * (Coordinate.partialAlong WeylMap.slotBasis a (fun u => M5 u b k) v +
                Coordinate.partialAlong WeylMap.slotBasis b (fun u => M5 u a k) v -
                Coordinate.partialAlong WeylMap.slotBasis k (fun u => M5 u a b) v) := by
              simp
          _ = _ := by rw [hsym_p a k]
      linarith
    have hmul : M5 v *ᵥ (Γ_int - Γ_coord) = 0 := by
      ext k; simp [Matrix.mulVec_sub, hvec_eq k]
    have hzero : Γ_int - Γ_coord = 0 := by
      have := congrArg ((M5 v)⁻¹ *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact sub_eq_zero.mp (congrFun hzero σ)
  -- Apply `AtlasChart.ricciTensor_basis` at `c.symm x₀`
  have hp₀ : c.symm x₀ ∈ c.source := c.map_target hx₀_tgt
  have hric_p₀ := AtlasChart.ricciTensor_basis slotBasis5 c hc_atlas D hreg htor hp₀ j i
  have hzero_p₀ : CurvatureOperator.ricciTensor D hreg htor (c.symm x₀)
      (AtlasChart.field c (slotBasis5 i) (c.symm x₀))
      (AtlasChart.field c (slotBasis5 j) (c.symm x₀)) = 0 := by
    rw [hric_zero (c.symm x₀)]; simp
  rw [hzero_p₀] at hric_p₀
  -- Match `connectionCoefficientRate` with `Coordinate.partialAlong` of `christoffel`
  have hrate_eq : ∀ α σ m n : Slot,
      AtlasChart.connectionCoefficientRate slotBasis5 c D (c.symm x₀) α σ m n =
      Coordinate.partialAlong WeylMap.slotBasis α
        (fun u => Coordinate.christoffel (Coordinate.partialAlong WeylMap.slotBasis) M5 u σ m n)
        v₀ := by
    intro α σ m n
    unfold AtlasChart.connectionCoefficientRate
    rw [c.right_inv hx₀_tgt]
    have hev : (fun y : Coord5 => AtlasChart.connectionCoefficient slotBasis5 c D (c.symm y) σ m n)
        =ᶠ[𝓝 x₀] (fun y : Coord5 => Coordinate.christoffel
          (Coordinate.partialAlong WeylMap.slotBasis) M5 (slotToCoord5.symm y) σ m n) := by
      filter_upwards [c.open_target.mem_nhds hx₀_tgt] with y hy
      exact hΓ_eq y hy σ m n
    rw [hev.fderiv_eq]
    have hd_Γ : DifferentiableAt ℝ (fun y : Coord5 => Coordinate.christoffel
        (Coordinate.partialAlong WeylMap.slotBasis) M5 (slotToCoord5.symm y) σ m n) x₀ := by
      -- Pull back from `M` on `lc.chart.target` via `christoffel_lift`
      have hev2 : (fun y : Coord5 => Coordinate.christoffel
          (Coordinate.partialAlong WeylMap.slotBasis) M5 (slotToCoord5.symm y) σ m n) =ᶠ[𝓝 x₀]
          (fun y : Coord5 => Coordinate.christoffel rate M
            (WeylMap.liftPlane (slotToCoord5.symm y)) σ m n) := by
        filter_upwards [hU₅_open.mem_nhds hx₀_U₅] with y hy
        exact WeylMap.christoffel_lift
          (fun a b => ((hM_sm a b).contDiffAt (lc.chart.open_target.mem_nhds hy)).differentiableAt (by norm_num))
          σ m n
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev2
      have hz_nhds : lc.chart.target ∈ 𝓝 z₀ := lc.chart.open_target.mem_nhds hz₀
      have hM_at : ∀ a b, ContDiffAt ℝ 2 (fun u => M u a b) z₀ :=
        fun a b => (hM_sm a b).contDiffAt hz_nhds
      have hInv_d : ∀ k, DifferentiableAt ℝ (fun u => (M u)⁻¹ σ k) z₀ :=
        fun k => (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
          (fun a b => (hM_at a b).of_le (by norm_num))
          (hM_det z₀ hz₀) σ k).differentiableAt one_ne_zero
      have hr_d : ∀ (s a b : Slot), DifferentiableAt ℝ (fun u => rate s (fun w => M w a b) u) z₀ := by
        intro s a b
        cases s with
        | inl t => exact WeylMap.differentiableAt_partialP (hM_at a b) t
        | inr _ => exact differentiableAt_const 0
      have hΓ_M_d : DifferentiableAt ℝ (fun u => Coordinate.christoffel rate M u σ m n) z₀ := by
        unfold Coordinate.christoffel
        exact (DifferentiableAt.fun_sum fun k _ =>
          (hInv_d k).fun_mul (((hr_d m n k).fun_add (hr_d n m k)).fun_sub (hr_d k m n))).const_mul _
      have hlin_d : DifferentiableAt ℝ (fun y : Coord5 => WeylMap.liftPlane (slotToCoord5.symm y)) x₀ :=
        (WeylMap.liftPlane.comp slotToCoord5.symm.toContinuousLinearMap).differentiableAt
      have heq_z : WeylMap.liftPlane (slotToCoord5.symm x₀) = z₀ := by
        rw [slotToCoord5.symm_apply_apply, hv₀_lift]
      rw [← heq_z] at hΓ_M_d
      exact hΓ_M_d.comp (f := fun y : Coord5 => WeylMap.liftPlane (slotToCoord5.symm y)) x₀ hlin_d
    have hfs := fderiv_slotBasis5 hd_Γ α
    simpa [Function.comp_def, x₀, slotToCoord5.symm_apply_apply] using hfs
  have hmatch :
      Coordinate.ricci
        (Coordinate.riemann (Coordinate.partialAlong WeylMap.slotBasis)
          (Coordinate.christoffel (Coordinate.partialAlong WeylMap.slotBasis) M5))
        v₀ i j = 0 := by
    rw [hric_p₀]
    unfold Coordinate.ricci Coordinate.riemann
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hrate_eq α α j i, hrate_eq j α α i]
    have hsum_k :
        ∑ k : Slot,
          (Coordinate.christoffel (Coordinate.partialAlong WeylMap.slotBasis) M5 v₀ α α k *
            Coordinate.christoffel (Coordinate.partialAlong WeylMap.slotBasis) M5 v₀ k j i -
           Coordinate.christoffel (Coordinate.partialAlong WeylMap.slotBasis) M5 v₀ α j k *
            Coordinate.christoffel (Coordinate.partialAlong WeylMap.slotBasis) M5 v₀ k α i) =
        ∑ k : Slot,
          (AtlasChart.connectionCoefficient slotBasis5 c D (c.symm x₀) k j i *
            AtlasChart.connectionCoefficient slotBasis5 c D (c.symm x₀) α α k -
           AtlasChart.connectionCoefficient slotBasis5 c D (c.symm x₀) k α i *
            AtlasChart.connectionCoefficient slotBasis5 c D (c.symm x₀) α j k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΓ_eq x₀ hx₀_tgt k j i, hΓ_eq x₀ hx₀_tgt α α k,
          hΓ_eq x₀ hx₀_tgt k α i, hΓ_eq x₀ hx₀_tgt α j k]
      simp only [x₀, slotToCoord5.symm_apply_apply]
      ring
    rw [hsum_k]
  have hlift := WeylMap.ricci_lift (M := M) (V := lc.chart.target) (v := v₀)
    lc.chart.open_target (by rwa [hv₀_lift]) hM_sm hM_det i j
  rw [hv₀_lift] at hlift
  exact hlift.symm.trans hmatch

/-- On every `LocalCircularChart`, the doubled area `yB ∘ chart.symm` is `q`-harmonic. -/
theorem localCircularChart_harmonic_yB (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc : LocalCircularChart S c1.B_reg c1.proj) {z₀ : Plane} (hz₀ : z₀ ∈ lc.chart.target) :
    WeylMap.laplaceBeltrami lc.q (fun u => yB S c1 (lc.chart.symm u)) z₀ = 0 := by
  have hev : (fun u => yB S c1 (lc.chart.symm u)) =ᶠ[𝓝 z₀]
      WeylMap.doubledArea (fun u => S.killingGram (lc.sec u)) := by
    filter_upwards [lc.chart.open_target.mem_nhds hz₀] with u hu
    exact yB_comp_chart_symm_eq S c1 lc hu
  have hlap_eq : WeylMap.laplaceBeltrami lc.q (fun u => yB S c1 (lc.chart.symm u)) z₀ =
      WeylMap.laplaceBeltrami lc.q (WeylMap.doubledArea (fun u => S.killingGram (lc.sec u))) z₀ := by
    unfold WeylMap.laplaceBeltrami
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    refine WeylMap.partialP_congr ?_
    filter_upwards [lc.chart.open_target.mem_nhds hz₀] with u hu
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    exact WeylMap.partialP_congr (by
      filter_upwards [lc.chart.open_target.mem_nhds hu] with w hw
      exact yB_comp_chart_symm_eq S c1 lc hw)
  rw [hlap_eq]
  exact WeylMap.vacuum_harmonic_doubledArea lc.chart.open_target hz₀
    (fun a b => (lc.q_smooth a b).of_le (by simp))
    lc.q_pos
    (fun i j => (killingGram_comp_smooth S lc.sec_smooth i j).of_le (by simp))
    (fun u _ => killingGram_symm S (lc.sec u))
    (fun u hu => killingGram_det_neg_of_regular S (lc.sec_mem u hu))
    (fun i j => localCircularChart_ricci_zero S c1 lc hz₀ (.inr i) (.inr j))

theorem yB_comp_chart_symm_smooth (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc : LocalCircularChart S c1.B_reg c1.proj) :
    ContDiffOn ℝ ∞ (fun u => yB S c1 (lc.chart.symm u)) lc.chart.target := by
  have hG_sm : ∀ i j, ContDiffOn ℝ ∞ (fun u => S.killingGram (lc.sec u) i j) lc.chart.target :=
    fun i j => killingGram_comp_smooth S lc.sec_smooth i j
  have hda : ContDiffOn ℝ ∞ (WeylMap.doubledArea (fun u => S.killingGram (lc.sec u))) lc.chart.target := by
    intro u hu
    have hz_nhds := lc.chart.open_target.mem_nhds hu
    have hdet_sm : ContDiffAt ℝ ∞ (fun w => -(S.killingGram (lc.sec w)).det) u := by
      have h1 : ContDiffAt ℝ ∞ (fun w => (S.killingGram (lc.sec w)).det) u := by
        simp_rw [Matrix.det_fin_three]
        have h := fun i j => (hG_sm i j).contDiffAt hz_nhds
        fun_prop
      exact h1.neg
    have hpos : 0 < -(S.killingGram (lc.sec u)).det :=
      neg_pos.mpr (killingGram_det_neg_of_regular S (lc.sec_mem u hu))
    exact (contDiffAt_const.mul (WeylMap.contDiffAt_sqrt_comp hdet_sm hpos)).contDiffWithinAt
  exact hda.congr (fun u hu => yB_comp_chart_symm_eq S c1 lc hu)

theorem yB_smooth (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (yB S c1) := by
  intro b
  obtain ⟨lc, hb⟩ := c1.atlas b
  have hcomp : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞
      ((fun u => yB S c1 (lc.chart.symm u)) ∘ lc.chart) b := by
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞
        (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b) :=
      contMDiffAt_iff_contDiffAt.mpr
        ((yB_comp_chart_symm_smooth S c1 lc).contDiffAt
          (lc.chart.open_target.mem_nhds (lc.chart.map_source hb)))
    exact h1.comp b (contMDiffAt_of_mem_maximalAtlas lc.chart_mem hb)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [lc.chart.open_source.mem_nhds hb] with b' hb'
  simp [lc.chart.left_inv hb']

/-! ## 6. General 5D Schur Complement Pullback & Overlap Metric Gluing -/

/-- Planar Jacobian matrix of a map `φ : Plane → Plane` at `z`. -/
def planeJac (φ : Plane → Plane) (z : Plane) : WeylMap.BaseMat :=
  WeylMap.weylJacobian (fun u => (φ u).1) (fun u => (φ u).2) z

/-- Basis vector `e₀ = (1, 0)` or `e₁ = (0, 1)` of `Plane = ℝ × ℝ`. -/
def planeBasis (a : Fin 2) : Plane :=
  match a with
  | 0 => (1, 0)
  | 1 => (0, 1)

theorem planeJac_apply (φ : Plane → Plane) (z : Plane) (a b : Fin 2) :
    planeJac φ z a b = match a with
      | 0 => WeylMap.partialP b (fun u => (φ u).1) z
      | 1 => WeylMap.partialP b (fun u => (φ u).2) z := by
  fin_cases a <;> fin_cases b <;> rfl

theorem fderiv_plane_eq_planeJac {φ : Plane → Plane} {z : Plane}
    (hφ : DifferentiableAt ℝ φ z) (b : Fin 2) :
    fderiv ℝ φ z (planeBasis b) = (planeJac φ z 0 b, planeJac φ z 1 b) := by
  have h1 : fderiv ℝ (fun u => (φ u).1) z (planeBasis b) = (fderiv ℝ φ z (planeBasis b)).1 := by
    have hc := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hc (planeBasis b)
  have h2 : fderiv ℝ (fun u => (φ u).2) z (planeBasis b) = (fderiv ℝ φ z (planeBasis b)).2 := by
    have hc := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hc (planeBasis b)
  ext
  · rw [← h1]; fin_cases b <;> rfl
  · rw [← h2]; fin_cases b <;> rfl

/-- **General 5D Schur complement pullback identity:**
Given any smooth map `σ : Plane → S.M` into `regularExterior S` on an open `V ⊆ Plane` and a
`LocalCircularChart lc` covering `c1.proj (σ z₀)`, let `φ z = lc.chart (c1.proj (σ z))`.
Then the pullback of `lc.q` along `φ` equals the 5D Schur complement
`g_base - g_mixᵀ G⁻¹ g_mix` of `S.g` along `σ` with respect to the Killing space `(T, Φ₁, Φ₂)`. -/
theorem schur_pullback_eq (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    {V : Set Plane} (hV : IsOpen V) {σ : Plane → S.M}
    (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ V)
    (hσ_reg : ∀ z ∈ V, σ z ∈ regularExterior S)
    (lc : LocalCircularChart S c1.B_reg c1.proj)
    {z₀ : Plane} (hz₀ : z₀ ∈ V)
    (hmem : c1.proj (σ z₀) ∈ lc.chart.source) :
    let φ : Plane → Plane := fun z => lc.chart (c1.proj (σ z))
    let g_base : WeylMap.BaseMat := Matrix.of fun a b =>
      S.g.form (σ z₀)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z₀ (planeBasis a))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z₀ (planeBasis b))
    let g_mix : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i a =>
      S.g.form (σ z₀) (killingVec S i (σ z₀))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z₀ (planeBasis a))
    ContDiffAt ℝ ∞ φ z₀ ∧
    (planeJac φ z₀)ᵀ * lc.q (φ z₀) * planeJac φ z₀ =
      g_base - g_mixᵀ * (S.killingGram (σ z₀))⁻¹ * g_mix := by
  intro φ g_base g_mix
  -- Smoothness of `φ` at `z₀`
  have hproj_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ c1.proj (σ z₀) :=
    c1.proj_smooth.contMDiffAt ((isOpen_regularExterior S).mem_nhds (hσ_reg z₀ hz₀))
  have hσ_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ z₀ :=
    hσ_sm.contMDiffAt (hV.mem_nhds hz₀)
  have hchart_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ lc.chart (c1.proj (σ z₀)) :=
    contMDiffAt_of_mem_maximalAtlas lc.chart_mem hmem
  have hφ_sm : ContDiffAt ℝ ∞ φ z₀ :=
    contMDiffAt_iff_contDiffAt.mp (hchart_at.comp z₀ (hproj_at.comp z₀ hσ_at))
  -- Lift `σ` near `z₀` through a local inverse of `circularChartMap S lc.sec`
  have hsec_proj : c1.proj (lc.sec (φ z₀)) = c1.proj (σ z₀) := by
    rw [lc.proj_sec (φ z₀) (lc.chart.map_source hmem), lc.chart.left_inv hmem]
  have hfib := (c1.proj_fiber_eq (lc.sec (φ z₀)) (lc.sec_mem _ (lc.chart.map_source hmem))
    (σ z₀) (hσ_reg z₀ hz₀)).mp hsec_proj
  obtain ⟨s₀, θ₁₀, θ₂₀, horb⟩ := hfib
  let v₀ : Slot → ℝ := fun s => match s with
    | .inl 0 => (φ z₀).1 | .inl 1 => (φ z₀).2
    | .inr 0 => s₀ | .inr 1 => θ₁₀ | .inr 2 => θ₂₀
  let x₀ : Coord5 := slotToCoord5 v₀
  let F : Coord5 → S.M := fun x => circularChartMap S lc.sec (slotToCoord5.symm x)
  let U₅ : Set Coord5 := (WeylMap.liftPlane ∘ slotToCoord5.symm) ⁻¹' lc.chart.target
  have hU₅_open : IsOpen U₅ :=
    lc.chart.open_target.preimage (WeylMap.liftPlane.continuous.comp slotToCoord5.symm.continuous)
  have hv₀_lift : WeylMap.liftPlane v₀ = φ z₀ := by ext <;> rfl
  have hx₀_U₅ : x₀ ∈ U₅ := by
    change WeylMap.liftPlane (slotToCoord5.symm (slotToCoord5 v₀)) ∈ lc.chart.target
    rw [slotToCoord5.symm_apply_apply, hv₀_lift]
    exact lc.chart.map_source hmem
  have hFx₀ : F x₀ = σ z₀ := by
    change circularChartMap S lc.sec (slotToCoord5.symm (slotToCoord5 v₀)) = σ z₀
    rw [slotToCoord5.symm_apply_apply]
    exact horb
  have hF_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F U₅ :=
    (circularChartMap_smooth S lc.sec_smooth).comp
      slotToCoord5.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  have hF_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x₀) := by
    have hcomp := mfderiv_comp x₀
      (((circularChartMap_smooth S lc.sec_smooth).contMDiffAt
        ((lc.chart.open_target.preimage WeylMap.liftPlane.continuous).mem_nhds
          (show WeylMap.liftPlane (slotToCoord5.symm x₀) ∈ lc.chart.target by
            rw [slotToCoord5.symm_apply_apply, hv₀_lift]; exact lc.chart.map_source hmem))).mdifferentiableAt (by simp))
      (slotToCoord5.symm.contDiff.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
    have hF_eq : F = circularChartMap S lc.sec ∘ slotToCoord5.symm := rfl
    rw [hF_eq, hcomp]
    have h1 : Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5)
        (circularChartMap S lc.sec) (slotToCoord5.symm x₀)) := by
      rw [slotToCoord5.symm_apply_apply]
      exact lc.local_diffeo (φ z₀) (lc.chart.map_source hmem) s₀ θ₁₀ θ₂₀
    have h2 : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Slot → ℝ) slotToCoord5.symm x₀) := by
      have hfun : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Slot → ℝ) slotToCoord5.symm x₀ : Coord5 → Slot → ℝ) =
          (slotToCoord5.symm : Coord5 → Slot → ℝ) := by
        ext w; rw [mfderiv_eq_fderiv]; exact DFunLike.congr_fun slotToCoord5.symm.fderiv w
      rw [hfun]
      exact slotToCoord5.symm.bijective
    exact h1.comp h2
  obtain ⟨c, hc_atlas, hFx₀_src, hx₀_tgt, hc_sub, hc_symm⟩ :=
    exists_chart_of_local_diffeo hU₅_open hF_sm hx₀_U₅ hF_bij
  rw [hFx₀] at hFx₀_src
  -- Express `σ z = circularChartMap S lc.sec (ψ z)` near `z₀`, where `ψ z = slotToCoord5.symm (c (σ z))`
  let ψ : Plane → Slot → ℝ := fun z => slotToCoord5.symm (c (σ z))
  have hψ_at : ContDiffAt ℝ ∞ ψ z₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (c ∘ σ) z₀ :=
      (contMDiffAt_of_mem_maximalAtlas hc_atlas hFx₀_src).comp z₀ hσ_at
    exact slotToCoord5.symm.contDiff.contDiffAt.comp z₀ (contMDiffAt_iff_contDiffAt.mp h1)
  have hψ_z₀ : ψ z₀ = v₀ := by
    have hcx : c (σ z₀) = x₀ := by rw [← hFx₀, ← hc_symm x₀ hx₀_tgt, c.right_inv hx₀_tgt]
    simp [ψ, hcx, x₀]
  have hlift_ψ : ∀ᶠ z in 𝓝 z₀, WeylMap.liftPlane (ψ z) = φ z := by
    filter_upwards [(hσ_at.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hFx₀_src))] with z hz
    have hct : c (σ z) ∈ c.target := c.map_source hz
    have hσ_eq : σ z = circularChartMap S lc.sec (ψ z) := by
      have h1 := hc_symm (c (σ z)) hct
      rw [c.left_inv hz] at h1
      exact h1
    have hproj_eq : c1.proj (σ z) = lc.chart.symm (WeylMap.liftPlane (ψ z)) := by
      rw [hσ_eq]
      unfold circularChartMap
      have hlp : (ψ z (.inl 0), ψ z (.inl 1)) = WeylMap.liftPlane (ψ z) := rfl
      rw [hlp]
      have hsec_mem := lc.sec_mem (WeylMap.liftPlane (ψ z)) (hc_sub hct)
      rw [c1.proj_station _ _ (regularExterior_axial S _ _ hsec_mem),
          c1.proj_axial _ _ _ hsec_mem,
          lc.proj_sec (WeylMap.liftPlane (ψ z)) (hc_sub hct)]
    simp only [φ, hproj_eq]
    exact (lc.chart.right_inv (hc_sub hct)).symm
  have hσ_eq_ev : σ =ᶠ[𝓝 z₀] fun z => circularChartMap S lc.sec (ψ z) := by
    filter_upwards [(hσ_at.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hFx₀_src))] with z hz
    have h1 := hc_symm (c (σ z)) (c.map_source hz)
    rw [c.left_inv hz] at h1
    exact h1
  -- Differentiate `σ = circularChartMap S lc.sec ∘ ψ` at `z₀`
  let Dψ : Plane →L[ℝ] (Slot → ℝ) := fderiv ℝ ψ z₀
  have hderiv_σ : ∀ a : Fin 2,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z₀ (planeBasis a) =
        ∑ s : Slot, Dψ (planeBasis a) s •
          mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single s 1) := by
    intro a
    rw [hσ_eq_ev.mfderiv_eq]
    have hcirc_d : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5)
        (circularChartMap S lc.sec) (ψ z₀) := by
      rw [hψ_z₀]
      exact ((circularChartMap_smooth S lc.sec_smooth).contMDiffAt
        ((lc.chart.open_target.preimage WeylMap.liftPlane.continuous).mem_nhds
          (show WeylMap.liftPlane v₀ ∈ lc.chart.target by
            rw [hv₀_lift]; exact lc.chart.map_source hmem))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z₀ hcirc_d
      ((contMDiffAt_iff_contDiffAt.mpr hψ_at).mdifferentiableAt (by simp))
    have hval := DFunLike.congr_fun hcomp (planeBasis a)
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (fun z => circularChartMap S lc.sec (ψ z)) z₀ (planeBasis a) =
      mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) (ψ z₀)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Slot → ℝ) ψ z₀ (planeBasis a)) at hval
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (fun z => circularChartMap S lc.sec (ψ z)) z₀ (planeBasis a) = _
    rw [hval, mfderiv_eq_fderiv, hψ_z₀]
    change mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Dψ (planeBasis a)) = _
    conv_lhs => rw [WeylMap.slotFrame (Dψ (planeBasis a))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]; rfl
  -- Match the base components of `Dψ` with `planeJac φ z₀`
  have hDψ_inl : ∀ (b a : Fin 2), Dψ (planeBasis a) (.inl b) = planeJac φ z₀ b a := by
    intro b a
    have hfd_eq : fderiv ℝ (WeylMap.liftPlane ∘ ψ) z₀ = fderiv ℝ φ z₀ :=
      Filter.EventuallyEq.fderiv_eq hlift_ψ
    have hcomp_l := (WeylMap.liftPlane.hasFDerivAt.comp z₀ (hψ_at.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hev_a := DFunLike.congr_fun (hcomp_l.symm.trans hfd_eq) (planeBasis a)
    rw [ContinuousLinearMap.comp_apply, fderiv_plane_eq_planeJac (hφ_sm.differentiableAt (by simp)) a] at hev_a
    fin_cases b
    · exact congrArg Prod.fst hev_a
    · exact congrArg Prod.snd hev_a
  -- Extract the symmetry components `α_mat i a := Dψ (planeBasis a) (.inr i)`
  let α_mat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i a => Dψ (planeBasis a) (.inr i)
  have hG_eq : S.killingGram (σ z₀) = S.killingGram (lc.sec (φ z₀)) := by
    rw [← horb, killingGram_station, killingGram_axial]
  have hpair_circ : ∀ s t : Slot,
      S.g.form (σ z₀)
        (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single s 1))
        (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single t 1)) =
      WeylMap.blockMetric lc.q (fun u => S.killingGram (lc.sec u)) (φ z₀) s t := by
    intro s t
    have hpb := lc_metric_pullback_v S c1 lc (v := v₀) (by rw [hv₀_lift]; exact lc.chart.map_source hmem) s t
    have hv₀_circ : circularChartMap S lc.sec v₀ = σ z₀ := horb
    rw [hv₀_circ, hv₀_lift] at hpb
    exact hpb
  -- Show `g_mix = S.killingGram (σ z₀) * α_mat`
  have hg_mix_eq : g_mix = S.killingGram (σ z₀) * α_mat := by
    ext i a
    simp only [g_mix, Matrix.of_apply, Matrix.mul_apply, α_mat, hderiv_σ a]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Fintype.sum_sum_type]
    have hK_eq : killingVec S i (σ z₀) =
        mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inr i) 1) := by
      have h1 := circularChartMap_deriv_inr S lc.chart.open_target lc.sec_smooth
        (v := v₀) (by rw [hv₀_lift]; exact lc.chart.map_source hmem) i
      have hv₀_eq : circularChartMap S lc.sec v₀ = σ z₀ := horb
      rw [hv₀_eq] at h1
      exact h1.symm
    rw [hK_eq]
    have hzero_inl : ∑ b : Fin 2, Dψ (planeBasis a) (.inl b) *
        S.g.form (σ z₀)
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inr i) 1))
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inl b) 1)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hpair_circ (.inr i) (.inl b)]
      simp [WeylMap.blockMetric]
    rw [hzero_inl, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpair_circ (.inr i) (.inr j)]
    simp only [WeylMap.blockMetric, Matrix.fromBlocks_apply₂₂, ← hG_eq]
    ring
  -- Show `g_base = (planeJac φ z₀)ᵀ * lc.q (φ z₀) * planeJac φ z₀ + α_matᵀ * S.killingGram (σ z₀) * α_mat`
  have hg_base_eq : g_base =
      (planeJac φ z₀)ᵀ * lc.q (φ z₀) * planeJac φ z₀ +
      α_matᵀ * S.killingGram (σ z₀) * α_mat := by
    ext a b
    simp only [g_base, Matrix.of_apply, Matrix.add_apply, hderiv_σ a, hderiv_σ b]
    have hbil : S.g.form (σ z₀)
        (∑ s : Slot, Dψ (planeBasis a) s •
          mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single s 1))
        (∑ t : Slot, Dψ (planeBasis b) t •
          mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single t 1)) =
        ∑ s : Slot, Dψ (planeBasis a) s *
          ∑ t : Slot, Dψ (planeBasis b) t *
            S.g.form (σ z₀)
              (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single s 1))
              (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single t 1)) := by
      rw [map_sum (S.g.form (σ z₀))]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, _root_.smul_apply, smul_eq_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hbil]
    simp only [Fintype.sum_sum_type]
    have hcross1 : ∀ u : Fin 2, ∑ v : Fin 3, Dψ (planeBasis b) (.inr v) *
        S.g.form (σ z₀)
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inl u) 1))
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inr v) 1)) = 0 := by
      intro u; refine Finset.sum_eq_zero fun v _ => ?_
      rw [hpair_circ (.inl u) (.inr v)]
      change Dψ (planeBasis b) (.inr v) * 0 = 0
      ring
    have hcross2 : ∀ u : Fin 3, ∑ v : Fin 2, Dψ (planeBasis b) (.inl v) *
        S.g.form (σ z₀)
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inr u) 1))
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inl v) 1)) = 0 := by
      intro u; refine Finset.sum_eq_zero fun v _ => ?_
      rw [hpair_circ (.inr u) (.inl v)]
      change Dψ (planeBasis b) (.inl v) * 0 = 0
      ring
    simp_rw [hcross1, hcross2, add_zero, zero_add]
    congr 1
    · simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ u : Fin 2, Dψ (planeBasis a) (.inl u) *
              ∑ v : Fin 2, Dψ (planeBasis b) (.inl v) *
                S.g.form (σ z₀)
                  (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inl u) 1))
                  (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inl v) 1))
          = ∑ u : Fin 2, ∑ v : Fin 2, planeJac φ z₀ u a * lc.q (φ z₀) u v * planeJac φ z₀ v b := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hpair_circ (.inl u) (.inl v), hDψ_inl u a, hDψ_inl v b]
            simp only [WeylMap.blockMetric, Matrix.fromBlocks_apply₁₁]; ring
        _ = ∑ v : Fin 2, (∑ u : Fin 2, planeJac φ z₀ u a * lc.q (φ z₀) u v) * planeJac φ z₀ v b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, α_mat, Matrix.of_apply]
      calc ∑ u : Fin 3, Dψ (planeBasis a) (.inr u) *
              ∑ v : Fin 3, Dψ (planeBasis b) (.inr v) *
                S.g.form (σ z₀)
                  (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inr u) 1))
                  (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) v₀ (Pi.single (.inr v) 1))
          = ∑ u : Fin 3, ∑ v : Fin 3, Dψ (planeBasis a) (.inr u) * S.killingGram (σ z₀) u v *
              Dψ (planeBasis b) (.inr v) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hpair_circ (.inr u) (.inr v)]
            simp only [WeylMap.blockMetric, Matrix.fromBlocks_apply₂₂, ← hG_eq]; ring
        _ = ∑ v : Fin 3, (∑ u : Fin 3, Dψ (planeBasis a) (.inr u) * S.killingGram (σ z₀) u v) *
              Dψ (planeBasis b) (.inr v) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
  -- Eliminate `α_mat = G⁻¹ * g_mix` using invertibility of `S.killingGram (σ z₀)`
  have hG_unit : IsUnit (S.killingGram (σ z₀)).det :=
    isUnit_iff_ne_zero.mpr (killingGram_det_neg_of_regular S (hσ_reg z₀ hz₀)).ne
  have hschur : g_mixᵀ * (S.killingGram (σ z₀))⁻¹ * g_mix =
      α_matᵀ * S.killingGram (σ z₀) * α_mat := by
    rw [hg_mix_eq, Matrix.transpose_mul, killingGram_symm S (σ z₀),
      Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (S.killingGram (σ z₀)) (S.killingGram (σ z₀))⁻¹,
      Matrix.mul_nonsing_inv _ hG_unit, Matrix.one_mul, ← Matrix.mul_assoc]
  refine ⟨hφ_sm, ?_⟩
  rw [hg_base_eq, hschur, add_sub_cancel_right]

/-- Overlap metric transformation between two `LocalCircularChart`s on `c1.B_reg`:
`c₂.q z = Jᵀ * c₁.q (φ z) * J`, where `φ = c₁.chart ∘ c₂.chart.symm`. -/
theorem localCircularChart_overlap_metric (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc₁ lc₂ : LocalCircularChart S c1.B_reg c1.proj)
    {z : Plane} (hz : z ∈ lc₂.chart.target)
    (hmem : lc₂.chart.symm z ∈ lc₁.chart.source) :
    let φ : Plane → Plane := fun u => lc₁.chart (lc₂.chart.symm u)
    (planeJac φ z)ᵀ * lc₁.q (φ z) * planeJac φ z = lc₂.q z ∧
    (planeJac φ z).det ≠ 0 := by
  intro φ
  have hsch := schur_pullback_eq S c1 lc₂.chart.open_target lc₂.sec_smooth lc₂.sec_mem lc₁ hz
    (by rwa [lc₂.proj_sec z hz])
  -- On `lc₂.chart.target`, `lc₁.chart (c1.proj (lc₂.sec u)) = φ u`
  have hev : (fun u => lc₁.chart (c1.proj (lc₂.sec u))) =ᶠ[𝓝 z] φ := by
    filter_upwards [lc₂.chart.open_target.mem_nhds hz] with u hu
    simp [φ, lc₂.proj_sec u hu]
  have hjac_eq : planeJac (fun u => lc₁.chart (c1.proj (lc₂.sec u))) z = planeJac φ z := by
    ext a b
    fin_cases a <;> fin_cases b <;>
    exact WeylMap.partialP_congr (hev.mono fun u hu => by simp [hu])
  have hφ_eq : lc₁.chart (c1.proj (lc₂.sec z)) = φ z := by simp [φ, lc₂.proj_sec z hz]
  -- Evaluate `g_base = lc₂.q z` and `g_mix = 0` from `lc₂.metric_pullback`
  let v₀ : Slot → ℝ := fun s => match s with
    | .inl 0 => z.1 | .inl 1 => z.2 | .inr 0 => 0 | .inr 1 => 0 | .inr 2 => 0
  have hsec_deriv : ∀ a : Fin 2,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) lc₂.sec z (planeBasis a) =
        mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc₂.sec) v₀ (Pi.single (.inl a) 1) := by
    intro a
    let ι : Plane → Slot → ℝ := fun u s => match s with
      | .inl 0 => u.1 | .inl 1 => u.2 | .inr 0 => 0 | .inr 1 => 0 | .inr 2 => 0
    have hι_sm : ContDiff ℝ ∞ ι := by
      rw [contDiff_pi]
      intro s
      cases s with
      | inl b =>
        fin_cases b
        · exact contDiff_fst
        · exact contDiff_snd
      | inr b =>
        fin_cases b <;> exact contDiff_const
    have hcomp_eq : circularChartMap S lc₂.sec ∘ ι = lc₂.sec := by
      funext u; unfold circularChartMap; simp [ι, S.axial_zero, S.station_zero]
    have hcomp := mfderiv_comp z
      (((circularChartMap_smooth S lc₂.sec_smooth).contMDiffAt
        ((lc₂.chart.open_target.preimage WeylMap.liftPlane.continuous).mem_nhds
          (by change z ∈ lc₂.chart.target; exact hz))).mdifferentiableAt (by simp))
      (hι_sm.contMDiff.mdifferentiableAt (by simp))
    rw [hcomp_eq] at hcomp
    have hι_d : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Slot → ℝ) ι z (planeBasis a) = Pi.single (.inl a) 1 := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ ι z (planeBasis a) = Pi.single (.inl a) 1
      let ιL : Plane →L[ℝ] (Slot → ℝ) := ContinuousLinearMap.mk
        { toFun := ι
          map_add' := fun u w => by funext s; rcases s with b | b <;> fin_cases b <;> simp [ι]
          map_smul' := fun r u => by funext s; rcases s with b | b <;> fin_cases b <;> simp [ι] }
        hι_sm.continuous
      have hf := (ιL.hasFDerivAt (x := z)).fderiv
      rw [show fderiv ℝ ι z = ιL from hf]
      funext s
      rcases s with b | b <;> fin_cases a <;> fin_cases b <;> simp [ιL, ι, planeBasis]
    have hval := DFunLike.congr_fun hcomp (planeBasis a)
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) lc₂.sec z (planeBasis a) =
      mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc₂.sec) v₀
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Slot → ℝ) ι z (planeBasis a)) at hval
    rw [hι_d] at hval
    exact hval
  have hg_base : Matrix.of (fun a b => S.g.form (lc₂.sec z)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) lc₂.sec z (planeBasis a))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) lc₂.sec z (planeBasis b))) = lc₂.q z := by
    ext a b
    simp only [Matrix.of_apply, hsec_deriv]
    have hpb := lc_metric_pullback_v S c1 lc₂ (v := v₀) (by change z ∈ lc₂.chart.target; exact hz) (.inl a) (.inl b)
    have hcirc0 : circularChartMap S lc₂.sec v₀ = lc₂.sec z := by
      unfold circularChartMap; simp [v₀, S.axial_zero, S.station_zero]
    rw [hcirc0] at hpb
    exact hpb
  have hg_mix : Matrix.of (fun i a => S.g.form (lc₂.sec z) (killingVec S i (lc₂.sec z))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) lc₂.sec z (planeBasis a))) = 0 := by
    ext i a
    simp only [Matrix.of_apply, Matrix.zero_apply, hsec_deriv]
    have hcirc0 : circularChartMap S lc₂.sec v₀ = lc₂.sec z := by
      unfold circularChartMap; simp [v₀, S.axial_zero, S.station_zero]
    have hK := circularChartMap_deriv_inr S lc₂.chart.open_target lc₂.sec_smooth (v := v₀)
      (by change z ∈ lc₂.chart.target; exact hz) i
    rw [hcirc0] at hK
    rw [← hK]
    have hpb := lc_metric_pullback_v S c1 lc₂ (v := v₀) (by change z ∈ lc₂.chart.target; exact hz) (.inr i) (.inl a)
    rw [hcirc0] at hpb
    exact hpb
  have hmet : (planeJac φ z)ᵀ * lc₁.q (φ z) * planeJac φ z = lc₂.q z := by
    have h2 := hsch.2
    dsimp only at h2
    rw [hjac_eq, hφ_eq, hg_base, hg_mix] at h2
    simpa using h2
  have hdet_ne : (planeJac φ z).det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hmet
    simp only [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero] at hd
    exact (lc₂.q_pos z hz).det_ne_zero hd.symm
  exact ⟨hmet, hdet_ne⟩

/-! ## 7. 2D Hodge-Star Transformation Law Under Diffeomorphisms -/

/-- Exact 2D Hodge-star pullback identity: under a local diffeomorphism `φ` pulling back a
positive-definite metric `q₁` to `q₂ = Jᵀ q₁ J` and `y₂ = y₁ ∘ φ`,
`(*_{q₂} dy₂) = sign(det J) · Jᵀ (*_{q₁} dy₁)`. -/
theorem hodgeStar_comp_diffeo {q₁ q₂ : Plane → WeylMap.BaseMat} {y₁ y₂ : Plane → ℝ}
    {φ : Plane → Plane} {z : Plane}
    (hq₁ : WeylMap.IsPosDef2 (q₁ (φ z)))
    (hmet : (planeJac φ z)ᵀ * q₁ (φ z) * planeJac φ z = q₂ z)
    (hdet : (planeJac φ z).det ≠ 0)
    (hφ_diff : DifferentiableAt ℝ φ z)
    (hy₁_diff : DifferentiableAt ℝ y₁ (φ z))
    (hy₂_eq : y₂ =ᶠ[𝓝 z] y₁ ∘ φ) :
    ∀ a : Fin 2,
      WeylMap.hodgeStar q₂ y₂ z a =
        (if 0 < (planeJac φ z).det then (1 : ℝ) else -1) *
          ((planeJac φ z)ᵀ *ᵥ WeylMap.hodgeStar q₁ y₁ (φ z)) a := by
  set J := planeJac φ z
  set Q₁ := q₁ (φ z)
  set Q₂ := q₂ z
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  have hQ₁_det_pos : 0 < Q₁.det := hq₁.det_pos
  have hQ₂_det : Q₂.det = J.det ^ 2 * Q₁.det := by
    rw [← hmet, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hsqrt : Real.sqrt Q₂.det = |J.det| * Real.sqrt Q₁.det := by
    rw [hQ₂_det, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hQ₂_pos : WeylMap.IsPosDef2 Q₂ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hmet, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hq₁.symm, Matrix.mul_assoc]
    · have hv : J *ᵥ ![1, 0] ≠ 0 := by
        intro h0
        have := congrArg (J⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ_unit,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        have := congrFun this 0; norm_num at this
      have hpos := hq₁.quad_pos hv
      have hq : Q₂ 0 0 = (J *ᵥ ![1, 0]) ⬝ᵥ (Q₁ *ᵥ (J *ᵥ ![1, 0])) := by
        rw [← hmet]
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [hq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hpos ⊢
      linarith
    · rw [hQ₂_det]
      exact mul_pos (sq_pos_of_ne_zero hdet) hQ₁_det_pos
  -- Chain rule for `partialP a y₂ z = ∑ c, J c a * partialP c y₁ (φ z)`
  have hdy₂ : ∀ a : Fin 2, WeylMap.partialP a y₂ z =
      J 0 a * WeylMap.partialP 0 y₁ (φ z) + J 1 a * WeylMap.partialP 1 y₁ (φ z) := by
    intro a
    rw [WeylMap.partialP_congr hy₂_eq]
    have hcomp := (hy₁_diff.hasFDerivAt.comp z hφ_diff.hasFDerivAt).fderiv
    have hev : WeylMap.partialP a (y₁ ∘ φ) z = fderiv ℝ y₁ (φ z) (fderiv ℝ φ z (planeBasis a)) := by
      have hpa : WeylMap.partialP a (y₁ ∘ φ) z = fderiv ℝ (y₁ ∘ φ) z (planeBasis a) := by
        fin_cases a <;> rfl
      rw [hpa, hcomp, ContinuousLinearMap.comp_apply]
    rw [hev, fderiv_plane_eq_planeJac hφ_diff a]
    have hsplit : (J 0 a, J 1 a) = J 0 a • planeBasis 0 + J 1 a • planeBasis 1 := by
      ext <;> simp [planeBasis]
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  -- Direct 2×2 algebraic verification using explicit 2×2 inverses
  have hQ₁_sym : Q₁ 1 0 = Q₁ 0 1 := hq₁.entry_symm
  have hQ₂_sym : Q₂ 1 0 = Q₂ 0 1 := hQ₂_pos.entry_symm
  have hQ₂_entries :
      Q₂ 0 0 = J 0 0 ^ 2 * Q₁ 0 0 + 2 * J 0 0 * J 1 0 * Q₁ 0 1 + J 1 0 ^ 2 * Q₁ 1 1 ∧
      Q₂ 0 1 = J 0 0 * J 0 1 * Q₁ 0 0 + (J 0 0 * J 1 1 + J 1 0 * J 0 1) * Q₁ 0 1 + J 1 0 * J 1 1 * Q₁ 1 1 ∧
      Q₂ 1 1 = J 0 1 ^ 2 * Q₁ 0 0 + 2 * J 0 1 * J 1 1 * Q₁ 0 1 + J 1 1 ^ 2 * Q₁ 1 1 := by
    refine ⟨?_, ?_, ?_⟩
    · have := congrFun (congrFun hmet.symm 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hQ₁_sym] at this
      linarith
    · have := congrFun (congrFun hmet.symm 0) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hQ₁_sym] at this
      linarith
    · have := congrFun (congrFun hmet.symm 1) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hQ₁_sym] at this
      linarith
  have hJ_det_exp : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have hsgn : |J.det| / J.det = if 0 < J.det then 1 else -1 := by
    split_ifs with h
    · rw [abs_of_pos h, div_self h.ne']
    · have hneg : J.det < 0 := lt_of_le_of_ne (not_lt.mp h) hdet
      rw [abs_of_neg hneg]; field_simp [hdet]
  intro a
  simp only [WeylMap.hodgeStar, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
  rw [hQ₂_pos.inv_entry_00, hQ₂_pos.inv_entry_01,
      hQ₂_pos.inv_entry_10, hQ₂_pos.inv_entry_11,
      hq₁.inv_entry_00, hq₁.inv_entry_01,
      hq₁.inv_entry_10, hq₁.inv_entry_11]
  rw [← hsgn]
  have hsq_pos : 0 < Real.sqrt Q₁.det := Real.sqrt_pos.mpr hQ₁_det_pos
  have hQ₁_ne : Q₁.det ≠ 0 := hQ₁_det_pos.ne'
  have hQ₂_ne : Q₂.det ≠ 0 := hQ₂_pos.det_ne_zero
  fin_cases a
  · rw [hsqrt, hdy₂ 0, hdy₂ 1, hQ₂_det, hQ₂_entries.1, hQ₂_entries.2.1]
    change -( |J.det| * Real.sqrt Q₁.det) * _ =
      |J.det| / J.det * (J 0 0 * (-Real.sqrt Q₁.det * _) + J 1 0 * (Real.sqrt Q₁.det * _))
    field_simp [hdet, hQ₁_ne]
    rw [hJ_det_exp]
    ring
  · rw [hsqrt, hdy₂ 0, hdy₂ 1, hQ₂_det, hQ₂_entries.2.1, hQ₂_entries.2.2]
    change |J.det| * Real.sqrt Q₁.det * _ =
      |J.det| / J.det * (J 0 1 * (-Real.sqrt Q₁.det * _) + J 1 1 * (Real.sqrt Q₁.det * _))
    field_simp [hdet, hQ₁_ne]
    rw [hJ_det_exp]
    ring

/-- Pullback of the Hodge-star equation `dx = σ *_q dy` under a local diffeomorphism `φ`. -/
theorem hodgeStar_pullback_eq {q₁ q₂ : Plane → WeylMap.BaseMat} {y₁ x₁ y₂ x₂ : Plane → ℝ}
    {φ : Plane → Plane} {z : Plane} {σ₁ : ℝ}
    (hq₁ : WeylMap.IsPosDef2 (q₁ (φ z)))
    (hmet : (planeJac φ z)ᵀ * q₁ (φ z) * planeJac φ z = q₂ z)
    (hdet : (planeJac φ z).det ≠ 0)
    (hφ_diff : DifferentiableAt ℝ φ z)
    (hy₁_diff : DifferentiableAt ℝ y₁ (φ z))
    (hx₁_diff : DifferentiableAt ℝ x₁ (φ z))
    (hy₂_eq : y₂ =ᶠ[𝓝 z] y₁ ∘ φ)
    (hx₂_eq : x₂ =ᶠ[𝓝 z] x₁ ∘ φ)
    (hhodge₁ : ∀ a : Fin 2, WeylMap.partialP a x₁ (φ z) = σ₁ * WeylMap.hodgeStar q₁ y₁ (φ z) a) :
    ∀ a : Fin 2,
      WeylMap.partialP a x₂ z =
        (σ₁ * (if 0 < (planeJac φ z).det then (1 : ℝ) else -1)) *
          WeylMap.hodgeStar q₂ y₂ z a := by
  intro a
  have hdx₂ : WeylMap.partialP a x₂ z =
      ((planeJac φ z)ᵀ *ᵥ fun c => WeylMap.partialP c x₁ (φ z)) a := by
    rw [WeylMap.partialP_congr hx₂_eq]
    have hcomp := (hx₁_diff.hasFDerivAt.comp z hφ_diff.hasFDerivAt).fderiv
    have hpa : WeylMap.partialP a (x₁ ∘ φ) z = fderiv ℝ (x₁ ∘ φ) z (planeBasis a) := by
      fin_cases a <;> rfl
    rw [hpa, hcomp, ContinuousLinearMap.comp_apply, fderiv_plane_eq_planeJac hφ_diff a]
    have hsplit : (planeJac φ z 0 a, planeJac φ z 1 a) =
        planeJac φ z 0 a • planeBasis 0 + planeJac φ z 1 a • planeBasis 1 := by
      ext <;> simp [planeBasis]
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
    rfl
  rw [hdx₂, hodgeStar_comp_diffeo hq₁ hmet hdet hφ_diff hy₁_diff hy₂_eq a]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, hhodge₁]
  split_ifs <;> ring

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
