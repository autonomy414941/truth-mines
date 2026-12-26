module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.Statement
public import TruthMines.Results.MultiSectorBlackHoleInextendibility.SubBallisticContractingObstruction
import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffineEnergy
import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Completeness
import TruthMines.StrongCosmicCensorship.BoostBivectorAlgebra
import TruthMines.StrongCosmicCensorship.BoundaryChart
import Mathlib.Topology.Compactness.Compact

/-!
# Exterior Timelike-Completeness Boundary Trapping (`C⁰` Under-Graph Localization into `B_int`)

Proves Part 3a of `Claim.multisector_black_hole_w1s_inextendibility`:
adapting **Galloway, Ling & Sbierski** (*Commun. Math. Phys.* **359** (2018), 937–949 /
`arXiv:1704.00353`, Theorems 1 & 3.3), **Sbierski** (`arXiv:2007.12049`, Proposition 2.11), and
**Y. Li** (`hexagon:2612.01235v1`, Proposition 5.3 & §6), for every globally hyperbolic 4D
spacetime `(M, g, T)`, every open future set `B_int ⊆ M` (`IsOpenFutureSet4 T B_int`) whose
exterior is future timelike geodesically complete for trajectories not entering `B_int`
(`IsExteriorTimelikeCompleteOutside4 g T B_int`), and every proper `C⁰` Lorentzian extension
`(M_ext, g_ext, ι)` with `(futureBoundary4 g T g_ext ι).Nonempty`, there exists an adapted
Lipschitz `B_ug : UnderGraphBoundaryChart4 g T g_ext ι` whose entire open under-graph region maps
into `ι '' B_int`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. `(1 / 500)`-Nearly-Minkowski Causal Algebra and Piecewise-Smooth Boundary Chains -/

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
    congr 1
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

end LocalAffineGeodesicAndGluing

end TruthMines.Results.MultiSectorBlackHoleInextendibility
