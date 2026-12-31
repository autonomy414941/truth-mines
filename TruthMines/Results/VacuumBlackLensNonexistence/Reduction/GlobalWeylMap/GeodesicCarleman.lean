module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.ChartVacuum
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.GaussLemma
import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InducedMetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Geodesic-Polar Carleman Unique Continuation for Elliptic Hodge-Star Systems

Proves strong unique continuation for smooth solutions `(y, x)` of `dx = *_q dy` with a smooth
2D Riemannian metric `q` (`q(0) = I₂`): if `(y, x)` vanishes to infinite order at `0`, then
`(y, x)` vanishes identically on a neighborhood of `0`.

The proof uses `GeodesicExponential.intrinsic_gauss_lemma` to pass to geodesic normal coordinates
where `q = dr² + r² a(r, θ)² dθ²` (`a(0, θ) = 1`, `∂_r a(0, θ) = 0`), reducing `dx = *_q dy` to
`∂_t X + b ∂_θ Y = 0`, `∂_t Y - b ∂_θ X = 0` (`t = log r`, `b = 1/a = 1 + O(r²)`) with zero
anti-holomorphic perturbation, followed by a pointwise Carleman divergence inequality with
weight `φ(t) = -λ t + λ e^t` and 1D FTC in `θ ∈ [0, 2π]` and `t ∈ [T, log R]`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff Manifold Matrix Real

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## 1. Bilinear Form on `Plane` and `PseudoRiemannianMetric` on an Open Subset -/

/-- Continuous bilinear form on `Plane = ℝ × ℝ` associated to a `2 × 2` matrix `Q`. -/
def planeBilin (Q : WeylMap.BaseMat) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  let row0 : Plane →L[ℝ] ℝ :=
    Q 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + Q 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let row1 : Plane →L[ℝ] ℝ :=
    Q 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + Q 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight row0 +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight row1

theorem planeBilin_apply (Q : WeylMap.BaseMat) (u v : Plane) :
    planeBilin Q u v =
      u.1 * (Q 0 0 * v.1 + Q 0 1 * v.2) + u.2 * (Q 1 0 * v.1 + Q 1 1 * v.2) := by
  simp [planeBilin]; ring

theorem planeBilin_symm {Q : WeylMap.BaseMat} (hQ : WeylMap.IsPosDef2 Q) (u v : Plane) :
    planeBilin Q u v = planeBilin Q v u := by
  rw [planeBilin_apply, planeBilin_apply, hQ.entry_symm]; ring

theorem planeBilin_nondeg {Q : WeylMap.BaseMat} (hQ : WeylMap.IsPosDef2 Q) :
    Function.Injective (planeBilin Q) := by
  intro u v huv
  have hdiff : planeBilin Q (u - v) (u - v) = 0 := by
    rw [map_sub (planeBilin Q) u v, huv, sub_self, _root_.zero_apply]
  by_contra hne
  have hne0 : (![(u - v).1, (u - v).2] : Fin 2 → ℝ) ≠ 0 := by
    intro h0; apply hne; apply Prod.ext
    · exact sub_eq_zero.mp (congrFun h0 0)
    · exact sub_eq_zero.mp (congrFun h0 1)
  have hpos := hQ.quad_pos hne0
  rw [planeBilin_apply] at hdiff
  have heq : (u - v).1 * (Q 0 0 * (u - v).1 + Q 0 1 * (u - v).2) +
      (u - v).2 * (Q 1 0 * (u - v).1 + Q 1 1 * (u - v).2) =
      ∑ a : Fin 2, ∑ b : Fin 2, Q a b * (![(u - v).1, (u - v).2] a) * (![(u - v).1, (u - v).2] b) := by
    simp [Fin.sum_univ_two]; ring
  linarith

theorem contDiffOn_planeBilin {U : Set Plane} {q : Plane → WeylMap.BaseMat}
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U) :
    ContDiffOn ℝ ∞ (fun z => planeBilin (q z)) U := by
  unfold planeBilin
  have hsm : ∀ (f : Plane → ℝ) (L : Plane →L[ℝ] ℝ),
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (fun z => f z • L) U :=
    fun f L hf => hf.smul contDiffOn_const
  have hrow0 : ContDiffOn ℝ ∞
      (fun z => q z 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + q z 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
    (hsm _ _ (hq_sm 0 0)).add (hsm _ _ (hq_sm 0 1))
  have hrow1 : ContDiffOn ℝ ∞
      (fun z => q z 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + q z 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
    (hsm _ _ (hq_sm 1 0)).add (hsm _ _ (hq_sm 1 1))
  have hfst : ContDiff ℝ ∞
      ((ContinuousLinearMap.smulRightL ℝ Plane (Plane →L[ℝ] ℝ)) (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    ContinuousLinearMap.contDiff _
  have hsnd : ContDiff ℝ ∞
      ((ContinuousLinearMap.smulRightL ℝ Plane (Plane →L[ℝ] ℝ)) (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    ContinuousLinearMap.contDiff _
  exact (hfst.comp_contDiffOn hrow0).add (hsnd.comp_contDiffOn hrow1)

private theorem opens_chartAt_source (Ω : TopologicalSpace.Opens Plane) (p y : Ω) :
    y ∈ (chartAt Plane p).source := by
  change y ∈ ((chartAt Plane p.1).subtypeRestr ⟨p⟩).source
  simp [OpenPartialHomeomorph.subtypeRestr_source]

private theorem mfderiv_opens_val (Ω : TopologicalSpace.Opens Plane) (p : Ω) (v : Plane) :
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (Subtype.val : Ω → Plane) p v = v := by
  have h : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (Subtype.val : Ω → Plane) p
      (ContinuousLinearMap.id ℝ Plane) := by
    refine ⟨continuousAt_subtype_val, ?_⟩
    have h1 : HasFDerivWithinAt (fun x : Plane => x) (ContinuousLinearMap.id ℝ Plane) Set.univ p.1 :=
      (hasFDerivAt_id p.1).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) p (Subtype.val : Ω → Plane))
        (ContinuousLinearMap.id ℝ Plane) Set.univ p.1 := by
      refine h1.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ω.2.mem_nhds p.2)] with y hy
        exact congrArg Subtype.val ((chartAt Plane p).left_inv (opens_chartAt_source Ω p ⟨y, hy⟩))
      · exact congrArg Subtype.val ((chartAt Plane p).left_inv (mem_chart_source Plane p))
    convert h2 using 1
    · apply ContinuousLinearMap.ext; intro w; rfl
    · simp
    · rfl
  rw [h.mfderiv]; rfl

/-- Product rule for `HasDerivAt` into `Plane = ℝ × ℝ`. -/
lemma hasDerivAt_prodMk {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  have h1 := hf.hasFDerivAt.prodMk hg.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  convert h1 using 1
  apply ContinuousLinearMap.ext; intro s; ext <;> simp

/-- Construct a `PseudoRiemannianMetric 𝓘(ℝ, Plane)` on an open subset `Ω : TopologicalSpace.Opens Plane`
from a smooth positive-definite `2 × 2` matrix field `q`. -/
def openPlaneMetric (Ω : TopologicalSpace.Opens Plane) (q : Plane → WeylMap.BaseMat)
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) Ω.1)
    (hq_pos : ∀ z ∈ Ω.1, WeylMap.IsPosDef2 (q z)) :
    PseudoRiemannianMetric 𝓘(ℝ, Plane) Ω where
  form p := planeBilin (q p.1)
  smooth_form := by
    refine AtlasChart.bilinearSection_smooth_of_fields (fun x : Ω => planeBilin (q x.1)) fun c hc s hs u v => ?_
    have hcm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ c c.source :=
      contMDiffOn_of_mem_maximalAtlas hc
    have hcms : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ c.symm c.target :=
      contMDiffOn_symm_of_mem_maximalAtlas hc
    let φ : Plane → Plane := fun y => (c.symm y).1
    have hφ_sm : ContDiffOn ℝ ∞ φ c.target :=
      contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn hcms)
    have hfield_eq : ∀ p ∈ c.source, ∀ w : Plane,
        (AtlasChart.field c w p : Plane) = fderiv ℝ φ (c p) w := by
      intro p hp w
      have hp_t : c p ∈ c.target := c.map_source hp
      have h1 := AtlasChart.field_eq_inverse_derivative c hc hp_t w
      rw [c.left_inv hp] at h1
      rw [h1]
      have hcomp := mfderiv_comp (c p) ((contMDiff_subtype_val (n := ∞) (c.symm (c p))).mdifferentiableAt (by simp))
        ((hcms.contMDiffAt (c.open_target.mem_nhds hp_t)).mdifferentiableAt (by simp))
      have hval := DFunLike.congr_fun hcomp w
      change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ (c p) w =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (Subtype.val : Ω → Plane) (c.symm (c p))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) c.symm (c p) w) at hval
      rw [mfderiv_opens_val] at hval
      have hmf : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ (c p) w = fderiv ℝ φ (c p) w := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [← hmf]
      exact hval.symm
    have hcs_t : c s ∈ c.target := c.map_source hs
    have hφ_at : ContDiffAt ℝ ∞ φ (c s) := hφ_sm.contDiffAt (c.open_target.mem_nhds hcs_t)
    have hvc : ∀ w : Plane, ContDiffAt ℝ ∞ (fun y => fderiv ℝ φ y w) (c s) := fun w =>
      (hφ_at.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := w))
    have hq_φ : ∀ a b : Fin 2, ContDiffAt ℝ ∞ (fun y => q (φ y) a b) (c s) := fun a b =>
      ContDiffAt.comp (g := fun z => q z a b) (c s)
        ((hq_sm a b).contDiffAt (Ω.2.mem_nhds (c.symm (c s)).2)) hφ_at
    have hvc1 : ∀ w : Plane, ContDiffAt ℝ ∞ (fun y => (fderiv ℝ φ y w).1) (c s) :=
      fun w => (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp (c s) (hvc w)
    have hvc2 : ∀ w : Plane, ContDiffAt ℝ ∞ (fun y => (fderiv ℝ φ y w).2) (c s) :=
      fun w => (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp (c s) (hvc w)
    have hF_sm : ContDiffAt ℝ ∞
        (fun y => (planeBilin (q (φ y)) (fderiv ℝ φ y u)) (fderiv ℝ φ y v)) (c s) := by
      have heq : (fun y => (planeBilin (q (φ y)) (fderiv ℝ φ y u)) (fderiv ℝ φ y v)) =
          fun y =>
            (fderiv ℝ φ y u).1 * (q (φ y) 0 0 * (fderiv ℝ φ y v).1 + q (φ y) 0 1 * (fderiv ℝ φ y v).2) +
            (fderiv ℝ φ y u).2 * (q (φ y) 1 0 * (fderiv ℝ φ y v).1 + q (φ y) 1 1 * (fderiv ℝ φ y v).2) := by
        funext y; exact planeBilin_apply _ _ _
      rw [heq]
      exact ((hvc1 u).mul (((hq_φ 0 0).mul (hvc1 v)).add ((hq_φ 0 1).mul (hvc2 v)))).add
        ((hvc2 u).mul (((hq_φ 1 0).mul (hvc1 v)).add ((hq_φ 1 1).mul (hvc2 v))))
    have hpair : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞
        (fun p : Ω => (planeBilin (q (φ (c p))) (fderiv ℝ φ (c p) u)) (fderiv ℝ φ (c p) v)) s :=
      (contMDiffAt_iff_contDiffAt.mpr hF_sm).comp s (hcm.contMDiffAt (c.open_source.mem_nhds hs))
    refine hpair.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hs] with p hp
    have hφcp : φ (c p) = p.1 := congrArg Subtype.val (c.left_inv hp)
    rw [hfield_eq p hp u, hfield_eq p hp v, hφcp]
    rfl
  symmetric p u v := planeBilin_symm (hq_pos p.1 p.2) u v
  nondegenerate p := planeBilin_nondeg (hq_pos p.1 p.2)

/-! ## 2. Geodesic Normal Coordinates via `intrinsic_gauss_lemma` -/

/-- Existence of 2D geodesic normal coordinates around `0 ∈ U` where `q 0 = 1`:
`φ : Plane → Plane` is a smooth diffeomorphism on `Metric.ball 0 r₀` with `φ 0 = 0`,
`fderiv φ 0 = id`, `det (planeJac φ v) > 0`, radial isometry `vᵀ (q_exp v) w = ⟨v, w⟩`,
and vanishing first derivative `fderiv q_exp 0 = 0`. -/
theorem exists_geodesic_normal_coords {U : Set Plane} (hU : IsOpen U) (h0 : (0 : Plane) ∈ U)
    {q : Plane → WeylMap.BaseMat}
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, WeylMap.IsPosDef2 (q z))
    (hq0 : q 0 = 1) :
    ∃ (φ : Plane → Plane) (q_exp : Plane → WeylMap.BaseMat) (r₀ : ℝ),
      0 < r₀ ∧
      ContDiffOn ℝ ∞ φ (Metric.ball 0 r₀) ∧
      φ 0 = 0 ∧
      MapsTo φ (Metric.ball 0 r₀) U ∧
      (∀ v ∈ Metric.ball 0 r₀, 0 < (planeJac φ v).det) ∧
      (∀ v ∈ Metric.ball 0 r₀, q_exp v = (planeJac φ v)ᵀ * q (φ v) * planeJac φ v) ∧
      (∀ a b, ContDiffOn ℝ ∞ (fun v => q_exp v a b) (Metric.ball 0 r₀)) ∧
      (∀ v ∈ Metric.ball 0 r₀, WeylMap.IsPosDef2 (q_exp v)) ∧
      q_exp 0 = 1 ∧
      (∀ a b, fderiv ℝ (fun v => q_exp v a b) 0 = 0) ∧
      (∀ v ∈ Metric.ball 0 r₀, ∀ w : Plane,
        planeBilin (q_exp v) v w = v.1 * w.1 + v.2 * w.2) ∧
      (∀ r, 0 < r → r ≤ r₀ → ∃ δ > 0, Metric.ball (0 : Plane) δ ⊆ φ '' Metric.ball 0 r) := by
  let Ω : TopologicalSpace.Opens Plane := ⟨U, hU⟩
  let g := openPlaneMetric Ω q hq_sm hq_pos
  obtain ⟨D, exp, r₁, _, _, _, hr₁, hsrc, hexp0, hsm, hsmi, hder0, _, hgauss, _, hjet0⟩ :=
    GeodesicExponential.intrinsic_gauss_lemma g ⟨0, h0⟩
  let φ : Plane → Plane := fun v => (exp v).1
  have hφ_sm : ContDiffOn ℝ ∞ φ (Metric.ball 0 r₁) := by
    have h1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ (Metric.ball 0 r₁) :=
      contMDiff_subtype_val.comp_contMDiffOn (hsrc ▸ hsm)
    rwa [contMDiffOn_iff_contDiffOn] at h1
  have hφ0 : φ 0 = 0 := congrArg Subtype.val hexp0
  have hφ_maps : MapsTo φ (Metric.ball 0 r₁) U := fun v _ => (exp v).2
  have hφ_deriv0 : fderiv ℝ φ 0 = ContinuousLinearMap.id ℝ Plane := by
    apply ContinuousLinearMap.ext; intro t
    have hcomp := mfderiv_comp (0 : Plane)
      ((contMDiff_subtype_val (n := ∞) (exp 0)).mdifferentiableAt (by simp))
      ((hsm.contMDiffAt ((hsrc ▸ Metric.isOpen_ball).mem_nhds (hsrc ▸ Metric.mem_ball_self hr₁))).mdifferentiableAt (by simp))
    have hval := DFunLike.congr_fun hcomp t
    have h1 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ 0 t =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (Subtype.val : Ω → Plane) (exp 0)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) 0 t) := hval
    have h2 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) 0 t = t := by
      rw [hder0]; rfl
    rw [h2, mfderiv_opens_val] at h1
    have hmf : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ 0 t = fderiv ℝ φ 0 t := by
      rw [mfderiv_eq_fderiv]; rfl
    exact hmf.symm.trans h1
  have hJ0 : planeJac φ 0 = 1 := by
    ext a b
    have h1 := fderiv_plane_eq_planeJac
      ((hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))).differentiableAt (by simp)) b
    rw [hφ_deriv0, ContinuousLinearMap.id_apply] at h1
    fin_cases a <;> fin_cases b <;>
    · simp only [planeBasis] at h1
      first | exact (congrArg Prod.fst h1).symm | exact (congrArg Prod.snd h1).symm
  -- Shrink `r₀ ≤ r₁` so `0 < (planeJac φ v).det` on `Metric.ball 0 r₀`
  have hdet_cont : ContinuousOn (fun v => (planeJac φ v).det) (Metric.ball 0 r₁) := by
    have hent : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun v => planeJac φ v a b) (Metric.ball 0 r₁) := by
      intro a b v hv
      have hfd := (hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).fderiv_right (m := ∞) (by simp)
      have hcomp := hfd.clm_apply (contDiffAt_const (c := planeBasis b))
      have hproj : ContDiffAt ℝ ∞ (fun w => match a with
          | 0 => (fderiv ℝ φ w (planeBasis b)).1
          | 1 => (fderiv ℝ φ w (planeBasis b)).2) v := by
        fin_cases a
        · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp v hcomp
        · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp v hcomp
      refine hproj.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hv)] with w hw
        have hd := (hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
        fin_cases a
        · exact (congrArg Prod.fst (fderiv_plane_eq_planeJac hd b)).symm
        · exact (congrArg Prod.snd (fderiv_plane_eq_planeJac hd b)).symm
      · have hd := (hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
        fin_cases a
        · exact (congrArg Prod.fst (fderiv_plane_eq_planeJac hd b)).symm
        · exact (congrArg Prod.snd (fderiv_plane_eq_planeJac hd b)).symm
    exact (((hent 0 0).continuousOn.mul (hent 1 1).continuousOn).sub
      ((hent 0 1).continuousOn.mul (hent 1 0).continuousOn)).congr (fun v _ => by simp [Matrix.det_fin_two])
  have hdet0 : 0 < (planeJac φ 0).det := by rw [hJ0, Matrix.det_one]; norm_num
  have hnhds_det : {v : Plane | 0 < (planeJac φ v).det} ∈ 𝓝 (0 : Plane) :=
    (hdet_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hdet0)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hnhds_det
  let r₀ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hsub1 : Metric.ball (0 : Plane) r₀ ⊆ Metric.ball 0 r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub2 : Metric.ball (0 : Plane) r₀ ⊆ Metric.ball 0 r₂ := Metric.ball_subset_ball (min_le_right _ _)
  let q_exp : Plane → WeylMap.BaseMat := fun v => (planeJac φ v)ᵀ * q (φ v) * planeJac φ v
  have hq_exp_apply : ∀ v ∈ Metric.ball 0 r₀, ∀ u w : Plane,
      planeBilin (q_exp v) u w =
        g.form (exp v) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) v u)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) v w) := by
    intro v hv u w
    have hv1 : v ∈ Metric.ball 0 r₁ := hsub1 hv
    have hdφ : DifferentiableAt ℝ φ v :=
      (hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hv1)).differentiableAt (by simp)
    have hmf_exp : ∀ t : Plane,
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) v t = fderiv ℝ φ v t := by
      intro t
      have hcomp := mfderiv_comp v
        ((contMDiff_subtype_val (n := ∞) (exp v)).mdifferentiableAt (by simp))
        ((hsm.contMDiffAt ((hsrc ▸ Metric.isOpen_ball).mem_nhds (hsrc ▸ hv1))).mdifferentiableAt (by simp))
      have hval := DFunLike.congr_fun hcomp t
      change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ v t =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (Subtype.val : Ω → Plane) (exp v)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) v t) at hval
      rw [mfderiv_opens_val] at hval
      have hmf : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ v t = fderiv ℝ φ v t := by
        rw [mfderiv_eq_fderiv]; rfl
      exact hval.symm.trans hmf
    have hvec : ∀ t : Plane,
        fderiv ℝ φ v t =
          (planeJac φ v 0 0 * t.1 + planeJac φ v 0 1 * t.2,
           planeJac φ v 1 0 * t.1 + planeJac φ v 1 1 * t.2) := by
      intro t
      have hs : t = t.1 • planeBasis 0 + t.2 • planeBasis 1 := by ext <;> simp [planeBasis]
      conv_lhs => rw [hs]
      rw [map_add, map_smul, map_smul, fderiv_plane_eq_planeJac hdφ 0, fderiv_plane_eq_planeJac hdφ 1]
      ext <;> simp <;> ring
    change planeBilin (q_exp v) u w = planeBilin (q (φ v)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) v u)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) v w)
    rw [hmf_exp u, hmf_exp w, hvec u, hvec w, planeBilin_apply, planeBilin_apply]
    simp only [q_exp, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  -- Check `fderiv q_exp 0 = 0` from `hjet0 : fderiv ℝ (AtlasChart.metricInChart g exp.symm) 0 = 0`
  have hq_exp_jet0 : ∀ a b : Fin 2, fderiv ℝ (fun v => q_exp v a b) 0 = 0 := by
    intro a b
    have hc_atlas : exp.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ Ω :=
      OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn exp.symm hsmi hsm
    have hev : (fun v => q_exp v a b) =ᶠ[𝓝 (0 : Plane)]
        (fun v => AtlasChart.metricInChart g exp.symm v (planeBasis a) (planeBasis b)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with v hv
      have hv_t : v ∈ exp.symm.target := by change v ∈ exp.source; rw [hsrc]; exact hsub1 hv
      have h1 : q_exp v a b = planeBilin (q_exp v) (planeBasis a) (planeBasis b) := by
        fin_cases a <;> fin_cases b <;> simp [planeBilin_apply, planeBasis]
      rw [h1, hq_exp_apply v hv (planeBasis a) (planeBasis b)]
      have hfe : ∀ w : Plane, AtlasChart.field exp.symm w (exp v) =
          mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) v w := fun w =>
        AtlasChart.field_eq_inverse_derivative exp.symm hc_atlas hv_t w
      change g.form (exp v) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) v (planeBasis a))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (exp : Plane → Ω) v (planeBasis b)) =
        g.form (exp v) (AtlasChart.field exp.symm (planeBasis a) (exp v))
          (AtlasChart.field exp.symm (planeBasis b) (exp v))
      rw [hfe (planeBasis a), hfe (planeBasis b)]
    rw [hev.fderiv_eq]
    let P := (ContinuousLinearMap.apply ℝ ℝ (planeBasis b)).comp
      (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) (planeBasis a))
    have hmd := ((AtlasChart.metricInChart_smooth g exp.symm hc_atlas).contDiffAt
      ((hsrc ▸ Metric.isOpen_ball).mem_nhds (hsrc ▸ Metric.mem_ball_self hr₁))).differentiableAt (by simp)
    have hcomp := (P.hasFDerivAt.comp (0 : Plane) hmd.hasFDerivAt).fderiv
    change fderiv ℝ (P ∘ AtlasChart.metricInChart g exp.symm) 0 = 0
    rw [hcomp, hjet0, ContinuousLinearMap.comp_zero]
  -- Check `q_exp` smoothness and positive definiteness on `Metric.ball 0 r₀`
  have hq_exp_sm : ∀ a b, ContDiffOn ℝ ∞ (fun v => q_exp v a b) (Metric.ball 0 r₀) := by
    have hentJ : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun v => planeJac φ v a b) (Metric.ball 0 r₀) := by
      intro a b v hv
      have hfd := (hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub1 hv))).fderiv_right (m := ∞) (by simp)
      have hcomp := hfd.clm_apply (contDiffAt_const (c := planeBasis b))
      have hproj : ContDiffAt ℝ ∞ (fun w => match a with
          | 0 => (fderiv ℝ φ w (planeBasis b)).1
          | 1 => (fderiv ℝ φ w (planeBasis b)).2) v := by
        fin_cases a
        · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp v hcomp
        · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp v hcomp
      refine hproj.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hv)] with w hw
        have hd := (hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub1 hw))).differentiableAt (by simp)
        fin_cases a
        · exact (congrArg Prod.fst (fderiv_plane_eq_planeJac hd b)).symm
        · exact (congrArg Prod.snd (fderiv_plane_eq_planeJac hd b)).symm
      · have hd := (hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub1 hv))).differentiableAt (by simp)
        fin_cases a
        · exact (congrArg Prod.fst (fderiv_plane_eq_planeJac hd b)).symm
        · exact (congrArg Prod.snd (fderiv_plane_eq_planeJac hd b)).symm
    have hq_comp : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun v => q (φ v) a b) (Metric.ball 0 r₀) :=
      fun a b => (hq_sm a b).comp (hφ_sm.mono hsub1) (fun v hv => hφ_maps (hsub1 hv))
    intro a b
    have heq : (fun v => q_exp v a b) = fun v =>
        (planeJac φ v 0 a * q (φ v) 0 0 + planeJac φ v 1 a * q (φ v) 1 0) * planeJac φ v 0 b +
        (planeJac φ v 0 a * q (φ v) 0 1 + planeJac φ v 1 a * q (φ v) 1 1) * planeJac φ v 1 b := by
      funext v
      simp only [q_exp, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [heq]
    exact ((((hentJ 0 a).mul (hq_comp 0 0)).add ((hentJ 1 a).mul (hq_comp 1 0))).mul (hentJ 0 b)).add
      ((((hentJ 0 a).mul (hq_comp 0 1)).add ((hentJ 1 a).mul (hq_comp 1 1))).mul (hentJ 1 b))
  have hq_exp_pos : ∀ v ∈ Metric.ball 0 r₀, WeylMap.IsPosDef2 (q_exp v) := by
    intro v hv
    have hqv := hq_pos (φ v) (hφ_maps (hsub1 hv))
    have hJdet : 0 < (planeJac φ v).det := hr₂_sub (hsub2 hv)
    refine ⟨?_, ?_, ?_⟩
    · simp only [q_exp, Matrix.transpose_mul, Matrix.transpose_transpose, hqv.symm, Matrix.mul_assoc]
    · have hv_ne : planeJac φ v *ᵥ ![1, 0] ≠ 0 := by
        intro h0
        have := congrArg ((planeJac φ v)⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJdet.ne'),
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        have := congrFun this 0; norm_num at this
      have hpos := hqv.quad_pos hv_ne
      have heq : q_exp v 0 0 =
          ∑ a : Fin 2, ∑ b : Fin 2, q (φ v) a b * (planeJac φ v *ᵥ ![1, 0]) a * (planeJac φ v *ᵥ ![1, 0]) b := by
        simp [q_exp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]; ring
      rwa [heq]
    · simp only [q_exp, Matrix.det_mul, Matrix.det_transpose]
      exact mul_pos (mul_pos hJdet hqv.det_pos) hJdet
  -- For every `0 < r ≤ r₀`, `φ '' Metric.ball 0 r` is open and contains `0`
  have himg_open : ∀ r, 0 < r → r ≤ r₀ → ∃ δ > 0, Metric.ball (0 : Plane) δ ⊆ φ '' Metric.ball 0 r := by
    intro r hr hrle
    have hopen_sub : IsOpen (exp '' Metric.ball 0 r) := by
      have heq : exp '' Metric.ball 0 r = exp.target ∩ exp.symm ⁻¹' Metric.ball 0 r := by
        ext p; constructor
        · rintro ⟨v, hv, rfl⟩
          have hv1 : v ∈ Metric.ball 0 r₁ := hsub1 (Metric.ball_subset_ball hrle hv)
          exact ⟨exp.map_source (hsrc ▸ hv1), by simpa [exp.left_inv (hsrc ▸ hv1)] using hv⟩
        · rintro ⟨hp, hpv⟩
          exact ⟨exp.symm p, hpv, exp.right_inv hp⟩
      rw [heq]
      exact exp.continuousOn_symm.isOpen_inter_preimage exp.open_target Metric.isOpen_ball
    have hopen_U : IsOpen ((Subtype.val : Ω → Plane) '' (exp '' Metric.ball 0 r)) :=
      hU.isOpenMap_subtype_val _ hopen_sub
    have hopen_φ : IsOpen (φ '' Metric.ball 0 r) := by simpa [Set.image_image, φ] using hopen_U
    exact Metric.isOpen_iff.mp hopen_φ 0 ⟨0, Metric.mem_ball_self hr, hφ0⟩
  refine ⟨φ, q_exp, r₀, hr₀, hφ_sm.mono hsub1, hφ0, fun v hv => hφ_maps (hsub1 hv),
    fun v hv => hr₂_sub (hsub2 hv), fun _ _ => rfl, hq_exp_sm, hq_exp_pos, ?_, hq_exp_jet0, ?_, himg_open⟩
  · simp [q_exp, hJ0, hφ0, hq0]
  · intro v hv w
    rw [hq_exp_apply v hv v w]
    have hg := hgauss v (hsrc ▸ hsub1 hv) 1 w
    simp only [one_smul] at hg
    rw [hg]
    change planeBilin (q 0) v w = v.1 * w.1 + v.2 * w.2
    rw [hq0, planeBilin_apply]
    simp

/-! ## 3. Infinite-Order Vanishing Implies Polynomial Decay `O(‖v‖^N)` for Every `N` -/

/-- If a smooth function `f : Plane → ℝ` on an open ball `Metric.ball 0 r₀` vanishes to infinite
order at `0`, then for every `N : ℕ` and `0 < r₁ < r₀`, there exists `C ≥ 0` such that
`|f v| ≤ C * ‖v‖^N` for all `v ∈ Metric.closedBall 0 r₁`. -/
theorem norm_pow_bound_of_infinite_vanishing {f : Plane → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf_sm : ContDiffOn ℝ ∞ f (Metric.ball 0 r₀))
    (hinf : ∀ k : ℕ, iteratedFDeriv ℝ k f 0 = 0)
    (N : ℕ) {r₁ : ℝ} (_hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Metric.closedBall (0 : Plane) r₁, |f v| ≤ C * ‖v‖ ^ N := by
  induction N generalizing f with
  | zero =>
    have hcomp : IsCompact (Metric.closedBall (0 : Plane) r₁) := isCompact_closedBall 0 r₁
    have hcont : ContinuousOn (fun v => |f v|) (Metric.closedBall (0 : Plane) r₁) :=
      (hf_sm.mono (Metric.closedBall_subset_ball hr₁_lt)).continuousOn.abs
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
    refine ⟨max C 0, le_max_right _ _, fun v hv => ?_⟩
    have h1 := hC v hv
    simp only [Real.norm_eq_abs, abs_abs] at h1
    simpa using h1.trans (le_max_left C 0)
  | succ n ih =>
    -- Both first partials `∂_0 f, ∂_1 f` are `C^∞` on `Metric.ball 0 r₀` and vanish to infinite order at `0`
    have hpart_sm : ∀ a : Fin 2, ContDiffOn ℝ ∞ (WeylMap.partialP a f) (Metric.ball 0 r₀) := by
      intro a z hz
      have hfd := (hf_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
      have hcomp := hfd.clm_apply (contDiffAt_const (c := planeBasis a))
      refine hcomp.contDiffWithinAt.congr (fun w _ => ?_) ?_
      · fin_cases a <;> rfl
      · fin_cases a <;> rfl
    have hpart_inf : ∀ a : Fin 2, ∀ k : ℕ, iteratedFDeriv ℝ k (WeylMap.partialP a f) 0 = 0 := by
      intro a k
      -- `iteratedFDeriv ℝ k (fun w => fderiv ℝ f w (planeBasis a)) 0 = 0` since `iteratedFDeriv ℝ (k+1) f 0 = 0`
      have heq_f : WeylMap.partialP a f = fun w => fderiv ℝ f w (planeBasis a) := by
        funext w; fin_cases a <;> rfl
      rw [heq_f]
      have hev : (fun w => fderiv ℝ f w (planeBasis a)) =
          (ContinuousLinearMap.apply ℝ ℝ (planeBasis a)) ∘ (fderiv ℝ f) := rfl
      rw [hev]
      have hcd_fd : ContDiffAt ℝ k (fderiv ℝ f) 0 :=
        ((hf_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).fderiv_right (m := ∞)
          (by simp)).of_le (by simp)
      rw [(ContinuousLinearMap.apply ℝ ℝ (planeBasis a)).iteratedFDeriv_comp_left hcd_fd le_rfl]
      ext m
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, _root_.zero_apply]
      have hconn : iteratedFDeriv ℝ k (fderiv ℝ f) 0 m (planeBasis a) =
          iteratedFDeriv ℝ (k + 1) f 0 (Fin.snoc m (planeBasis a)) := by
        rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
      rw [hconn, hinf (k + 1)]
      rfl
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := ih (hpart_sm 0) (hpart_inf 0)
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih (hpart_sm 1) (hpart_inf 1)
    have hf0 : f 0 = 0 := by
      have h0 := hinf 0
      have := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Plane) ℝ => M Fin.elim0) h0
      simpa [iteratedFDeriv_zero_apply] using this
    refine ⟨C₀ + C₁, add_nonneg hC₀_nn hC₁_nn, fun v hv => ?_⟩
    -- Apply 1D MVT to `g(t) := f (t • v)` on `[0, 1]`
    let g : ℝ → ℝ := fun t => f (t • v)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (v.1 * WeylMap.partialP 0 f (t • v) + v.2 * WeylMap.partialP 1 f (t • v)) t := by
      intro t ht
      have hmem : t • v ∈ Metric.ball (0 : Plane) r₀ := by
        have h1 : ‖t • v‖ ≤ r₁ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          have hv_le : ‖v‖ ≤ r₁ := by simpa using hv
          nlinarith [ht.2, norm_nonneg v]
        simpa using lt_of_le_of_lt h1 hr₁_lt
      have hdf : DifferentiableAt ℝ f (t • v) :=
        (hf_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
      have hline : HasDerivAt (fun s : ℝ => s • v) v t := by
        simpa using (hasDerivAt_id' t).smul_const v
      have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t hline
      have hsplit : v = v.1 • planeBasis 0 + v.2 • planeBasis 1 := by ext <;> simp [planeBasis]
      have heval : fderiv ℝ f (t • v) v =
          v.1 * WeylMap.partialP 0 f (t • v) + v.2 * WeylMap.partialP 1 f (t • v) := by
        nth_rw 2 [hsplit]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
      rwa [heval] at hcomp
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g zero_lt_one
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    have hderiv_c : deriv g c =
        v.1 * WeylMap.partialP 0 f (c • v) + v.2 * WeylMap.partialP 1 f (c • v) :=
      (hg_deriv c ⟨hc.1.le, hc.2.le⟩).deriv
    have hfv : f v = deriv g c := by
      have : g 1 - g 0 = f v := by simp [g, hf0]
      linarith
    have hc_mem : c • v ∈ Metric.closedBall (0 : Plane) r₁ := by
      have h1 : ‖c • v‖ ≤ r₁ := by
        rw [norm_smul, Real.norm_of_nonneg hc.1.le]
        have hv_le : ‖v‖ ≤ r₁ := by simpa using hv
        nlinarith [hc.2.le, norm_nonneg v]
      simpa using h1
    have hnorm_cv : ‖c • v‖ ^ n ≤ ‖v‖ ^ n := by
      rw [norm_smul, Real.norm_of_nonneg hc.1.le]
      exact pow_le_pow_left₀ (mul_nonneg hc.1.le (norm_nonneg v))
        (by nlinarith [hc.2.le, norm_nonneg v]) n
    have hv1 : |v.1| ≤ ‖v‖ := by
      have := norm_fst_le v; simpa [Real.norm_eq_abs] using this
    have hv2 : |v.2| ≤ ‖v‖ := by
      have := norm_snd_le v; simpa [Real.norm_eq_abs] using this
    rw [hfv, hderiv_c]
    calc |v.1 * WeylMap.partialP 0 f (c • v) + v.2 * WeylMap.partialP 1 f (c • v)|
        ≤ |v.1| * |WeylMap.partialP 0 f (c • v)| + |v.2| * |WeylMap.partialP 1 f (c • v)| := by
          simpa [abs_mul] using
            abs_add_le (v.1 * WeylMap.partialP 0 f (c • v)) (v.2 * WeylMap.partialP 1 f (c • v))
      _ ≤ ‖v‖ * (C₀ * ‖c • v‖ ^ n) + ‖v‖ * (C₁ * ‖c • v‖ ^ n) := by
          gcongr
          · exact hC₀ _ hc_mem
          · exact hC₁ _ hc_mem
      _ ≤ ‖v‖ * (C₀ * ‖v‖ ^ n) + ‖v‖ * (C₁ * ‖v‖ ^ n) := by
          gcongr
      _ = (C₀ + C₁) * ‖v‖ ^ (n + 1) := by rw [pow_succ]; ring

/-! ## 4. Elementary `C¹` Cutoff and Pointwise Carleman Divergence Inequality -/

/-- Explicit `C¹` cutoff on `ℝ`: `1` for `s ≤ 0`, `0` for `s ≥ 1`, `(1 - s²)²` on `[0, 1]`. -/
def cutoffUnit (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if 1 ≤ s then 0 else (1 - s ^ 2) ^ 2

def cutoffUnitDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else -4 * s * (1 - s ^ 2)

theorem hasDerivAt_cutoffUnit (s : ℝ) : HasDerivAt cutoffUnit (cutoffUnitDeriv s) s := by
  by_cases h0 : s < 0
  · have hev : cutoffUnit =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h0] with u hu
      simp [cutoffUnit, hu.le]
    have h1 := (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
    simpa [cutoffUnitDeriv, h0.le] using h1
  · by_cases h0eq : s = 0
    · subst h0eq
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [cutoffUnit, cutoffUnitDeriv, le_refl, ↓reduceIte, zero_add]
      have hbd : ∀ t : ℝ, |t| < 1 → |t⁻¹ * ((if t ≤ 0 then 1 else if 1 ≤ t then 0 else (1 - t ^ 2) ^ 2) - 1)| ≤ 2 * |t| := by
        intro t ht
        by_cases htle : t ≤ 0
        · simp [htle]
        · have htpos : 0 < t := not_le.mp htle
          have htlt1 : t < 1 := (abs_lt.mp ht).2
          simp only [not_le.mpr htpos, ↓reduceIte, not_le.mpr htlt1]
          have heq : t⁻¹ * ((1 - t ^ 2) ^ 2 - 1) = t * (t ^ 2 - 2) := by
            field_simp [htpos.ne']; ring
          rw [heq, abs_mul, abs_of_pos htpos]
          have h1 : |t ^ 2 - 2| ≤ 2 := by
            rw [abs_le]; constructor <;> nlinarith [htpos, htlt1]
          nlinarith
      refine squeeze_zero_norm' ?_
        (by simpa using ((continuous_const (y := (2 : ℝ))).mul continuous_abs).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))] with t ht
      have hlt : |t| < 1 := by simpa [Real.dist_eq] using ht
      simpa [Real.norm_eq_abs, smul_eq_mul] using hbd t hlt
    · have hspos : 0 < s := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0eq)
      by_cases h1 : s < 1
      · have hev : cutoffUnit =ᶠ[𝓝 s] fun u => (1 - u ^ 2) ^ 2 := by
          filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds ⟨hspos, h1⟩] with u ⟨hu0, hu1⟩
          simp [cutoffUnit, not_le.mpr hu0, not_le.mpr hu1]
        have hd : HasDerivAt (fun u : ℝ => (1 - u ^ 2) ^ 2) (-4 * s * (1 - s ^ 2)) s := by
          have hinner : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (0 - (2 : ℕ) * s ^ (2 - 1)) s :=
            (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
          convert hinner.pow 2 using 1; ring
        have hres := hd.congr_of_eventuallyEq hev
        simpa [cutoffUnitDeriv, not_le.mpr hspos, not_le.mpr h1] using hres
      · by_cases h1eq : s = 1
        · subst h1eq
          rw [hasDerivAt_iff_tendsto_slope_zero]
          simp only [cutoffUnit, cutoffUnitDeriv, show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte, sub_zero]
          have hbd : ∀ t : ℝ, |t| < 1 / 2 →
              |t⁻¹ * (if 1 + t ≤ 0 then 1 else if 1 ≤ 1 + t then 0 else (1 - (1 + t) ^ 2) ^ 2)| ≤ 9 * |t| := by
            intro t ht
            have ht_gt : -(1 / 2 : ℝ) < t := (abs_lt.mp ht).1
            have ht_lt : t < 1 / 2 := (abs_lt.mp ht).2
            have hpos1 : ¬ 1 + t ≤ 0 := by linarith
            simp only [hpos1, ↓reduceIte]
            by_cases hge : 1 ≤ 1 + t
            · simp [hge]
            · have htneg : t < 0 := by linarith
              simp only [hge, ↓reduceIte]
              have heq : t⁻¹ * (1 - (1 + t) ^ 2) ^ 2 = t * (2 + t) ^ 2 := by
                field_simp [htneg.ne]; ring
              rw [heq, abs_mul, abs_of_neg htneg]
              have h1 : |(2 + t) ^ 2| ≤ 9 := by
                rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
              nlinarith
          refine squeeze_zero_norm' ?_
            (by simpa using ((continuous_const (y := (9 : ℝ))).mul continuous_abs).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
          filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))] with t ht
          have hlt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
          simpa [Real.norm_eq_abs, smul_eq_mul] using hbd t hlt
        · have hsgt : 1 < s := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1eq)
          have hev : cutoffUnit =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hsgt] with u hu
            have hu1 : 1 < u := hu
            simp [cutoffUnit, show ¬ u ≤ 0 by linarith, hu1.le]
          have hres := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
          simpa [cutoffUnitDeriv, show ¬ s ≤ 0 by linarith, hsgt.le] using hres

theorem continuous_cutoffUnitDeriv : Continuous cutoffUnitDeriv := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases h0 : s < 0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds h0] with u hu
    simp [cutoffUnitDeriv, hu.le]
  · by_cases h1 : 1 < s
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds h1] with u hu
      have hu1 : 1 < u := hu
      simp [cutoffUnitDeriv, show ¬ u ≤ 0 by linarith, hu1.le]
    · have hcont_poly : Continuous (fun u : ℝ => -4 * u * (1 - u ^ 2)) := by fun_prop
      have hmin : cutoffUnitDeriv = fun u => -4 * (max 0 (min 1 u)) * (1 - (max 0 (min 1 u)) ^ 2) := by
        funext u
        unfold cutoffUnitDeriv
        by_cases hu0 : u ≤ 0
        · simp [hu0, min_eq_right (hu0.trans zero_le_one)]
        · by_cases hu1 : 1 ≤ u
          · simp [hu0, hu1]
          · have hlt0 : 0 < u := not_le.mp hu0
            have hlt1 : u < 1 := not_le.mp hu1
            simp [hu0, hu1, min_eq_right hlt1.le, max_eq_right hlt0.le]
      rw [hmin]
      exact (hcont_poly.comp (continuous_const.max (continuous_const.min continuous_id))).continuousAt

/-- **Pointwise Carleman algebraic inequality:**
For any real numbers `u, v, ut, vt, uθ, vθ, u_tθ, v_tθ, b, bt, bθ, φ', φ''` with `0 < b`:
`(ut - φ' * u + b * vθ)² + (vt - φ' * v - b * uθ)²` is bounded below by the exact divergence
`Dt + (-Dθ)` plus `(φ'' - bθ²/2 - bt²/(2*b²) - (|bt|/b)*|φ'|) * (u² + v²)`. -/
theorem carleman_pointwise_ineq (u v ut vt uθ vθ u_tθ v_tθ b bt bθ φ' φ'' : ℝ) (hb : 0 < b) :
    let P1 := ut - φ' * u + b * vθ
    let P2 := vt - φ' * v - b * uθ
    let Dt := -φ'' * (u ^ 2 + v ^ 2) - 2 * φ' * (u * ut + v * vt) +
              bt * (u * vθ - v * uθ) + b * (ut * vθ + u * v_tθ - vt * uθ - v * u_tθ)
    let Dθ := bθ * (u * vt - v * ut) + b * (uθ * vt + u * v_tθ - vθ * ut - v * u_tθ)
    Dt - Dθ + (φ'' - bθ ^ 2 / 2 - bt ^ 2 / (2 * b ^ 2) - (|bt| / b) * |φ'|) * (u ^ 2 + v ^ 2)
      ≤ P1 ^ 2 + P2 ^ 2 := by
  intro P1 P2 Dt Dθ
  let B1 := -φ' * u + b * vθ
  let B2 := -φ' * v - b * uθ
  have hcross : b * (u * vθ - v * uθ) = u * B1 + v * B2 + φ' * (u ^ 2 + v ^ 2) := by
    simp only [B1, B2]; ring
  have hdiv : Dt - Dθ = -φ'' * (u ^ 2 + v ^ 2) - 2 * φ' * (u * ut + v * vt) +
      2 * b * (ut * vθ - vt * uθ) + bt * (u * vθ - v * uθ) - bθ * (u * vt - v * ut) := by
    simp only [Dt, Dθ]; ring
  have hP : P1 ^ 2 + P2 ^ 2 = ut ^ 2 + vt ^ 2 + B1 ^ 2 + B2 ^ 2 -
      2 * φ' * (u * ut + v * vt) + 2 * b * (ut * vθ - vt * uθ) := by
    simp only [P1, P2, B1, B2]; ring
  have hbt_term : bt * (u * vθ - v * uθ) =
      (bt / b) * (u * B1 + v * B2) + (bt / b) * φ' * (u ^ 2 + v ^ 2) := by
    have := congrArg (fun x => (bt / b) * x) hcross
    have hlhs : (bt / b) * (b * (u * vθ - v * uθ)) = bt * (u * vθ - v * uθ) := by
      field_simp [hb.ne']
    linarith
  have habs_bt : (bt / b) * φ' ≤ (|bt| / b) * |φ'| := by
    have h1 : bt * φ' ≤ |bt * φ'| := le_abs_self _
    rw [abs_mul] at h1
    have h2 := div_le_div_of_nonneg_right h1 hb.le
    simpa [mul_div_assoc, div_mul_eq_mul_div] using h2
  have hsq1 : 0 ≤ (B1 - (bt / (2 * b)) * u) ^ 2 + (B2 - (bt / (2 * b)) * v) ^ 2 := by positivity
  have hsq2 : 0 ≤ (ut - (bθ / 2) * v) ^ 2 + (vt + (bθ / 2) * u) ^ 2 := by positivity
  have hsq3 : 0 ≤ (bt ^ 2 / (4 * b ^ 2) + bθ ^ 2 / 4) * (u ^ 2 + v ^ 2) := by positivity
  have hmul_abs : ((bt / b) * φ') * (u ^ 2 + v ^ 2) ≤ ((|bt| / b) * |φ'|) * (u ^ 2 + v ^ 2) :=
    mul_le_mul_of_nonneg_right habs_bt (by positivity)
  have hident1 : B1 ^ 2 + B2 ^ 2 - (bt / b) * (u * B1 + v * B2) +
      (bt ^ 2 / (2 * b ^ 2)) * (u ^ 2 + v ^ 2) =
      (B1 - (bt / (2 * b)) * u) ^ 2 + (B2 - (bt / (2 * b)) * v) ^ 2 +
      (bt ^ 2 / (4 * b ^ 2)) * (u ^ 2 + v ^ 2) := by
    field_simp [hb.ne']; ring
  have hident2 : ut ^ 2 + vt ^ 2 + bθ * (u * vt - v * ut) +
      (bθ ^ 2 / 2) * (u ^ 2 + v ^ 2) =
      (ut - (bθ / 2) * v) ^ 2 + (vt + (bθ / 2) * u) ^ 2 +
      (bθ ^ 2 / 4) * (u ^ 2 + v ^ 2) := by
    ring
  linarith [hdiv, hP, hbt_term, hsq1, hsq2, hsq3, hmul_abs, hident1, hident2]

/-! ## 5. Strong Unique Continuation for Normalized `dx = *_q dy` -/

/-- If the scalar factor of a scalar-vector product `g v • L v` vanishes through order `n` at `x₀`,
then `g v • L v` vanishes through order `n` at `x₀`. -/
private theorem iteratedFDeriv_smul_eq_zero_of_left_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {g : Plane → ℝ} {L : Plane → F} {x₀ : Plane}
    (hg : ContDiffAt ℝ n g x₀) (hL : ContDiffAt ℝ n L x₀)
    (hgj : ∀ j ≤ n, iteratedFDeriv ℝ j g x₀ = 0) :
    iteratedFDeriv ℝ n (fun v => g v • L v) x₀ = 0 := by
  induction n generalizing g L with
  | zero =>
    ext m
    have hg0 : g x₀ = 0 := by
      have h0 := hgj 0 le_rfl
      have := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Plane) ℝ => M Fin.elim0) h0
      simpa [iteratedFDeriv_zero_apply] using this
    simp [iteratedFDeriv_zero_apply, hg0]
  | succ n ih =>
    ext m
    let u : Plane := m (Fin.last n)
    have hsnoc : Fin.snoc (Fin.init m) u = m := Fin.snoc_init_self m
    rw [← hsnoc, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
    have hcd_fd : ContDiffAt ℝ n (fderiv ℝ (fun v => g v • L v)) x₀ :=
      (hg.smul hL).fderiv_right (m := n) (by simp)
    have hcomp := (ContinuousLinearMap.apply ℝ F u).iteratedFDeriv_comp_left hcd_fd le_rfl
    have hval := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) F => M (Fin.init m)) hcomp
    have h1 : iteratedFDeriv ℝ n (fderiv ℝ (fun v => g v • L v)) x₀ (Fin.init m) u =
        iteratedFDeriv ℝ n (fun v => fderiv ℝ (fun z => g z • L z) v u) x₀ (Fin.init m) := by
      simpa [Function.comp_def] using hval.symm
    rw [h1]
    have hev : (fun v => fderiv ℝ (fun z => g z • L z) v u) =ᶠ[𝓝 x₀]
        fun v => (fderiv ℝ g v u) • L v + g v • (fderiv ℝ L v u) := by
      filter_upwards [(hg.eventually (by simp)).and (hL.eventually (by simp))] with v ⟨hgv, hLv⟩
      have hdg : DifferentiableAt ℝ g v := hgv.differentiableAt (by simp)
      have hdL : DifferentiableAt ℝ L v := hLv.differentiableAt (by simp)
      change (fderiv ℝ (g • L) v) u = _
      rw [(hdg.hasFDerivAt.smul hdL.hasFDerivAt).fderiv]
      simp [add_comm]
    have hdgu_sm : ContDiffAt ℝ n (fun v => fderiv ℝ g v u) x₀ :=
      (hg.fderiv_right (m := n) (by simp)).clm_apply (contDiffAt_const (c := u))
    have hdLu_sm : ContDiffAt ℝ n (fun v => fderiv ℝ L v u) x₀ :=
      (hL.fderiv_right (m := n) (by simp)).clm_apply (contDiffAt_const (c := u))
    have hg_sm' : ContDiffAt ℝ n g x₀ := hg.of_le (by exact_mod_cast Nat.le_succ n)
    have hL_sm' : ContDiffAt ℝ n L x₀ := hL.of_le (by exact_mod_cast Nat.le_succ n)
    have hdgu_zero : ∀ j ≤ n, iteratedFDeriv ℝ j (fun v => fderiv ℝ g v u) x₀ = 0 := by
      intro j hj
      have hcd_g : ContDiffAt ℝ j (fderiv ℝ g) x₀ :=
        (hg.fderiv_right (m := n) (by simp)).of_le (by exact_mod_cast hj)
      have heq_f : (fun v => fderiv ℝ g v u) = (ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ g := rfl
      rw [heq_f, (ContinuousLinearMap.apply ℝ ℝ u).iteratedFDeriv_comp_left hcd_g le_rfl]
      ext k
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, _root_.zero_apply]
      have hconn : iteratedFDeriv ℝ j (fderiv ℝ g) x₀ k u =
          iteratedFDeriv ℝ (j + 1) g x₀ (Fin.snoc k u) := by
        rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
      rw [hconn, hgj (j + 1) (Nat.succ_le_succ hj)]; rfl
    have htot : iteratedFDeriv ℝ n (fun v => fderiv ℝ (fun z => g z • L z) v u) x₀ = 0 := by
      rw [(hev.iteratedFDeriv ℝ n).self_of_nhds]
      have hadd := iteratedFDeriv_add_apply (hdgu_sm.smul hL_sm') (hg_sm'.smul hdLu_sm)
      change iteratedFDeriv ℝ n (fun v => (fderiv ℝ g v) u • L v + g v • (fderiv ℝ L v) u) x₀ =
        iteratedFDeriv ℝ n (fun v => (fderiv ℝ g v) u • L v) x₀ +
        iteratedFDeriv ℝ n (fun v => g v • (fderiv ℝ L v) u) x₀ at hadd
      rw [hadd, ih hdgu_sm hL_sm' hdgu_zero,
        ih hg_sm' hdLu_sm (fun j hj => hgj j (hj.trans (Nat.le_succ n))),
        add_zero]
    rw [htot]; rfl

/-- Fubini swap for `intervalIntegral` of a continuous function on a compact rectangle. -/
private theorem intervalIntegral_swap_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    (∫ t in a..b, ∫ θ in c..d, F (t, θ)) = ∫ θ in c..d, ∫ t in a..b, F (t, θ) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  have hint_Icc : IntegrableOn F (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_Ioc : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact hint_Icc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint_Ioc

/-- Continuity in the parameter `t ∈ [a, b]` of `∫ θ in c..d, F (t, θ)` when `F` is continuous on `[a, b] × [c, d]`. -/
private theorem continuousOn_intervalIntegral_param {a b c d : ℝ} (hcd : c ≤ d)
    {F : Plane → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun t => ∫ θ in c..d, F (t, θ)) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let clamp : ℝ → ℝ := fun θ => max c (min d θ)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ θ, clamp θ ∈ Icc c d := fun θ =>
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hclamp_eq : ∀ θ ∈ Icc c d, clamp θ = θ := fun θ hθ => by
    simp only [clamp, min_eq_right hθ.2, max_eq_right hθ.1]
  let G : Icc a b → ℝ → ℝ := fun t θ => F (t.1, clamp θ)
  have hG_cont : Continuous (Function.uncurry G) := by
    have hmap : Continuous (fun p : Icc a b × ℝ => (p.1.1, clamp p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (hclamp_cont.comp continuous_snd)
    exact hF.comp_continuous hmap (fun p => ⟨p.1.2, hclamp_mem p.2⟩)
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG_cont c d
  refine hcont.congr fun t => intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le hcd] at hθ
  simp [G, hclamp_eq θ hθ]

/-- Mixed partial derivatives of a `C^∞` planar function are equal and continuous. -/
private theorem hasDerivAt_mixed_partials_plane {U : Set Plane} (hU : IsOpen U)
    {g : Plane → ℝ} (hg : ContDiffOn ℝ ∞ g U) {p : Plane} (hp : p ∈ U) :
    let gx := fun q => fderiv ℝ g q (planeBasis 0)
    let gy := fun q => fderiv ℝ g q (planeBasis 1)
    let gxy := fderiv ℝ (fderiv ℝ g) p (planeBasis 0) (planeBasis 1)
    HasDerivAt (fun s => g (s, p.2)) (gx p) p.1 ∧
    HasDerivAt (fun s => g (p.1, s)) (gy p) p.2 ∧
    HasDerivAt (fun s => gy (s, p.2)) gxy p.1 ∧
    HasDerivAt (fun s => gx (p.1, s)) gxy p.2 := by
  intro gx gy gxy
  have hg_at : ContDiffAt ℝ ∞ g p := hg.contDiffAt (hU.mem_nhds hp)
  have hd_g : DifferentiableAt ℝ g p := hg_at.differentiableAt (by simp)
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hgx : HasDerivAt (fun s => g (s, p.2)) (gx p) p.1 := by
    have h1 := hd_g.hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2))
    simpa [Function.comp_def, gx, planeBasis] using h1
  have hgy : HasDerivAt (fun s => g (p.1, s)) (gy p) p.2 := by
    have h1 := hd_g.hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))
    simpa [Function.comp_def, gy, planeBasis] using h1
  have hgxy1 : HasDerivAt (fun s => gy (s, p.2)) gxy p.1 := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (planeBasis 1)).hasFDerivAt.comp p
      hd_fd.hasFDerivAt).comp_hasDerivAt p.1
      (hasDerivAt_prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2))
    simpa [Function.comp_def, gy, gxy, planeBasis] using h1
  have hsym : fderiv ℝ (fderiv ℝ g) p (planeBasis 1) (planeBasis 0) = gxy :=
    ((hg_at.of_le (m := (2 : ℕ∞)) (by simp)).isSymmSndFDerivAt (by norm_num)).eq (planeBasis 1) (planeBasis 0)
  have hgxy2 : HasDerivAt (fun s => gx (p.1, s)) gxy p.2 := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (planeBasis 0)).hasFDerivAt.comp p
      hd_fd.hasFDerivAt).comp_hasDerivAt p.2
      (hasDerivAt_prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))
    rw [← hsym]
    simpa [Function.comp_def, gx, planeBasis] using h1
  exact ⟨hgx, hgy, hgxy1, hgxy2⟩

/-! ## 5. Log-Polar Carleman Energy Estimates and Strong Unique Continuation -/

private def polarMap (p : Plane) : Plane := (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
private def logExpMap (q : Plane) : Plane := (Real.exp q.1, q.2)
private def carlPhi (lam t : ℝ) : ℝ := -lam * t + lam * Real.exp t
private def carlPhi' (lam t : ℝ) : ℝ := lam * (Real.exp t - 1)
private def carlPhi'' (lam t : ℝ) : ℝ := lam * Real.exp t
private def carlChi (R t : ℝ) : ℝ := cutoffUnit ((2 * Real.exp t - R) / R)
private def carlChi' (R t : ℝ) : ℝ := cutoffUnitDeriv ((2 * Real.exp t - R) / R) * (2 * Real.exp t / R)
private def carlW (R lam t : ℝ) : ℝ := Real.exp (carlPhi lam t) * carlChi R t
private def carlW' (R lam t : ℝ) : ℝ := Real.exp (carlPhi lam t) * (carlPhi' lam t * carlChi R t + carlChi' R t)

private theorem polarMap_smooth : ContDiff ℝ ∞ polarMap :=
  (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
    (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))

private theorem logExpMap_smooth : ContDiff ℝ ∞ logExpMap :=
  (Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd

private theorem polarMap_mapsTo {r₀ : ℝ} : MapsTo polarMap (Ioo (-r₀) r₀ ×ˢ Set.univ) (Metric.ball 0 r₀) := by
  intro p hp
  have hr_abs : |p.1| < r₀ := abs_lt.mpr hp.1
  have hnorm : ‖polarMap p‖ = max |p.1 * Real.cos p.2| |p.1 * Real.sin p.2| := by
    simp [polarMap, Prod.norm_def, Real.norm_eq_abs]
  have h1 : |p.1 * Real.cos p.2| ≤ |p.1| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |p.1 * Real.sin p.2| ≤ |p.1| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  change dist (polarMap p) 0 < r₀
  rw [dist_zero_right, hnorm]
  exact max_lt (lt_of_le_of_lt h1 hr_abs) (lt_of_le_of_lt h2 hr_abs)

private theorem logExpMap_mapsTo {r₀ : ℝ} (hr₀ : 0 < r₀) :
    MapsTo logExpMap (Iio (Real.log r₀) ×ˢ Set.univ) (Ioo (-r₀) r₀ ×ˢ Set.univ) := fun q hq =>
  ⟨⟨(Real.exp_pos q.1).trans_le' (by linarith), (Real.lt_log_iff_exp_lt hr₀).mp hq.1⟩, trivial⟩

private theorem hasDerivAt_carlPhi (lam t : ℝ) : HasDerivAt (carlPhi lam) (carlPhi' lam t) t := by
  have h1 : HasDerivAt (carlPhi lam) (-lam * 1 + lam * Real.exp t) t :=
    ((hasDerivAt_id' t).const_mul (-lam)).add ((Real.hasDerivAt_exp t).const_mul lam)
  convert h1 using 1; simp only [carlPhi']; ring

private theorem hasDerivAt_carlPhi' (lam t : ℝ) : HasDerivAt (carlPhi' lam) (carlPhi'' lam t) t :=
  ((Real.hasDerivAt_exp t).sub_const 1).const_mul lam

private theorem continuous_carlPhi (lam : ℝ) : Continuous (carlPhi lam) := by
  unfold carlPhi; fun_prop

private theorem continuous_carlPhi' (lam : ℝ) : Continuous (carlPhi' lam) := by
  unfold carlPhi'; fun_prop

private theorem continuous_carlPhi'' (lam : ℝ) : Continuous (carlPhi'' lam) := by
  unfold carlPhi''; fun_prop

private theorem hasDerivAt_carlChi {R : ℝ} (t : ℝ) : HasDerivAt (carlChi R) (carlChi' R t) t := by
  have hinner : HasDerivAt (fun s : ℝ => (2 * Real.exp s - R) / R) (2 * Real.exp t / R) t :=
    (((Real.hasDerivAt_exp t).const_mul 2).sub_const R).div_const R
  exact (hasDerivAt_cutoffUnit _).comp t hinner

private theorem continuous_carlChi' (R : ℝ) : Continuous (carlChi' R) :=
  (continuous_cutoffUnitDeriv.comp (by fun_prop)).mul (by fun_prop)

private theorem carlChi_eq_one {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ≤ Real.log (R / 2)) :
    carlChi R t = 1 := by
  have hexp : Real.exp t ≤ R / 2 := (Real.le_log_iff_exp_le (half_pos hR)).mp ht
  have hle : (2 * Real.exp t - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
  simp [carlChi, cutoffUnit, hle]

private theorem carlChi'_eq_zero_left {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ≤ Real.log (R / 2)) :
    carlChi' R t = 0 := by
  have hexp : Real.exp t ≤ R / 2 := (Real.le_log_iff_exp_le (half_pos hR)).mp ht
  have hle : (2 * Real.exp t - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
  simp [carlChi', cutoffUnitDeriv, hle]

private theorem carlChi_end {R : ℝ} (hR : 0 < R) :
    carlChi R (Real.log R) = 0 ∧ carlChi' R (Real.log R) = 0 := by
  have harg : (2 * Real.exp (Real.log R) - R) / R = 1 := by
    rw [Real.exp_log hR]; field_simp [hR.ne']; ring
  simp [carlChi, carlChi', harg, cutoffUnit, cutoffUnitDeriv]

private theorem hasDerivAt_carlW (R lam t : ℝ) : HasDerivAt (carlW R lam) (carlW' R lam t) t := by
  have h1 : HasDerivAt (carlW R lam)
      (Real.exp (carlPhi lam t) * carlPhi' lam t * carlChi R t + Real.exp (carlPhi lam t) * carlChi' R t) t :=
    ((Real.hasDerivAt_exp (carlPhi lam t)).comp t (hasDerivAt_carlPhi lam t)).mul (hasDerivAt_carlChi t)
  convert h1 using 1; simp only [carlW']; ring

private theorem carlPhi_anti {R lam : ℝ} (hR : 0 < R) (hR_half : R ≤ 1 / 2) (hlam : 1 ≤ lam)
    {s t : ℝ} (hst : s ≤ t) (htR : t ≤ Real.log R) : carlPhi lam t ≤ carlPhi lam s := by
  by_cases heq : s = t
  · rw [heq]
  · have hlt : s < t := lt_of_le_of_ne hst heq
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (carlPhi lam) hlt
      (fun r _ => (hasDerivAt_carlPhi lam r).continuousAt.continuousWithinAt)
      (fun r _ => (hasDerivAt_carlPhi lam r).differentiableAt.differentiableWithinAt)
    have hdc : deriv (carlPhi lam) c = carlPhi' lam c := (hasDerivAt_carlPhi lam c).deriv
    have hexp_c : Real.exp c ≤ R := (Real.le_log_iff_exp_le hR).mp (hc.2.le.trans htR)
    have hneg : carlPhi' lam c ≤ 0 := by
      simp only [carlPhi']; exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hlam]) (by linarith only [hexp_c, hR_half])
    have hdiv : (carlPhi lam t - carlPhi lam s) / (t - s) ≤ 0 := by linarith only [hdc, hslope, hneg]
    have hsub : carlPhi lam t - carlPhi lam s ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hdiv (sub_nonneg.mpr hst)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))] at this
    linarith only [hsub]

/-- Boundary flux at `t = T → -∞` vanishes for any fixed Carleman parameter `lam ≥ 1`
when `(x_tilde, y_tilde)` vanishes to infinite order at `0`. -/
private theorem carleman_boundary_flux_tendsto {r₀ R lam : ℝ}
    (hr₀ : 0 < r₀) (hR_pos : 0 < R) (hR_r0 : R ≤ r₀ / 2) (hR_half : R ≤ 1 / 2) (hlam : 1 ≤ lam)
    {b x_tilde y_tilde : Plane → ℝ}
    (hb_sm : ContDiffOn ℝ ∞ b (Ioo (-r₀) r₀ ×ˢ Set.univ))
    (hx_tilde_sm : ContDiffOn ℝ ∞ x_tilde (Metric.ball 0 r₀))
    (hy_tilde_sm : ContDiffOn ℝ ∞ y_tilde (Metric.ball 0 r₀))
    (hx_tilde_inf : ∀ k : ℕ, iteratedFDeriv ℝ k x_tilde 0 = 0)
    (hy_tilde_inf : ∀ k : ℕ, iteratedFDeriv ℝ k y_tilde 0 = 0) :
    let Xt : Plane → ℝ := x_tilde ∘ polarMap ∘ logExpMap
    let Yt : Plane → ℝ := y_tilde ∘ polarMap ∘ logExpMap
    let β : Plane → ℝ := b ∘ logExpMap
    let Ft : Plane → ℝ := fun q =>
      -carlPhi' lam q.1 * ((carlW R lam q.1 * Xt q) ^ 2 + (carlW R lam q.1 * Yt q) ^ 2) +
      β q * ((carlW R lam q.1 * Xt q) * (carlW R lam q.1 * fderiv ℝ Yt q (planeBasis 1)) -
             (carlW R lam q.1 * Yt q) * (carlW R lam q.1 * fderiv ℝ Xt q (planeBasis 1)))
    Tendsto (fun T => ∫ θ in (0 : ℝ)..2 * π, Ft (T, θ)) atBot (𝓝 0) := by
  intro Xt Yt β Ft
  let D : Set Plane := Ioo (-r₀) r₀ ×ˢ Set.univ
  let Ω_log : Set Plane := Iio (Real.log r₀) ×ˢ Set.univ
  have hΩ_open : IsOpen Ω_log := isOpen_Iio.prod isOpen_univ
  have hlogR_lt : Real.log R < Real.log r₀ := Real.log_lt_log hR_pos (by linarith)
  have hlogR2_lt_R : Real.log (R / 2) < Real.log R := Real.log_lt_log (half_pos hR_pos) (by linarith)
  let K : Set Plane := Icc (0 : ℝ) (r₀ / 2) ×ˢ Icc (0 : ℝ) (2 * π)
  have hK_sub : K ⊆ D := fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
  let N : ℕ := Nat.ceil lam + 2
  have hN_ge : lam + 1 ≤ (N : ℝ) := by
    have : lam ≤ (Nat.ceil lam : ℝ) := Nat.le_ceil lam
    simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hpart_inf_bal : ∀ {f : Plane → ℝ} (_ : ContDiffOn ℝ ∞ f (Metric.ball 0 r₀))
      (_ : ∀ k, iteratedFDeriv ℝ k f 0 = 0) (a : Fin 2),
      ContDiffOn ℝ ∞ (WeylMap.partialP a f) (Metric.ball 0 r₀) ∧
      ∀ k, iteratedFDeriv ℝ k (WeylMap.partialP a f) 0 = 0 := by
    intro f hf hfinf a
    refine ⟨fun z hz => ?_, fun k => ?_⟩
    · have hfd := (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
      have hcomp := hfd.clm_apply (contDiffAt_const (c := planeBasis a))
      refine hcomp.contDiffWithinAt.congr (fun w _ => ?_) ?_ <;> (fin_cases a <;> rfl)
    · have heq_f : WeylMap.partialP a f = (ContinuousLinearMap.apply ℝ ℝ (planeBasis a)) ∘ (fderiv ℝ f) := by
        funext w; fin_cases a <;> rfl
      rw [heq_f]
      have hcd_fd : ContDiffAt ℝ k (fderiv ℝ f) 0 :=
        ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).fderiv_right (m := ∞) (by simp)).of_le (by simp)
      rw [(ContinuousLinearMap.apply ℝ ℝ (planeBasis a)).iteratedFDeriv_comp_left hcd_fd le_rfl]
      ext m
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, _root_.zero_apply]
      have hconn : iteratedFDeriv ℝ k (fderiv ℝ f) 0 m (planeBasis a) =
          iteratedFDeriv ℝ (k + 1) f 0 (Fin.snoc m (planeBasis a)) := by
        rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
      rw [hconn, hfinf (k + 1)]; rfl
  have hr1_lt : R < r₀ := by linarith
  obtain ⟨Cx, hCx_nn, hCx⟩ := norm_pow_bound_of_infinite_vanishing hr₀ hx_tilde_sm hx_tilde_inf N hR_pos hr1_lt
  obtain ⟨Cy, hCy_nn, hCy⟩ := norm_pow_bound_of_infinite_vanishing hr₀ hy_tilde_sm hy_tilde_inf N hR_pos hr1_lt
  obtain ⟨Cx0, hCx0_nn, hCx0⟩ := norm_pow_bound_of_infinite_vanishing hr₀
    (hpart_inf_bal hx_tilde_sm hx_tilde_inf 0).1 (hpart_inf_bal hx_tilde_sm hx_tilde_inf 0).2 N hR_pos hr1_lt
  obtain ⟨Cx1, hCx1_nn, hCx1⟩ := norm_pow_bound_of_infinite_vanishing hr₀
    (hpart_inf_bal hx_tilde_sm hx_tilde_inf 1).1 (hpart_inf_bal hx_tilde_sm hx_tilde_inf 1).2 N hR_pos hr1_lt
  obtain ⟨Cy0, hCy0_nn, hCy0⟩ := norm_pow_bound_of_infinite_vanishing hr₀
    (hpart_inf_bal hy_tilde_sm hy_tilde_inf 0).1 (hpart_inf_bal hy_tilde_sm hy_tilde_inf 0).2 N hR_pos hr1_lt
  obtain ⟨Cy1, hCy1_nn, hCy1⟩ := norm_pow_bound_of_infinite_vanishing hr₀
    (hpart_inf_bal hy_tilde_sm hy_tilde_inf 1).1 (hpart_inf_bal hy_tilde_sm hy_tilde_inf 1).2 N hR_pos hr1_lt
  obtain ⟨B_β_raw, hB_β_raw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hb_sm.continuousOn.mono hK_sub)
  let B_β : ℝ := max B_β_raw 0
  have hB_β_nn : 0 ≤ B_β := le_max_right _ _
  let C_bd : ℝ := Real.exp (2 * lam * R) *
    (lam * (Cx ^ 2 + Cy ^ 2) + B_β * (Cx * (Cy0 + Cy1) + Cy * (Cx0 + Cx1)))
  have hFt_pt : ∀ T ≤ Real.log (R / 2), ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      |Ft (T, θ)| ≤ C_bd * Real.exp (2 * T) := by
    intro T hT θ hθ
    have hr_pos : 0 < Real.exp T := Real.exp_pos T
    have hr_le : Real.exp T ≤ R / 2 := (Real.le_log_iff_exp_le (half_pos hR_pos)).mp hT
    have hr_le_R : Real.exp T ≤ R := by linarith
    have hr_le1 : Real.exp T ≤ 1 := by linarith
    have hP_norm : ‖polarMap (Real.exp T, θ)‖ ≤ Real.exp T := by
      simp only [polarMap, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_mul, abs_of_pos hr_pos]
      exact ⟨mul_le_of_le_one_right hr_pos.le (Real.abs_cos_le_one θ),
             mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one θ)⟩
    have hP_mem : polarMap (Real.exp T, θ) ∈ Metric.closedBall (0 : Plane) R := by
      simpa using hP_norm.trans hr_le_R
    have hpow_le : ‖polarMap (Real.exp T, θ)‖ ^ N ≤ Real.exp T ^ N :=
      pow_le_pow_left₀ (norm_nonneg _) hP_norm N
    have hXt_bd : |Xt (T, θ)| ≤ Cx * Real.exp T ^ N :=
      (hCx _ hP_mem).trans (mul_le_mul_of_nonneg_left hpow_le hCx_nn)
    have hYt_bd : |Yt (T, θ)| ≤ Cy * Real.exp T ^ N :=
      (hCy _ hP_mem).trans (mul_le_mul_of_nonneg_left hpow_le hCy_nn)
    have hder_θ : ∀ {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 r₀)),
        fderiv ℝ (f ∘ polarMap ∘ logExpMap) (T, θ) (planeBasis 1) =
          -Real.exp T * Real.sin θ * WeylMap.partialP 0 f (polarMap (Real.exp T, θ)) +
          Real.exp T * Real.cos θ * WeylMap.partialP 1 f (polarMap (Real.exp T, θ)) := by
      intro f hf
      have hq : (T, θ) ∈ Ω_log := ⟨hT.trans_lt (hlogR2_lt_R.trans hlogR_lt), trivial⟩
      have hP_b : polarMap (Real.exp T, θ) ∈ Metric.ball (0 : Plane) r₀ := polarMap_mapsTo (logExpMap_mapsTo hr₀ hq)
      have hdf := (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hP_b)).differentiableAt (by simp)
      have hPθ : HasDerivAt (fun s => polarMap (Real.exp T, s)) (-Real.exp T * Real.sin θ, Real.exp T * Real.cos θ) θ := by
        have h1 : HasDerivAt (fun s => Real.exp T * Real.cos s) (-Real.exp T * Real.sin θ) θ := by
          have := (Real.hasDerivAt_cos θ).const_mul (Real.exp T); convert this using 1; ring
        have h2 : HasDerivAt (fun s => Real.exp T * Real.sin s) (Real.exp T * Real.cos θ) θ :=
          (Real.hasDerivAt_sin θ).const_mul (Real.exp T)
        exact hasDerivAt_prodMk h1 h2
      have hcomp := hdf.hasFDerivAt.comp_hasDerivAt θ hPθ
      have hs : (-Real.exp T * Real.sin θ, Real.exp T * Real.cos θ) =
          (-Real.exp T * Real.sin θ) • planeBasis 0 + (Real.exp T * Real.cos θ) • planeBasis 1 := by
        ext <;> simp [planeBasis]
      rw [hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hcomp
      have hmp := (hasDerivAt_mixed_partials_plane hΩ_open
        ((hf.comp polarMap_smooth.contDiffOn polarMap_mapsTo).comp logExpMap_smooth.contDiffOn (logExpMap_mapsTo hr₀)) hq).2.1
      exact hmp.unique hcomp
    have hXtθ_bd : |fderiv ℝ Xt (T, θ) (planeBasis 1)| ≤ (Cx0 + Cx1) * Real.exp T ^ N := by
      rw [hder_θ hx_tilde_sm]
      have h1 : |-Real.exp T * Real.sin θ * WeylMap.partialP 0 x_tilde (polarMap (Real.exp T, θ))| ≤ Cx0 * Real.exp T ^ N := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hr_pos]
        have ha := (hCx0 _ hP_mem).trans (mul_le_mul_of_nonneg_left hpow_le hCx0_nn)
        have hs : Real.exp T * |Real.sin θ| ≤ 1 := by
          have := mul_le_mul hr_le1 (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one
          linarith only [this]
        calc Real.exp T * |Real.sin θ| * |WeylMap.partialP 0 x_tilde (polarMap (Real.exp T, θ))|
            ≤ 1 * (Cx0 * Real.exp T ^ N) := mul_le_mul hs ha (abs_nonneg _) zero_le_one
          _ = Cx0 * Real.exp T ^ N := one_mul _
      have h2 : |Real.exp T * Real.cos θ * WeylMap.partialP 1 x_tilde (polarMap (Real.exp T, θ))| ≤ Cx1 * Real.exp T ^ N := by
        rw [abs_mul, abs_mul, abs_of_pos hr_pos]
        have ha := (hCx1 _ hP_mem).trans (mul_le_mul_of_nonneg_left hpow_le hCx1_nn)
        have hc : Real.exp T * |Real.cos θ| ≤ 1 := by
          have := mul_le_mul hr_le1 (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
          linarith only [this]
        calc Real.exp T * |Real.cos θ| * |WeylMap.partialP 1 x_tilde (polarMap (Real.exp T, θ))|
            ≤ 1 * (Cx1 * Real.exp T ^ N) := mul_le_mul hc ha (abs_nonneg _) zero_le_one
          _ = Cx1 * Real.exp T ^ N := one_mul _
      linarith only [abs_add_le (-Real.exp T * Real.sin θ * WeylMap.partialP 0 x_tilde (polarMap (Real.exp T, θ)))
        (Real.exp T * Real.cos θ * WeylMap.partialP 1 x_tilde (polarMap (Real.exp T, θ))), h1, h2]
    have hYtθ_bd : |fderiv ℝ Yt (T, θ) (planeBasis 1)| ≤ (Cy0 + Cy1) * Real.exp T ^ N := by
      rw [hder_θ hy_tilde_sm]
      have h1 : |-Real.exp T * Real.sin θ * WeylMap.partialP 0 y_tilde (polarMap (Real.exp T, θ))| ≤ Cy0 * Real.exp T ^ N := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hr_pos]
        have ha := (hCy0 _ hP_mem).trans (mul_le_mul_of_nonneg_left hpow_le hCy0_nn)
        have hs : Real.exp T * |Real.sin θ| ≤ 1 := by
          have := mul_le_mul hr_le1 (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one
          linarith only [this]
        calc Real.exp T * |Real.sin θ| * |WeylMap.partialP 0 y_tilde (polarMap (Real.exp T, θ))|
            ≤ 1 * (Cy0 * Real.exp T ^ N) := mul_le_mul hs ha (abs_nonneg _) zero_le_one
          _ = Cy0 * Real.exp T ^ N := one_mul _
      have h2 : |Real.exp T * Real.cos θ * WeylMap.partialP 1 y_tilde (polarMap (Real.exp T, θ))| ≤ Cy1 * Real.exp T ^ N := by
        rw [abs_mul, abs_mul, abs_of_pos hr_pos]
        have ha := (hCy1 _ hP_mem).trans (mul_le_mul_of_nonneg_left hpow_le hCy1_nn)
        have hc : Real.exp T * |Real.cos θ| ≤ 1 := by
          have := mul_le_mul hr_le1 (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
          linarith only [this]
        calc Real.exp T * |Real.cos θ| * |WeylMap.partialP 1 y_tilde (polarMap (Real.exp T, θ))|
            ≤ 1 * (Cy1 * Real.exp T ^ N) := mul_le_mul hc ha (abs_nonneg _) zero_le_one
          _ = Cy1 * Real.exp T ^ N := one_mul _
      linarith only [abs_add_le (-Real.exp T * Real.sin θ * WeylMap.partialP 0 y_tilde (polarMap (Real.exp T, θ)))
        (Real.exp T * Real.cos θ * WeylMap.partialP 1 y_tilde (polarMap (Real.exp T, θ))), h1, h2]
    have hβ_le : |β (T, θ)| ≤ B_β := by
      have h1 := (hB_β_raw (logExpMap (T, θ)) ⟨⟨hr_pos.le, hr_le_R.trans hR_r0⟩, hθ⟩).trans (le_max_left B_β_raw 0)
      simp only [Real.norm_eq_abs] at h1
      exact h1
    have hφ'_abs : |carlPhi' lam T| ≤ lam := by
      simp only [carlPhi']; rw [abs_mul, abs_of_nonneg (by linarith only [hlam])]
      have h1 : |Real.exp T - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hr_pos, hr_le1]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hlam] : 0 ≤ lam)
      linarith only [h2]
    have hχ1 : carlChi R T = 1 := carlChi_eq_one hR_pos hT
    have hexp2 : Real.exp (2 * carlPhi lam T) = Real.exp (carlPhi lam T) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have hFt_eq : Ft (T, θ) = Real.exp (2 * carlPhi lam T) *
        (-carlPhi' lam T * (Xt (T, θ) ^ 2 + Yt (T, θ) ^ 2) +
          β (T, θ) * (Xt (T, θ) * fderiv ℝ Yt (T, θ) (planeBasis 1) -
                      Yt (T, θ) * fderiv ℝ Xt (T, θ) (planeBasis 1))) := by
      simp only [Ft, carlW, hχ1, mul_one, hexp2]; ring
    have hweight : Real.exp (2 * carlPhi lam T) * Real.exp T ^ (2 * N) ≤
        Real.exp (2 * lam * R) * Real.exp (2 * T) := by
      have hpow_exp : Real.exp T ^ (2 * N) = Real.exp ((2 * N : ℕ) * T) := by rw [← Real.exp_nat_mul]
      rw [hpow_exp, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hT_neg : T ≤ 0 := Real.exp_le_exp.mp (by simpa using hr_le1)
      simp only [carlPhi, Nat.cast_mul, Nat.cast_ofNat]
      have h1 : 2 * lam * Real.exp T ≤ 2 * lam * R :=
        mul_le_mul_of_nonneg_left hr_le_R (by linarith only [hlam])
      have h2 : 2 * ((N : ℝ) - lam - 1) * T ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hN_ge]) hT_neg
      linarith only [h1, h2]
    have hsqX : Xt (T, θ) ^ 2 ≤ Cx ^ 2 * Real.exp T ^ (2 * N) := by
      have := sq_le_sq' (by linarith [abs_nonneg (Xt (T, θ)), mul_nonneg hCx_nn (pow_nonneg hr_pos.le N)]) hXt_bd
      rw [sq_abs] at this
      simpa [mul_pow, ← pow_mul, mul_comm 2 N] using this
    have hsqY : Yt (T, θ) ^ 2 ≤ Cy ^ 2 * Real.exp T ^ (2 * N) := by
      have := sq_le_sq' (by linarith [abs_nonneg (Yt (T, θ)), mul_nonneg hCy_nn (pow_nonneg hr_pos.le N)]) hYt_bd
      rw [sq_abs] at this
      simpa [mul_pow, ← pow_mul, mul_comm 2 N] using this
    have hXY : |Xt (T, θ) * fderiv ℝ Yt (T, θ) (planeBasis 1)| ≤ Cx * (Cy0 + Cy1) * Real.exp T ^ (2 * N) := by
      rw [abs_mul]
      calc |Xt (T, θ)| * |fderiv ℝ Yt (T, θ) (planeBasis 1)|
          ≤ (Cx * Real.exp T ^ N) * ((Cy0 + Cy1) * Real.exp T ^ N) :=
            mul_le_mul hXt_bd hYtθ_bd (abs_nonneg _) (by positivity)
        _ = Cx * (Cy0 + Cy1) * Real.exp T ^ (2 * N) := by rw [two_mul, pow_add]; ring
    have hYX : |Yt (T, θ) * fderiv ℝ Xt (T, θ) (planeBasis 1)| ≤ Cy * (Cx0 + Cx1) * Real.exp T ^ (2 * N) := by
      rw [abs_mul]
      calc |Yt (T, θ)| * |fderiv ℝ Xt (T, θ) (planeBasis 1)|
          ≤ (Cy * Real.exp T ^ N) * ((Cx0 + Cx1) * Real.exp T ^ N) :=
            mul_le_mul hYt_bd hXtθ_bd (abs_nonneg _) (by positivity)
        _ = Cy * (Cx0 + Cx1) * Real.exp T ^ (2 * N) := by rw [two_mul, pow_add]; ring
    have hinner_bd :
        |-carlPhi' lam T * (Xt (T, θ) ^ 2 + Yt (T, θ) ^ 2) +
          β (T, θ) * (Xt (T, θ) * fderiv ℝ Yt (T, θ) (planeBasis 1) -
                      Yt (T, θ) * fderiv ℝ Xt (T, θ) (planeBasis 1))| ≤
        (lam * (Cx ^ 2 + Cy ^ 2) + B_β * (Cx * (Cy0 + Cy1) + Cy * (Cx0 + Cx1))) * Real.exp T ^ (2 * N) := by
      have h1 : |-carlPhi' lam T * (Xt (T, θ) ^ 2 + Yt (T, θ) ^ 2)| ≤
          lam * (Cx ^ 2 + Cy ^ 2) * Real.exp T ^ (2 * N) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (add_nonneg (sq_nonneg (Xt (T, θ))) (sq_nonneg (Yt (T, θ))))]
        calc |carlPhi' lam T| * (Xt (T, θ) ^ 2 + Yt (T, θ) ^ 2)
            ≤ lam * ((Cx ^ 2 + Cy ^ 2) * Real.exp T ^ (2 * N)) :=
              mul_le_mul hφ'_abs (by linarith) (by positivity) (by linarith)
          _ = lam * (Cx ^ 2 + Cy ^ 2) * Real.exp T ^ (2 * N) := by ring
      have h2 : |β (T, θ) * (Xt (T, θ) * fderiv ℝ Yt (T, θ) (planeBasis 1) -
                  Yt (T, θ) * fderiv ℝ Xt (T, θ) (planeBasis 1))| ≤
          B_β * (Cx * (Cy0 + Cy1) + Cy * (Cx0 + Cx1)) * Real.exp T ^ (2 * N) := by
        rw [abs_mul]
        have hsub : |Xt (T, θ) * fderiv ℝ Yt (T, θ) (planeBasis 1) -
            Yt (T, θ) * fderiv ℝ Xt (T, θ) (planeBasis 1)| ≤
            (Cx * (Cy0 + Cy1) + Cy * (Cx0 + Cx1)) * Real.exp T ^ (2 * N) := by
          linarith only [abs_sub (Xt (T, θ) * fderiv ℝ Yt (T, θ) (planeBasis 1))
            (Yt (T, θ) * fderiv ℝ Xt (T, θ) (planeBasis 1)), hXY, hYX]
        calc |β (T, θ)| * |Xt (T, θ) * fderiv ℝ Yt (T, θ) (planeBasis 1) -
              Yt (T, θ) * fderiv ℝ Xt (T, θ) (planeBasis 1)|
            ≤ B_β * ((Cx * (Cy0 + Cy1) + Cy * (Cx0 + Cx1)) * Real.exp T ^ (2 * N)) :=
              mul_le_mul hβ_le hsub (abs_nonneg _) hB_β_nn
          _ = B_β * (Cx * (Cy0 + Cy1) + Cy * (Cx0 + Cx1)) * Real.exp T ^ (2 * N) := by ring
      linarith only [abs_add_le (-carlPhi' lam T * (Xt (T, θ) ^ 2 + Yt (T, θ) ^ 2))
        (β (T, θ) * (Xt (T, θ) * fderiv ℝ Yt (T, θ) (planeBasis 1) -
          Yt (T, θ) * fderiv ℝ Xt (T, θ) (planeBasis 1))), h1, h2]
    rw [hFt_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (2 * carlPhi lam T) *
          |-carlPhi' lam T * (Xt (T, θ) ^ 2 + Yt (T, θ) ^ 2) +
            β (T, θ) * (Xt (T, θ) * fderiv ℝ Yt (T, θ) (planeBasis 1) -
                        Yt (T, θ) * fderiv ℝ Xt (T, θ) (planeBasis 1))|
        ≤ Real.exp (2 * carlPhi lam T) *
          ((lam * (Cx ^ 2 + Cy ^ 2) + B_β * (Cx * (Cy0 + Cy1) + Cy * (Cx0 + Cx1))) * Real.exp T ^ (2 * N)) :=
          mul_le_mul_of_nonneg_left hinner_bd (Real.exp_pos _).le
      _ = (lam * (Cx ^ 2 + Cy ^ 2) + B_β * (Cx * (Cy0 + Cy1) + Cy * (Cx0 + Cx1))) *
          (Real.exp (2 * carlPhi lam T) * Real.exp T ^ (2 * N)) := by ring
      _ ≤ (lam * (Cx ^ 2 + Cy ^ 2) + B_β * (Cx * (Cy0 + Cy1) + Cy * (Cx0 + Cx1))) *
          (Real.exp (2 * lam * R) * Real.exp (2 * T)) :=
          mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = C_bd * Real.exp (2 * T) := by simp only [C_bd]; ring
  have hlim_exp : Tendsto (fun T : ℝ => (2 * π * C_bd) * Real.exp (2 * T)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 2 * T) atBot atBot :=
      Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 2) tendsto_id
    have h2 : Tendsto (fun T : ℝ => Real.exp (2 * T)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (2 * π * C_bd)
  refine squeeze_zero_norm' ?_ hlim_exp
  filter_upwards [Filter.Iic_mem_atBot (Real.log (R / 2))] with T hT
  have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (C := C_bd * Real.exp (2 * T)) (f := fun θ => Ft (T, θ)) (fun θ hθ => by
      rw [Set.uIoc_of_le (by positivity)] at hθ
      simpa [Real.norm_eq_abs] using hFt_pt T hT θ ⟨hθ.1.le, hθ.2⟩)
  have h2pi_abs : |2 * π - 0| = 2 * π := by rw [sub_zero, abs_of_pos (by positivity)]
  rw [h2pi_abs] at hbd_int
  linarith

/-- Fixed-`lam` Carleman estimate on `[T₀, log (R/4)] × [0, 2π]` for the log-polar Cauchy-Riemann system. -/
private theorem carleman_fixed_lam_bound {r₀ R c_b M₁ M₂ C_cut T₀ lam : ℝ}
    (hr₀ : 0 < r₀) (hR_pos : 0 < R) (hR_r0 : R ≤ r₀ / 2) (hR_half : R ≤ 1 / 2)
    (hc_b_pos : 0 < c_b) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hR_cbM1 : R ≤ c_b / (4 * M₁ + 1)) (hR_M2 : R ≤ 1 / (4 * M₂ ^ 2 + 1))
    (hR_cbM1sq : R ≤ c_b ^ 2 / (4 * M₁ ^ 2 + 1))
    (hC_cut_nn : 0 ≤ C_cut) (hT₀ : T₀ < Real.log (R / 4)) (hlam : 1 ≤ lam)
    {b x_tilde y_tilde : Plane → ℝ}
    (hb_sm : ContDiffOn ℝ ∞ b (Ioo (-r₀) r₀ ×ˢ Set.univ))
    (hb_ge : ∀ p ∈ Icc (0 : ℝ) (r₀ / 2) ×ˢ Icc (0 : ℝ) (2 * π), c_b ≤ b p)
    (hb_dr_bd : ∀ r ∈ Icc (0 : ℝ) (r₀ / 2), ∀ θ ∈ Icc (0 : ℝ) (2 * π), |WeylMap.partialP 0 b (r, θ)| ≤ M₁ * r)
    (hb_dθ_bd : ∀ r ∈ Icc (0 : ℝ) (r₀ / 2), ∀ θ ∈ Icc (0 : ℝ) (2 * π), |WeylMap.partialP 1 b (r, θ)| ≤ M₂ * r)
    (hb_per : ∀ t : ℝ, b (Real.exp t, 2 * π) = b (Real.exp t, 0))
    (hx_tilde_sm : ContDiffOn ℝ ∞ x_tilde (Metric.ball 0 r₀))
    (hy_tilde_sm : ContDiffOn ℝ ∞ y_tilde (Metric.ball 0 r₀))
    (hx_tilde_inf : ∀ k : ℕ, iteratedFDeriv ℝ k x_tilde 0 = 0)
    (hy_tilde_inf : ∀ k : ℕ, iteratedFDeriv ℝ k y_tilde 0 = 0)
    (hpolar_pde : ∀ p ∈ Ioo (-r₀) r₀ ×ˢ Set.univ, 0 < p.1 →
      p.1 * WeylMap.partialP 0 (x_tilde ∘ polarMap) p + b p * WeylMap.partialP 1 (y_tilde ∘ polarMap) p = 0 ∧
      p.1 * WeylMap.partialP 0 (y_tilde ∘ polarMap) p - b p * WeylMap.partialP 1 (x_tilde ∘ polarMap) p = 0)
    (hC_cut_bd : ∀ q ∈ Icc (Real.log (R / 2)) (Real.log R) ×ˢ Icc (0 : ℝ) (2 * π),
      carlChi' R q.1 ^ 2 * ((x_tilde ∘ polarMap ∘ logExpMap) q ^ 2 + (y_tilde ∘ polarMap ∘ logExpMap) q ^ 2) ≤ C_cut) :
    (1 / 2 : ℝ) * lam *
      (∫ t in T₀..Real.log (R / 4), ∫ θ in (0 : ℝ)..2 * π,
        Real.exp t * ((x_tilde ∘ polarMap ∘ logExpMap) (t, θ) ^ 2 + (y_tilde ∘ polarMap ∘ logExpMap) (t, θ) ^ 2))
      ≤ (Real.log R - Real.log (R / 2)) * (2 * π * C_cut) := by
  let D : Set Plane := Ioo (-r₀) r₀ ×ˢ Set.univ
  have hD_open : IsOpen D := isOpen_Ioo.prod isOpen_univ
  let Ω_log : Set Plane := Iio (Real.log r₀) ×ˢ Set.univ
  have hΩ_open : IsOpen Ω_log := isOpen_Iio.prod isOpen_univ
  have hE_maps : MapsTo logExpMap Ω_log D := logExpMap_mapsTo hr₀
  let X : Plane → ℝ := x_tilde ∘ polarMap
  let Y : Plane → ℝ := y_tilde ∘ polarMap
  let β : Plane → ℝ := b ∘ logExpMap
  let Xt : Plane → ℝ := x_tilde ∘ polarMap ∘ logExpMap
  let Yt : Plane → ℝ := y_tilde ∘ polarMap ∘ logExpMap
  have hX_sm : ContDiffOn ℝ ∞ X D := hx_tilde_sm.comp polarMap_smooth.contDiffOn polarMap_mapsTo
  have hY_sm : ContDiffOn ℝ ∞ Y D := hy_tilde_sm.comp polarMap_smooth.contDiffOn polarMap_mapsTo
  have hβ_sm : ContDiffOn ℝ ∞ β Ω_log := hb_sm.comp logExpMap_smooth.contDiffOn hE_maps
  have hXt_sm : ContDiffOn ℝ ∞ Xt Ω_log := hX_sm.comp logExpMap_smooth.contDiffOn hE_maps
  have hYt_sm : ContDiffOn ℝ ∞ Yt Ω_log := hY_sm.comp logExpMap_smooth.contDiffOn hE_maps
  have hlogR_lt : Real.log R < Real.log r₀ := Real.log_lt_log hR_pos (by linarith)
  have hlogR4_lt_R2 : Real.log (R / 4) < Real.log (R / 2) := Real.log_lt_log (by linarith) (by linarith)
  have hlogR2_lt_R : Real.log (R / 2) < Real.log R := Real.log_lt_log (half_pos hR_pos) (by linarith)
  have hP_per : ∀ r θ, polarMap (r, θ + 2 * π) = polarMap (r, θ) := fun r θ => by
    simp [polarMap, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hXt_per : ∀ t, Xt (t, 2 * π) = Xt (t, 0) := fun t => by
    simpa [Xt, logExpMap] using congrArg x_tilde (by simpa using hP_per (Real.exp t) 0)
  have hYt_per : ∀ t, Yt (t, 2 * π) = Yt (t, 0) := fun t => by
    simpa [Yt, logExpMap] using congrArg y_tilde (by simpa using hP_per (Real.exp t) 0)
  have hXt_t_per : ∀ t, t < Real.log r₀ →
      fderiv ℝ Xt (t, 2 * π) (planeBasis 0) = fderiv ℝ Xt (t, 0) (planeBasis 0) := by
    intro t ht
    have hfun : (fun s => Xt (s, 2 * π)) = (fun s => Xt (s, 0)) := funext hXt_per
    have h1 := (hasDerivAt_mixed_partials_plane hΩ_open hXt_sm (p := (t, 2 * π)) ⟨ht, trivial⟩).1
    have h2 := (hasDerivAt_mixed_partials_plane hΩ_open hXt_sm (p := (t, 0)) ⟨ht, trivial⟩).1
    rw [hfun] at h1; exact h1.unique h2
  have hYt_t_per : ∀ t, t < Real.log r₀ →
      fderiv ℝ Yt (t, 2 * π) (planeBasis 0) = fderiv ℝ Yt (t, 0) (planeBasis 0) := by
    intro t ht
    have hfun : (fun s => Yt (s, 2 * π)) = (fun s => Yt (s, 0)) := funext hYt_per
    have h1 := (hasDerivAt_mixed_partials_plane hΩ_open hYt_sm (p := (t, 2 * π)) ⟨ht, trivial⟩).1
    have h2 := (hasDerivAt_mixed_partials_plane hΩ_open hYt_sm (p := (t, 0)) ⟨ht, trivial⟩).1
    rw [hfun] at h1; exact h1.unique h2
  have hlog_part : ∀ {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f D) {q : Plane} (hq : q ∈ Ω_log),
      fderiv ℝ (f ∘ logExpMap) q (planeBasis 0) = Real.exp q.1 * WeylMap.partialP 0 f (logExpMap q) ∧
      fderiv ℝ (f ∘ logExpMap) q (planeBasis 1) = WeylMap.partialP 1 f (logExpMap q) := by
    intro f hf q hq
    have hdf := (hf.contDiffAt (hD_open.mem_nhds (hE_maps hq))).differentiableAt (by simp)
    have hfd_t : HasDerivAt (fun s => (f ∘ logExpMap) (s, q.2))
        (Real.exp q.1 * WeylMap.partialP 0 f (logExpMap q)) q.1 := by
      have h1 := hdf.hasFDerivAt.comp_hasDerivAt q.1
        (hasDerivAt_prodMk (Real.hasDerivAt_exp q.1) (hasDerivAt_const q.1 q.2))
      have hs : (Real.exp q.1, (0 : ℝ)) = Real.exp q.1 • planeBasis 0 := by ext <;> simp [planeBasis]
      rw [hs, map_smul, smul_eq_mul] at h1
      exact h1
    have hfd_θ : HasDerivAt (fun s => (f ∘ logExpMap) (q.1, s))
        (WeylMap.partialP 1 f (logExpMap q)) q.2 :=
      hdf.hasFDerivAt.comp_hasDerivAt q.2
        (hasDerivAt_prodMk (hasDerivAt_const q.2 (Real.exp q.1)) (hasDerivAt_id' q.2))
    have hmp := hasDerivAt_mixed_partials_plane hΩ_open (hf.comp logExpMap_smooth.contDiffOn hE_maps) hq
    exact ⟨hmp.1.unique hfd_t, hmp.2.1.unique hfd_θ⟩
  have hlog_pde : ∀ q ∈ Ω_log,
      fderiv ℝ Xt q (planeBasis 0) + β q * fderiv ℝ Yt q (planeBasis 1) = 0 ∧
      fderiv ℝ Yt q (planeBasis 0) - β q * fderiv ℝ Xt q (planeBasis 1) = 0 := by
    intro q hq
    have hX_p := hlog_part hX_sm hq
    have hY_p := hlog_part hY_sm hq
    change fderiv ℝ (X ∘ logExpMap) q (planeBasis 0) + β q * fderiv ℝ (Y ∘ logExpMap) q (planeBasis 1) = 0 ∧
      fderiv ℝ (Y ∘ logExpMap) q (planeBasis 0) - β q * fderiv ℝ (X ∘ logExpMap) q (planeBasis 1) = 0
    rw [hX_p.1, hX_p.2, hY_p.1, hY_p.2]
    exact hpolar_pde (logExpMap q) (hE_maps hq) (Real.exp_pos q.1)
  have hw_cont : Continuous (carlW R lam) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlW R lam t).continuousAt
  have hw'_cont : Continuous (carlW' R lam) := by
    have h1 : Continuous (fun t => Real.exp (carlPhi lam t)) := Real.continuous_exp.comp (continuous_carlPhi lam)
    have hχ_c : Continuous (carlChi R) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlChi t).continuousAt
    have h2 : Continuous (fun t => carlPhi' lam t * carlChi R t + carlChi' R t) :=
      ((continuous_carlPhi' lam).mul hχ_c).add (continuous_carlChi' R)
    exact h1.mul h2
  let u : Plane → ℝ := fun q => carlW R lam q.1 * Xt q
  let v : Plane → ℝ := fun q => carlW R lam q.1 * Yt q
  let Xtt : Plane → ℝ := fun q => fderiv ℝ Xt q (planeBasis 0)
  let Xtθ : Plane → ℝ := fun q => fderiv ℝ Xt q (planeBasis 1)
  let Ytt : Plane → ℝ := fun q => fderiv ℝ Yt q (planeBasis 0)
  let Ytθ : Plane → ℝ := fun q => fderiv ℝ Yt q (planeBasis 1)
  let Xt_tθ : Plane → ℝ := fun q => fderiv ℝ (fderiv ℝ Xt) q (planeBasis 0) (planeBasis 1)
  let Yt_tθ : Plane → ℝ := fun q => fderiv ℝ (fderiv ℝ Yt) q (planeBasis 0) (planeBasis 1)
  let ut : Plane → ℝ := fun q => carlW' R lam q.1 * Xt q + carlW R lam q.1 * Xtt q
  let vt : Plane → ℝ := fun q => carlW' R lam q.1 * Yt q + carlW R lam q.1 * Ytt q
  let uθ : Plane → ℝ := fun q => carlW R lam q.1 * Xtθ q
  let vθ : Plane → ℝ := fun q => carlW R lam q.1 * Ytθ q
  let u_tθ : Plane → ℝ := fun q => carlW' R lam q.1 * Xtθ q + carlW R lam q.1 * Xt_tθ q
  let v_tθ : Plane → ℝ := fun q => carlW' R lam q.1 * Ytθ q + carlW R lam q.1 * Yt_tθ q
  let βt : Plane → ℝ := fun q => fderiv ℝ β q (planeBasis 0)
  let βθ : Plane → ℝ := fun q => fderiv ℝ β q (planeBasis 1)
  let Ft : Plane → ℝ := fun q => -carlPhi' lam q.1 * (u q ^ 2 + v q ^ 2) + β q * (u q * vθ q - v q * uθ q)
  let Fθ : Plane → ℝ := fun q => β q * (u q * vt q - v q * ut q)
  let Dt : Plane → ℝ := fun q =>
    -carlPhi'' lam q.1 * (u q ^ 2 + v q ^ 2) - 2 * carlPhi' lam q.1 * (u q * ut q + v q * vt q) +
    βt q * (u q * vθ q - v q * uθ q) + β q * (ut q * vθ q + u q * v_tθ q - vt q * uθ q - v q * u_tθ q)
  let Dθ : Plane → ℝ := fun q =>
    βθ q * (u q * vt q - v q * ut q) + β q * (uθ q * vt q + u q * v_tθ q - vθ q * ut q - v q * u_tθ q)
  have hFt_d : ∀ q ∈ Ω_log, HasDerivAt (fun s => Ft (s, q.2)) (Dt q) q.1 := by
    rintro ⟨t, θ⟩ hq
    have hXm := hasDerivAt_mixed_partials_plane hΩ_open hXt_sm hq
    have hYm := hasDerivAt_mixed_partials_plane hΩ_open hYt_sm hq
    have hβm := hasDerivAt_mixed_partials_plane hΩ_open hβ_sm hq
    have hu_d : HasDerivAt (fun s => u (s, θ)) (ut (t, θ)) t := (hasDerivAt_carlW R lam t).mul hXm.1
    have hv_d : HasDerivAt (fun s => v (s, θ)) (vt (t, θ)) t := (hasDerivAt_carlW R lam t).mul hYm.1
    have huθ_d : HasDerivAt (fun s => uθ (s, θ)) (u_tθ (t, θ)) t := (hasDerivAt_carlW R lam t).mul hXm.2.2.1
    have hvθ_d : HasDerivAt (fun s => vθ (s, θ)) (v_tθ (t, θ)) t := (hasDerivAt_carlW R lam t).mul hYm.2.2.1
    have hterm1 : HasDerivAt (fun s => -carlPhi' lam s * (u (s, θ) ^ 2 + v (s, θ) ^ 2))
        (-carlPhi'' lam t * (u (t, θ) ^ 2 + v (t, θ) ^ 2) - 2 * carlPhi' lam t * (u (t, θ) * ut (t, θ) + v (t, θ) * vt (t, θ))) t := by
      have h1 : HasDerivAt (fun s => -carlPhi' lam s * (u (s, θ) ^ 2 + v (s, θ) ^ 2))
          (-carlPhi'' lam t * (u (t, θ) ^ 2 + v (t, θ) ^ 2) +
            -carlPhi' lam t * (↑2 * u (t, θ) ^ (2 - 1) * ut (t, θ) + ↑2 * v (t, θ) ^ (2 - 1) * vt (t, θ))) t :=
        ((hasDerivAt_carlPhi' lam t).neg).mul ((hu_d.pow 2).add (hv_d.pow 2))
      convert h1 using 1; ring
    have hterm2 : HasDerivAt (fun s => β (s, θ) * (u (s, θ) * vθ (s, θ) - v (s, θ) * uθ (s, θ)))
        (βt (t, θ) * (u (t, θ) * vθ (t, θ) - v (t, θ) * uθ (t, θ)) +
          β (t, θ) * (ut (t, θ) * vθ (t, θ) + u (t, θ) * v_tθ (t, θ) - vt (t, θ) * uθ (t, θ) - v (t, θ) * u_tθ (t, θ))) t := by
      have h1 : HasDerivAt (fun s => β (s, θ) * (u (s, θ) * vθ (s, θ) - v (s, θ) * uθ (s, θ)))
          (βt (t, θ) * (u (t, θ) * vθ (t, θ) - v (t, θ) * uθ (t, θ)) +
            β (t, θ) * (ut (t, θ) * vθ (t, θ) + u (t, θ) * v_tθ (t, θ) - (vt (t, θ) * uθ (t, θ) + v (t, θ) * u_tθ (t, θ)))) t :=
        hβm.1.mul ((hu_d.mul hvθ_d).sub (hv_d.mul huθ_d))
      convert h1 using 1; ring
    have hsum := hterm1.add hterm2
    convert hsum using 1; simp only [Dt]; ring
  have hFθ_d : ∀ q ∈ Ω_log, HasDerivAt (fun s => Fθ (q.1, s)) (Dθ q) q.2 := by
    rintro ⟨t, θ⟩ hq
    have hXm := hasDerivAt_mixed_partials_plane hΩ_open hXt_sm hq
    have hYm := hasDerivAt_mixed_partials_plane hΩ_open hYt_sm hq
    have hβm := hasDerivAt_mixed_partials_plane hΩ_open hβ_sm hq
    have hu_d : HasDerivAt (fun s => u (t, s)) (uθ (t, θ)) θ := hXm.2.1.const_mul (carlW R lam t)
    have hv_d : HasDerivAt (fun s => v (t, s)) (vθ (t, θ)) θ := hYm.2.1.const_mul (carlW R lam t)
    have hut_d : HasDerivAt (fun s => ut (t, s)) (u_tθ (t, θ)) θ :=
      (hXm.2.1.const_mul (carlW' R lam t)).add (hXm.2.2.2.const_mul (carlW R lam t))
    have hvt_d : HasDerivAt (fun s => vt (t, s)) (v_tθ (t, θ)) θ :=
      (hYm.2.1.const_mul (carlW' R lam t)).add (hYm.2.2.2.const_mul (carlW R lam t))
    have h1 : HasDerivAt (fun s => Fθ (t, s))
        (βθ (t, θ) * (u (t, θ) * vt (t, θ) - v (t, θ) * ut (t, θ)) +
          β (t, θ) * (uθ (t, θ) * vt (t, θ) + u (t, θ) * v_tθ (t, θ) - (vθ (t, θ) * ut (t, θ) + v (t, θ) * u_tθ (t, θ)))) θ :=
      hβm.2.1.mul ((hu_d.mul hvt_d).sub (hv_d.mul hut_d))
    convert h1 using 1; simp only [Dθ]; ring
  have hpw : ∀ t ≤ Real.log R, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      Dt (t, θ) - Dθ (t, θ) + (1 / 2 : ℝ) * lam * Real.exp t * (u (t, θ) ^ 2 + v (t, θ) ^ 2)
        ≤ Real.exp (2 * carlPhi lam t) * carlChi' R t ^ 2 * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2) := by
    intro t ht θ hθ
    have hq : (t, θ) ∈ Ω_log := ⟨ht.trans_lt hlogR_lt, trivial⟩
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_le_R : Real.exp t ≤ R := (Real.le_log_iff_exp_le hR_pos).mp ht
    have hβ_ge : c_b ≤ β (t, θ) := hb_ge _ ⟨⟨hexp_pos.le, hexp_le_R.trans hR_r0⟩, hθ⟩
    have hβ_pos : 0 < β (t, θ) := lt_of_lt_of_le hc_b_pos hβ_ge
    have hβp := hlog_part hb_sm hq
    have hβt_bd : |βt (t, θ)| ≤ M₁ * Real.exp t ^ 2 := by
      change |fderiv ℝ β (t, θ) (planeBasis 0)| ≤ _
      rw [hβp.1, abs_mul, abs_of_pos hexp_pos]
      have h1 := hb_dr_bd (Real.exp t) ⟨hexp_pos.le, hexp_le_R.trans hR_r0⟩ θ hθ
      have h2 := mul_le_mul_of_nonneg_left h1 hexp_pos.le
      simp only [logExpMap]
      linarith only [h2, show Real.exp t * (M₁ * Real.exp t) = M₁ * Real.exp t ^ 2 by ring]
    have hβθ_bd : |βθ (t, θ)| ≤ M₂ * Real.exp t := by
      change |fderiv ℝ β (t, θ) (planeBasis 1)| ≤ _
      rw [hβp.2]
      exact hb_dθ_bd (Real.exp t) ⟨hexp_pos.le, hexp_le_R.trans hR_r0⟩ θ hθ
    have hφ'_abs : |carlPhi' lam t| ≤ lam := by
      simp only [carlPhi']
      rw [abs_mul, abs_of_nonneg (by linarith only [hlam])]
      have h1 : |Real.exp t - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith only [hexp_pos, hexp_le_R, hR_half]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hlam] : 0 ≤ lam)
      linarith only [h2]
    have herr1 : βθ (t, θ) ^ 2 / 2 ≤ (1 / 8 : ℝ) * lam * Real.exp t := by
      have h1 : βθ (t, θ) ^ 2 ≤ (M₂ * Real.exp t) ^ 2 := by
        rw [← sq_abs (βθ (t, θ))]
        exact sq_le_sq' (by linarith only [abs_nonneg (βθ (t, θ)), mul_nonneg hM₂_nn hexp_pos.le]) hβθ_bd
      have h2 : M₂ ^ 2 * R ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hR_M2 (sq_nonneg M₂)
        have hden : 0 < 4 * M₂ ^ 2 + 1 := by positivity
        have h3 : M₂ ^ 2 * (1 / (4 * M₂ ^ 2 + 1)) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]; linarith only []
        exact this.trans h3
      have h3 : (M₂ * Real.exp t) ^ 2 ≤ (1 / 4 : ℝ) * Real.exp t := by
        calc (M₂ * Real.exp t) ^ 2 = (M₂ ^ 2 * Real.exp t) * Real.exp t := by ring
          _ ≤ (M₂ ^ 2 * R) * Real.exp t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le_R (sq_nonneg M₂)) hexp_pos.le
          _ ≤ (1 / 4 : ℝ) * Real.exp t := mul_le_mul_of_nonneg_right h2 hexp_pos.le
      have h4 : (1 / 8 : ℝ) * Real.exp t ≤ (1 / 8 : ℝ) * lam * Real.exp t := by
        have := mul_le_mul_of_nonneg_right hlam (by positivity : 0 ≤ (1 / 8 : ℝ) * Real.exp t)
        linarith only [this]
      linarith only [h1, h3, h4]
    have herr2 : βt (t, θ) ^ 2 / (2 * β (t, θ) ^ 2) ≤ (1 / 8 : ℝ) * lam * Real.exp t := by
      have h1 : βt (t, θ) ^ 2 ≤ (M₁ * Real.exp t ^ 2) ^ 2 := by
        rw [← sq_abs (βt (t, θ))]
        exact sq_le_sq' (by linarith only [abs_nonneg (βt (t, θ)), mul_nonneg hM₁_nn (sq_nonneg (Real.exp t))]) hβt_bd
      have h2 : 2 * c_b ^ 2 ≤ 2 * β (t, θ) ^ 2 := by
        have := mul_le_mul hβ_ge hβ_ge hc_b_pos.le hβ_pos.le
        linarith only [this, show c_b * c_b = c_b ^ 2 by ring, show β (t, θ) * β (t, θ) = β (t, θ) ^ 2 by ring]
      have h3 : βt (t, θ) ^ 2 / (2 * β (t, θ) ^ 2) ≤ (M₁ * Real.exp t ^ 2) ^ 2 / (2 * c_b ^ 2) :=
        div_le_div₀ (by positivity) h1 (by positivity) h2
      have h4 : M₁ ^ 2 * R ≤ c_b ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left hR_cbM1sq (sq_nonneg M₁)
        have hden : 0 < 4 * M₁ ^ 2 + 1 := by positivity
        have h5 : M₁ ^ 2 * (c_b ^ 2 / (4 * M₁ ^ 2 + 1)) ≤ c_b ^ 2 / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
          have : 0 ≤ c_b ^ 2 := sq_nonneg c_b
          linarith only [this]
        exact this.trans h5
      have hexp3 : Real.exp t ^ 3 ≤ R := by
        have hle1 : Real.exp t ≤ 1 := by linarith only [hexp_le_R, hR_half]
        have hsq1 : Real.exp t ^ 2 ≤ 1 := by
          have := mul_le_mul hle1 hle1 hexp_pos.le zero_le_one
          linarith only [this, show Real.exp t * Real.exp t = Real.exp t ^ 2 by ring]
        have hcb := mul_le_mul hsq1 hexp_le_R hexp_pos.le zero_le_one
        linarith only [hcb, show Real.exp t ^ 2 * Real.exp t = Real.exp t ^ 3 by ring]
      have h5 : (M₁ * Real.exp t ^ 2) ^ 2 / (2 * c_b ^ 2) ≤ (1 / 8 : ℝ) * lam * Real.exp t := by
        rw [div_le_iff₀ (by positivity)]
        have h6 : (M₁ * Real.exp t ^ 2) ^ 2 = (M₁ ^ 2 * Real.exp t ^ 3) * Real.exp t := by ring
        rw [h6]
        have h7 : M₁ ^ 2 * Real.exp t ^ 3 ≤ c_b ^ 2 / 4 :=
          (mul_le_mul_of_nonneg_left hexp3 (sq_nonneg M₁)).trans h4
        have h8 : (M₁ ^ 2 * Real.exp t ^ 3) * Real.exp t ≤ (c_b ^ 2 / 4) * Real.exp t :=
          mul_le_mul_of_nonneg_right h7 hexp_pos.le
        have h9 : (c_b ^ 2 / 4) * Real.exp t ≤ (1 / 8 : ℝ) * lam * Real.exp t * (2 * c_b ^ 2) := by
          have := mul_le_mul_of_nonneg_right hlam (by positivity : 0 ≤ (c_b ^ 2 / 4) * Real.exp t)
          linarith only [this]
        exact h8.trans h9
      exact h3.trans h5
    have herr3 : (|βt (t, θ)| / β (t, θ)) * |carlPhi' lam t| ≤ (1 / 4 : ℝ) * lam * Real.exp t := by
      have h1 : |βt (t, θ)| / β (t, θ) ≤ (M₁ * Real.exp t ^ 2) / c_b :=
        div_le_div₀ (by positivity) hβt_bd hc_b_pos hβ_ge
      have h2 : M₁ * R ≤ c_b / 4 := by
        have := mul_le_mul_of_nonneg_left hR_cbM1 hM₁_nn
        have hden : 0 < 4 * M₁ + 1 := by positivity
        have h3 : M₁ * (c_b / (4 * M₁ + 1)) ≤ c_b / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
          linarith only [hc_b_pos]
        exact this.trans h3
      have h3 : (|βt (t, θ)| / β (t, θ)) * |carlPhi' lam t| ≤ ((M₁ * Real.exp t ^ 2) / c_b) * lam :=
        mul_le_mul h1 hφ'_abs (abs_nonneg _) (by positivity)
      have h4 : ((M₁ * Real.exp t ^ 2) / c_b) * lam ≤ (1 / 4 : ℝ) * lam * Real.exp t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc_b_pos]
        have h5 : M₁ * Real.exp t ^ 2 * lam = (M₁ * Real.exp t) * (lam * Real.exp t) := by ring
        have h6 : M₁ * Real.exp t ≤ c_b / 4 := (mul_le_mul_of_nonneg_left hexp_le_R hM₁_nn).trans h2
        have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ lam * Real.exp t)
        linarith only [h5, h7]
      exact h3.trans h4
    have hcoef : (1 / 2 : ℝ) * lam * Real.exp t ≤
        carlPhi'' lam t - βθ (t, θ) ^ 2 / 2 - βt (t, θ) ^ 2 / (2 * β (t, θ) ^ 2) -
        (|βt (t, θ)| / β (t, θ)) * |carlPhi' lam t| := by
      simp only [carlPhi'']; linarith only [herr1, herr2, herr3]
    have hineq := carleman_pointwise_ineq (u (t, θ)) (v (t, θ)) (ut (t, θ)) (vt (t, θ))
      (uθ (t, θ)) (vθ (t, θ)) (u_tθ (t, θ)) (v_tθ (t, θ))
      (β (t, θ)) (βt (t, θ)) (βθ (t, θ)) (carlPhi' lam t) (carlPhi'' lam t) hβ_pos
    have hpde := hlog_pde (t, θ) hq
    have hP1 : ut (t, θ) - carlPhi' lam t * u (t, θ) + β (t, θ) * vθ (t, θ) =
        Real.exp (carlPhi lam t) * carlChi' R t * Xt (t, θ) := by
      have hp1 : Xtt (t, θ) + β (t, θ) * Ytθ (t, θ) = 0 := hpde.1
      simp only [ut, u, vθ, carlW, carlW']
      linear_combination (Real.exp (carlPhi lam t) * carlChi R t) * hp1
    have hP2 : vt (t, θ) - carlPhi' lam t * v (t, θ) - β (t, θ) * uθ (t, θ) =
        Real.exp (carlPhi lam t) * carlChi' R t * Yt (t, θ) := by
      have hp2 : Ytt (t, θ) - β (t, θ) * Xtθ (t, θ) = 0 := hpde.2
      simp only [vt, v, uθ, carlW, carlW']
      linear_combination (Real.exp (carlPhi lam t) * carlChi R t) * hp2
    have hexp2 : Real.exp (2 * carlPhi lam t) = Real.exp (carlPhi lam t) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have hrhs_eq : (ut (t, θ) - carlPhi' lam t * u (t, θ) + β (t, θ) * vθ (t, θ)) ^ 2 +
        (vt (t, θ) - carlPhi' lam t * v (t, θ) - β (t, θ) * uθ (t, θ)) ^ 2 =
        Real.exp (2 * carlPhi lam t) * carlChi' R t ^ 2 * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2) := by
      rw [hP1, hP2, hexp2]; ring
    have hmul_c : (1 / 2 : ℝ) * lam * Real.exp t * (u (t, θ) ^ 2 + v (t, θ) ^ 2) ≤
        (carlPhi'' lam t - βθ (t, θ) ^ 2 / 2 - βt (t, θ) ^ 2 / (2 * β (t, θ) ^ 2) -
        (|βt (t, θ)| / β (t, θ)) * |carlPhi' lam t|) * (u (t, θ) ^ 2 + v (t, θ) ^ 2) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    dsimp only at hineq
    linarith [hineq, hrhs_eq, hmul_c]
  have hfd_cont : ∀ {f : Plane → ℝ}, ContDiffOn ℝ ∞ f Ω_log → ContinuousOn (fderiv ℝ f) Ω_log :=
    fun hf q hq => ((hf.contDiffAt (hΩ_open.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have hfd2_cont : ∀ {f : Plane → ℝ}, ContDiffOn ℝ ∞ f Ω_log → ContinuousOn (fderiv ℝ (fderiv ℝ f)) Ω_log :=
    fun hf q hq => (((hf.contDiffAt (hΩ_open.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have hXtt_c : ContinuousOn Xtt Ω_log :=
    (ContinuousLinearMap.apply ℝ ℝ (planeBasis 0)).continuous.comp_continuousOn (hfd_cont hXt_sm)
  have hXtθ_c : ContinuousOn Xtθ Ω_log :=
    (ContinuousLinearMap.apply ℝ ℝ (planeBasis 1)).continuous.comp_continuousOn (hfd_cont hXt_sm)
  have hYtt_c : ContinuousOn Ytt Ω_log :=
    (ContinuousLinearMap.apply ℝ ℝ (planeBasis 0)).continuous.comp_continuousOn (hfd_cont hYt_sm)
  have hYtθ_c : ContinuousOn Ytθ Ω_log :=
    (ContinuousLinearMap.apply ℝ ℝ (planeBasis 1)).continuous.comp_continuousOn (hfd_cont hYt_sm)
  have hXt_tθ_c : ContinuousOn Xt_tθ Ω_log :=
    ((ContinuousLinearMap.apply ℝ ℝ (planeBasis 1)).comp
      (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) (planeBasis 0))).continuous.comp_continuousOn (hfd2_cont hXt_sm)
  have hYt_tθ_c : ContinuousOn Yt_tθ Ω_log :=
    ((ContinuousLinearMap.apply ℝ ℝ (planeBasis 1)).comp
      (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) (planeBasis 0))).continuous.comp_continuousOn (hfd2_cont hYt_sm)
  have hβt_c : ContinuousOn βt Ω_log :=
    (ContinuousLinearMap.apply ℝ ℝ (planeBasis 0)).continuous.comp_continuousOn (hfd_cont hβ_sm)
  have hβθ_c : ContinuousOn βθ Ω_log :=
    (ContinuousLinearMap.apply ℝ ℝ (planeBasis 1)).continuous.comp_continuousOn (hfd_cont hβ_sm)
  have hu_c : ContinuousOn u Ω_log := (hw_cont.comp continuous_fst).continuousOn.mul hXt_sm.continuousOn
  have hv_c : ContinuousOn v Ω_log := (hw_cont.comp continuous_fst).continuousOn.mul hYt_sm.continuousOn
  have hut_c : ContinuousOn ut Ω_log :=
    ((hw'_cont.comp continuous_fst).continuousOn.mul hXt_sm.continuousOn).add
      ((hw_cont.comp continuous_fst).continuousOn.mul hXtt_c)
  have hvt_c : ContinuousOn vt Ω_log :=
    ((hw'_cont.comp continuous_fst).continuousOn.mul hYt_sm.continuousOn).add
      ((hw_cont.comp continuous_fst).continuousOn.mul hYtt_c)
  have huθ_c : ContinuousOn uθ Ω_log := (hw_cont.comp continuous_fst).continuousOn.mul hXtθ_c
  have hvθ_c : ContinuousOn vθ Ω_log := (hw_cont.comp continuous_fst).continuousOn.mul hYtθ_c
  have hu_tθ_c : ContinuousOn u_tθ Ω_log :=
    ((hw'_cont.comp continuous_fst).continuousOn.mul hXtθ_c).add
      ((hw_cont.comp continuous_fst).continuousOn.mul hXt_tθ_c)
  have hv_tθ_c : ContinuousOn v_tθ Ω_log :=
    ((hw'_cont.comp continuous_fst).continuousOn.mul hYtθ_c).add
      ((hw_cont.comp continuous_fst).continuousOn.mul hYt_tθ_c)
  have hDt_c : ContinuousOn Dt Ω_log := by
    have h1 : ContinuousOn (fun q : Plane => -carlPhi'' lam q.1 * (u q ^ 2 + v q ^ 2)) Ω_log :=
      (((continuous_carlPhi'' lam).comp continuous_fst).neg).continuousOn.mul ((hu_c.pow 2).add (hv_c.pow 2))
    have h2 : ContinuousOn (fun q : Plane => 2 * carlPhi' lam q.1 * (u q * ut q + v q * vt q)) Ω_log :=
      (continuous_const.mul ((continuous_carlPhi' lam).comp continuous_fst)).continuousOn.mul
        ((hu_c.mul hut_c).add (hv_c.mul hvt_c))
    have h3 : ContinuousOn (fun q : Plane => βt q * (u q * vθ q - v q * uθ q)) Ω_log :=
      hβt_c.mul ((hu_c.mul hvθ_c).sub (hv_c.mul huθ_c))
    have h4 : ContinuousOn (fun q : Plane => β q * (ut q * vθ q + u q * v_tθ q - vt q * uθ q - v q * u_tθ q)) Ω_log :=
      hβ_sm.continuousOn.mul ((((hut_c.mul hvθ_c).add (hu_c.mul hv_tθ_c)).sub (hvt_c.mul huθ_c)).sub (hv_c.mul hu_tθ_c))
    exact ((h1.sub h2).add h3).add h4
  have hDθ_c : ContinuousOn Dθ Ω_log :=
    (hβθ_c.mul ((hu_c.mul hvt_c).sub (hv_c.mul hut_c))).add
      (hβ_sm.continuousOn.mul ((((huθ_c.mul hvt_c).add (hu_c.mul hv_tθ_c)).sub (hvθ_c.mul hut_c)).sub (hv_c.mul hu_tθ_c)))
  have hE_c : ContinuousOn (fun q : Plane => (1 / 2 : ℝ) * lam * Real.exp q.1 * (u q ^ 2 + v q ^ 2)) Ω_log :=
    (by fun_prop : Continuous fun q : Plane => (1 / 2 : ℝ) * lam * Real.exp q.1).continuousOn.mul
      ((hu_c.pow 2).add (hv_c.pow 2))
  have hRHS_c : ContinuousOn (fun q : Plane => Real.exp (2 * carlPhi lam q.1) * carlChi' R q.1 ^ 2 * (Xt q ^ 2 + Yt q ^ 2)) Ω_log :=
    ((Real.continuous_exp.comp (continuous_const.mul ((continuous_carlPhi lam).comp continuous_fst))).continuousOn.mul
      ((((continuous_carlChi' R).comp continuous_fst).pow 2).continuousOn)).mul
        ((hXt_sm.continuousOn.pow 2).add (hYt_sm.continuousOn.pow 2))
  set I_T0 := ∫ t in T₀..Real.log (R / 4), ∫ θ in (0 : ℝ)..2 * π,
    Real.exp t * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2)
  have hT_bound : ∀ T : ℝ, T ≤ T₀ →
      (1 / 2 : ℝ) * lam * Real.exp (2 * carlPhi lam (Real.log (R / 4))) * I_T0 ≤
        (∫ θ in (0 : ℝ)..2 * π, Ft (T, θ)) +
        Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (Real.log R - Real.log (R / 2)) * (2 * π * C_cut) := by
    intro T hTT0
    have hTR4 : T < Real.log (R / 4) := hTT0.trans_lt hT₀
    have hTR : T ≤ Real.log R := (hTR4.trans (hlogR4_lt_R2.trans hlogR2_lt_R)).le
    have hrect_sub : Icc T (Real.log R) ×ˢ Icc (0 : ℝ) (2 * π) ⊆ Ω_log :=
      fun q hq => ⟨hq.1.2.trans_lt hlogR_lt, trivial⟩
    have hcont_t : ∀ {f : Plane → ℝ}, ContinuousOn f Ω_log →
        ContinuousOn (fun t => ∫ θ in (0 : ℝ)..2 * π, f (t, θ)) (Icc T (Real.log R)) :=
      fun hf => continuousOn_intervalIntegral_param (by positivity) (hf.mono hrect_sub)
    have hint_Dθ : ∀ t ∈ Icc T (Real.log R), (∫ θ in (0 : ℝ)..2 * π, Dθ (t, θ)) = 0 := by
      intro t ht
      have ht_lt : t < Real.log r₀ := ht.2.trans_lt hlogR_lt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
        (f := fun θ => Fθ (t, θ)) (f' := fun θ => Dθ (t, θ))
        (fun θ _ => hFθ_d (t, θ) ⟨ht_lt, trivial⟩)
        ((hDθ_c.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ _ => ⟨ht_lt, trivial⟩)).intervalIntegrable)
      rw [hftc]
      have hper_Fθ : Fθ (t, 2 * π) = Fθ (t, 0) := by
        simp only [Fθ, u, v, ut, vt, Xtt, Ytt, β, Function.comp_apply, logExpMap,
          hb_per t, hXt_per t, hYt_per t, hXt_t_per t ht_lt, hYt_t_per t ht_lt]
      rw [hper_Fθ, sub_self]
    have hstep_θ : ∀ t ∈ Icc T (Real.log R),
        (∫ θ in (0 : ℝ)..2 * π, Dt (t, θ)) +
        (∫ θ in (0 : ℝ)..2 * π, (1 / 2 : ℝ) * lam * Real.exp t * (u (t, θ) ^ 2 + v (t, θ) ^ 2)) ≤
        ∫ θ in (0 : ℝ)..2 * π, Real.exp (2 * carlPhi lam t) * carlChi' R t ^ 2 * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2) := by
      intro t ht
      have ht_lt : t < Real.log r₀ := ht.2.trans_lt hlogR_lt
      have hi1 : IntervalIntegrable (fun θ => Dt (t, θ)) volume 0 (2 * π) :=
        (hDt_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht_lt, trivial⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun θ => Dθ (t, θ)) volume 0 (2 * π) :=
        (hDθ_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht_lt, trivial⟩)).intervalIntegrable
      have hi3 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * lam * Real.exp t * (u (t, θ) ^ 2 + v (t, θ) ^ 2)) volume 0 (2 * π) :=
        (hE_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht_lt, trivial⟩)).intervalIntegrable
      have hi4 : IntervalIntegrable (fun θ => Real.exp (2 * carlPhi lam t) * carlChi' R t ^ 2 * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2)) volume 0 (2 * π) :=
        (hRHS_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht_lt, trivial⟩)).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
        ((hi1.sub hi2).add hi3) hi4 (fun θ hθ => hpw t ht.2 θ hθ)
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
          intervalIntegral.integral_sub hi1 hi2, hint_Dθ t ht, sub_zero] at hmono
      exact hmono
    have hstep_t := intervalIntegral.integral_mono_on (μ := volume) hTR
      (((hcont_t hDt_c).intervalIntegrable_of_Icc (μ := volume) hTR).add
        ((hcont_t hE_c).intervalIntegrable_of_Icc (μ := volume) hTR))
      ((hcont_t hRHS_c).intervalIntegrable_of_Icc (μ := volume) hTR) hstep_θ
    rw [intervalIntegral.integral_add ((hcont_t hDt_c).intervalIntegrable_of_Icc (μ := volume) hTR)
        ((hcont_t hE_c).intervalIntegrable_of_Icc (μ := volume) hTR)] at hstep_t
    have hDt_eval : (∫ t in T..Real.log R, ∫ θ in (0 : ℝ)..2 * π, Dt (t, θ)) =
        -(∫ θ in (0 : ℝ)..2 * π, Ft (T, θ)) := by
      rw [intervalIntegral_swap_continuousOn hTR (by positivity) (hDt_c.mono hrect_sub)]
      have heq : ∀ θ ∈ Icc (0 : ℝ) (2 * π), (∫ t in T..Real.log R, Dt (t, θ)) = -Ft (T, θ) := by
        intro θ _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := T) (b := Real.log R)
          (f := fun t => Ft (t, θ)) (f' := fun t => Dt (t, θ))
          (fun t ht => hFt_d (t, θ) ⟨(by rw [Set.uIcc_of_le hTR] at ht; exact ht.2.trans_lt hlogR_lt), trivial⟩)
          ((hDt_c.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨ht.2.trans_lt hlogR_lt, trivial⟩)).intervalIntegrable_of_Icc (μ := volume) hTR)
        have hFt_end : Ft (Real.log R, θ) = 0 := by
          simp [Ft, u, v, uθ, vθ, carlW, (carlChi_end hR_pos).1]
        rw [hftc, hFt_end, zero_sub]
      rw [intervalIntegral.integral_congr (fun θ hθ => heq θ (by rwa [Set.uIcc_of_le (by positivity)] at hθ)),
          intervalIntegral.integral_neg]
    have hE_lower : (1 / 2 : ℝ) * lam * Real.exp (2 * carlPhi lam (Real.log (R / 4))) * I_T0 ≤
        ∫ t in T..Real.log R, ∫ θ in (0 : ℝ)..2 * π,
          (1 / 2 : ℝ) * lam * Real.exp t * (u (t, θ) ^ 2 + v (t, θ) ^ 2) := by
      let gE : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..2 * π,
        (1 / 2 : ℝ) * lam * Real.exp t * (u (t, θ) ^ 2 + v (t, θ) ^ 2)
      have hgE_nn : ∀ t, 0 ≤ gE t := fun t =>
        intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
      have hgE_int : ∀ a b, T ≤ a → a ≤ b → b ≤ Real.log R → IntervalIntegrable gE volume a b :=
        fun a b ha hab hb => ((hcont_t hE_c).mono (fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)).intervalIntegrable_of_Icc hab
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hgE_int T T₀ le_rfl hTT0 (hT₀.le.trans (hlogR4_lt_R2.le.trans hlogR2_lt_R.le)))
        (hgE_int T₀ (Real.log R) hTT0 (hT₀.le.trans (hlogR4_lt_R2.le.trans hlogR2_lt_R.le)) le_rfl)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hgE_int T₀ (Real.log (R / 4)) hTT0 hT₀.le (hlogR4_lt_R2.le.trans hlogR2_lt_R.le))
        (hgE_int (Real.log (R / 4)) (Real.log R) hTR4.le (hlogR4_lt_R2.le.trans hlogR2_lt_R.le) le_rfl)
      have hnn1 : 0 ≤ ∫ t in T..T₀, gE t := intervalIntegral.integral_nonneg hTT0 fun t _ => hgE_nn t
      have hnn2 : 0 ≤ ∫ t in Real.log (R / 4)..Real.log R, gE t :=
        intervalIntegral.integral_nonneg (hlogR4_lt_R2.le.trans hlogR2_lt_R.le) fun t _ => hgE_nn t
      have hsub_int : (∫ t in T₀..Real.log (R / 4), gE t) ≤ ∫ t in T..Real.log R, gE t := by linarith
      have hcomp_I0 : (1 / 2 : ℝ) * lam * Real.exp (2 * carlPhi lam (Real.log (R / 4))) * I_T0 ≤
          ∫ t in T₀..Real.log (R / 4), gE t := by
        have hconst_pull : (1 / 2 : ℝ) * lam * Real.exp (2 * carlPhi lam (Real.log (R / 4))) * I_T0 =
            ∫ t in T₀..Real.log (R / 4), ∫ θ in (0 : ℝ)..2 * π,
              (1 / 2 : ℝ) * lam * Real.exp (2 * carlPhi lam (Real.log (R / 4))) *
                (Real.exp t * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2)) := by
          simp only [I_T0, ← intervalIntegral.integral_const_mul]
        rw [hconst_pull]
        refine intervalIntegral.integral_mono_on hT₀.le ?_ (hgE_int T₀ (Real.log (R / 4)) hTT0 hT₀.le (hlogR4_lt_R2.le.trans hlogR2_lt_R.le)) ?_
        · have hcont_I : ContinuousOn (fun q : Plane =>
              (1 / 2 : ℝ) * lam * Real.exp (2 * carlPhi lam (Real.log (R / 4))) *
                (Real.exp q.1 * (Xt q ^ 2 + Yt q ^ 2))) Ω_log :=
            continuousOn_const.mul
              ((Real.continuous_exp.comp continuous_fst).continuousOn.mul
                ((hXt_sm.continuousOn.pow 2).add (hYt_sm.continuousOn.pow 2)))
          exact ((hcont_t hcont_I).mono (fun t ht => ⟨hTT0.trans ht.1, ht.2.trans (hlogR4_lt_R2.le.trans hlogR2_lt_R.le)⟩)).intervalIntegrable_of_Icc hT₀.le
        · intro t ht
          have ht_lt : t < Real.log r₀ := ht.2.trans_lt (hlogR4_lt_R2.trans (hlogR2_lt_R.trans hlogR_lt))
          have hχ1 : carlChi R t = 1 := carlChi_eq_one hR_pos (ht.2.trans hlogR4_lt_R2.le)
          have hφ_ge : carlPhi lam (Real.log (R / 4)) ≤ carlPhi lam t :=
            carlPhi_anti hR_pos hR_half hlam ht.2 (hlogR4_lt_R2.le.trans hlogR2_lt_R.le)
          have hexp_ge : Real.exp (2 * carlPhi lam (Real.log (R / 4))) ≤ Real.exp (2 * carlPhi lam t) :=
            Real.exp_le_exp.mpr (by linarith)
          refine intervalIntegral.integral_mono_on (by positivity)
            ((continuousOn_const.mul (continuousOn_const.mul
              (((hXt_sm.continuousOn.pow 2).add (hYt_sm.continuousOn.pow 2)).comp
                (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht_lt, trivial⟩)))).intervalIntegrable)
            ((hE_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht_lt, trivial⟩)).intervalIntegrable)
            fun θ _ => ?_
          have hexp2 : Real.exp (2 * carlPhi lam t) = Real.exp (carlPhi lam t) ^ 2 := by
            rw [two_mul, Real.exp_add, sq]
          have huv_eq : u (t, θ) ^ 2 + v (t, θ) ^ 2 = Real.exp (2 * carlPhi lam t) * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2) := by
            simp only [u, v, carlW, hχ1, mul_one, hexp2]; ring
          rw [huv_eq]
          have hfac : 0 ≤ (1 / 2 : ℝ) * lam * Real.exp t * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2) := by positivity
          have := mul_le_mul_of_nonneg_right hexp_ge hfac
          linarith
      exact hcomp_I0.trans hsub_int
    have hRHS_upper :
        (∫ t in T..Real.log R, ∫ θ in (0 : ℝ)..2 * π,
          Real.exp (2 * carlPhi lam t) * carlChi' R t ^ 2 * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2)) ≤
        Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (Real.log R - Real.log (R / 2)) * (2 * π * C_cut) := by
      let gR : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..2 * π,
        Real.exp (2 * carlPhi lam t) * carlChi' R t ^ 2 * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2)
      have hTR2 : T ≤ Real.log (R / 2) := (hTR4.trans hlogR4_lt_R2).le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (((hcont_t hRHS_c).mono (fun t ht => ⟨ht.1, ht.2.trans hlogR2_lt_R.le⟩)).intervalIntegrable_of_Icc hTR2)
        (((hcont_t hRHS_c).mono (fun t ht => ⟨hTR2.trans ht.1, ht.2⟩)).intervalIntegrable_of_Icc hlogR2_lt_R.le)
      have hleft0 : (∫ t in T..Real.log (R / 2), gR t) = 0 := by
        have hcongr : ∀ t ∈ Set.uIcc T (Real.log (R / 2)), gR t = 0 := by
          intro t ht; rw [Set.uIcc_of_le hTR2] at ht
          simp [gR, carlChi'_eq_zero_left hR_pos ht.2]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [← hsplit, hleft0, zero_add]
      have hconst_int : (∫ _ in Real.log (R / 2)..Real.log R,
          Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (2 * π * C_cut)) =
          Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (Real.log R - Real.log (R / 2)) * (2 * π * C_cut) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on hlogR2_lt_R.le
        (((hcont_t hRHS_c).mono (fun t ht => ⟨hTR2.trans ht.1, ht.2⟩)).intervalIntegrable_of_Icc hlogR2_lt_R.le)
        intervalIntegrable_const fun t ht => ?_
      have ht_lt : t < Real.log r₀ := ht.2.trans_lt hlogR_lt
      have hφ_le : Real.exp (2 * carlPhi lam t) ≤ Real.exp (2 * carlPhi lam (Real.log (R / 2))) :=
        Real.exp_le_exp.mpr (by linarith [carlPhi_anti hR_pos hR_half hlam ht.1 ht.2])
      have hinner_const : (∫ _ in (0 : ℝ)..2 * π, Real.exp (2 * carlPhi lam (Real.log (R / 2))) * C_cut) =
          Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (2 * π * C_cut) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      rw [← hinner_const]
      refine intervalIntegral.integral_mono_on (by positivity)
        ((hRHS_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht_lt, trivial⟩)).intervalIntegrable)
        intervalIntegrable_const fun θ hθ => ?_
      have hbd := hC_cut_bd (t, θ) ⟨ht, hθ⟩
      rw [mul_assoc]
      exact mul_le_mul hφ_le hbd (by positivity) (by positivity)
    linarith [hstep_t, hDt_eval, hE_lower, hRHS_upper]
  have hFt_tendsto : Tendsto (fun T => ∫ θ in (0 : ℝ)..2 * π, Ft (T, θ)) atBot (𝓝 0) :=
    carleman_boundary_flux_tendsto hr₀ hR_pos hR_r0 hR_half hlam hb_sm hx_tilde_sm hy_tilde_sm hx_tilde_inf hy_tilde_inf
  have hlim_le : (1 / 2 : ℝ) * lam * Real.exp (2 * carlPhi lam (Real.log (R / 4))) * I_T0 ≤
      Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (Real.log R - Real.log (R / 2)) * (2 * π * C_cut) := by
    have h_ev : ∀ᶠ T in atBot,
        (1 / 2 : ℝ) * lam * Real.exp (2 * carlPhi lam (Real.log (R / 4))) * I_T0 ≤
        (∫ θ in (0 : ℝ)..2 * π, Ft (T, θ)) +
        Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (Real.log R - Real.log (R / 2)) * (2 * π * C_cut) :=
      Filter.eventually_of_mem (Filter.Iic_mem_atBot T₀) hT_bound
    have htend_rhs : Tendsto (fun T => (∫ θ in (0 : ℝ)..2 * π, Ft (T, θ)) +
        Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (Real.log R - Real.log (R / 2)) * (2 * π * C_cut))
        atBot (𝓝 (0 + Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (Real.log R - Real.log (R / 2)) * (2 * π * C_cut))) :=
      hFt_tendsto.add tendsto_const_nhds
    simpa using ge_of_tendsto htend_rhs h_ev
  have hφ_drop : Real.exp (2 * carlPhi lam (Real.log (R / 2))) ≤ Real.exp (2 * carlPhi lam (Real.log (R / 4))) :=
    Real.exp_le_exp.mpr (by linarith [carlPhi_anti hR_pos hR_half hlam hlogR4_lt_R2.le hlogR2_lt_R.le])
  have hC_nn_int : 0 ≤ (Real.log R - Real.log (R / 2)) * (2 * π * C_cut) :=
    mul_nonneg (sub_nonneg.mpr hlogR2_lt_R.le) (by positivity)
  have hcancel : Real.exp (2 * carlPhi lam (Real.log (R / 4))) * ((1 / 2 : ℝ) * lam * I_T0) ≤
      Real.exp (2 * carlPhi lam (Real.log (R / 4))) * ((Real.log R - Real.log (R / 2)) * (2 * π * C_cut)) := by
    calc Real.exp (2 * carlPhi lam (Real.log (R / 4))) * ((1 / 2 : ℝ) * lam * I_T0)
        = (1 / 2 : ℝ) * lam * Real.exp (2 * carlPhi lam (Real.log (R / 4))) * I_T0 := by ring
      _ ≤ Real.exp (2 * carlPhi lam (Real.log (R / 2))) * (Real.log R - Real.log (R / 2)) * (2 * π * C_cut) := hlim_le
      _ = Real.exp (2 * carlPhi lam (Real.log (R / 2))) * ((Real.log R - Real.log (R / 2)) * (2 * π * C_cut)) := by ring
      _ ≤ Real.exp (2 * carlPhi lam (Real.log (R / 4))) * ((Real.log R - Real.log (R / 2)) * (2 * π * C_cut)) :=
          mul_le_mul_of_nonneg_right hφ_drop hC_nn_int
  exact le_of_mul_le_mul_left hcancel (Real.exp_pos _)

/-- Sending `lam → ∞` in `carleman_fixed_lam_bound` shows `(y_tilde, x_tilde) = (0, 0)` on `ball 0 (R/8)`. -/
private theorem log_polar_vanishing_of_pde {r₀ R c_b M₁ M₂ : ℝ}
    (hr₀ : 0 < r₀) (hR_pos : 0 < R) (hR_r0 : R ≤ r₀ / 2) (hR_half : R ≤ 1 / 2)
    (hc_b_pos : 0 < c_b) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hR_cbM1 : R ≤ c_b / (4 * M₁ + 1)) (hR_M2 : R ≤ 1 / (4 * M₂ ^ 2 + 1))
    (hR_cbM1sq : R ≤ c_b ^ 2 / (4 * M₁ ^ 2 + 1))
    {b x_tilde y_tilde : Plane → ℝ}
    (hb_sm : ContDiffOn ℝ ∞ b (Ioo (-r₀) r₀ ×ˢ Set.univ))
    (hb_ge : ∀ p ∈ Icc (0 : ℝ) (r₀ / 2) ×ˢ Icc (0 : ℝ) (2 * π), c_b ≤ b p)
    (hb_dr_bd : ∀ r ∈ Icc (0 : ℝ) (r₀ / 2), ∀ θ ∈ Icc (0 : ℝ) (2 * π), |WeylMap.partialP 0 b (r, θ)| ≤ M₁ * r)
    (hb_dθ_bd : ∀ r ∈ Icc (0 : ℝ) (r₀ / 2), ∀ θ ∈ Icc (0 : ℝ) (2 * π), |WeylMap.partialP 1 b (r, θ)| ≤ M₂ * r)
    (hb_per : ∀ t : ℝ, b (Real.exp t, 2 * π) = b (Real.exp t, 0))
    (hx_tilde_sm : ContDiffOn ℝ ∞ x_tilde (Metric.ball 0 r₀))
    (hy_tilde_sm : ContDiffOn ℝ ∞ y_tilde (Metric.ball 0 r₀))
    (hx_tilde_inf : ∀ k : ℕ, iteratedFDeriv ℝ k x_tilde 0 = 0)
    (hy_tilde_inf : ∀ k : ℕ, iteratedFDeriv ℝ k y_tilde 0 = 0)
    (hpolar_pde : ∀ p ∈ Ioo (-r₀) r₀ ×ˢ Set.univ, 0 < p.1 →
      p.1 * WeylMap.partialP 0 (x_tilde ∘ polarMap) p + b p * WeylMap.partialP 1 (y_tilde ∘ polarMap) p = 0 ∧
      p.1 * WeylMap.partialP 0 (y_tilde ∘ polarMap) p - b p * WeylMap.partialP 1 (x_tilde ∘ polarMap) p = 0) :
    ∀ v ∈ Metric.ball (0 : Plane) (R / 8), y_tilde v = 0 ∧ x_tilde v = 0 := by
  let Ω_log : Set Plane := Iio (Real.log r₀) ×ˢ Set.univ
  let Xt : Plane → ℝ := x_tilde ∘ polarMap ∘ logExpMap
  let Yt : Plane → ℝ := y_tilde ∘ polarMap ∘ logExpMap
  have hXt_sm : ContDiffOn ℝ ∞ Xt Ω_log :=
    (hx_tilde_sm.comp polarMap_smooth.contDiffOn polarMap_mapsTo).comp logExpMap_smooth.contDiffOn (logExpMap_mapsTo hr₀)
  have hYt_sm : ContDiffOn ℝ ∞ Yt Ω_log :=
    (hy_tilde_sm.comp polarMap_smooth.contDiffOn polarMap_mapsTo).comp logExpMap_smooth.contDiffOn (logExpMap_mapsTo hr₀)
  have hlogR_lt : Real.log R < Real.log r₀ := Real.log_lt_log hR_pos (by linarith)
  have hlogR4_lt_R2 : Real.log (R / 4) < Real.log (R / 2) := Real.log_lt_log (by linarith) (by linarith)
  have hlogR2_lt_R : Real.log (R / 2) < Real.log R := Real.log_lt_log (half_pos hR_pos) (by linarith)
  let K_cut : Set Plane := Icc (Real.log (R / 2)) (Real.log R) ×ˢ Icc (0 : ℝ) (2 * π)
  have hK_cut_sub : K_cut ⊆ Ω_log := fun q hq => ⟨hq.1.2.trans_lt hlogR_lt, trivial⟩
  have hcut_cont : ContinuousOn (fun q : Plane => carlChi' R q.1 ^ 2 * (Xt q ^ 2 + Yt q ^ 2)) K_cut :=
    ((((continuous_carlChi' R).comp continuous_fst).pow 2).continuousOn).mul
      (((hXt_sm.continuousOn.mono hK_cut_sub).pow 2).add ((hYt_sm.continuousOn.mono hK_cut_sub).pow 2))
  obtain ⟨C_cut_raw, hC_cut_raw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcut_cont
  let C_cut : ℝ := max C_cut_raw 0
  have hC_cut_nn : 0 ≤ C_cut := le_max_right _ _
  have hC_cut_bd : ∀ q ∈ K_cut, carlChi' R q.1 ^ 2 * (Xt q ^ 2 + Yt q ^ 2) ≤ C_cut := by
    intro q hq
    have h1 := (hC_cut_raw q hq).trans (le_max_left C_cut_raw 0)
    simp only [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hI_zero : ∀ T₀ : ℝ, T₀ < Real.log (R / 4) →
      (∫ t in T₀..Real.log (R / 4), ∫ θ in (0 : ℝ)..2 * π,
        Real.exp t * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2)) = 0 := by
    intro T₀ hT₀
    set I_T0 := ∫ t in T₀..Real.log (R / 4), ∫ θ in (0 : ℝ)..2 * π,
      Real.exp t * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2)
    have hI_nn : 0 ≤ I_T0 :=
      intervalIntegral.integral_nonneg hT₀.le fun t _ =>
        intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
    by_contra hne
    have hI_pos : 0 < I_T0 := lt_of_le_of_ne hI_nn (Ne.symm hne)
    let lam₀ := max 1 (2 * ((Real.log R - Real.log (R / 2)) * (2 * π * C_cut) + 1) / I_T0)
    have h1 := carleman_fixed_lam_bound (lam := lam₀) hr₀ hR_pos hR_r0 hR_half hc_b_pos hM₁_nn hM₂_nn
      hR_cbM1 hR_M2 hR_cbM1sq hC_cut_nn hT₀ (le_max_left 1 _) hb_sm hb_ge hb_dr_bd hb_dθ_bd
      hb_per hx_tilde_sm hy_tilde_sm hx_tilde_inf hy_tilde_inf hpolar_pde hC_cut_bd
    have h2 : 2 * ((Real.log R - Real.log (R / 2)) * (2 * π * C_cut) + 1) / I_T0 ≤ lam₀ := le_max_right _ _
    have h3 : (Real.log R - Real.log (R / 2)) * (2 * π * C_cut) + 1 ≤ (1 / 2 : ℝ) * lam₀ * I_T0 := by
      have hm := mul_le_mul_of_nonneg_right h2 hI_pos.le
      rw [div_mul_cancel₀ _ hI_pos.ne'] at hm
      linarith
    linarith
  have hXY_zero : ∀ t < Real.log (R / 4), ∀ θ ∈ Icc (0 : ℝ) (2 * π), Xt (t, θ) = 0 ∧ Yt (t, θ) = 0 := by
    intro t ht θ hθ
    let T₀ := t - 1
    have hT₀ : T₀ < Real.log (R / 4) := by linarith
    have h0 := hI_zero T₀ hT₀
    have hcont_outer : ContinuousOn (fun s => ∫ α in (0 : ℝ)..2 * π,
        Real.exp s * (Xt (s, α) ^ 2 + Yt (s, α) ^ 2)) (Icc T₀ (Real.log (R / 4))) := by
      have hsub : Icc T₀ (Real.log (R / 4)) ×ˢ Icc (0 : ℝ) (2 * π) ⊆ Ω_log :=
        fun q hq => ⟨hq.1.2.trans_lt (hlogR4_lt_R2.trans (hlogR2_lt_R.trans hlogR_lt)), trivial⟩
      have h1 : ContinuousOn (fun q : Plane => Real.exp q.1 * (Xt q ^ 2 + Yt q ^ 2)) Ω_log :=
        (Real.continuous_exp.comp continuous_fst).continuousOn.mul
          ((hXt_sm.continuousOn.pow 2).add (hYt_sm.continuousOn.pow 2))
      exact continuousOn_intervalIntegral_param (by positivity) (h1.mono hsub)
    have houter0 : (∫ α in (0 : ℝ)..2 * π, Real.exp t * (Xt (t, α) ^ 2 + Yt (t, α) ^ 2)) = 0 := by
      by_contra hne
      have hpos : 0 < ∫ α in (0 : ℝ)..2 * π, Real.exp t * (Xt (t, α) ^ 2 + Yt (t, α) ^ 2) :=
        lt_of_le_of_ne (intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity) (Ne.symm hne)
      have hnhds := (hcont_outer t ⟨by linarith, ht.le⟩).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (half_lt_self hpos))
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ, hδ_sub⟩ := hnhds
      let b' := min (Real.log (R / 4)) (t + δ / 2)
      have htb' : t < b' := lt_min ht (by linarith)
      let f := fun s => ∫ α in (0 : ℝ)..2 * π, Real.exp s * (Xt (s, α) ^ 2 + Yt (s, α) ^ 2)
      have hf_int : ∀ a b, T₀ ≤ a → a ≤ b → b ≤ Real.log (R / 4) → IntervalIntegrable f volume a b :=
        fun a b ha hab hb => (hcont_outer.mono (fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩)).intervalIntegrable_of_Icc hab
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int T₀ t le_rfl (by linarith) ht.le) (hf_int t (Real.log (R / 4)) (by linarith) ht.le le_rfl)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int t b' (by linarith) htb'.le (min_le_left _ _))
        (hf_int b' (Real.log (R / 4)) (by linarith) (min_le_left _ _) le_rfl)
      have hnn1 : 0 ≤ ∫ s in T₀..t, f s := intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity
      have hnn2 : 0 ≤ ∫ s in b'..Real.log (R / 4), f s := intervalIntegral.integral_nonneg (min_le_left _ _) fun _ _ =>
        intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity
      have hmid : (b' - t) * (f t / 2) ≤ ∫ s in t..b', f s := by
        rw [← (by rw [intervalIntegral.integral_const, smul_eq_mul] : (∫ _ in t..b', f t / 2) = (b' - t) * (f t / 2))]
        refine intervalIntegral.integral_mono_on htb'.le intervalIntegrable_const
          (hf_int t b' (by linarith) htb'.le (min_le_left _ _)) fun s hs => ?_
        have hmem : s ∈ Metric.ball t δ ∩ Icc T₀ (Real.log (R / 4)) := by
          refine ⟨?_, ⟨by linarith [hs.1], hs.2.trans (min_le_left _ _)⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
          constructor <;> linarith [hs.1]
        exact (hδ_sub hmem).le
      have hprod_pos : 0 < (b' - t) * (f t / 2) := mul_pos (sub_pos.mpr htb') (half_pos hpos)
      linarith
    have hpt0 : Real.exp t * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2) = 0 := by
      have ht_lt : t < Real.log r₀ := ht.trans (hlogR4_lt_R2.trans (hlogR2_lt_R.trans hlogR_lt))
      have hcont_in : ContinuousOn (fun α => Real.exp t * (Xt (t, α) ^ 2 + Yt (t, α) ^ 2)) (Icc (0 : ℝ) (2 * π)) :=
        continuousOn_const.mul (((hXt_sm.continuousOn.pow 2).add (hYt_sm.continuousOn.pow 2)).comp
          (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht_lt, trivial⟩))
      by_contra hne
      have hpos : 0 < Real.exp t * (Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hne)
      have hnhds := (hcont_in θ hθ).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (half_lt_self hpos))
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ, hδ_sub⟩ := hnhds
      let a' := max (0 : ℝ) (θ - δ / 2)
      let b' := min (2 * π) (θ + δ / 2)
      have hab' : a' < b' := by
        simp only [a', b', max_lt_iff, lt_min_iff]
        refine ⟨⟨by positivity, by linarith [hθ.2, hδ]⟩, ⟨by linarith [hθ.1, hδ], by linarith [hδ]⟩⟩
      let f := fun α => Real.exp t * (Xt (t, α) ^ 2 + Yt (t, α) ^ 2)
      have hf_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2 * π → IntervalIntegrable f volume a b :=
        fun a b ha hab hb => (hcont_in.mono (fun α hα => ⟨ha.trans hα.1, hα.2.trans hb⟩)).intervalIntegrable_of_Icc hab
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int 0 a' le_rfl (le_max_left _ _) (hab'.le.trans (min_le_left _ _)))
        (hf_int a' (2 * π) (le_max_left _ _) (hab'.le.trans (min_le_left _ _)) le_rfl)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int a' b' (le_max_left _ _) hab'.le (min_le_left _ _))
        (hf_int b' (2 * π) ((le_max_left _ _).trans hab'.le) (min_le_left _ _) le_rfl)
      have hnn1 : 0 ≤ ∫ α in (0 : ℝ)..a', f α := intervalIntegral.integral_nonneg (le_max_left _ _) fun _ _ => by positivity
      have hnn2 : 0 ≤ ∫ α in b'..2 * π, f α := intervalIntegral.integral_nonneg (min_le_left _ _) fun _ _ => by positivity
      have hmid : (b' - a') * (f θ / 2) ≤ ∫ α in a'..b', f α := by
        rw [← (by rw [intervalIntegral.integral_const, smul_eq_mul] : (∫ _ in a'..b', f θ / 2) = (b' - a') * (f θ / 2))]
        refine intervalIntegral.integral_mono_on hab'.le intervalIntegrable_const
          (hf_int a' b' (le_max_left _ _) hab'.le (min_le_left _ _)) fun α hα => ?_
        have hmem : α ∈ Metric.ball θ δ ∩ Icc (0 : ℝ) (2 * π) := by
          refine ⟨?_, ⟨(le_max_left _ _).trans hα.1, hα.2.trans (min_le_left _ _)⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [le_max_right (0 : ℝ) (θ - δ / 2), min_le_right (2 * π) (θ + δ / 2), hα.1, hα.2]
        exact (hδ_sub hmem).le
      have hprod_pos : 0 < (b' - a') * (f θ / 2) := mul_pos (sub_pos.mpr hab') (half_pos hpos)
      linarith
    have hsq0 : Xt (t, θ) ^ 2 + Yt (t, θ) ^ 2 = 0 := (mul_eq_zero.mp hpt0).resolve_left (Real.exp_pos t).ne'
    exact ⟨sq_eq_zero_iff.mp (by linarith only [hsq0, sq_nonneg (Xt (t, θ)), sq_nonneg (Yt (t, θ))]),
           sq_eq_zero_iff.mp (by linarith only [hsq0, sq_nonneg (Xt (t, θ)), sq_nonneg (Yt (t, θ))])⟩
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0
    have hx0 : x_tilde 0 = 0 := by
      have := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Plane) ℝ => M Fin.elim0) (hx_tilde_inf 0)
      simpa [iteratedFDeriv_zero_apply] using this
    have hy0 : y_tilde 0 = 0 := by
      have := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Plane) ℝ => M Fin.elim0) (hy_tilde_inf 0)
      simpa [iteratedFDeriv_zero_apply] using this
    exact ⟨hy0, hx0⟩
  · let r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
    have hsq_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      by_contra hle
      have h1 : v.1 = 0 := sq_eq_zero_iff.mp (by linarith only [hle, sq_nonneg v.1, sq_nonneg v.2])
      have h2 : v.2 = 0 := sq_eq_zero_iff.mp (by linarith only [hle, sq_nonneg v.1, sq_nonneg v.2])
      exact hv0 (Prod.ext h1 h2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
    have hr_lt : r < R / 4 := by
      have hv1 : |v.1| < R / 8 := by
        have := (norm_fst_le v).trans_lt (by simpa using hv : ‖v‖ < R / 8)
        simpa [Real.norm_eq_abs] using this
      have hv2 : |v.2| < R / 8 := by
        have := (norm_snd_le v).trans_lt (by simpa using hv : ‖v‖ < R / 8)
        simpa [Real.norm_eq_abs] using this
      have hsq_lt : v.1 ^ 2 + v.2 ^ 2 < (R / 4) ^ 2 := by
        have h1 : v.1 ^ 2 < (R / 8) ^ 2 := by rw [← sq_abs v.1]; exact sq_lt_sq' (by linarith only [abs_nonneg v.1, hv1]) hv1
        have h2 : v.2 ^ 2 < (R / 8) ^ 2 := by rw [← sq_abs v.2]; exact sq_lt_sq' (by linarith only [abs_nonneg v.2, hv2]) hv2
        have hR2 : (R / 8) ^ 2 + (R / 8) ^ 2 < (R / 4) ^ 2 := by
          have : 0 < R ^ 2 := sq_pos_of_pos hR_pos
          linarith only [this, show (R / 4) ^ 2 - ((R / 8) ^ 2 + (R / 8) ^ 2) = R ^ 2 / 32 by ring]
        linarith only [h1, h2, hR2]
      exact (Real.sqrt_lt' (by linarith only [hR_pos])).mpr hsq_lt
    let α := Real.arccos (v.1 / r)
    let θ := if 0 ≤ v.2 then α else 2 * π - α
    have hv1_div : v.1 / r ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      have hsq : |v.1| ^ 2 ≤ r ^ 2 := by rw [sq_abs, Real.sq_sqrt hsq_pos.le]; linarith only [sq_nonneg v.2]
      nlinarith only [hsq, abs_nonneg v.1, hr_pos]
    have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * π) := by
      simp only [θ, α]; split_ifs
      · exact ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [Real.arccos_le_pi (v.1 / r), Real.pi_pos], by linarith [Real.arccos_nonneg (v.1 / r)]⟩
    have hcos : Real.cos θ = v.1 / r := by
      simp only [θ]; split_ifs
      · exact Real.cos_arccos hv1_div.1 hv1_div.2
      · rw [Real.cos_two_pi_sub, Real.cos_arccos hv1_div.1 hv1_div.2]
    have hsin_α : Real.sin α = |v.2| / r := by
      rw [Real.sin_arccos]
      have h1 : 1 - (v.1 / r) ^ 2 = (|v.2| / r) ^ 2 := by
        have hr2 : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt hsq_pos.le
        rw [div_pow, div_pow, sq_abs]; field_simp [hr_pos.ne']; linarith
      rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg _) hr_pos.le)]
    have hsin : Real.sin θ = v.2 / r := by
      simp only [θ]; split_ifs with h2
      · rw [hsin_α, abs_of_nonneg h2]
      · rw [Real.sin_two_pi_sub, hsin_α, abs_of_neg (not_le.mp h2), neg_div, neg_neg]
    have hPv : polarMap (Real.exp (Real.log r), θ) = v := by
      rw [Real.exp_log hr_pos]
      ext
      · simp [polarMap, hcos, mul_div_cancel₀ _ hr_pos.ne']
      · simp [polarMap, hsin, mul_div_cancel₀ _ hr_pos.ne']
    have hz := hXY_zero (Real.log r) (Real.log_lt_log hr_pos hr_lt) θ hθ_mem
    exact ⟨by simpa [Yt, logExpMap, hPv] using hz.2, by simpa [Xt, logExpMap, hPv] using hz.1⟩

/-- **Strong unique continuation at `0` (normalized):**
If `q 0 = 1`, `dx = *_q dy` on an open neighborhood `U` of `0`, and both `y` and `x` vanish to
infinite order at `0`, then `y = 0` and `x = 0` on an open ball around `0`. -/
theorem unique_continuation_of_infinite_vanishing {U : Set Plane} (hU : IsOpen U)
    (h0 : (0 : Plane) ∈ U)
    {q : Plane → WeylMap.BaseMat}
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, WeylMap.IsPosDef2 (q z))
    (hq0 : q 0 = 1)
    {y x : Plane → ℝ}
    (hy_sm : ContDiffOn ℝ ∞ y U) (hx_sm : ContDiffOn ℝ ∞ x U)
    (hhodge : ∀ z ∈ U, ∀ a : Fin 2, WeylMap.partialP a x z = WeylMap.hodgeStar q y z a)
    (hy_inf : ∀ k : ℕ, iteratedFDeriv ℝ k y 0 = 0)
    (hx_inf : ∀ k : ℕ, iteratedFDeriv ℝ k x 0 = 0) :
    ∃ r > 0, Metric.ball (0 : Plane) r ⊆ U ∧
      ∀ z ∈ Metric.ball (0 : Plane) r, y z = 0 ∧ x z = 0 := by
  obtain ⟨φ, q_exp, r₀, hr₀, hφ_sm, hφ0, hφ_maps, hφ_det, hq_exp_eq, hq_exp_sm, hq_exp_pos,
    hq_exp0, hq_exp_jet0, hgauss, himg_open⟩ :=
    exists_geodesic_normal_coords hU h0 hq_sm hq_pos hq0
  let y_tilde : Plane → ℝ := y ∘ φ
  let x_tilde : Plane → ℝ := x ∘ φ
  have hy_tilde_sm : ContDiffOn ℝ ∞ y_tilde (Metric.ball 0 r₀) := hy_sm.comp hφ_sm hφ_maps
  have hx_tilde_sm : ContDiffOn ℝ ∞ x_tilde (Metric.ball 0 r₀) := hx_sm.comp hφ_sm hφ_maps
  have htilde_hodge : ∀ v ∈ Metric.ball 0 r₀, ∀ a : Fin 2,
      WeylMap.partialP a x_tilde v = WeylMap.hodgeStar q_exp y_tilde v a := by
    intro v hv a
    have hpb := hodgeStar_pullback_eq (σ₁ := 1) (hq_pos (φ v) (hφ_maps hv)) (hq_exp_eq v hv).symm
      (hφ_det v hv).ne'
      ((hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt (by simp))
      ((hy_sm.contDiffAt (hU.mem_nhds (hφ_maps hv))).differentiableAt (by simp))
      ((hx_sm.contDiffAt (hU.mem_nhds (hφ_maps hv))).differentiableAt (by simp))
      EventuallyEq.rfl EventuallyEq.rfl (fun c => by rw [one_mul]; exact hhodge (φ v) (hφ_maps hv) c) a
    simpa [hφ_det v hv] using hpb
  have hcomp_inf : ∀ k : ℕ, ∀ {f : Plane → ℝ}, ContDiffOn ℝ ∞ f U →
      (∀ m : ℕ, iteratedFDeriv ℝ m f 0 = 0) →
      iteratedFDeriv ℝ k (f ∘ φ) 0 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro f hf_sm hf_inf
      cases k with
      | zero =>
        ext m
        have hf0 : f 0 = 0 := by
          have := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Plane) ℝ => M Fin.elim0) (hf_inf 0)
          simpa [iteratedFDeriv_zero_apply] using this
        simp [iteratedFDeriv_zero_apply, hφ0, hf0]
      | succ n =>
        have hev_fd : fderiv ℝ (f ∘ φ) =ᶠ[𝓝 (0 : Plane)]
            fun v =>
              (WeylMap.partialP 0 f (φ v)) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ φ v)) +
              (WeylMap.partialP 1 f (φ v)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ φ v)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with v hv
          have hdf := (hf_sm.contDiffAt (hU.mem_nhds (hφ_maps hv))).differentiableAt (by simp)
          have hdφ := (hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
          apply ContinuousLinearMap.ext; intro w
          rw [(hdf.hasFDerivAt.comp v hdφ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
          have hs : fderiv ℝ φ v w = (fderiv ℝ φ v w).1 • planeBasis 0 + (fderiv ℝ φ v w).2 • planeBasis 1 := by
            ext <;> simp [planeBasis]
          conv_lhs => rw [hs]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have hp0 : WeylMap.partialP 0 f (φ v) = fderiv ℝ f (φ v) (planeBasis 0) := rfl
          have hp1 : WeylMap.partialP 1 f (φ v) = fderiv ℝ f (φ v) (planeBasis 1) := rfl
          rw [hp0, hp1]
          simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
          ring
        have hpart_sm : ∀ a : Fin 2, ContDiffOn ℝ ∞ (WeylMap.partialP a f) U := by
          intro a z hz
          have hfd := (hf_sm.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
          have hcomp := hfd.clm_apply (contDiffAt_const (c := planeBasis a))
          refine hcomp.contDiffWithinAt.congr (fun w _ => ?_) ?_ <;> (fin_cases a <;> rfl)
        have hpart_inf : ∀ a : Fin 2, ∀ m : ℕ, iteratedFDeriv ℝ m (WeylMap.partialP a f) 0 = 0 := by
          intro a m
          have heq_f : WeylMap.partialP a f = (ContinuousLinearMap.apply ℝ ℝ (planeBasis a)) ∘ (fderiv ℝ f) := by
            funext w; fin_cases a <;> rfl
          rw [heq_f]
          have hcd_fd : ContDiffAt ℝ m (fderiv ℝ f) 0 :=
            ((hf_sm.contDiffAt (hU.mem_nhds h0)).fderiv_right (m := ∞) (by simp)).of_le (by simp)
          rw [(ContinuousLinearMap.apply ℝ ℝ (planeBasis a)).iteratedFDeriv_comp_left hcd_fd le_rfl]
          ext v
          simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
            ContinuousLinearMap.apply_apply, _root_.zero_apply]
          have hconn : iteratedFDeriv ℝ m (fderiv ℝ f) 0 v (planeBasis a) =
              iteratedFDeriv ℝ (m + 1) f 0 (Fin.snoc v (planeBasis a)) := by
            rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
          rw [hconn, hf_inf (m + 1)]; rfl
        have hsm0 : ContDiffAt ℝ n (fun v => WeylMap.partialP 0 f (φ v)) 0 :=
          (((hpart_sm 0).comp hφ_sm hφ_maps).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).of_le (by simp)
        have hsm1 : ContDiffAt ℝ n (fun v => WeylMap.partialP 1 f (φ v)) 0 :=
          (((hpart_sm 1).comp hφ_sm hφ_maps).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).of_le (by simp)
        have hL0 : ContDiffAt ℝ n (fun v => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ φ v)) 0 := by
          have h1 : ContDiffAt ℝ n (fderiv ℝ φ) 0 :=
            ((hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).fderiv_right (m := ∞) (by simp)).of_le (by simp)
          exact ((ContinuousLinearMap.compL ℝ Plane Plane ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.contDiffAt.comp 0 h1
        have hL1 : ContDiffAt ℝ n (fun v => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ φ v)) 0 := by
          have h1 : ContDiffAt ℝ n (fderiv ℝ φ) 0 :=
            ((hφ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).fderiv_right (m := ∞) (by simp)).of_le (by simp)
          exact ((ContinuousLinearMap.compL ℝ Plane Plane ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contDiffAt.comp 0 h1
        have hfd_n : iteratedFDeriv ℝ n (fderiv ℝ (f ∘ φ)) 0 = 0 := by
          rw [(hev_fd.iteratedFDeriv ℝ n).self_of_nhds]
          have hadd := iteratedFDeriv_add_apply (hsm0.smul hL0) (hsm1.smul hL1)
          change iteratedFDeriv ℝ n (fun v =>
              WeylMap.partialP 0 f (φ v) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ φ v) +
              WeylMap.partialP 1 f (φ v) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ φ v)) 0 =
            iteratedFDeriv ℝ n (fun v =>
              WeylMap.partialP 0 f (φ v) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ φ v)) 0 +
            iteratedFDeriv ℝ n (fun v =>
              WeylMap.partialP 1 f (φ v) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ φ v)) 0 at hadd
          rw [hadd,
            iteratedFDeriv_smul_eq_zero_of_left_zero hsm0 hL0
              (fun j hj => ih j (Nat.lt_succ_of_le hj) (hpart_sm 0) (hpart_inf 0)),
            iteratedFDeriv_smul_eq_zero_of_left_zero hsm1 hL1
              (fun j hj => ih j (Nat.lt_succ_of_le hj) (hpart_sm 1) (hpart_inf 1)),
            add_zero]
        ext m
        have hsnoc : Fin.snoc (Fin.init m) (m (Fin.last n)) = m := Fin.snoc_init_self m
        rw [← hsnoc, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last, hfd_n]
        rfl
  have hy_tilde_inf : ∀ k : ℕ, iteratedFDeriv ℝ k y_tilde 0 = 0 := fun k => hcomp_inf k hy_sm hy_inf
  have hx_tilde_inf : ∀ k : ℕ, iteratedFDeriv ℝ k x_tilde 0 = 0 := fun k => hcomp_inf k hx_sm hx_inf
  let G : Plane → ℝ := fun p =>
    planeBilin (q_exp (polarMap p)) (-Real.sin p.2, Real.cos p.2) (-Real.sin p.2, Real.cos p.2)
  let D : Set Plane := Set.Ioo (-r₀) r₀ ×ˢ Set.univ
  have hD_open : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hG_sm : ContDiffOn ℝ ∞ G D := by
    have hq_comp : ∀ a b, ContDiffOn ℝ ∞ (fun p => q_exp (polarMap p) a b) D :=
      fun a b => (hq_exp_sm a b).comp polarMap_smooth.contDiffOn polarMap_mapsTo
    have hsin : ContDiffOn ℝ ∞ (fun p : Plane => Real.sin p.2) D :=
      (Real.contDiff_sin.comp contDiff_snd).contDiffOn
    have hcos : ContDiffOn ℝ ∞ (fun p : Plane => Real.cos p.2) D :=
      (Real.contDiff_cos.comp contDiff_snd).contDiffOn
    have hG_eq : G = fun p => (-Real.sin p.2) * (q_exp (polarMap p) 0 0 * (-Real.sin p.2) + q_exp (polarMap p) 0 1 * Real.cos p.2) +
        Real.cos p.2 * (q_exp (polarMap p) 1 0 * (-Real.sin p.2) + q_exp (polarMap p) 1 1 * Real.cos p.2) :=
      funext fun p => planeBilin_apply _ _ _
    rw [hG_eq]
    exact (hsin.neg.mul (((hq_comp 0 0).mul hsin.neg).add ((hq_comp 0 1).mul hcos))).add
      (hcos.mul (((hq_comp 1 0).mul hsin.neg).add ((hq_comp 1 1).mul hcos)))
  have hG_pos : ∀ p ∈ D, 0 < G p := by
    intro p hp
    have hq := hq_exp_pos (polarMap p) (polarMap_mapsTo hp)
    have hne : (![-Real.sin p.2, Real.cos p.2] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have hs : Real.sin p.2 = 0 := by simpa using congrFun h0 0
      have hc : Real.cos p.2 = 0 := by simpa using congrFun h0 1
      nlinarith only [hs, hc, Real.sin_sq_add_cos_sq p.2]
    have hpos := hq.quad_pos hne
    have heq : G p = ∑ a : Fin 2, ∑ b : Fin 2, q_exp (polarMap p) a b *
        (![-Real.sin p.2, Real.cos p.2] a) * (![-Real.sin p.2, Real.cos p.2] b) := by
      simp only [G, planeBilin_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rwa [heq]
  have hG_zero : ∀ θ : ℝ, G (0, θ) = 1 := by
    intro θ
    have hP0 : polarMap (0, θ) = 0 := by simp [polarMap]
    simp only [G, hP0, hq_exp0, planeBilin_apply, Matrix.one_apply]
    norm_num; nlinarith only [Real.sin_sq_add_cos_sq θ]
  have hG_dr_zero : ∀ θ : ℝ, WeylMap.partialP 0 G (0, θ) = 0 := by
    intro θ
    have hP0 : polarMap (0, θ) = 0 := by simp [polarMap]
    have h0D : ((0 : ℝ), θ) ∈ D := ⟨⟨neg_lt_zero.mpr hr₀, hr₀⟩, trivial⟩
    have hder_q : ∀ a b : Fin 2, HasFDerivAt (fun r : ℝ => q_exp (polarMap (r, θ)) a b) (0 : ℝ →L[ℝ] ℝ) 0 := by
      intro a b
      have hqd : HasFDerivAt (fun v => q_exp v a b) (0 : Plane →L[ℝ] ℝ) (polarMap (0, θ)) := by
        rw [hP0, ← hq_exp_jet0 a b]
        exact ((hq_exp_sm a b).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).differentiableAt (by simp) |>.hasFDerivAt
      have hPd : HasDerivAt (fun r : ℝ => polarMap (r, θ)) (Real.cos θ, Real.sin θ) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => r * Real.cos θ) (Real.cos θ) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (Real.cos θ)
        have h2 : HasDerivAt (fun r : ℝ => r * Real.sin θ) (Real.sin θ) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (Real.sin θ)
        exact hasDerivAt_prodMk h1 h2
      simpa [Function.comp_def] using hqd.comp (0 : ℝ) hPd.hasFDerivAt
    have hGd : HasFDerivAt (fun r : ℝ => G (r, θ)) (0 : ℝ →L[ℝ] ℝ) 0 := by
      have heq : (fun r : ℝ => G (r, θ)) = fun r =>
          ((-Real.sin θ) * (-Real.sin θ)) * q_exp (polarMap (r, θ)) 0 0 +
          ((-Real.sin θ) * Real.cos θ) * q_exp (polarMap (r, θ)) 0 1 +
          (Real.cos θ * (-Real.sin θ)) * q_exp (polarMap (r, θ)) 1 0 +
          (Real.cos θ * Real.cos θ) * q_exp (polarMap (r, θ)) 1 1 := by
        funext r; simp only [G, planeBilin_apply]; ring
      rw [heq]
      convert (((((hder_q 0 0).const_mul _).add ((hder_q 0 1).const_mul _)).add
        ((hder_q 1 0).const_mul _)).add ((hder_q 1 1).const_mul _)) using 1
      simp
    have hG_diff : DifferentiableAt ℝ G (0, θ) := (hG_sm.contDiffAt (hD_open.mem_nhds h0D)).differentiableAt (by simp)
    have hcomp := hG_diff.hasFDerivAt.comp (0 : ℝ)
      (hasDerivAt_prodMk (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) θ)).hasFDerivAt
    have huniq := DFunLike.congr_fun (hGd.unique hcomp) (1 : ℝ)
    simpa [WeylMap.partialP, dir] using huniq.symm
  let b : Plane → ℝ := fun p => (Real.sqrt (G p))⁻¹
  have hb_sm : ContDiffOn ℝ ∞ b D := fun p hp =>
    ((WeylMap.contDiffAt_sqrt_comp (hG_sm.contDiffAt (hD_open.mem_nhds hp)) (hG_pos p hp)).inv
      (Real.sqrt_pos.mpr (hG_pos p hp)).ne').contDiffWithinAt
  have hb_pos : ∀ p ∈ D, 0 < b p := fun p hp => inv_pos.mpr (Real.sqrt_pos.mpr (hG_pos p hp))
  have hb_zero : ∀ θ : ℝ, b (0, θ) = 1 := fun θ => by simp [b, hG_zero θ]
  have hb_dr_zero : ∀ θ : ℝ, WeylMap.partialP 0 b (0, θ) = 0 := by
    intro θ
    have h0D : ((0 : ℝ), θ) ∈ D := ⟨⟨neg_lt_zero.mpr hr₀, hr₀⟩, trivial⟩
    have hG_diff : DifferentiableAt ℝ G (0, θ) := (hG_sm.contDiffAt (hD_open.mem_nhds h0D)).differentiableAt (by simp)
    have hsq_diff : DifferentiableAt ℝ (fun p => Real.sqrt (G p)) (0, θ) :=
      WeylMap.differentiableAt_sqrt_comp hG_diff (hG_pos _ h0D)
    have hsq_d : WeylMap.partialP 0 (fun p => Real.sqrt (G p)) (0, θ) = 0 := by
      rw [WeylMap.partialP_sqrt 0 hG_diff (hG_pos _ h0D), hG_dr_zero θ]; ring
    have hinv_d := (hasDerivAt_inv (Real.sqrt_pos.mpr (hG_pos _ h0D)).ne').comp_hasFDerivAt (0, θ) hsq_diff.hasFDerivAt
    have hval := DFunLike.congr_fun hinv_d.fderiv (planeBasis 0)
    change WeylMap.partialP 0 b (0, θ) = _ at hval
    rw [hval, _root_.smul_apply, smul_eq_mul]
    change (-(Real.sqrt (G (0, θ)) ^ 2)⁻¹) * WeylMap.partialP 0 (fun p => Real.sqrt (G p)) (0, θ) = 0
    rw [hsq_d, mul_zero]
  have hb_dθ_zero : ∀ θ : ℝ, WeylMap.partialP 1 b (0, θ) = 0 := by
    intro θ
    have h0D : ((0 : ℝ), θ) ∈ D := ⟨⟨neg_lt_zero.mpr hr₀, hr₀⟩, trivial⟩
    have hb_diff : DifferentiableAt ℝ b (0, θ) := (hb_sm.contDiffAt (hD_open.mem_nhds h0D)).differentiableAt (by simp)
    have hcomp := hb_diff.hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_prodMk (hasDerivAt_const θ (0 : ℝ)) (hasDerivAt_id' θ))
    have hconst : HasDerivAt (fun s : ℝ => b (0, s)) 0 θ := by
      have : (fun s : ℝ => b (0, s)) = fun _ => (1 : ℝ) := funext hb_zero
      rw [this]; exact hasDerivAt_const θ (1 : ℝ)
    have huniq := hconst.unique (by simpa [Function.comp_def] using hcomp)
    simpa [WeylMap.partialP, dir] using huniq.symm
  let q_pol : Plane → WeylMap.BaseMat := fun p => Matrix.of ![![1, 0], ![0, p.1 ^ 2 * G p]]
  have hP_jac : ∀ p : Plane, planeJac polarMap p =
      Matrix.of ![![Real.cos p.2, -p.1 * Real.sin p.2], ![Real.sin p.2, p.1 * Real.cos p.2]] := by
    intro p
    have hdP : HasFDerivAt polarMap
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.cos p.2) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-p.1 * Real.sin p.2)).prod
         ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.sin p.2) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (p.1 * Real.cos p.2))) p := by
      have h1 : HasFDerivAt (fun q : Plane => q.1 * Real.cos q.2)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.cos p.2) +
           (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-p.1 * Real.sin p.2)) p := by
        have hf1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
        have hf2 := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
        have hmul : HasFDerivAt (fun q : Plane => q.1 * Real.cos q.2) _ p := hf1.mul hf2
        convert hmul using 1
        apply ContinuousLinearMap.ext; rintro ⟨a, c⟩; simp; ring
      have h2 : HasFDerivAt (fun q : Plane => q.1 * Real.sin q.2)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.sin p.2) +
           (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (p.1 * Real.cos p.2)) p := by
        have hf1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
        have hf2 := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
        have hmul : HasFDerivAt (fun q : Plane => q.1 * Real.sin q.2) _ p := hf1.mul hf2
        convert hmul using 1
        apply ContinuousLinearMap.ext; rintro ⟨a, c⟩; simp; ring
      exact h1.prodMk h2
    ext a c
    have h1 := fderiv_plane_eq_planeJac hdP.differentiableAt c
    rw [hdP.fderiv] at h1
    fin_cases a <;> fin_cases c <;>
    · simp only [planeBasis] at h1
      first | simpa using (congrArg Prod.fst h1).symm | simpa using (congrArg Prod.snd h1).symm
  have hP_det : ∀ p : Plane, (planeJac polarMap p).det = p.1 := by
    intro p; rw [hP_jac p, Matrix.det_fin_two]; simp
    linear_combination p.1 * Real.sin_sq_add_cos_sq p.2
  have hq_pol_pull : ∀ p ∈ D, 0 < p.1 →
      (planeJac polarMap p)ᵀ * q_exp (polarMap p) * planeJac polarMap p = q_pol p := by
    intro p hp hrpos
    have hmem : polarMap p ∈ Metric.ball 0 r₀ := polarMap_mapsTo hp
    have hg1 := hgauss (polarMap p) hmem (Real.cos p.2, Real.sin p.2)
    have hg2 := hgauss (polarMap p) hmem (-Real.sin p.2, Real.cos p.2)
    have hP_smul : polarMap p = p.1 • (Real.cos p.2, Real.sin p.2) := by ext <;> simp [polarMap]
    nth_rw 2 [hP_smul] at hg1 hg2
    rw [map_smul, _root_.smul_apply, smul_eq_mul] at hg1 hg2
    have hrr : planeBilin (q_exp (polarMap p)) (Real.cos p.2, Real.sin p.2) (Real.cos p.2, Real.sin p.2) = 1 := by
      have : p.1 * planeBilin (q_exp (polarMap p)) (Real.cos p.2, Real.sin p.2) (Real.cos p.2, Real.sin p.2) = p.1 * 1 := by
        rw [hg1]; simp only [polarMap]; linear_combination p.1 * Real.sin_sq_add_cos_sq p.2
      exact mul_left_cancel₀ hrpos.ne' this
    have hrθ : planeBilin (q_exp (polarMap p)) (Real.cos p.2, Real.sin p.2) (-Real.sin p.2, Real.cos p.2) = 0 := by
      have : p.1 * planeBilin (q_exp (polarMap p)) (Real.cos p.2, Real.sin p.2) (-Real.sin p.2, Real.cos p.2) = 0 := by
        rw [hg2]; simp only [polarMap]; ring
      exact (mul_eq_zero.mp this).resolve_left hrpos.ne'
    ext a c
    simp only [hP_jac p, q_pol, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    have hsym := (hq_exp_pos (polarMap p) hmem).entry_symm
    fin_cases a <;> fin_cases c
    · rw [← hrr, planeBilin_apply]
      simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, hsym]; ring
    · have h0 := hrθ; rw [planeBilin_apply, hsym] at h0
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, hsym]
      linear_combination p.1 * h0
    · have h0 := hrθ; rw [planeBilin_apply, hsym] at h0
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, hsym]
      linear_combination p.1 * h0
    · simp only [G, planeBilin_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, hsym]; ring
  have hpolar_pde : ∀ p ∈ D, 0 < p.1 →
      p.1 * WeylMap.partialP 0 (x_tilde ∘ polarMap) p + b p * WeylMap.partialP 1 (y_tilde ∘ polarMap) p = 0 ∧
      p.1 * WeylMap.partialP 0 (y_tilde ∘ polarMap) p - b p * WeylMap.partialP 1 (x_tilde ∘ polarMap) p = 0 := by
    intro p hp hrpos
    have hpb := hodgeStar_pullback_eq (σ₁ := 1) (hq_exp_pos (polarMap p) (polarMap_mapsTo hp)) (hq_pol_pull p hp hrpos)
      (by rw [hP_det p]; exact hrpos.ne')
      (polarMap_smooth.differentiable (by simp) p)
      ((hy_tilde_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (polarMap_mapsTo hp))).differentiableAt (by simp))
      ((hx_tilde_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (polarMap_mapsTo hp))).differentiableAt (by simp))
      EventuallyEq.rfl EventuallyEq.rfl
      (fun a => by rw [one_mul]; exact htilde_hodge (polarMap p) (polarMap_mapsTo hp) a)
    have h0 := hpb 0
    have h1 := hpb 1
    rw [hP_det p] at h0 h1
    simp only [hrpos, ↓reduceIte, one_mul, mul_one] at h0 h1
    have hqpol_pos : WeylMap.IsPosDef2 (q_pol p) := by
      refine ⟨?_, ?_, ?_⟩
      · ext a c; fin_cases a <;> fin_cases c <;> simp [q_pol]
      · simp [q_pol]
      · simp only [q_pol, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul, mul_zero, sub_zero]
        exact mul_pos (sq_pos_of_pos hrpos) (hG_pos p hp)
    have hdet_qpol : (q_pol p).det = p.1 ^ 2 * G p := by simp [q_pol, Matrix.det_fin_two]
    have hsqrt_qpol : Real.sqrt (q_pol p).det = p.1 * Real.sqrt (G p) := by
      rw [hdet_qpol, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrpos.le]
    have hsqG_pos : 0 < Real.sqrt (G p) := Real.sqrt_pos.mpr (hG_pos p hp)
    rw [WeylMap.hodgeStar, hqpol_pos.inv_entry_10, hqpol_pos.inv_entry_11, hsqrt_qpol, hdet_qpol] at h0
    rw [WeylMap.hodgeStar, hqpol_pos.inv_entry_00, hqpol_pos.inv_entry_01, hsqrt_qpol, hdet_qpol] at h1
    simp only [q_pol, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_zero, zero_div, zero_mul, zero_add, add_zero] at h0 h1
    have hG_sq : Real.sqrt (G p) ^ 2 = G p := Real.sq_sqrt (hG_pos p hp).le
    constructor
    · rw [h0]; simp only [b]; field_simp [hrpos.ne', hsqG_pos.ne', (hG_pos p hp).ne']
      rw [hG_sq]; ring
    · rw [h1]; simp only [b]; field_simp [hrpos.ne', hsqG_pos.ne', (hG_pos p hp).ne']
      ring
  let K : Set Plane := Icc (0 : ℝ) (r₀ / 2) ×ˢ Icc (0 : ℝ) (2 * π)
  have hK_sub : K ⊆ D := fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨⟨le_refl 0, by linarith⟩, ⟨le_refl 0, by positivity⟩⟩⟩
  obtain ⟨p_min, hp_minK, hp_min⟩ := hK_comp.exists_isMinOn hK_ne (hb_sm.continuousOn.mono hK_sub)
  let c_b : ℝ := b p_min
  have hc_b_pos : 0 < c_b := hb_pos p_min (hK_sub hp_minK)
  have hpartD_sm : ∀ {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f D) (a : Fin 2),
      ContDiffOn ℝ ∞ (WeylMap.partialP a f) D := by
    intro f hf a p hp
    have hfd := (hf.contDiffAt (hD_open.mem_nhds hp)).fderiv_right (m := ∞) (by simp)
    have hcomp := hfd.clm_apply (contDiffAt_const (c := planeBasis a))
    refine hcomp.contDiffWithinAt.congr (fun w _ => ?_) ?_ <;> (fin_cases a <;> rfl)
  obtain ⟨M₁_raw, hM₁_raw⟩ := hK_comp.exists_bound_of_continuousOn
    ((hpartD_sm (hpartD_sm hb_sm 0) 0).continuousOn.mono hK_sub)
  obtain ⟨M₂_raw, hM₂_raw⟩ := hK_comp.exists_bound_of_continuousOn
    ((hpartD_sm (hpartD_sm hb_sm 1) 0).continuousOn.mono hK_sub)
  let M₁ : ℝ := max M₁_raw 0
  let M₂ : ℝ := max M₂_raw 0
  have hb_dr_bd : ∀ r ∈ Icc (0 : ℝ) (r₀ / 2), ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      |WeylMap.partialP 0 b (r, θ)| ≤ M₁ * r := by
    intro r hr θ hθ
    by_cases hr0 : r = 0
    · subst hr0; simp [hb_dr_zero θ]
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      let g : ℝ → ℝ := fun s => WeylMap.partialP 0 b (s, θ)
      have hg_d : ∀ s ∈ Icc (0 : ℝ) r, HasDerivAt g (WeylMap.partialP 0 (WeylMap.partialP 0 b) (s, θ)) s := by
        intro s hs
        have hsD : (s, θ) ∈ D := hK_sub ⟨⟨hs.1, hs.2.trans hr.2⟩, hθ⟩
        have hd := ((hpartD_sm hb_sm 0).contDiffAt (hD_open.mem_nhds hsD)).differentiableAt (by simp)
        have h1 := hd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk (hasDerivAt_id' s) (hasDerivAt_const s θ))
        exact h1
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hrpos
        (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_d s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
      have hderiv_c : deriv g c = WeylMap.partialP 0 (WeylMap.partialP 0 b) (c, θ) :=
        (hg_d c ⟨hc.1.le, hc.2.le⟩).deriv
      have hcK : (c, θ) ∈ K := ⟨⟨hc.1.le, hc.2.le.trans hr.2⟩, hθ⟩
      have hbd : |WeylMap.partialP 0 (WeylMap.partialP 0 b) (c, θ)| ≤ M₁ := by
        have h0 := (hM₁_raw (c, θ) hcK).trans (le_max_left M₁_raw 0)
        simp only [Real.norm_eq_abs] at h0; exact h0
      have hgr : g r = deriv g c * r := by
        have hg0 : g 0 = 0 := hb_dr_zero θ
        rw [hg0, sub_zero, sub_zero] at hslope
        rw [hslope, div_mul_cancel₀ _ hrpos.ne']
      rw [show WeylMap.partialP 0 b (r, θ) = g r from rfl, hgr, hderiv_c, abs_mul, abs_of_pos hrpos]
      exact mul_le_mul_of_nonneg_right hbd hrpos.le
  have hb_dθ_bd : ∀ r ∈ Icc (0 : ℝ) (r₀ / 2), ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      |WeylMap.partialP 1 b (r, θ)| ≤ M₂ * r := by
    intro r hr θ hθ
    by_cases hr0 : r = 0
    · subst hr0; simp [hb_dθ_zero θ]
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      let g : ℝ → ℝ := fun s => WeylMap.partialP 1 b (s, θ)
      have hg_d : ∀ s ∈ Icc (0 : ℝ) r, HasDerivAt g (WeylMap.partialP 0 (WeylMap.partialP 1 b) (s, θ)) s := by
        intro s hs
        have hsD : (s, θ) ∈ D := hK_sub ⟨⟨hs.1, hs.2.trans hr.2⟩, hθ⟩
        have hd := ((hpartD_sm hb_sm 1).contDiffAt (hD_open.mem_nhds hsD)).differentiableAt (by simp)
        have h1 := hd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk (hasDerivAt_id' s) (hasDerivAt_const s θ))
        exact h1
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hrpos
        (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_d s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
      have hderiv_c : deriv g c = WeylMap.partialP 0 (WeylMap.partialP 1 b) (c, θ) :=
        (hg_d c ⟨hc.1.le, hc.2.le⟩).deriv
      have hcK : (c, θ) ∈ K := ⟨⟨hc.1.le, hc.2.le.trans hr.2⟩, hθ⟩
      have hbd : |WeylMap.partialP 0 (WeylMap.partialP 1 b) (c, θ)| ≤ M₂ := by
        have h0 := (hM₂_raw (c, θ) hcK).trans (le_max_left M₂_raw 0)
        simp only [Real.norm_eq_abs] at h0; exact h0
      have hgr : g r = deriv g c * r := by
        have hg0 : g 0 = 0 := hb_dθ_zero θ
        rw [hg0, sub_zero, sub_zero] at hslope
        rw [hslope, div_mul_cancel₀ _ hrpos.ne']
      rw [show WeylMap.partialP 1 b (r, θ) = g r from rfl, hgr, hderiv_c, abs_mul, abs_of_pos hrpos]
      exact mul_le_mul_of_nonneg_right hbd hrpos.le
  have hb_per : ∀ t : ℝ, b (Real.exp t, 2 * π) = b (Real.exp t, 0) := fun t => by
    have h1 : polarMap (Real.exp t, 2 * π) = polarMap (Real.exp t, 0) := by
      simp [polarMap, Real.cos_two_pi, Real.sin_two_pi]
    simp [b, G, h1, Real.sin_two_pi, Real.cos_two_pi]
  let R : ℝ := min (min (r₀ / 2) (1 / 2))
    (min (c_b / (4 * M₁ + 1)) (min (1 / (4 * M₂ ^ 2 + 1)) (c_b ^ 2 / (4 * M₁ ^ 2 + 1))))
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hR_pos : 0 < R :=
    lt_min (lt_min (half_pos hr₀) (by norm_num))
      (lt_min (div_pos hc_b_pos (by positivity))
        (lt_min (div_pos one_pos (by positivity)) (div_pos (sq_pos_of_pos hc_b_pos) (by positivity))))
  have hR_r0 : R ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hR_half : R ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hR_cbM1 : R ≤ c_b / (4 * M₁ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hR_M2 : R ≤ 1 / (4 * M₂ ^ 2 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR_cbM1sq : R ≤ c_b ^ 2 / (4 * M₁ ^ 2 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have htilde_zero := log_polar_vanishing_of_pde hr₀ hR_pos hR_r0 hR_half hc_b_pos hM₁_nn hM₂_nn
    hR_cbM1 hR_M2 hR_cbM1sq hb_sm (fun p hp => hp_min hp) hb_dr_bd hb_dθ_bd hb_per
    hx_tilde_sm hy_tilde_sm hx_tilde_inf hy_tilde_inf hpolar_pde
  obtain ⟨δ, hδ, hδ_sub⟩ := himg_open (R / 8) (by linarith) (by linarith)
  refine ⟨δ, hδ, hδ_sub.trans (fun z ⟨v, hv, hzv⟩ => hzv ▸ hφ_maps (Metric.ball_subset_ball (by linarith) hv)), ?_⟩
  intro z hz
  obtain ⟨v, hv, rfl⟩ := hδ_sub hz
  exact htilde_zero v hv

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
