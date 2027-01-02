/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeakGradientUniformAnchor
public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityFrequency
import Mathlib.Tactic

/-! # Actual C¹ representative of a continuous weak gradient

Friedrichs mollification commutes with each weak partial derivative
on a smaller ball. Continuity of the genuine vector representative
gives uniform derivative convergence there; the L² anchor gives
uniform value convergence to a representative of the original
function. Uniform limits of derivatives identify its true derivative.
This proves the local Sobolev-to-classical connector, independently
of any elliptic Schauder estimate. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory MeasureTheory.Measure Metric Function
open scoped Topology ContDiff BigOperators ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.Campanato

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem fderiv_eq_innerSL (q:E→ℝ)(x:E):
    fderiv ℝ q x=innerSL ℝ (WithLp.toLp 2 (fun i=>partialDeriv i q x):E):=by
  ext y
  rw [directional_eq_sum,innerSL_apply_apply,PiLp.inner_apply]
  simp [RCLike.inner_apply,mul_comm]

theorem continuous_weak_gradient_C1_representative {R:ℝ}(hR:0<R)(c:E)
    (u:E→ℝ)(gu:Fin 3→E→ℝ)
    (hu:HasH1GradOn (ball c (2*R)) u gu)
    (G:E→E)(hG:ContinuousOn G (closedBall c (2*R)))
    (hRep:∀i,gu i=ᵐ[volume.restrict (ball c (2*R))] (fun z=>G z i)):
    ∃v:E→ℝ, v=ᵐ[volume.restrict (closedBall c R)]u ∧
      ContDiffOn ℝ 1 v (ball c R) ∧
      (∀x∈ball c R,HasFDerivAt v (innerSL ℝ (G x)) x) ∧
      (∀H α:ℝ≥0,HolderOnWith H α G (closedBall c (2*R))→
         HolderOnWith H α (fderiv ℝ v) (ball c R)):=by
  classical
  let U:=ball c (2*R)
  let S:=closedBall c R
  have hSU:S⊆U:=closedBall_subset_ball (by linarith)
  let ε:=fun n:ℕ=>(R/4)*(1/2:ℝ)^n
  have hε(n:ℕ):0<ε n:=by dsimp [ε];positivity
  have hεle(n:ℕ):ε n≤R/4:=by
    dsimp [ε]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hε0:Tendsto ε atTop (𝓝 0):=by
    have J:=tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num : (1/2:ℝ)<1)
    simpa [ε] using J.const_mul (R/4)
  let φ:=fun n=> (stdMollifier (n:=3) (ε n) (hε n))
  let uCut:=U.indicator u
  have huCut:MemLp uCut 2 volume:=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hu.1
  let q:=fun n=>mollify (φ n) uCut
  have hq:∀n,ContDiff ℝ ∞ (q n):=fun n=>mollify_contDiff (φ n) (huCut.locallyIntegrable one_le_two)
  have huS:MemLp u 2 (volume.restrict S):=hu.1.mono_measure (Measure.restrict_mono hSU le_rfl)
  have hL2:Tendsto (fun n=>∫z in S,(q n z-u z)^2) atTop (𝓝 0):=by
    have H:=mollify_tendsto_L2 (φ:=φ) hε0 huCut
    apply squeeze_zero (fun n=>integral_nonneg (fun _=>sq_nonneg _)) _ H
    intro n
    have E0:(∫z in S,(q n z-u z)^2)=(∫z in S,(q n z-uCut z)^2):=
      setIntegral_congr_fun measurableSet_closedBall fun z hz=>by rw [show uCut z=u z from indicator_of_mem (hSU hz) _]
    rw [E0]
    exact setIntegral_le_integral (((memLp_mollify (φ n) huCut).sub huCut).integrable_sq)
      (Eventually.of_forall fun _=>sq_nonneg _)
  have hsub(n:ℕ)(x:E)(hx:x∈S):closedBall x (φ n).rOut⊆U:=by
    intro y hy
    apply mem_ball.mpr
    have Hx:=mem_closedBall.mp hx
    have Hy:=mem_closedBall.mp hy
    change dist y x≤ε n at Hy
    exact (dist_triangle y x c).trans_lt (by linarith [hεle n])
  have hcomp(i:Fin 3):TendstoUniformlyOn (fun n x=>partialDeriv i (q n) x)
      (fun z=>G z i) atTop S:=by
    have hw:HasWeakPartialDerivOn U i u (fun z=>G z i):=
      (hu.2 i).2.congr EventuallyEq.rfl (hRep i)
    let gCut:=U.indicator (fun z=>G z i)
    have hgL:MemLp (gu i) 2 (volume.restrict U):=(hu.2 i).1
    have hgCut:MemLp gCut 2 volume:=
      (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
        (hgL.ae_eq (hRep i))
    have hgContinuous:ContinuousOn (fun z=>G z i) (closedBall c (2*R)):=
      (EuclideanSpace.proj i).continuous.comp_continuousOn hG
    have hgUC:UniformContinuousOn (fun z=>G z i) (closedBall c (2*R)):=
      (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hgContinuous
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro d hd
    obtain ⟨δ,hδ,hmod⟩:=Metric.uniformContinuousOn_iff.mp hgUC (d/2) (by positivity)
    filter_upwards [hε0.eventually (gt_mem_nhds hδ)] with n hn x hx
    have hid:partialDeriv i (q n) x=mollify (φ n) gCut x:=
      mollify_partialDeriv_eq (φ n) hw (huCut.locallyIntegrable one_le_two) (hsub n x hx)
    have J:=ContDiffBump.dist_normed_convolution_le (φ:=φ n) (g:=gCut) (μ:=volume) (x₀:=x)
      (ε:=d/2) hgCut.aestronglyMeasurable (fun y hy=>by
        have hyU:=hsub n x hx (ball_subset_closedBall hy)
        have hxU:=hSU hx
        change dist y x<ε n at hy
        rw [show gCut y=G y i from indicator_of_mem hyU _,show gCut x=G x i from indicator_of_mem hxU _]
        exact (hmod y (ball_subset_closedBall hyU) x (ball_subset_closedBall hxU) (hy.trans hn)).le)
    rw [hid,dist_comm]
    change dist (mollify (φ n) gCut x) (G x i)<d
    have J0:dist (mollify (φ n) gCut x) (gCut x)≤d/2:=by simpa [mollify] using J
    rw [show gCut x=G x i from indicator_of_mem (hSU hx) _] at J0
    exact J0.trans_lt (by linarith)
  let D:=fun x=>innerSL ℝ (G x)
  have hD:TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) D atTop S:=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro d hd
    have hδ:0<d/4:=by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hcomp 0) _ hδ,
      Metric.tendstoUniformlyOn_iff.mp (hcomp 1) _ hδ,
      Metric.tendstoUniformlyOn_iff.mp (hcomp 2) _ hδ] with n h0 h1 h2 x hx
    change dist (innerSL ℝ (G x)) (fderiv ℝ (q n) x)<d
    rw [fderiv_eq_innerSL,dist_eq_norm,←map_sub,innerSL_apply_norm]
    have E0:=h0 x hx
    have E1:=h1 x hx
    have E2:=h2 x hx
    rw [Real.dist_eq] at E0 E1 E2
    let W:=G x-(WithLp.toLp 2 fun i=>partialDeriv i (q n) x:E)
    change ‖W‖<d
    have H:‖W‖^2=∑i:Fin 3,(G x i-partialDeriv i (q n) x)^2:=by
      rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,Fin.sum_univ_three]
      simp [W,Real.norm_eq_abs,sq_abs]
    rw [Fin.sum_univ_three] at H
    have J0:(G x 0-partialDeriv 0 (q n) x)^2≤(d/4)^2:=by
      nlinarith [sq_abs (G x 0-partialDeriv 0 (q n) x),abs_nonneg (G x 0-partialDeriv 0 (q n) x)]
    have J1:(G x 1-partialDeriv 1 (q n) x)^2≤(d/4)^2:=by
      nlinarith [sq_abs (G x 1-partialDeriv 1 (q n) x),abs_nonneg (G x 1-partialDeriv 1 (q n) x)]
    have J2:(G x 2-partialDeriv 2 (q n) x)^2≤(d/4)^2:=by
      nlinarith [sq_abs (G x 2-partialDeriv 2 (q n) x),abs_nonneg (G x 2-partialDeriv 2 (q n) x)]
    nlinarith [norm_nonneg W]
  obtain ⟨v,hv,hvae⟩:=uniform_value_limit_of_L2_and_derivatives hR c q u D hq huS hL2 hD
  have hder(x:E)(hx:x∈ball c R):HasFDerivAt v (D x) x:=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hD.mono ball_subset_closedBall)
      (fun n y _=>(hq n).differentiable (by simp) y |>.hasFDerivAt)
      (fun y hy=>hv.tendsto_at (ball_subset_closedBall hy)) hx
  have hcd:ContDiffOn ℝ 1 v (ball c R):=by
    rw [show (1:ℕ∞ω)=0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx=>(hder x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hDc:ContinuousOn D (ball c R):=
      (innerSL ℝ).continuous.comp_continuousOn (hG.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    exact (contDiffOn_zero.mpr hDc).congr (fun x hx=>(hder x hx).fderiv)
  refine ⟨v,hvae,hcd,hder,?_⟩
  intro H α hHold
  have hSub:ball c R⊆closedBall c (2*R):=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  intro x hx y hy
  rw [(hder x hx).fderiv,(hder y hy).fderiv]
  have hi:edist (D x) (D y)=edist (G x) (G y):=by
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
    change ENNReal.ofReal ‖innerSL ℝ (G x)-innerSL ℝ (G y)‖=ENNReal.ofReal ‖G x-G y‖
    rw [←map_sub,innerSL_apply_norm]
  exact hi.le.trans (hHold x (hSub hx) y (hSub hy))

end TruthMines.Results.KerrDeSitterUniqueness.Campanato
