/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.SphereMeasure.PolarIntegration
public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev
public import TruthMines.Core.Analysis.CompactTests
public import TruthMines.Core.Topology.BrouwerDegree.PiolaDivergence
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Euclidean ball divergence theorem with native surface measure

A smooth radial cutoff yields a weak flux identity from the existing
whole-space compact-support divergence theorem. Polar integration and
one-variable integration by parts make this an identity against every
nonnegative radial shell transition. The shell weights have integral one,
so continuity forces the exact flux on each sphere. This is the actual
ball divergence theorem with Haar surface measure, not a postulated
boundary functional.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace TruthMines.Core.MeasureTheory.SphereMeasure

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Topology.BrouwerDegree
open TruthMines.Core.Analysis
variable {n : ℕ}

private theorem divergence_eq_sum_partial_local
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    divergence F x = ∑ i : Fin n, partialDeriv i (fun y => F y i) x :=
  divergence_eq_sum_fderiv_coord hF

private theorem continuous_divergence_local
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ ∞ F) : Continuous (divergence F) := by
  rw [show divergence F = (fun x => ∑ i : Fin n, partialDeriv i (fun y => F y i) x) from
    funext fun x => divergence_eq_sum_partial_local (hF.differentiable (by simp) x)]
  exact continuous_finsetSum _ fun i _ =>
    ((((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hF).continuous_fderiv (by simp)).clm_apply continuous_const)

/-- The physical sphere flux of a vector field through the sphere of radius r. -/
def sphereFlux (F : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))) (r : ℝ) : ℝ :=
  r^(n-1) * ∫ w : UnitSphere n, ∑ i : Fin n, F (r • (w:(EuclideanSpace ℝ (Fin n)))) i * w.val i ∂surfaceMeasure n

private def shellCutoff (r s t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t^2-r^2)/(s^2-r^2))

private def shellWeight (r s t : ℝ) : ℝ :=
  (2*t/(s^2-r^2)) * deriv Real.smoothTransition ((t^2-r^2)/(s^2-r^2))

private theorem shellCutoff_smooth (r s : ℝ) : ContDiff ℝ ∞ (shellCutoff r s) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const (s^2-r^2)))

private theorem shellWeight_continuous (r s : ℝ) : Continuous (shellWeight r s) := by
  unfold shellWeight
  exact ((continuous_const.mul continuous_id).div_const _).mul
    (((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)).comp
      (((continuous_id.pow 2).sub continuous_const).div_const _))

private theorem shellCutoff_deriv (r s t : ℝ) : HasDerivAt (shellCutoff r s) (-shellWeight r s t) t := by
  have h := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) ((t^2-r^2)/(s^2-r^2))
  have hinner := (((hasDerivAt_id t).pow 2).sub_const (r^2)).div_const (s^2-r^2)
  have hd := (hasDerivAt_const t (1:ℝ)).sub (h.hasDerivAt.comp t hinner)
  convert hd using 1
  · rfl
  · simp [shellWeight]
    ring

private theorem shellCutoff_zero_of_ge {r s t : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hst : s ≤ t) :
    shellCutoff r s t = 0 := by
  unfold shellCutoff
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · have hden : 0 < s^2-r^2 := by nlinarith [sq_nonneg (s-r)]
    exact (le_div_iff₀ hden).mpr (by nlinarith)

private theorem shellCutoff_zero_center {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    shellCutoff r s 0 = 1 := by
  unfold shellCutoff
  rw [Real.smoothTransition.zero_of_nonpos]
  · ring
  · apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [sq_nonneg (s-r),sq_nonneg r]

private theorem shellWeight_nonneg {r s t : ℝ} (hr : 0 ≤ r) (hrs : r < s) (ht : 0 ≤ t) :
    0 ≤ shellWeight r s t := by
  unfold shellWeight
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) ht) (by nlinarith [sq_nonneg (s-r)]))
    Real.smoothTransition.monotone.deriv_nonneg

private theorem transition_deriv_zero_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [he.deriv_eq,deriv_const]

private theorem transition_deriv_zero_of_gt_one {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq,deriv_const]

private theorem shellWeight_zero_of_lt {r s t : ℝ} (ht : 0 ≤ t) (htr : t < r) (hrs : r < s) :
    shellWeight r s t = 0 := by
  unfold shellWeight
  rw [transition_deriv_zero_of_neg]
  · ring
  · exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (r-t)])
      (by nlinarith [sq_nonneg (s-r)])

private theorem shellWeight_zero_of_gt {r s t : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hst : s < t) :
    shellWeight r s t = 0 := by
  unfold shellWeight
  rw [transition_deriv_zero_of_gt_one]
  · ring
  · exact (lt_div_iff₀ (by nlinarith [sq_nonneg (s-r)])).mpr (by nlinarith)

private theorem integral_shellWeight {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∫ t in 0..s, shellWeight r s t = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => shellCutoff_deriv r s t)
    ((shellWeight_continuous r s).neg.intervalIntegrable 0 s)
  rw [intervalIntegral.integral_neg,shellCutoff_zero_center hr hrs,
    shellCutoff_zero_of_ge hr.le hrs le_rfl] at h
  linarith

/-- Radial expression for the existing concentric cutoff at center zero. -/
private theorem ballCutoff_eq_radial (r s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ballCutoff 0 r s x = shellCutoff r s ‖x‖ := by simp [ballCutoff,shellCutoff]

private theorem ballCutoff_zero {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ closedBall (0:EuclideanSpace ℝ (Fin n)) s) :
    ballCutoff 0 r s x = 0 :=
  ballCutoff_eq_zero_of_le_dist hr hrs (le_of_lt (by simpa [mem_closedBall] using hx))

private theorem partialDeriv_ballCutoff (r s : ℝ) (x : (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    partialDeriv i (ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s) x =
      - (2/(s^2-r^2)) * deriv Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2)) * x i := by
  have hinner : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin n)) => (‖y‖^2-r^2)/(s^2-r^2))
      ((s^2-r^2)⁻¹ • (2 • (innerSL ℝ) x)) x := by
    have hnorm : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin n)) => ‖y‖^2) (2 • (innerSL ℝ) x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    convert (hnorm.sub_const (r^2)).const_smul (s^2-r^2)⁻¹ using 1
    funext y
    change _ = (s^2-r^2)⁻¹ * (‖y‖^2-r^2)
    ring
  have htrans := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable
    (by simp) ((‖x‖^2-r^2)/(s^2-r^2))
  have hd := htrans.hasDerivAt.comp_hasFDerivAt x hinner
  have he := (hasFDerivAt_const (1:ℝ) x).sub hd
  unfold partialDeriv ballCutoff
  simp only [sub_zero]
  change fderiv ℝ ((fun _ : (EuclideanSpace ℝ (Fin n)) => (1:ℝ)) -
    Real.smoothTransition ∘ fun y => (‖y‖^2-r^2)/(s^2-r^2)) x (stdBasis i) = _
  rw [he.fderiv]
  simp [stdBasis,EuclideanSpace.inner_single_right]
  ring

/-- The derivative term of the cut off vector field. -/
private def cutoffRadialTerm (r s : ℝ) (F : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))) (x : (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (2/(s^2-r^2)) * deriv Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2)) *
    ∑ i : Fin n, x i * F x i

private theorem cutoff_div_identity {F : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))} (hF : ContDiff ℝ 1 F) (r s : ℝ) (x : (EuclideanSpace ℝ (Fin n))) :
    divergence (fun y => ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s y • F y) x =
      ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s x * divergence F x - cutoffRadialTerm r s F x := by
  have hd : DifferentiableAt ℝ (fun y => ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s y • F y) x :=
    ((ballCutoff_contDiff (0:EuclideanSpace ℝ (Fin n)) r s).differentiable (by simp) x).smul
      (hF.differentiable (by simp) x)
  rw [divergence_eq_sum_partial_local hd,divergence_eq_sum_partial_local (hF.differentiable (by simp) x)]
  have hp (i : Fin n) : partialDeriv i (fun y => (ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s y • F y) i) x =
      ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s x * partialDeriv i (fun y => F y i) x -
        (2/(s^2-r^2))*deriv Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2))*(x i*F x i) := by
    have hcom : DifferentiableAt ℝ (fun y => F y i) x :=
      (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt.comp x (hF.differentiable (by simp) x)
    change partialDeriv i (fun y => ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s y * F y i) x = _
    rw [partialDeriv_mul ((ballCutoff_contDiff (0:EuclideanSpace ℝ (Fin n)) r s).differentiable (by simp) x)
      hcom,
      partialDeriv_ballCutoff]
    change -(2/(s^2-r^2))*deriv Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2))*x i*F x i +
      ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s x*partialDeriv i (fun y => F y i) x = _
    ring
  simp_rw [hp]
  unfold cutoffRadialTerm
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]

/-- Exact weak shell identity from compact support divergence and polar
Fubini. All functions in this statement are actual volume or sphere
integrals of the vector field. -/
private theorem integral_shell_flux {F : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hF : ContDiff ℝ ∞ F)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (∫ t in 0..s, shellCutoff r s t * sphereSurfaceIntegral (divergence F) t) =
      ∫ t in 0..s, shellWeight r s t * sphereFlux F t := by
  let C := ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s
  let g := fun x : (EuclideanSpace ℝ (Fin n)) => C x • F x
  have hg : ContDiff ℝ 1 g := ((ballCutoff_contDiff (0:EuclideanSpace ℝ (Fin n)) r s).smul hF).of_le (by simp)
  have hgK : HasCompactSupport g :=
    (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin n))) s).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => by
        by_contra h
        exact hx (show g x = 0 by simp [g,C,ballCutoff_zero hr.le hrs h]))
        isClosed_closedBall)
  have hdiv' : ∫ x, divergence g x = 0 := by
    simp_rw [divergence_eq_sum_partial_local (hg.differentiable (by simp) _)]
    have hφ : ∀ i : Fin n, IsC1TestOn univ (fun z => g z i) := fun i =>
      ⟨(EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hg,
        hgK.comp_left (g:=fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) rfl,subset_univ _⟩
    unfold partialDeriv stdBasis
    rw [integral_finsetSum Finset.univ fun i _ => (hφ i).integrable_fderiv (EuclideanSpace.single i 1)]
    exact Finset.sum_eq_zero fun i _ => (hφ i).integral_fderiv_eq_zero (EuclideanSpace.single i 1)
  have hcdiv : Continuous (divergence F) := continuous_divergence_local hF
  let left := fun x : (EuclideanSpace ℝ (Fin n)) => C x * divergence F x
  let right := cutoffRadialTerm r s F
  have hlc : Continuous left := (ballCutoff_contDiff (0:EuclideanSpace ℝ (Fin n)) r s).continuous.mul hcdiv
  have hrc : Continuous right := by
    unfold right cutoffRadialTerm
    have hd : Continuous (deriv Real.smoothTransition) :=
      ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp))
    exact (continuous_const.mul (hd.comp
      (((continuous_norm.pow 2).sub continuous_const).div_const (s^2-r^2)))).mul
      (continuous_finsetSum _ fun i _ => (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.mul
        ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hF.continuous))
  have hlK : HasCompactSupport left :=
    (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin n))) s).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => by
        by_contra h
        exact hx (show left x = 0 by simp [left,C,ballCutoff_zero hr.le hrs h]))
        isClosed_closedBall)
  have hrK : HasCompactSupport right :=
    (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin n))) s).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => by
        by_contra h
        have hsx : s < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using h
        exact hx (show right x = 0 by
          unfold right cutoffRadialTerm
          rw [transition_deriv_zero_of_gt_one
            ((lt_div_iff₀ (by nlinarith [sq_nonneg (s-r)] : 0 < s^2-r^2)).mpr
              (by nlinarith))]
          ring))
        isClosed_closedBall)
  have hli := hlc.integrable_of_hasCompactSupport (μ:=volume) hlK
  have hri := hrc.integrable_of_hasCompactSupport (μ:=volume) hrK
  have heq : ∫ x, left x = ∫ x, right x := by
    simp_rw [show divergence g = fun x => left x-right x by
      funext x; exact cutoff_div_identity (hF.of_le (by simp)) r s x] at hdiv'
    rw [integral_sub hli hri] at hdiv'
    linarith
  rw [integral_polar hn hli,integral_polar hn hri] at heq
  have hl (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      t^(n-1)*sphereIntegral left t = shellCutoff r s t * sphereSurfaceIntegral (divergence F) t := by
    unfold sphereIntegral sphereSurfaceIntegral left C
    have he : (fun w : UnitSphere n => ballCutoff (0:EuclideanSpace ℝ (Fin n)) r s (t • (w:(EuclideanSpace ℝ (Fin n)))) *
        divergence F (t • (w:(EuclideanSpace ℝ (Fin n))))) = fun w : UnitSphere n => shellCutoff r s t * divergence F (t • (w:(EuclideanSpace ℝ (Fin n)))) := by
      funext w
      rw [ballCutoff_eq_radial,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      simp
    rw [he,integral_const_mul]
    unfold sphereIntegral
    ring
  have hr' (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      t^(n-1)*sphereIntegral right t = shellWeight r s t * sphereFlux F t := by
    unfold sphereIntegral sphereFlux right cutoffRadialTerm shellWeight
    have he : (fun w : UnitSphere n =>
        (2/(s^2-r^2)) * deriv Real.smoothTransition ((‖t • (w:(EuclideanSpace ℝ (Fin n)))‖^2-r^2)/(s^2-r^2)) *
          ∑ i : Fin n, (t • (w:(EuclideanSpace ℝ (Fin n)))) i * F (t • (w:(EuclideanSpace ℝ (Fin n)))) i) =
      fun w : UnitSphere n => ((2*t/(s^2-r^2)) * deriv Real.smoothTransition ((t^2-r^2)/(s^2-r^2))) *
        ∑ i : Fin n, F (t • (w:(EuclideanSpace ℝ (Fin n)))) i * w.val i := by
      funext w
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      simp only [show ‖(w:(EuclideanSpace ℝ (Fin n)))‖ = 1 from by simpa only [mem_sphere,dist_zero_right] using w.property,
        mul_one,PiLp.smul_apply,smul_eq_mul]
      have hs : ∑ i : Fin n, (t * (w:(EuclideanSpace ℝ (Fin n))) i) * F (t • (w:(EuclideanSpace ℝ (Fin n)))) i =
          t * ∑ i : Fin n, F (t • (w:(EuclideanSpace ℝ (Fin n)))) i * (w:(EuclideanSpace ℝ (Fin n))) i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hs]
      ring
    rw [he,integral_const_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hl,setIntegral_congr_fun measurableSet_Ioi hr'] at heq
  have hleft : (∫ t in Ioi (0:ℝ), shellCutoff r s t*sphereSurfaceIntegral (divergence F) t) =
      ∫ t in Ioc (0:ℝ) s, shellCutoff r s t*sphereSurfaceIntegral (divergence F) t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro t ht
    have hst : s < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1,h⟩)
    rw [shellCutoff_zero_of_ge hr.le hrs hst.le,zero_mul]
  have hright : (∫ t in Ioi (0:ℝ), shellWeight r s t*sphereFlux F t) =
      ∫ t in Ioc (0:ℝ) s, shellWeight r s t*sphereFlux F t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro t ht
    have hst : s < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1,h⟩)
    rw [shellWeight_zero_of_gt hr.le hrs hst,zero_mul]
  rw [hleft,hright] at heq
  simpa [intervalIntegral.integral_of_le (hr.trans hrs).le] using heq

/-- Continuity of the physical flux as the radius varies. -/
theorem sphereFlux_continuous {F : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))} (hF : Continuous F) :
    Continuous (sphereFlux F) := by
  unfold sphereFlux
  apply (continuous_id.pow _).mul
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ
  · exact (continuous_finsetSum _ fun i _ =>
      ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp
        (hF.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))).mul
      ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp (continuous_subtype_val.comp continuous_snd))).continuousOn
  · simp

/-- Divergence theorem for Euclidean balls with the actual radial surface
measure and arbitrary globally smooth Euclidean vector field. -/
theorem integral_ball_div_eq_flux {F : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hF : ContDiff ℝ ∞ F)
    {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0:(EuclideanSpace ℝ (Fin n))) r, divergence F x = sphereFlux F r := by
  let H := sphereSurfaceIntegral (divergence F)
  let P (t : ℝ) := ∫ a in 0..t, H a
  let Q := sphereFlux F
  have hcdiv : Continuous (divergence F) := continuous_divergence_local hF
  have hH : Continuous H := (continuous_id.pow _).mul (continuous_sphereIntegral hcdiv)
  have hP (t : ℝ) : HasDerivAt P (H t) t :=
    intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable _ _) (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt
  have hQ : Continuous Q := sphereFlux_continuous hF.continuous
  rw [integral_ball_eq_interval hn hcdiv hr.le]
  change P r=Q r
  have hweak (s : ℝ) (hrs : r < s) :
      ∫ t in 0..s, shellWeight r s t * (P t-Q t) = 0 := by
    have hj := integral_shell_flux hn hF hr hrs
    have hh (t : ℝ) : HasDerivAt (fun t => shellCutoff r s t * P t)
        (-(shellWeight r s t)*P t+shellCutoff r s t*H t) t :=
      (shellCutoff_deriv r s t).mul (hP t)
    have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
    have hgc := (shellWeight_continuous r s).mul hPc
    have hfc := (shellCutoff_smooth r s).continuous.mul hH
    have hqc := (shellWeight_continuous r s).mul hQ
    have hnegc : Continuous (fun t => -(shellWeight r s t)*P t) :=
      (shellWeight_continuous r s).neg.mul hPc
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hh t) ((hnegc.add hfc).intervalIntegrable 0 s)
    simp_rw [neg_mul] at hi
    have hgi : IntervalIntegrable (fun t => -(shellWeight r s t * P t)) volume 0 s :=
      hgc.neg.intervalIntegrable _ _
    have hfi : IntervalIntegrable (fun t => shellCutoff r s t*H t) volume 0 s :=
      hfc.intervalIntegrable _ _
    rw [shellCutoff_zero_of_ge hr.le hrs le_rfl,shellCutoff_zero_center hr hrs,zero_mul,
      show P 0=0 by simp [P],mul_zero,sub_zero,
      intervalIntegral.integral_add hgi hfi,intervalIntegral.integral_neg] at hi
    simp_rw [mul_sub]
    have hpi : IntervalIntegrable (fun t => shellWeight r s t*P t) volume 0 s :=
      hgc.intervalIntegrable _ _
    have hqi : IntervalIntegrable (fun t => shellWeight r s t*Q t) volume 0 s :=
      hqc.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hpi hqi]
    linarith
  by_contra hne
  let J (t : ℝ) := P t-Q t
  have hJ : Continuous J := (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt).sub hQ
  have hJr : J r ≠ 0 := sub_ne_zero.mpr hne
  let c := |J r|/2
  have hc : 0 < c := by dsimp [c]; positivity
  have he := hJ.continuousAt.eventually (Metric.ball_mem_nhds (J r) hc)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp he
  let s := r+δ/2
  have hrs : r < s := by dsimp [s]; linarith
  let W := shellWeight r s
  have hW : Continuous W := shellWeight_continuous r s
  have hWi : IntervalIntegrable W volume 0 s := hW.intervalIntegrable 0 s
  have hJWi : IntervalIntegrable (fun t => W t*J t) volume 0 s := (hW.mul hJ).intervalIntegrable 0 s
  have hWint : ∫ t in 0..s,W t = 1 := integral_shellWeight hr hrs
  have hJint := hweak s hrs
  have hbound (t : ℝ) (ht : t ∈ Icc r s) : |J t-J r| < c := by
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    dsimp [s] at ht
    linarith [ht.2]
  rcases lt_or_gt_of_ne hJr with hneg | hpos
  · have himp (t : ℝ) (ht : t ∈ Icc 0 s) : W t * J t ≤ -c * W t := by
      by_cases htr : t < r
      · simp [W,shellWeight_zero_of_lt ht.1 htr hrs]
      · have hb := hbound t ⟨le_of_not_gt htr,ht.2⟩
        have hJle : J t ≤ -c := by
          dsimp [c] at hb ⊢
          rw [abs_of_neg hneg] at hb ⊢
          linarith [(abs_lt.mp hb).2]
        exact mul_le_mul_of_nonneg_left hJle (shellWeight_nonneg hr.le hrs ht.1) |>.trans_eq (mul_comm _ _)
    have hint := intervalIntegral.integral_mono_on (hr.trans hrs).le hJWi
      (hWi.const_mul (-c)) himp
    rw [hJint,intervalIntegral.integral_const_mul,hWint,mul_one] at hint
    linarith
  · have himp (t : ℝ) (ht : t ∈ Icc 0 s) : c * W t ≤ W t * J t := by
      by_cases htr : t < r
      · simp [W,shellWeight_zero_of_lt ht.1 htr hrs]
      · have hb := hbound t ⟨le_of_not_gt htr,ht.2⟩
        have hJge : c ≤ J t := by
          dsimp [c] at hb ⊢
          rw [abs_of_pos hpos] at hb ⊢
          linarith [(abs_lt.mp hb).1]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hJge (shellWeight_nonneg hr.le hrs ht.1)
    have hint := intervalIntegral.integral_mono_on (hr.trans hrs).le
      (hWi.const_mul c) hJWi himp
    rw [hJint,intervalIntegral.integral_const_mul,hWint,mul_one] at hint
    linarith

end TruthMines.Core.MeasureTheory.SphereMeasure
end
