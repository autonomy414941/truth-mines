/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.PolarIntegration
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.LocalDivergence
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
namespace TruthMines.Core.Analysis.EllipticRegularity.Frequency

open TruthMines.Core.Analysis.EllipticRegularity
variable {n : ℕ}

/-- The physical sphere flux of a vector field through the sphere of radius r. -/
def sphereFlux (F : E n → E n) (r : ℝ) : ℝ :=
  r^(n-1) * ∫ w : UnitSphere n, ∑ i : Fin n, F (r • (w:E n)) i * w.val i ∂surfaceMeasure n

def shellCutoff (r s t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t^2-r^2)/(s^2-r^2))

def shellWeight (r s t : ℝ) : ℝ :=
  (2*t/(s^2-r^2)) * deriv Real.smoothTransition ((t^2-r^2)/(s^2-r^2))

theorem shellCutoff_smooth (r s : ℝ) : ContDiff ℝ ∞ (shellCutoff r s) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const (s^2-r^2)))

theorem shellWeight_continuous (r s : ℝ) : Continuous (shellWeight r s) := by
  unfold shellWeight
  exact ((continuous_const.mul continuous_id).div_const _).mul
    (((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)).comp
      (((continuous_id.pow 2).sub continuous_const).div_const _))

theorem shellCutoff_deriv (r s t : ℝ) : HasDerivAt (shellCutoff r s) (-shellWeight r s t) t := by
  have h := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) ((t^2-r^2)/(s^2-r^2))
  have hinner := (((hasDerivAt_id t).pow 2).sub_const (r^2)).div_const (s^2-r^2)
  have hd := (hasDerivAt_const t (1:ℝ)).sub (h.hasDerivAt.comp t hinner)
  convert hd using 1
  · rfl
  · simp [shellWeight]
    ring

theorem shellCutoff_zero_of_ge {r s t : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hst : s ≤ t) :
    shellCutoff r s t = 0 := by
  unfold shellCutoff
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · have hden : 0 < s^2-r^2 := by nlinarith [sq_nonneg (s-r)]
    exact (le_div_iff₀ hden).mpr (by nlinarith)

theorem shellCutoff_zero_center {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    shellCutoff r s 0 = 1 := by
  unfold shellCutoff
  rw [Real.smoothTransition.zero_of_nonpos]
  · ring
  · apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [sq_nonneg (s-r),sq_nonneg r]

theorem shellWeight_nonneg {r s t : ℝ} (hr : 0 ≤ r) (hrs : r < s) (ht : 0 ≤ t) :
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

theorem shellWeight_zero_of_lt {r s t : ℝ} (ht : 0 ≤ t) (htr : t < r) (hrs : r < s) :
    shellWeight r s t = 0 := by
  unfold shellWeight
  rw [transition_deriv_zero_of_neg]
  · ring
  · exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (r-t)])
      (by nlinarith [sq_nonneg (s-r)])

theorem shellWeight_zero_of_gt {r s t : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hst : s < t) :
    shellWeight r s t = 0 := by
  unfold shellWeight
  rw [transition_deriv_zero_of_gt_one]
  · ring
  · exact (lt_div_iff₀ (by nlinarith [sq_nonneg (s-r)])).mpr (by nlinarith)

theorem integral_shellWeight {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∫ t in 0..s, shellWeight r s t = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => shellCutoff_deriv r s t)
    ((shellWeight_continuous r s).neg.intervalIntegrable 0 s)
  rw [intervalIntegral.integral_neg,shellCutoff_zero_center hr hrs,
    shellCutoff_zero_of_ge hr.le hrs le_rfl] at h
  linarith

/-- The radial cutoff is globally smooth, since the squared Euclidean norm
is smooth even at zero. -/
def ballCutoff (r s : ℝ) (x : E n) : ℝ :=
  1 - Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2))

theorem ballCutoff_smooth (r s : ℝ) : ContDiff ℝ ∞ (ballCutoff (n:=n) r s) := by
  have hnorm : ContDiff ℝ ∞ (fun y : E n => ‖y‖^2) := by
    simp_rw [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff).pow 2
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hnorm.sub contDiff_const).div_const (s^2-r^2)))

theorem ballCutoff_eq_radial (r s : ℝ) (x : E n) :
    ballCutoff r s x = shellCutoff r s ‖x‖ := rfl

theorem ballCutoff_zero {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) {x : E n}
    (hx : x ∉ closedBall (0:E n) s) : ballCutoff r s x = 0 := by
  apply shellCutoff_zero_of_ge hr hrs
  exact le_of_lt (by simpa [Metric.mem_closedBall,dist_zero_right] using hx)

private theorem partialDeriv_ballCutoff (r s : ℝ) (x : E n) (i : Fin n) :
    partialDeriv i (ballCutoff r s) x =
      - (2/(s^2-r^2)) * deriv Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2)) * x i := by
  have hinner : HasFDerivAt (fun y : E n => (‖y‖^2-r^2)/(s^2-r^2))
      ((s^2-r^2)⁻¹ • (2 • (innerSL ℝ) x)) x := by
    have hnorm : HasFDerivAt (fun y : E n => ‖y‖^2) (2 • (innerSL ℝ) x) x :=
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
  change fderiv ℝ ((fun _ : E n => (1:ℝ)) -
    Real.smoothTransition ∘ fun y => (‖y‖^2-r^2)/(s^2-r^2)) x (stdBasis i) = _
  rw [he.fderiv]
  simp [stdBasis,EuclideanSpace.inner_single_right]
  ring

/-- The derivative term of the cut off vector field. -/
def cutoffRadialTerm (r s : ℝ) (F : E n → E n) (x : E n) : ℝ :=
  (2/(s^2-r^2)) * deriv Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2)) *
    ∑ i : Fin n, x i * F x i

theorem cutoff_div_identity {F : E n → E n} (hF : ContDiff ℝ 1 F) (r s : ℝ) (x : E n) :
    coordDiv (fun y => ballCutoff r s y • F y) x =
      ballCutoff r s x * coordDiv F x - cutoffRadialTerm r s F x := by
  have hd : DifferentiableAt ℝ (fun y => ballCutoff r s y • F y) x :=
    ((ballCutoff_smooth (n:=n) r s).differentiable (by simp) x).smul
      (hF.differentiable (by simp) x)
  rw [coordDiv_eq_sum_partial hd,coordDiv_eq_sum_partial (hF.differentiable (by simp) x)]
  have hp (i : Fin n) : partialDeriv i (fun y => (ballCutoff r s y • F y) i) x =
      ballCutoff r s x * partialDeriv i (fun y => F y i) x -
        (2/(s^2-r^2))*deriv Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2))*(x i*F x i) := by
    have hcom : DifferentiableAt ℝ (fun y => F y i) x :=
      (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt.comp x (hF.differentiable (by simp) x)
    change partialDeriv i (fun y => ballCutoff r s y * F y i) x = _
    rw [partialDeriv_mul ((ballCutoff_smooth (n:=n) r s).differentiable (by simp) x)
      hcom,
      partialDeriv_ballCutoff]
    change -(2/(s^2-r^2))*deriv Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2))*x i*F x i +
      ballCutoff r s x*partialDeriv i (fun y => F y i) x = _
    ring
  simp_rw [hp]
  unfold cutoffRadialTerm
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]

/-- Exact weak shell identity from compact support divergence and polar
Fubini. All functions in this statement are actual volume or sphere
integrals of the vector field. -/
theorem integral_shell_flux {F : E n → E n} (hn : 0 < n) (hF : ContDiff ℝ ∞ F)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (∫ t in 0..s, shellCutoff r s t * sphereSurfaceIntegral (coordDiv F) t) =
      ∫ t in 0..s, shellWeight r s t * sphereFlux F t := by
  let C := ballCutoff (n:=n) r s
  let g := fun x : E n => C x • F x
  have hg : ContDiff ℝ 1 g := ((ballCutoff_smooth r s).smul hF).of_le (by simp)
  have hgK : HasCompactSupport g :=
    (isCompact_closedBall (0:E n) s).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => by
        by_contra h
        exact hx (show g x = 0 by simp [g,C,ballCutoff_zero hr.le hrs h]))
        isClosed_closedBall)
  have hdiv := TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.integral_divergence_eq_zero_of_hasCompactSupport g hg hgK
  have hdiv' : ∫ x, coordDiv g x = 0 := by
    simp_rw [coordDiv_eq_sum_partial (hg.differentiable (by simp) _)]
    exact hdiv
  have hcdiv : Continuous (coordDiv F) := by
    rw [show coordDiv F = (fun x => ∑ i : Fin n, partialDeriv i (fun y => F y i) x) from
      funext fun x => coordDiv_eq_sum_partial (hF.differentiable (by simp) x)]
    exact continuous_finsetSum _ fun i _ => (partialDeriv_smooth
      ((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hF) i).continuous
  let left := fun x : E n => C x * coordDiv F x
  let right := cutoffRadialTerm r s F
  have hlc : Continuous left := (ballCutoff_smooth r s).continuous.mul hcdiv
  have hrc : Continuous right := by
    unfold right cutoffRadialTerm
    have hd : Continuous (deriv Real.smoothTransition) :=
      ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp))
    exact (continuous_const.mul (hd.comp
      (((continuous_norm.pow 2).sub continuous_const).div_const (s^2-r^2)))).mul
      (continuous_finsetSum _ fun i _ => (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.mul
        ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hF.continuous))
  have hlK : HasCompactSupport left :=
    (isCompact_closedBall (0:E n) s).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => by
        by_contra h
        exact hx (show left x = 0 by simp [left,C,ballCutoff_zero hr.le hrs h]))
        isClosed_closedBall)
  have hrK : HasCompactSupport right :=
    (isCompact_closedBall (0:E n) s).of_isClosed_subset isClosed_closure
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
    simp_rw [show coordDiv g = fun x => left x-right x by
      funext x; exact cutoff_div_identity (hF.of_le (by simp)) r s x] at hdiv'
    rw [integral_sub hli hri] at hdiv'
    linarith
  rw [integral_polar hn hli,integral_polar hn hri] at heq
  have hl (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      t^(n-1)*sphereIntegral left t = shellCutoff r s t * sphereSurfaceIntegral (coordDiv F) t := by
    unfold sphereIntegral sphereSurfaceIntegral left C
    have he : (fun w : UnitSphere n => ballCutoff r s (t • (w:E n)) *
        coordDiv F (t • (w:E n))) = fun w : UnitSphere n => shellCutoff r s t * coordDiv F (t • (w:E n)) := by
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
        (2/(s^2-r^2)) * deriv Real.smoothTransition ((‖t • (w:E n)‖^2-r^2)/(s^2-r^2)) *
          ∑ i : Fin n, (t • (w:E n)) i * F (t • (w:E n)) i) =
      fun w : UnitSphere n => ((2*t/(s^2-r^2)) * deriv Real.smoothTransition ((t^2-r^2)/(s^2-r^2))) *
        ∑ i : Fin n, F (t • (w:E n)) i * w.val i := by
      funext w
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      simp only [show ‖(w:E n)‖ = 1 from by simpa only [mem_sphere,dist_zero_right] using w.property,
        mul_one,PiLp.smul_apply,smul_eq_mul]
      have hs : ∑ i : Fin n, (t * (w:E n) i) * F (t • (w:E n)) i =
          t * ∑ i : Fin n, F (t • (w:E n)) i * (w:E n) i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hs]
      ring
    rw [he,integral_const_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hl,setIntegral_congr_fun measurableSet_Ioi hr'] at heq
  have hleft : (∫ t in Ioi (0:ℝ), shellCutoff r s t*sphereSurfaceIntegral (coordDiv F) t) =
      ∫ t in Ioc (0:ℝ) s, shellCutoff r s t*sphereSurfaceIntegral (coordDiv F) t := by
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
theorem sphereFlux_continuous {F : E n → E n} (hF : Continuous F) :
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
theorem integral_ball_div_eq_flux {F : E n → E n} (hn : 0 < n) (hF : ContDiff ℝ ∞ F)
    {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0:E n) r, coordDiv F x = sphereFlux F r := by
  let H := sphereSurfaceIntegral (coordDiv F)
  let P (t : ℝ) := ∫ a in 0..t, H a
  let Q := sphereFlux F
  have hcdiv : Continuous (coordDiv F) := by
    rw [show coordDiv F = (fun x => ∑ i : Fin n, partialDeriv i (fun y => F y i) x) from
      funext fun x => coordDiv_eq_sum_partial (hF.differentiable (by simp) x)]
    exact continuous_finsetSum _ fun i _ => (partialDeriv_smooth
      ((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hF) i).continuous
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

end TruthMines.Core.Analysis.EllipticRegularity.Frequency
end
