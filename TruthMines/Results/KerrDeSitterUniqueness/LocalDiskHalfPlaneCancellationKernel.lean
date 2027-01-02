/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneGreenRatio
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannTarget
import Mathlib.Tactic

/-! # Half-plane Green cancellation kernels

The explicit Dirichlet Green logarithm has a factor equal to the
inward source height. On separated sets only the tangential derivative
has this factor; the normal derivative is bounded without it.
This is the product-cutoff estimate in the unit-window argument.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def halfGreenSq (a b : ℝ) (y : Plane) : ℝ :=
  (y 0-a)^2+(y 1-b)^2

private theorem halfGreenSq_norm (z y : Plane) :
    halfGreenSq (z 0) (z 1) y=‖z-y‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp only [halfGreenSq,PiLp.sub_apply]
  ring

private theorem halfGreenSq_diff (a b : ℝ) (y : Plane) :
    DifferentiableAt ℝ (halfGreenSq a b) y :=
  (((target_coord_diff 0 y).sub_const a).pow 2).add
    (((target_coord_diff 1 y).sub_const b).pow 2)

private theorem halfGreenSq_partial (a b : ℝ) (y : Plane) (i : Fin 2) :
    partialDeriv i (halfGreenSq a b) y =
      2*(y i-(if i=0 then a else b)) := by
  unfold halfGreenSq
  have h0:DifferentiableAt ℝ (fun x:Plane=>(x 0-a)^2) y:=((target_coord_diff 0 y).sub_const a).pow 2
  have h1:DifferentiableAt ℝ (fun x:Plane=>(x 1-b)^2) y:=((target_coord_diff 1 y).sub_const b).pow 2
  rw [partialDeriv_add h0 h1,
    partialDeriv_sq ((target_coord_diff 0 y).sub_const a),
    partialDeriv_sq ((target_coord_diff 1 y).sub_const b),
    partialDeriv_sub (target_coord_diff 0 y) (differentiableAt_const a),
    partialDeriv_sub (target_coord_diff 1 y) (differentiableAt_const b),
    partialDeriv_const,partialDeriv_const,partialDeriv_coord,partialDeriv_coord]
  fin_cases i <;> simp

private theorem halfGreenSq_cont (a b : ℝ) : Continuous (halfGreenSq a b) := by
  unfold halfGreenSq
  fun_prop

private theorem halfGreenSq_smooth (a b : ℝ) : ContDiff ℝ ∞ (halfGreenSq a b) := by
  have h0:ContDiff ℝ ∞ (fun y:Plane=>y 0):=(EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff
  have h1:ContDiff ℝ ∞ (fun y:Plane=>y 1):=(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  exact ((h0.sub contDiff_const).pow 2).add ((h1.sub contDiff_const).pow 2)

private theorem reflectedSq_eq (z y : Plane) :
    halfGreenSq (z 0) (-z 1) y=halfGreenSq (z 0) (z 1) y+4*z 1*y 1 := by
  unfold halfGreenSq
  ring

private theorem flatGreen_log_difference {z y:Plane}
    (hd:0<halfGreenSq (z 0) (z 1) y)
    (hr:0<halfGreenSq (z 0) (-z 1) y) :
    flatHalfPlaneGreen z y=
      (1/(4*Real.pi))*(Real.log (halfGreenSq (z 0) (-z 1) y)-
        Real.log (halfGreenSq (z 0) (z 1) y)) := by
  unfold flatHalfPlaneGreen
  rw [←halfGreenSq_norm]
  have H:1+4*z 1*y 1/halfGreenSq (z 0) (z 1) y=
      halfGreenSq (z 0) (-z 1) y/halfGreenSq (z 0) (z 1) y := by
    rw [reflectedSq_eq]
    field_simp
  rw [H,Real.log_div hr.ne' hd.ne']

private theorem flatGreen_log_germ {z y:Plane}
    (hd:0<halfGreenSq (z 0) (z 1) y)
    (hr:0<halfGreenSq (z 0) (-z 1) y) :
    flatHalfPlaneGreen z=ᶠ[𝓝 y]
      (fun w=>(1/(4*Real.pi))*(Real.log (halfGreenSq (z 0) (-z 1) w)-
        Real.log (halfGreenSq (z 0) (z 1) w))) := by
  filter_upwards [(halfGreenSq_cont (z 0) (z 1)).continuousAt.eventually
      (Ioi_mem_nhds hd),
    (halfGreenSq_cont (z 0) (-z 1)).continuousAt.eventually (Ioi_mem_nhds hr)]
    with w hw hwr
  exact flatGreen_log_difference hw hwr

private theorem sq_dist_pos {z y:Plane}(h:y≠z) :
    0<halfGreenSq (z 0) (z 1) y := by
  rw [halfGreenSq_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm))

private theorem sq_reflect_pos {z y:Plane}(hz:0<z 1)(hy:0≤y 1) :
    0<halfGreenSq (z 0) (-z 1) y := by
  unfold halfGreenSq
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (by linarith))

theorem flatHalfPlaneGreen_smoothAt {z y:Plane}(hz:0<z 1)(hy:0≤y 1)(hne:y≠z) :
    ContDiffAt ℝ ∞ (flatHalfPlaneGreen z) y := by
  have hd:=sq_dist_pos hne
  have hr:=sq_reflect_pos hz hy
  apply ContDiffAt.congr_of_eventuallyEq ?_ (flatGreen_log_germ hd hr)
  exact contDiffAt_const.mul
    ((((halfGreenSq_smooth (z 0) (-z 1)).contDiffAt).log hr.ne').sub
      (((halfGreenSq_smooth (z 0) (z 1)).contDiffAt).log hd.ne'))

/-- The actual first partial of the reflected difference of logarithms. -/
theorem flatHalfPlaneGreen_partial {z y:Plane}(hz:0<z 1)(hy:0≤y 1)(hne:y≠z)
    (i:Fin 2) :
    partialDeriv i (flatHalfPlaneGreen z) y=
       (1/(2*Real.pi))*((y i-(if i=0 then z 0 else -z 1))/
         halfGreenSq (z 0) (-z 1) y -
        (y i-z i)/halfGreenSq (z 0) (z 1) y) := by
  have hd:=sq_dist_pos hne
  have hr:=sq_reflect_pos hz hy
  have hf:DifferentiableAt ℝ (fun w=>Real.log (halfGreenSq (z 0) (-z 1) w)) y:=
    target_log_diff (halfGreenSq_diff _ _ _) hr.ne'
  have hg:DifferentiableAt ℝ (fun w=>Real.log (halfGreenSq (z 0) (z 1) w)) y:=
    target_log_diff (halfGreenSq_diff _ _ _) hd.ne'
  have H:DifferentiableAt ℝ (fun w=>Real.log (halfGreenSq (z 0) (-z 1) w)-
      Real.log (halfGreenSq (z 0) (z 1) w)) y:=hf.sub hg
  rw [show partialDeriv i (flatHalfPlaneGreen z) y=
      partialDeriv i (fun w=>(1/(4*Real.pi))*(Real.log (halfGreenSq (z 0) (-z 1) w)-
        Real.log (halfGreenSq (z 0) (z 1) w))) y from
        by unfold partialDeriv;rw [(flatGreen_log_germ hd hr).fderiv_eq],
    partialDeriv_smul H,partialDeriv_sub hf hg,
    target_partial_log (halfGreenSq_diff _ _ _) hr.ne',target_partial_log (halfGreenSq_diff _ _ _) hd.ne',
    halfGreenSq_partial,halfGreenSq_partial]
  fin_cases i <;> simp <;> ring

/-- The source height cancels the singular normal drift. -/
theorem flatHalfPlaneGreen_height_bound {z y:Plane}(hz:0≤z 1)(hy:0≤y 1) :
    0≤flatHalfPlaneGreen z y ∧
      flatHalfPlaneGreen z y≤y 1/(Real.pi*‖z-y‖) := by
  let d:=‖z-y‖
  have hL:0≤Real.log (1+4*z 1*y 1/d^2):=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  refine ⟨by unfold flatHalfPlaneGreen; exact mul_nonneg (by positivity) hL,?_⟩
  by_cases he:z=y
  · subst y
    simp [flatHalfPlaneGreen]
  have hd:0<d:=norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hb:|z 1-y 1|≤d:=by
    simpa only [d,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-y) (1:Fin 2)
  have hza:z 1≤y 1+d:=by linarith [le_abs_self (z 1-y 1)]
  have harg:1+4*z 1*y 1/d^2≤(1+2*y 1/d)^2:=by
    have H:=mul_le_mul_of_nonneg_right hza hy
    rw [show 1+4*z 1*y 1/d^2=(d^2+4*z 1*y 1)/d^2 by field_simp [hd.ne']]
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    rw [show (1+2*y 1/d)^2*d^2=(d+2*y 1)^2 by field_simp [hd.ne']]
    nlinarith only [H]
  change (1/(4*Real.pi))*Real.log (1+4*z 1*y 1/d^2)≤_
  have hlog:Real.log (1+4*z 1*y 1/d^2)≤4*y 1/d:=by
    calc
      _≤Real.log ((1+2*y 1/d)^2):=Real.log_le_log (by positivity) harg
      _=2*Real.log (1+2*y 1/d):=by rw [Real.log_pow];norm_num
      _≤2*(1+2*y 1/d-1):=mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (show 0<1+2*y 1/d by positivity)) (by norm_num)
      _=_:=by ring
  calc
    _≤(1/(4*Real.pi))*(4*y 1/d):=mul_le_mul_of_nonneg_left hlog (by positivity)
    _=y 1/(Real.pi*d):=by field_simp [Real.pi_ne_zero,hd.ne']

/-- The ordinary logarithmic majorant, used for the nonsingular source. -/
theorem flatHalfPlaneGreen_log_bound {R:ℝ}(hR:0<R)
    {z y:Plane}(hz:z∈flatUpperHalfDisk R)(hy:y∈flatUpperHalfDisk R) :
    flatHalfPlaneGreen z y≤(1/(2*Real.pi))*(1+diskLog (2*R) (y-z)) := by
  let d:=‖z-y‖
  have hπ:=Real.pi_pos
  have hz0:0<z 1:=hz.2
  have hy0:0<y 1:=hy.2
  by_cases he:z=y
  · subst y
    simp [flatHalfPlaneGreen,diskLog]
    positivity
  have hd:0<d:=norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hdz:d≤2*R:=by
    have H:=norm_sub_le z y
    have h1:=mem_ball_zero_iff.mp hz.1
    have h2:=mem_ball_zero_iff.mp hy.1
    dsimp [d];linarith
  have hzR:z 1≤R:= (le_abs_self _).trans (by
    have H:=PiLp.norm_apply_le z (1:Fin 2)
    rw [Real.norm_eq_abs] at H
    exact H.trans (mem_ball_zero_iff.mp hz.1).le)
  have hyR:y 1≤R:= (le_abs_self _).trans (by
    have H:=PiLp.norm_apply_le y (1:Fin 2)
    rw [Real.norm_eq_abs] at H
    exact H.trans (mem_ball_zero_iff.mp hy.1).le)
  let u:=2*R/d
  have hu:1≤u:=(le_div_iff₀ hd).mpr (by simpa using hdz)
  have hu0:0<u:=by linarith
  have hfrac:4*z 1*y 1/d^2≤u^2:=by
    calc
      _≤4*R^2/d^2:=div_le_div_of_nonneg_right (by
        have H:=mul_le_mul hzR hyR hy.2.le hR.le
        nlinarith only [H]) (sq_nonneg _)
      _=u^2:=by dsimp [u];ring
  have harg:1+4*z 1*y 1/d^2≤2*u^2:=by
    nlinarith only [hfrac,one_le_pow₀ hu (n:=2)]
  have hlog:Real.log (1+4*z 1*y 1/d^2)≤1+2*Real.log u:=by
    calc
      _≤Real.log (2*u^2):=Real.log_le_log (by positivity) harg
      _=Real.log 2+2*Real.log u:=by rw [Real.log_mul (by norm_num) (pow_ne_zero _ hu0.ne'),Real.log_pow];norm_num
      _≤_:=by linarith [Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)]
  have H:diskLog (2*R) (y-z)=Real.log u:=by unfold diskLog u d;rw [norm_sub_rev]
  rw [H]
  unfold flatHalfPlaneGreen
  calc
    _≤(1/(4*Real.pi))*(1+2*Real.log u):=mul_le_mul_of_nonneg_left hlog (by positivity)
    _≤_:=by
      calc
        _≤(1/(4*Real.pi))*(2*(1+Real.log u)):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _=_:=by ring

/-- Tangential derivative separation preserves the inward height.
The normal derivative does not have this factor. -/
theorem flatHalfPlaneGreen_partial_separated {a R:ℝ}(ha:0<a)(_hR:0<R)
    {z y:Plane}(hz:0<z 1)(hzR:z 1≤R)(hy:0≤y 1)
    (hsep:a≤‖z-y‖) :
    |partialDeriv 0 (flatHalfPlaneGreen z) y|≤(2*R/(Real.pi*a^3))*y 1 ∧
    |partialDeriv 1 (flatHalfPlaneGreen z) y|≤1/(Real.pi*a) := by
  let d:=‖z-y‖
  let D:=halfGreenSq (z 0) (-z 1) y
  have hd:0<d:=ha.trans_le hsep
  have hne:y≠z:=by intro h;subst y;simp [d] at hd
  have hA:halfGreenSq (z 0) (z 1) y=d^2:=halfGreenSq_norm z y
  have hD:D=d^2+4*z 1*y 1:=by dsimp only [D];rw [reflectedSq_eq,hA]
  have hDpos:0<D:=sq_reflect_pos hz hy
  have hdD:d^2≤D:=by rw [hD];exact le_add_of_nonneg_right (by positivity)
  have hdx:|y 0-z 0|≤d:=by
    rw [abs_sub_comm]
    simpa only [d,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-y) (0:Fin 2)
  have hdy:|y 1-z 1|≤d:=by
    rw [abs_sub_comm]
    simpa only [d,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-y) (1:Fin 2)
  have hplus:(y 1+z 1)^2≤D:=by unfold D halfGreenSq; nlinarith [sq_nonneg (y 0-z 0)]
  have hπ:=Real.pi_pos
  constructor
  · rw [flatHalfPlaneGreen_partial hz hy hne]
    simp only [ite_true,Fin.isValue]
    change |(1/(2*Real.pi))*((y 0-z 0)/D-(y 0-z 0)/halfGreenSq (z 0) (z 1) y)|≤_
    rw [hA]
    have H:(y 0-z 0)/D-(y 0-z 0)/d^2=
        -(4*z 1*y 1)*(y 0-z 0)/(D*d^2):=by
      field_simp [hd.ne',hDpos.ne'];rw [hD];ring
    rw [H,abs_mul,abs_of_nonneg (by positivity:0≤1/(2*Real.pi)),abs_div,abs_mul,
      abs_neg,abs_of_nonneg (by positivity:0≤4*z 1*y 1),abs_of_nonneg (by positivity:0≤D*d^2)]
    calc
      _≤(1/(2*Real.pi))*(4*z 1*y 1*d/(D*d^2)):=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdx (by positivity)) (by positivity)) (by positivity)
      _=(2*z 1*y 1)/(Real.pi*D*d):=by field_simp [hd.ne',hπ.ne',hDpos.ne'];ring
      _≤(2*R/(Real.pi*a^3))*y 1:=by
        rw [show (2*R/(Real.pi*a^3))*y 1=(2*R*y 1)/(Real.pi*a^3) by ring]
        apply (div_le_div_iff₀ (by positivity : 0<Real.pi*D*d) (by positivity : 0<Real.pi*a^3)).mpr
        have H1:a^2≤D:= ((sq_le_sq₀ ha.le hd.le).mpr hsep).trans hdD
        have H2:a^3≤D*d:=by
          calc a^3=a^2*a:=by ring
               _≤D*d:=mul_le_mul H1 hsep ha.le hDpos.le
        have H3:2*z 1*y 1≤2*R*y 1:=by nlinarith [mul_le_mul_of_nonneg_right hzR hy]
        have H4:=mul_le_mul H3 (mul_le_mul_of_nonneg_left H2 hπ.le) (by positivity:0≤Real.pi*a^3) (by positivity:0≤2*R*y 1)
        nlinarith only [H4]
  · rw [flatHalfPlaneGreen_partial hz hy hne]
    simp only [show (1:Fin 2)≠0 by decide,ite_false,sub_neg_eq_add]
    change |(1/(2*Real.pi))*((y 1+z 1)/D-(y 1-z 1)/halfGreenSq (z 0) (z 1) y)|≤_
    rw [hA,abs_mul,abs_of_nonneg (by positivity:0≤1/(2*Real.pi))]
    have H1:|(y 1+z 1)/D|≤1/a:=by
      rw [abs_div,abs_of_nonneg hDpos.le,abs_of_nonneg (by linarith:0≤y 1+z 1)]
      apply (div_le_div_iff₀ hDpos ha).mpr
      have H2:=mul_le_mul_of_nonneg_right hsep (by linarith:0≤y 1+z 1)
      have H3:=sq_nonneg (d-(y 1+z 1))
      nlinarith [H2,H3,hdD,hplus]
    have H2:|(y 1-z 1)/d^2|≤1/a:=by
      rw [abs_div,abs_of_nonneg (sq_nonneg d)]
      apply (div_le_div_iff₀ (sq_pos_of_pos hd) ha).mpr
      exact (mul_le_mul hdy hsep ha.le hd.le).trans_eq (by ring)
    calc
      _≤(1/(2*Real.pi))*(|(y 1+z 1)/D|+|(y 1-z 1)/d^2|):=
        mul_le_mul_of_nonneg_left (by simpa using abs_sub_le ((y 1+z 1)/D) 0 ((y 1-z 1)/d^2)) (by positivity)
      _≤(1/(2*Real.pi))*(1/a+1/a):=mul_le_mul_of_nonneg_left (add_le_add H1 H2) (by positivity)
      _=1/(Real.pi*a):=by field_simp [hπ.ne',ha.ne'];norm_num

/-- The actual nonzero boundary Poisson term comes from the inward
normal partial of the Green logarithm. -/
theorem flatHalfPlaneGreen_boundary_partial {z y:Plane}(hz:0<z 1)(hy:y 1=0) :
    flatHalfPlaneGreen z y=0 ∧
    partialDeriv 1 (flatHalfPlaneGreen z) y=
      z 1/(Real.pi*((y 0-z 0)^2+(z 1)^2)) := by
  have hne:y≠z:=by intro h;rw [h] at hy;linarith
  refine ⟨by simp [flatHalfPlaneGreen,hy],?_⟩
  rw [flatHalfPlaneGreen_partial hz (by simp [hy]) hne]
  simp [halfGreenSq,hy]
  have hd:0<(y 0-z 0)^2+(z 1)^2:=add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hz)
  field_simp [Real.pi_ne_zero,hd.ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
