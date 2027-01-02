/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonicTrace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Physical logarithmic corner coordinates

The same genuine conformal coordinate calculation works for all four
corners by using the signs pointing inwards from the selected horizon
and axis. The coordinate map is smooth and its two differential
columns are orthogonal and have length r in the physical metric.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerSide (first:Bool):ℝ:=if first then 0 else Real.pi
def logCornerSign (first:Bool):ℝ:=if first then 1 else -1
def logCornerRadius (r0:ℝ)(z:OrbitPlane):ℝ:=r0*Real.exp (-z.1)
def logCornerX (r0:ℝ)(z:OrbitPlane):ℝ:=logCornerRadius r0 z*Real.cos z.2
def logCornerY (r0:ℝ)(z:OrbitPlane):ℝ:=logCornerRadius r0 z*Real.sin z.2

def logCornerMap (μ:ℝ)(left north:Bool)(r0:ℝ)(z:OrbitPlane):OrbitPlane:=
  (logCornerSide left+logCornerSign left*logCornerX r0 z/μ,
   logCornerSide north+logCornerSign north*logCornerY r0 z)

theorem logCornerRadius_pos {r0:ℝ}(hr:0<r0)(z:OrbitPlane):0<logCornerRadius r0 z:=
  mul_pos hr (Real.exp_pos _)

theorem logCornerRadius_le {r0:ℝ}(hr:0≤r0){z:OrbitPlane}(ht:0≤z.1):
    logCornerRadius r0 z≤r0:=by
  unfold logCornerRadius
  have H:Real.exp (-z.1)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  simpa using mul_le_mul_of_nonneg_left H hr

theorem logCornerRadius_smooth (r0:ℝ):ContDiff ℝ ∞ (logCornerRadius r0):=
  contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst.neg)

theorem logCornerX_smooth (r0:ℝ):ContDiff ℝ ∞ (logCornerX r0):=
  (logCornerRadius_smooth r0).mul (Real.contDiff_cos.comp contDiff_snd)

theorem logCornerY_smooth (r0:ℝ):ContDiff ℝ ∞ (logCornerY r0):=
  (logCornerRadius_smooth r0).mul (Real.contDiff_sin.comp contDiff_snd)

theorem logCornerMap_smooth (μ:ℝ)(left north:Bool)(r0:ℝ):
    ContDiff ℝ ∞ (logCornerMap μ left north r0):=
  (contDiff_const.add ((contDiff_const.mul (logCornerX_smooth r0)).div_const _)).prodMk
    (contDiff_const.add (contDiff_const.mul (logCornerY_smooth r0)))

private theorem side_interior (left:Bool){v:ℝ}(hv:0<v)(hπ:v<Real.pi):
    logCornerSide left+logCornerSign left*v∈Ioo 0 Real.pi:=by
  cases left <;> simp [logCornerSide,logCornerSign] <;> constructor <;> linarith

theorem logCornerMap_interior {μ r0:ℝ}(hμ:0<μ)(hr:0<r0)
    (hrx:r0<μ*Real.pi)(hry:r0<Real.pi)(left north:Bool){z:OrbitPlane}
    (ht:0≤z.1)(hθ:z.2∈Ioo 0 (Real.pi/2)):
    logCornerMap μ left north r0 z∈Exterior:=by
  have hp:=logCornerRadius_pos hr z
  have hl:=logCornerRadius_le hr.le ht
  have co:0<Real.cos z.2:=Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have si:0<Real.sin z.2:=Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have xc:logCornerX r0 z≤r0:=by
    have E:logCornerX r0 z≤logCornerRadius r0 z:=by
      unfold logCornerX
      simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one z.2) hp.le
    exact E.trans hl
  have yc:logCornerY r0 z≤r0:=by
    have E:logCornerY r0 z≤logCornerRadius r0 z:=by
      unfold logCornerY
      simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one z.2) hp.le
    exact E.trans hl
  have xx:0<logCornerX r0 z/μ:=div_pos (mul_pos hp co) hμ
  have yy:0<logCornerY r0 z:=mul_pos hp si
  have xπ:logCornerX r0 z/μ<Real.pi:=(div_lt_iff₀ hμ).2 (by linarith only [xc,hrx])
  have yπ:logCornerY r0 z<Real.pi:=yc.trans_lt hry
  change logCornerSide left+logCornerSign left*logCornerX r0 z/μ∈Ioo 0 Real.pi ∧
    logCornerSide north+logCornerSign north*logCornerY r0 z∈Ioo 0 Real.pi
  rw [show logCornerSign left*logCornerX r0 z/μ=logCornerSign left*(logCornerX r0 z/μ) by ring]
  exact ⟨side_interior left xx xπ,side_interior north yy yπ⟩

theorem logCornerMap_axis_edge {μ r0:ℝ}(hμ:0<μ)(hr:0<r0)(hrx:r0<μ*Real.pi)
    (left north:Bool){t:ℝ}(ht:0≤t):
    (logCornerMap μ left north r0 (t,0)).1∈Ioo 0 Real.pi ∧
      (logCornerMap μ left north r0 (t,0)).2=logCornerSide north:=by
  have h:=logCornerRadius_pos hr (t,0)
  have H:=logCornerRadius_le hr.le (z:=(t,0)) ht
  unfold logCornerMap logCornerX logCornerY
  simp only [Real.cos_zero,Real.sin_zero,mul_one,mul_zero,add_zero]
  rw [show logCornerSign left*logCornerRadius r0 (t,0)/μ=logCornerSign left*(logCornerRadius r0 (t,0)/μ) by ring]
  exact ⟨side_interior left (div_pos h hμ) ((div_lt_iff₀ hμ).2 (by linarith only [H,hrx])),trivial⟩

theorem logCornerMap_horizon_edge {r0:ℝ}(hr:0<r0)(hry:r0<Real.pi)
    (μ:ℝ)(left north:Bool){t:ℝ}(ht:0≤t):
    (logCornerMap μ left north r0 (t,Real.pi/2)).1=logCornerSide left ∧
      (logCornerMap μ left north r0 (t,Real.pi/2)).2∈Ioo 0 Real.pi:=by
  have h:=logCornerRadius_pos hr (t,Real.pi/2)
  have H:=logCornerRadius_le hr.le (z:=(t,Real.pi/2)) ht
  unfold logCornerMap logCornerX logCornerY
  simp only [Real.cos_pi_div_two,Real.sin_pi_div_two,mul_one,mul_zero,zero_div,add_zero]
  exact ⟨trivial,side_interior north h (H.trans_lt hry)⟩

private theorem cornerX_time (r0:ℝ)(t θ:ℝ):
    HasDerivAt (fun s=>logCornerX r0 (s,θ)) (-logCornerX r0 (t,θ)) t:=by
  unfold logCornerX logCornerRadius
  have H:=(((hasDerivAt_id t).neg.exp).const_mul r0).mul_const (Real.cos θ)
  convert H using 1
  · funext s
    simp only [Pi.neg_apply,id_eq]
  · simp only [Pi.neg_apply,id_eq]
    ring

private theorem cornerY_time (r0:ℝ)(t θ:ℝ):
    HasDerivAt (fun s=>logCornerY r0 (s,θ)) (-logCornerY r0 (t,θ)) t:=by
  unfold logCornerY logCornerRadius
  have H:=(((hasDerivAt_id t).neg.exp).const_mul r0).mul_const (Real.sin θ)
  convert H using 1
  · funext s
    simp only [Pi.neg_apply,id_eq]
  · simp only [Pi.neg_apply,id_eq]
    ring

private theorem cornerX_theta (r0:ℝ)(t θ:ℝ):
    HasDerivAt (fun s=>logCornerX r0 (t,s)) (-logCornerY r0 (t,θ)) θ:=by
  unfold logCornerX logCornerY logCornerRadius
  convert (Real.hasDerivAt_cos θ).const_mul (r0*Real.exp (-t)) using 1
  ring

private theorem cornerY_theta (r0:ℝ)(t θ:ℝ):
    HasDerivAt (fun s=>logCornerY r0 (t,s)) (logCornerX r0 (t,θ)) θ:=by
  unfold logCornerX logCornerY logCornerRadius
  exact (Real.hasDerivAt_sin θ).const_mul (r0*Real.exp (-t))

theorem logCornerX_derivatives (r0:ℝ)(z:OrbitPlane):
    orbD 0 (logCornerX r0) z= -logCornerX r0 z ∧ orbD 1 (logCornerX r0) z= -logCornerY r0 z:=
  ⟨(sliceX_hasDeriv (logCornerX_smooth r0) z.1 z.2).unique (cornerX_time r0 z.1 z.2),
   (sliceY_hasDeriv (logCornerX_smooth r0) z.1 z.2).unique (cornerX_theta r0 z.1 z.2)⟩

theorem logCornerY_derivatives (r0:ℝ)(z:OrbitPlane):
    orbD 0 (logCornerY r0) z= -logCornerY r0 z ∧ orbD 1 (logCornerY r0) z=logCornerX r0 z:=
  ⟨(sliceX_hasDeriv (logCornerY_smooth r0) z.1 z.2).unique (cornerY_time r0 z.1 z.2),
   (sliceY_hasDeriv (logCornerY_smooth r0) z.1 z.2).unique (cornerY_theta r0 z.1 z.2)⟩

private theorem map_time (μ r0:ℝ)(left north:Bool)(z:OrbitPlane):
    HasDerivAt (fun s=>logCornerMap μ left north r0 (s,z.2))
      (-(logCornerSign left*logCornerX r0 z)/μ,-(logCornerSign north*logCornerY r0 z)) z.1:=by
  have X:=(((cornerX_time r0 z.1 z.2).const_mul (logCornerSign left)).div_const μ).const_add (logCornerSide left)
  have Y:=((cornerY_time r0 z.1 z.2).const_mul (logCornerSign north)).const_add (logCornerSide north)
  have H:=HasDerivAt.prodMk X Y
  convert H using 1
  · rfl
  · rcases z with ⟨t,θ⟩
    apply Prod.ext
    · ring
    · ring

private theorem map_theta (μ r0:ℝ)(left north:Bool)(z:OrbitPlane):
    HasDerivAt (fun s=>logCornerMap μ left north r0 (z.1,s))
      (-(logCornerSign left*logCornerY r0 z)/μ,logCornerSign north*logCornerX r0 z) z.2:=by
  have X:=(((cornerX_theta r0 z.1 z.2).const_mul (logCornerSign left)).div_const μ).const_add (logCornerSide left)
  have Y:=((cornerY_theta r0 z.1 z.2).const_mul (logCornerSign north)).const_add (logCornerSide north)
  have H:=HasDerivAt.prodMk X Y
  convert H using 1
  · rfl
  · rcases z with ⟨t,θ⟩
    apply Prod.ext
    · ring
    · ring

private theorem native_phys_linear (μ:ℝ)(f:OrbitPlane→ℝ)(z:OrbitPlane)(a b:ℝ):
    fderiv ℝ f z (a/μ,b)=a*d μ 0 f z+b*d μ 1 f z:=by
  have E:((a/μ,b):OrbitPlane)=a•((μ⁻¹,0):OrbitPlane)+b•((0,1):OrbitPlane):=by
    ext <;> simp [div_eq_mul_inv]
  rw [E,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

/-- True chain rule in the original normalized coordinate chart. -/
theorem logCornerPull_gradient (μ r0:ℝ)(left north:Bool){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f (logCornerMap μ left north r0 z)):
    let m:=logCornerMap μ left north r0
    let X:=logCornerX r0 z
    let Y:=logCornerY r0 z
    let a:=d μ 0 f (m z)
    let b:=d μ 1 f (m z)
    orbD 0 (f∘m) z= -(logCornerSign left*X)*a-(logCornerSign north*Y)*b ∧
      orbD 1 (f∘m) z= -(logCornerSign left*Y)*a+logCornerSign north*X*b:=by
  let m:=logCornerMap μ left north r0
  have h: DifferentiableAt ℝ (f∘m) z:=hf.comp z ((logCornerMap_smooth μ left north r0).differentiable (by simp) z)
  have H0:=hf.hasFDerivAt.comp_hasDerivAt z.1 (map_time μ r0 left north z)
  have H1:=hf.hasFDerivAt.comp_hasDerivAt z.2 (map_theta μ r0 left north z)
  have D0:=h.hasFDerivAt.comp_hasDerivAt z.1 (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))
  have D1:=h.hasFDerivAt.comp_hasDerivAt z.2 (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2))
  change HasDerivAt (fun s=>f (m (s,z.2))) (orbD 0 (f∘m) z) z.1 at D0
  change HasDerivAt (fun s=>f (m (z.1,s))) (orbD 1 (f∘m) z) z.2 at D1
  have E0:=D0.unique H0
  have E1:=D1.unique H1
  rw [native_phys_linear μ] at E0 E1
  exact ⟨by rw [E0];ring,by rw [E1]⟩

theorem logCornerSign_sq (b:Bool):(logCornerSign b)^2=1:=by cases b <;> simp [logCornerSign]

theorem logCornerRadius_sq (r0:ℝ)(z:OrbitPlane):
    (logCornerX r0 z)^2+(logCornerY r0 z)^2=(logCornerRadius r0 z)^2:=by
  unfold logCornerX logCornerY
  linear_combination (logCornerRadius r0 z)^2*(Real.sin_sq_add_cos_sq z.2)

/-- Actual metric pairing, with the radius-squared scale. -/
theorem logCornerPull_dot (μ r0:ℝ)(left north:Bool){f g:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f (logCornerMap μ left north r0 z))
    (hg:DifferentiableAt ℝ g (logCornerMap μ left north r0 z)):
    conformalDot 1 (f∘logCornerMap μ left north r0) (g∘logCornerMap μ left north r0) z=
      (logCornerRadius r0 z)^2*targetGradientDot μ f g (logCornerMap μ left north r0 z):=by
  let m:=logCornerMap μ left north r0
  obtain ⟨F0,F1⟩:=logCornerPull_gradient μ r0 left north hf
  obtain ⟨G0,G1⟩:=logCornerPull_gradient μ r0 left north hg
  change (1:ℝ)⁻¹^2*(orbD 0 (f∘m) z*orbD 0 (g∘m) z)+orbD 1 (f∘m) z*orbD 1 (g∘m) z=_
  rw [F0,F1,G0,G1]
  unfold targetGradientDot
  simp only [Fin.sum_univ_two,inv_one,one_pow,one_mul]
  have L:=(logCornerSign_sq left)
  have N:=(logCornerSign_sq north)
  have R:=logCornerRadius_sq r0 z
  calc _= (logCornerX r0 z^2+logCornerY r0 z^2)*
      ((logCornerSign left)^2*(d μ 0 f (m z)*d μ 0 g (m z))+
       (logCornerSign north)^2*(d μ 1 f (m z)*d μ 1 g (m z))):=by ring
       _=_:=by rw [L,N,R,one_mul,one_mul]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
