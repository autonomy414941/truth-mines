/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularCornerAugmentation
public import TruthMines.Results.KerrDeSitterUniqueness.HorizontalEinstein
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Recovering the regular horizon and axis conditions

The imaginary component of the actual constraint recovers the
constant surface gravities and the constant elementary-flatness
defects on the complete polar axes. Only two scalar axis conditions
are subsequently needed in the bordered nonlinear problem. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F:RegularTrialFields)

private theorem boundary_rho_derivatives (p:OrbitPlane):
    orbD 0 F.rho p=Real.sin p.2*orbD 0 F.H p ∧
    orbD 1 F.rho p=Real.cos p.2*F.H p+Real.sin p.2*orbD 1 F.H p:=by
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  unfold rho
  rw [orbD_mul si F.H_smooth,orbD_mul si F.H_smooth,
    show orbD 0 (fun q:OrbitPlane=>Real.sin q.2) p=0 from sineCoord_first 1 0 p,
    show orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2 from sineCoord_first 1 1 p]
  simp

private theorem Hx_rate (p:OrbitPlane):
    orbD 0 F.H p=Real.exp (F.r p)*(Real.cos p.1+Real.sin p.1*orbD 0 F.r p):=by
  change orbD 0 (sineExp 0 F.r) p=_
  rw [sineExp_first F.r_smooth 0 0,sineCoord_first 0 0]
  rfl

private theorem Hxy_horizon {p:OrbitPlane}(h:Real.sin p.1=0):
    orbD 0 (orbD 1 F.H) p=Real.exp (F.r p)*orbD 1 F.r p*Real.cos p.1:=by
  have E:=orbDD_comm F.H_smooth p 0 1
  change orbD 0 (orbD 1 F.H) p=orbD 1 (orbD 0 F.H) p at E
  rw [E,funext F.Hx_rate]
  have X:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.cos q.1):=cosineCoord_smooth 0
  have Y:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.1):=sineCoord_smooth 0
  have rX:=orbD_smooth F.r_smooth 0
  have R:ContDiff ℝ ∞ (fun q=>Real.exp (F.r q)):=Real.contDiff_exp.comp F.r_smooth
  rw [orbD_mul R (X.add (Y.mul rX)),orbD_exp F.r_smooth,
    orbD_add X (Y.mul rX),orbD_mul Y rX,
    show orbD 1 (fun q:OrbitPlane=>Real.cos q.1) p=0 from cosineCoord_first 0 1 p,
    show orbD 1 (fun q:OrbitPlane=>Real.sin q.1) p=0 from sineCoord_first 0 1 p]
  simp [h]

private theorem im4_zero {μ J:ℝ}{p:OrbitPlane}(h:F.regularConstraint μ J p=0):
    F.constraintIm4 μ J p=0:=by
  have H:=congrArg Complex.im h
  simp [regularConstraint,Complex.mul_im,Complex.add_im] at H
  linarith

/-- A zero constraint makes the logarithmic elementary-flatness
defect constant in the tangent direction of each polar axis. -/
theorem constraint_axis_tangent {μ J:ℝ}(hμ:μ≠0){x y:ℝ}
    (hx:x∈Ioo 0 Real.pi)(hy:y=0∨y=Real.pi)
    (h:F.regularConstraint μ J (x,y)=0):
    orbD 0 F.a (x,y)=orbD 0 F.b (x,y):=by
  have z:Real.sin y=0:=by rcases hy with q|q <;> simp [q]
  have cn:Real.cos y≠0:=by rcases hy with q|q <;> simp [q]
  have H0:F.H (x,y)≠0:=mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne' (Real.exp_ne_zero _)
  have E:=F.im4_zero h
  unfold constraintIm4 at E
  rw [(F.boundary_rho_derivatives (x,y)).1,(F.boundary_rho_derivatives (x,y)).2] at E
  have r0:F.rho (x,y)=0:=by unfold rho; simp [z]
  rw [r0] at E
  simp only [z,zero_mul,add_zero,sub_zero,zero_sub] at E
  have P:(-2*μ⁻¹)*(F.H (x,y)*Real.cos y)*
      (orbD 0 F.a (x,y)-orbD 0 F.b (x,y))=0:=by
    calc _ = _ := by ring
         _ = 0 := E
  exact sub_eq_zero.mp ((mul_eq_zero.mp P).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hμ)) (mul_ne_zero H0 cn)))

/-- At a nondegenerate horizon the same actual constraint is the
tangential zeroth law equation for the regular logarithm r-a-b. -/
theorem constraint_horizon_tangent {μ J:ℝ}(hμ:μ≠0){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)
    (h:F.regularConstraint μ J (x,y)=0):
    orbD 1 F.r (x,y)=orbD 1 F.a (x,y)+orbD 1 F.b (x,y):=by
  have z:Real.sin x=0:=by rcases hx with q|q <;> simp [q]
  have cn:Real.cos x≠0:=by rcases hx with q|q <;> simp [q]
  have sn:Real.sin y≠0:=(Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  have H0:F.H (x,y)=0:=by unfold H; simp [z]
  have hY:orbD 1 F.H (x,y)=0:=by
    change orbD 1 (sineExp 0 F.r) (x,y)=0
    rw [sineExp_first F.r_smooth 0 1,sineCoord_first 0 1]
    simp [sineCoord,z]
  have E:=F.im4_zero h
  unfold constraintIm4 at E
  rw [(F.boundary_rho_derivatives (x,y)).1,(F.boundary_rho_derivatives (x,y)).2,
    F.Hxy_horizon z,F.Hx_rate,H0,hY] at E
  have r0:F.rho (x,y)=0:=by unfold rho; simp [H0]
  rw [r0] at E
  simp only [z,zero_mul,mul_zero,add_zero,sub_zero] at E
  have P:(-2*μ⁻¹)*(Real.sin y*Real.exp (F.r (x,y))*Real.cos x)*
      (orbD 1 F.r (x,y)-(orbD 1 F.a (x,y)+orbD 1 F.b (x,y)))=0:=by
    calc _ = _ := by ring
         _ = 0 := E
  exact sub_eq_zero.mp ((mul_eq_zero.mp P).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hμ))
      (mul_ne_zero (mul_ne_zero sn (Real.exp_ne_zero _)) cn)))

private theorem constant_closed_interval {f:ℝ→ℝ}(fs:ContDiff ℝ ∞ f)
    (hz:∀x∈Ioo (0:ℝ) Real.pi,deriv f x=0):
    ∃ c:ℝ,∀x∈Icc (0:ℝ) Real.pi,f x=c:=by
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fs.differentiable (by simp)).differentiableOn hz
  have E:EqOn f (fun _=>c) (Ioo (0:ℝ) Real.pi):=hc
  have H:=E.closure fs.continuous continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at H
  exact ⟨c,H⟩

theorem constraint_axis_defect_constant {μ J:ℝ}(hμ:μ≠0){y:ℝ}
    (hy:y=0∨y=Real.pi)(h:∀p∈closedOrbitRect2,F.regularConstraint μ J p=0):
    ∃ c:ℝ,∀x∈Icc (0:ℝ) Real.pi,F.a (x,y)-F.b (x,y)=c:=by
  have fs:ContDiff ℝ ∞ (fun x=>F.a (x,y)-F.b (x,y)):=
    (F.a_smooth.sub F.b_smooth).comp (contDiff_id.prodMk contDiff_const)
  apply constant_closed_interval fs
  intro x hx
  have hy':y∈Icc (0:ℝ) Real.pi:=by rcases hy with q|q <;> simp [q,Real.pi_pos.le]
  have h0:=F.constraint_axis_tangent hμ hx hy (h (x,y) ⟨Ioo_subset_Icc_self hx,hy'⟩)
  rw [(sliceX_hasDeriv (F.a_smooth.sub F.b_smooth) x y).deriv,
    orbD_sub F.a_smooth F.b_smooth,h0,sub_self]

theorem constraint_horizon_gravity_constant {μ J:ℝ}(hμ:0<μ){x:ℝ}
    (hx:x=0∨x=Real.pi)(h:∀p∈closedOrbitRect2,F.regularConstraint μ J p=0):
    ∃ κ:ℝ,0<κ∧∀y∈Icc (0:ℝ) Real.pi,
      μ⁻¹*Real.exp (F.r (x,y)-F.a (x,y)-F.b (x,y))=κ:=by
  have fs:ContDiff ℝ ∞ (fun y=>F.r (x,y)-F.a (x,y)-F.b (x,y)):=
    ((F.r_smooth.sub F.a_smooth).sub F.b_smooth).comp (contDiff_const.prodMk contDiff_id)
  have hx':x∈Icc (0:ℝ) Real.pi:=by rcases hx with q|q <;> simp [q,Real.pi_pos.le]
  have z:∀y∈Ioo (0:ℝ) Real.pi,deriv (fun y=>F.r (x,y)-F.a (x,y)-F.b (x,y)) y=0:=by
    intro y hy
    have e:=F.constraint_horizon_tangent hμ.ne' hx hy (h (x,y) ⟨hx',Ioo_subset_Icc_self hy⟩)
    rw [(sliceY_hasDeriv ((F.r_smooth.sub F.a_smooth).sub F.b_smooth) x y).deriv,
      orbD_sub (F.r_smooth.sub F.a_smooth) F.b_smooth,orbD_sub F.r_smooth F.a_smooth,e]
    ring
  obtain ⟨c,hc⟩:=constant_closed_interval fs z
  exact ⟨μ⁻¹*Real.exp c,mul_pos (inv_pos.mpr hμ) (Real.exp_pos _),fun y hy=>by rw [hc y hy]⟩

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
