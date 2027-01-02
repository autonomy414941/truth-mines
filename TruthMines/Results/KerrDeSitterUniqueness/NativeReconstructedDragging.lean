/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularConstraintPropagation
public import TruthMines.Results.KerrDeSitterUniqueness.RegularBoundaryRecovery
import all TruthMines.Results.KerrDeSitterUniqueness.GlobalTwist
import Mathlib.Tactic

/-! # Inverse twist reconstruction on the reflected plane

The regular trial field defines a smooth reflected dragging one-form.
The actual Routhian twist equation implies global closedness, and the
ordinary Poincaré lemma gives a smooth even primitive with the required
physical first derivatives. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F : RegularTrialFields)

def reconstructionDragX (μ J : ℝ) (p : OrbitPlane) : ℝ :=
  -μ * Real.sin p.1 * Real.exp (F.r p - 4 * F.a p) * twistRegularPolar J F.W p

def reconstructionDragY (μ : ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹ * Real.sin p.1 * Real.sin p.2 * Real.exp (F.r p - 4 * F.a p) * orbD 0 F.W p

private theorem polar_signed (J : ℝ) : SignedPeriodic (twistRegularPolar J F.W) 1 1 := by
  have hw := SignedPeriodic.of_reflected F.W_smooth F.W_reflected
  have a := ((SignedPeriodic.const 4).mul cosY_signed).mul hw
  have b := sinY_signed.mul hw.derivY
  have b' : SignedPeriodic (fun p => Real.sin p.2 * orbD 1 F.W p) 1 1 := by
    convert b using 1 <;> norm_num
  exact (((SignedPeriodic.const (6*J)).add (by simpa using a)).add b')

private theorem radialExp_signed :
    SignedPeriodic (fun p => Real.exp (F.r p - 4 * F.a p)) 1 1 := by
  apply SignedPeriodic.of_reflected
  · exact Real.contDiff_exp.comp (F.r_smooth.sub (contDiff_const.mul F.a_smooth))
  · intro x y
    rcases F.r_reflected x y with ⟨a,b,c,d⟩
    rcases F.a_reflected x y with ⟨e,f,g,h⟩
    exact ⟨by dsimp; rw [a,e],by dsimp; rw [b,f],by dsimp; rw [c,g],by dsimp; rw [d,h]⟩

theorem reconstructionDragX_signed (μ J : ℝ) :
    SignedPeriodic (F.reconstructionDragX μ J) (-1) 1 := by
  have H := (((SignedPeriodic.const (-μ)).mul sinX_signed).mul F.radialExp_signed).mul
    (F.polar_signed J)
  change SignedPeriodic (fun p => -μ * Real.sin p.1 * Real.exp (F.r p-4*F.a p)*twistRegularPolar J F.W p) (-1) 1
  simpa only [one_mul,mul_one] using H

theorem reconstructionDragY_signed (μ : ℝ) :
    SignedPeriodic (F.reconstructionDragY μ) 1 (-1) := by
  have hw := SignedPeriodic.of_reflected F.W_smooth F.W_reflected
  have H := ((((SignedPeriodic.const μ⁻¹).mul sinX_signed).mul sinY_signed).mul
    F.radialExp_signed).mul hw.derivX
  change SignedPeriodic (fun p => μ⁻¹*Real.sin p.1*Real.sin p.2*Real.exp (F.r p-4*F.a p)*orbD 0 F.W p) 1 (-1)
  convert H using 1 <;> norm_num

theorem reconstruction_flux (μ J : ℝ) {p : OrbitPlane} (hp : p ∈ Exterior) :
    F.reconstructionDragX μ J p =
      -μ * ((F.rho p * Real.exp (-(2 * F.routhianTargetLog p))) * orbD 1 (F.twist J) p) ∧
    F.reconstructionDragY μ p =
      μ⁻¹ * ((F.rho p * Real.exp (-(2 * F.routhianTargetLog p))) * orbD 0 (F.twist J) p) := by
  have hV := F.axial_pos hp
  have hs := (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have expU : Real.exp (-(2 * F.routhianTargetLog p)) = (F.axial p)⁻¹ ^ 4 := by
    unfold routhianTargetLog logAxial
    rw [show -(2*(2*Real.log (F.axial p)))=-(4*Real.log (F.axial p)) by ring, Real.exp_neg]
    have H := Real.exp_nat_mul (Real.log (F.axial p)) 4
    norm_num at H
    rw [H, Real.exp_log hV, inv_pow]
  rw [expU, (F.twist_rates J p).1, (F.twist_rates J p).2]
  unfold reconstructionDragX reconstructionDragY rho H axial sineExp sineCoord
  simp only [Fin.isValue, one_ne_zero, ite_false]
  have ex : Real.exp (4 * F.a p) = Real.exp (F.a p)^4 := by
    simpa using Real.exp_nat_mul (F.a p) 4
  rw [Real.exp_sub,ex]
  constructor <;> field_simp [hs, Real.exp_ne_zero _]

theorem reconstruction_closed (μ J : ℝ) (hμ : 0 < μ)
    (h : ∀ p ∈ Exterior, routhianELY μ F.rho F.routhianTargetLog (F.twist J) p = 0)
    (p : OrbitPlane) :
    orbD 0 (F.reconstructionDragY μ) p = orbD 1 (F.reconstructionDragX μ J) p := by
  let X := F.reconstructionDragX μ J
  let Y := F.reconstructionDragY μ
  let w : OrbitPlane → ℝ := fun q => F.rho q * Real.exp (-(2 * F.routhianTargetLog q))
  let f := fun q => orbD 0 Y q - orbD 1 X q
  have sf : SignedPeriodic f (-1) (-1) :=
    ((F.reconstructionDragY_signed μ).derivX).sub ((F.reconstructionDragX_signed μ J).derivY)
  have op : IsOpen Exterior := isOpen_Ioo.prod isOpen_Ioo
  have E : EqOn f (fun _ => 0) Exterior := by
    intro q hq
    have hX : X =ᶠ[𝓝 q] fun z => -μ*(w z*orbD 1 (F.twist J) z) := by
      filter_upwards [op.mem_nhds hq] with z hz
      exact (F.reconstruction_flux μ J hz).1
    have hY : Y =ᶠ[𝓝 q] fun z => μ⁻¹*(w z*orbD 0 (F.twist J) z) := by
      filter_upwards [op.mem_nhds hq] with z hz
      exact (F.reconstruction_flux μ J hz).2
    have dX := congrArg (fun D : OrbitPlane →L[ℝ] ℝ => D (planarBasis 1)) hX.fderiv_eq
    have dY := congrArg (fun D : OrbitPlane →L[ℝ] ℝ => D (planarBasis 0)) hY.fderiv_eq
    change orbD 1 X q = orbD 1 (fun z => -μ*(w z*orbD 1 (F.twist J) z)) q at dX
    change orbD 0 Y q = orbD 0 (fun z => μ⁻¹*(w z*orbD 0 (F.twist J) z)) q at dY
    have wu : ContDiffAt ℝ ∞ w q := F.rho_smooth.contDiffAt.mul
      (Real.contDiff_exp.contDiffAt.comp q
        ((contDiffAt_const.mul (F.routhianTargetLog_smoothOn.contDiffAt (op.mem_nhds hq))).neg))
    have hd (i : OrbitSlot) : DifferentiableAt ℝ (fun z => w z * orbD i (F.twist J) z) q :=
      (wu.differentiableAt (by simp)).mul ((orbD_smooth (F.twist_smooth J) i).differentiable (by simp) q)
    rw [orbD_mul_at (F:=fun _=>-μ) (differentiableAt_const _) (hd 1)] at dX
    rw [orbD_mul_at (F:=fun _=>μ⁻¹) (differentiableAt_const _) (hd 0)] at dY
    have kX : orbD 1 (fun _=>-μ) q=0 := by simp [orbD]
    have kY : orbD 0 (fun _=>μ⁻¹) q=0 := by simp [orbD]
    rw [kX, zero_mul, zero_add] at dX
    rw [kY, zero_mul, zero_add] at dY
    have hy := h q hq
    change (1/2:ℝ)*(μ⁻¹^2*orbD 0 (fun z=>w z*orbD 0 (F.twist J) z) q +
      orbD 1 (fun z=>w z*orbD 1 (F.twist J) z) q)=0 at hy
    change orbD 0 Y q-orbD 1 X q=0
    rw [dY,dX]
    calc _ = μ * (2 * ((1/2:ℝ)*(μ⁻¹^2*orbD 0 (fun z=>w z*orbD 0 (F.twist J) z) q +
        orbD 1 (fun z=>w z*orbD 1 (F.twist J) z) q))) := by field_simp [hμ.ne']; ring
      _ = 0 := by rw [hy, mul_zero, mul_zero]
  have cl : closure Exterior = closedOrbitRect2 := by
    unfold Exterior closedOrbitRect2
    simp only [closure_prod_eq, closure_Ioo Real.pi_pos.ne]
  have H := E.of_subset_closure sf.smooth.continuous.continuousOn continuous_const.continuousOn
    (show Exterior ⊆ closedOrbitRect2 from by rw [←cl]; exact subset_closure) (by rw [cl])
  exact sub_eq_zero.mp (signed_zero_extension sf (by norm_num) (by norm_num) (fun q hq=>H hq) p)

private theorem scalar_even_of_odd_derivative {g v : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (v x) x) (a : ℝ)
    (hv : ∀ x, v (a-x) = -v x) :
    ∀ x, g (a-x)=g x := by
  intro x
  let f := fun t : ℝ => g (a-t)-g t
  have D (t : ℝ) : HasDerivAt f 0 t := by
    have H := ((hg (a-t)).comp t ((hasDerivAt_const t a).sub (hasDerivAt_id t))).sub (hg t)
    change HasDerivAt f (v (a-t)*(0-1)-v t) t at H
    convert H using 1
    rw [hv]
    ring
  have E : f x = f (a/2) :=
    is_const_of_deriv_eq_zero (f:=f) (fun t=>(D t).differentiableAt)
      (fun t=>(D t).deriv) x (a/2)
  have e : f (a/2)=0 := by unfold f; rw [show a-a/2=a/2 by ring,sub_self]
  exact sub_eq_zero.mp (E.trans e)

theorem reconstructionDrag_exists (μ J : ℝ) (hμ : 0 < μ)
    (h : ∀ p ∈ Exterior, routhianELY μ F.rho F.routhianTargetLog (F.twist J) p = 0) :
    ∃ wfun : OrbitPlane → ℝ, ContDiff ℝ ∞ wfun ∧ IsReflectedEven2D wfun ∧
       (∀ p, orbD 0 wfun p = F.reconstructionDragX μ J p) ∧
       (∀ p, orbD 1 wfun p = F.reconstructionDragY μ p) := by
  let X := F.reconstructionDragX μ J
  let Y := F.reconstructionDragY μ
  have sx : SignedPeriodic X (-1) 1 := F.reconstructionDragX_signed μ J
  have sy : SignedPeriodic Y 1 (-1) := F.reconstructionDragY_signed μ
  let A : OrbitPlane → OrbitPlane →L[ℝ] ℝ := fun p =>
    X p • ContinuousLinearMap.fst ℝ ℝ ℝ + Y p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have As : ContDiff ℝ ∞ A :=
    (sx.smooth.smul contDiff_const).add (sy.smooth.smul contDiff_const)
  have App (p u : OrbitPlane) : A p u=X p*u.1+Y p*u.2 := by simp [A]
  have ad (p u v : OrbitPlane) : fderiv ℝ A p u v =
      fderiv ℝ X p u*v.1+fderiv ℝ Y p u*v.2 := by
    have dx := (sx.smooth.differentiable (by simp) p).hasFDerivAt
    have dy := (sy.smooth.differentiable (by simp) p).hasFDerivAt
    have D : HasFDerivAt A _ p :=
      (dx.smul (hasFDerivAt_const (ContinuousLinearMap.fst ℝ ℝ ℝ) p)).add
        (dy.smul (hasFDerivAt_const (ContinuousLinearMap.snd ℝ ℝ ℝ) p))
    rw [D.fderiv]
    simp
  have symm (p u v : OrbitPlane) : fderiv ℝ A p u v=fderiv ℝ A p v u := by
    rw [ad,ad,fderiv_plane X p u,fderiv_plane Y p u,fderiv_plane X p v,fderiv_plane Y p v]
    have cl : orbD 0 Y p = orbD 1 X p := F.reconstruction_closed μ J hμ h p
    rw [cl]
    ring
  obtain ⟨wfun,dwfun⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (As.differentiable (by simp)).differentiableOn (fun p _ u v=>symm p u v)
  have D (p : OrbitPlane) : HasFDerivAt wfun (A p) p := dwfun p (mem_univ _)
  have diff : Differentiable ℝ wfun := fun p=>(D p).differentiableAt
  have fw : fderiv ℝ wfun=A := funext fun p=>(D p).fderiv
  have ws : ContDiff ℝ ∞ wfun := by
    apply contDiff_infty.2
    intro n
    cases n with
    | zero => exact contDiff_zero.2 diff.continuous
    | succ n =>
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv,fw]
      exact ⟨diff,by simp,As.of_le (by simp)⟩
  have dx (p : OrbitPlane) : orbD 0 wfun p=X p := by
    unfold orbD
    rw [fw,App]
    simp [planarBasis]
  have dy (p : OrbitPlane) : orbD 1 wfun p=Y p := by
    unfold orbD
    rw [fw,App]
    simp [planarBasis]
  refine ⟨wfun,ws,?_,dx,dy⟩
  intro x y
  have hx (t:ℝ) : HasDerivAt (fun z => wfun (z,y)) (X (t,y)) t := by
    rw [←dx]; exact sliceX_hasDeriv ws t y
  have hy (t:ℝ) : HasDerivAt (fun z => wfun (x,z)) (Y (x,t)) t := by
    rw [←dy]; exact sliceY_hasDeriv ws x t
  refine ⟨?_,?_,?_,?_⟩
  · simpa using scalar_even_of_odd_derivative hx 0 (fun t=>by simpa using sx.signX t y) x
  · apply scalar_even_of_odd_derivative hx (2*Real.pi) (fun t=>?_) x
    have H := sx.px (-t,y)
    change X (-t+2*Real.pi,y+0)=X (-t,y) at H
    rw [add_zero, show -t+2*Real.pi=2*Real.pi-t by ring] at H
    rw [H,sx.signX]; ring
  · simpa using scalar_even_of_odd_derivative hy 0 (fun t=>by simpa using sy.signY x t) y
  · apply scalar_even_of_odd_derivative hy (2*Real.pi) (fun t=>?_) y
    have H := sy.py (x,-t)
    change Y (x+0,-t+2*Real.pi)=Y (x,-t) at H
    rw [add_zero,show -t+2*Real.pi=2*Real.pi-t by ring] at H
    rw [H,sy.signY]; ring

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
