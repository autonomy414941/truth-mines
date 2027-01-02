/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEvenRadialLift
import Mathlib.Tactic

/-! The actual double radial lift of a smooth profile even in both
normal coordinates. Each normal derivative has its genuine smooth even
quotient. The derivative at either or both radial axes follows from
the same genuine little-o linear approximation as the one-radius lift.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology ContDiff RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def DoublyEven (f:OrbitPlane→ℝ):Prop:=
  (∀x y,f (-x,y)=f (x,y))∧(∀x y,f (x,-y)=f (x,y))

theorem doublyEven_quotientX {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(he:DoublyEven f):
    ∃g:OrbitPlane→ℝ,ContDiff ℝ ∞ g∧DoublyEven g∧∀p,orbD 0 f p=p.1*g p:=by
  obtain ⟨u,us,ue,uf⟩:=even_normal_derivative_quotient fs he.1
  let g:=fun p:OrbitPlane=>(u p+u (p.1,-p.2))/2
  have gs:ContDiff ℝ ∞ g:=
    (us.add (us.comp (contDiff_fst.prodMk contDiff_snd.neg))).div_const _
  have dy(x y:ℝ):orbD 0 f (x,-y)=orbD 0 f (x,y):=by
    simpa using orbD_signY fs 1 (fun x y=>by simpa using he.2 x y) 0 x y
  refine ⟨g,gs,⟨?_,?_⟩,?_⟩
  · intro x y
    simp [g,ue]
  · intro x y
    simp [g,add_comm]
  · intro p
    have H:=dy p.1 p.2
    rw [uf (p.1,-p.2),uf p] at H
    change p.1*u (p.1,-p.2)=p.1*u p at H
    rw [uf]
    unfold g
    linear_combination -(1/2:ℝ)*H

private theorem swap_orbD (f:OrbitPlane→ℝ)(fs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    orbD 0 (fun q=>f (q.2,q.1)) p=orbD 1 f (p.2,p.1):=by
  let A:OrbitPlane→L[ℝ]OrbitPlane:=(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have H:HasFDerivAt (fun q=>f (q.2,q.1))
      ((fderiv ℝ f (p.2,p.1)).comp A) p:=
    ((fs.differentiable (by simp) (p.2,p.1)).hasFDerivAt).comp p A.hasFDerivAt
  unfold orbD
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  rfl

theorem doublyEven_quotientY {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(he:DoublyEven f):
    ∃h:OrbitPlane→ℝ,ContDiff ℝ ∞ h∧DoublyEven h∧∀p,orbD 1 f p=p.2*h p:=by
  let v:=fun q:OrbitPlane=>f (q.2,q.1)
  have vs:ContDiff ℝ ∞ v:=fs.comp (contDiff_snd.prodMk contDiff_fst)
  have ve:DoublyEven v:=⟨fun x y=>he.2 y x,fun x y=>he.1 y x⟩
  obtain ⟨g,gs,ge,hg⟩:=doublyEven_quotientX vs ve
  refine ⟨fun p=>g (p.2,p.1),gs.comp (contDiff_snd.prodMk contDiff_fst),
    ⟨fun x y=>ge.2 y x,fun x y=>ge.1 y x⟩,?_⟩
  intro p
  have H:=hg (p.2,p.1)
  rw [show orbD 0 v (p.2,p.1)=orbD 1 f p from swap_orbD f fs (p.2,p.1)] at H
  exact H

variable {E X Y:Type*}
  [NormedAddCommGroup E][NormedSpace ℝ E]
  [NormedAddCommGroup X][InnerProductSpace ℝ X]
  [NormedAddCommGroup Y][InnerProductSpace ℝ Y]

def pairedRadialPoint (A:E→L[ℝ]X)(B:E→L[ℝ]Y)(z:E):OrbitPlane:=(‖A z‖,‖B z‖)

def pairedRadialLift (A:E→L[ℝ]X)(B:E→L[ℝ]Y)(f:OrbitPlane→ℝ)(z:E):ℝ:=
  f (pairedRadialPoint A B z)

theorem pairedRadialPoint_continuous (A:E→L[ℝ]X)(B:E→L[ℝ]Y):
    Continuous (pairedRadialPoint A B):=A.continuous.norm.prodMk B.continuous.norm

def pairedRadialDerivative (A:E→L[ℝ]X)(B:E→L[ℝ]Y)(g h:OrbitPlane→ℝ)(z:E):E→L[ℝ]ℝ:=
  pairedRadialLift A B g z • ((innerSL ℝ (A z)).comp A)+
    pairedRadialLift A B h z • ((innerSL ℝ (B z)).comp B)

private theorem radial_increment_littleO (A:E→L[ℝ]X)(p:E)(c:ℝ):
    (fun w:E=>‖A p‖*c*(‖A (p+w)‖-‖A p‖)-c*((innerSL ℝ (A p)) (A w)))=o[𝓝 0](fun w=>w):=by
  by_cases hz:A p=0
  · simp [hz]
  · have H:HasFDerivAt (fun z:E=>‖A z‖)
        ((‖A p‖⁻¹ • innerSL ℝ (A p)).comp A) p:=
      (hasFDerivAt_norm_away (A p) hz).comp p A.hasFDerivAt
    have J:=((hasFDerivAt_iff_isLittleO_nhds_zero.mp H).const_mul_left (‖A p‖*c))
    apply J.congr_left
    intro w
    simp only [ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul]
    field_simp [(norm_ne_zero_iff.mpr hz)]

/-- Actual derivative, including either radial norm equal to zero. -/
theorem pairedRadialLift_hasFDerivAt
    (A:E→L[ℝ]X)(B:E→L[ℝ]Y){f g h:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (hg:∀p,orbD 0 f p=p.1*g p)(hh:∀p,orbD 1 f p=p.2*h p)(p:E):
    HasFDerivAt (pairedRadialLift A B f) (pairedRadialDerivative A B g h p) p:=by
  let z:=pairedRadialPoint A B p
  let R:=fun w:E=>(‖A (p+w)‖-‖A p‖,‖B (p+w)‖-‖B p‖)
  have R0:R 0=0:=by ext <;> simp [R]
  have Rc:Continuous R:=
    (((A.continuous.comp (continuous_const.add continuous_id)).norm).sub continuous_const).prodMk
      (((B.continuous.comp (continuous_const.add continuous_id)).norm).sub continuous_const)
  have Rt:Tendsto R (𝓝 0) (𝓝 0):=by rw [←R0];exact Rc.continuousAt.tendsto
  have Rpos(w:E):z+R w=pairedRadialPoint A B (p+w):=by ext <;> simp [z,R,pairedRadialPoint]
  have RO:R=O[𝓝 (0:E)](fun w=>w):=by
    apply isBigO_of_le' (c:=max ‖A‖ ‖B‖)
    intro w
    change max ‖(R w).1‖ ‖(R w).2‖≤max ‖A‖ ‖B‖*‖w‖
    refine max_le ?_ ?_
    · have H:=abs_norm_sub_norm_le (A (p+w)) (A p)
      rw [map_add,add_sub_cancel_left] at H
      change |‖A (p+w)‖-‖A p‖|≤max ‖A‖ ‖B‖*‖w‖
      rw [map_add]
      exact (H.trans (A.le_opNorm w)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have H:=abs_norm_sub_norm_le (B (p+w)) (B p)
      rw [map_add,add_sub_cancel_left] at H
      change |‖B (p+w)‖-‖B p‖|≤max ‖A‖ ‖B‖*‖w‖
      rw [map_add]
      exact (H.trans (B.le_opNorm w)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have H:=hasFDerivAt_iff_isLittleO_nhds_zero.mp ((fs.differentiable (by simp) z).hasFDerivAt)
  have J:=(H.comp_tendsto Rt).trans_isBigO RO
  have E1:=radial_increment_littleO A p (g z)
  have E2:=radial_increment_littleO B p (h z)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply (J.add (E1.add E2)).congr_left
  intro w
  change (f (z+R w)-f z-fderiv ℝ f z (R w))+(_+_)=_
  rw [fderiv_plane_decomp z (R w),hg z,hh z,Rpos w]
  simp [pairedRadialLift,pairedRadialDerivative,z,pairedRadialPoint,R]
  ring

/-- Genuine global smoothness of the double radial lift of a
doubly even smooth scalar. -/
theorem pairedRadialLift_smooth (A:E→L[ℝ]X)(B:E→L[ℝ]Y){f:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(he:DoublyEven f):ContDiff ℝ ∞ (pairedRadialLift A B f):=by
  have H:∀n:ℕ,∀{f:OrbitPlane→ℝ},ContDiff ℝ ∞ f→DoublyEven f→
      ContDiff ℝ n (pairedRadialLift A B f):=by
    intro n
    induction n with
    | zero =>
      intro f F _
      exact contDiff_zero.mpr (F.continuous.comp (pairedRadialPoint_continuous A B))
    | succ n ih =>
      intro f F H
      obtain ⟨g,gs,ge,gfac⟩:=doublyEven_quotientX F H
      obtain ⟨h,hs,he,hfac⟩:=doublyEven_quotientY F H
      have DS:∀p,HasFDerivAt (pairedRadialLift A B f) (pairedRadialDerivative A B g h p) p:=
        pairedRadialLift_hasFDerivAt A B F gfac hfac
      have E':fderiv ℝ (pairedRadialLift A B f)=pairedRadialDerivative A B g h:=
        funext fun p=>(DS p).fderiv
      have G:ContDiff ℝ n (pairedRadialLift A B g):=ih gs ge
      have K:ContDiff ℝ n (pairedRadialLift A B h):=ih hs he
      have A':ContDiff ℝ n (fun p:E=>innerSL ℝ (A p)):=
        (innerSL ℝ (E:=X)).contDiff.comp A.contDiff
      have B':ContDiff ℝ n (fun p:E=>innerSL ℝ (B p)):=
        (innerSL ℝ (E:=Y)).contDiff.comp B.contDiff
      have D:ContDiff ℝ n (pairedRadialDerivative A B g h):=
        (G.smul (A'.clm_comp contDiff_const)).add (K.smul (B'.clm_comp contDiff_const))
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      exact ⟨fun p=>(DS p).differentiableAt,by simp,E'.symm ▸ D⟩
  exact contDiff_infty.2 fun n=>H n fs he

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
