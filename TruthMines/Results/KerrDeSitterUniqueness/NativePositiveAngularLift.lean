/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalAngularEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFourthTwistSourceClosure
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRetainedDiskScaling
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenGradientScale
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialDriftAlgebra
import Mathlib.Tactic

/-! Exact first-jet and source scaling of the positive angular system.
The horizon is a genuine two-dimensional radial lift, not a singular
coefficient evaluated at radius zero. Its equation extends by continuity
only on a box where the actual divided density is positive. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def angularEuclideanDot {n:ℕ}(f g:Euclidean n→ℝ)(z:Euclidean n):ℝ :=
  ∑ k:Fin n,partialDeriv k f z*partialDeriv k g z

def AngularEuclideanSystem {n:ℕ}(q w ψ Q Tk V:Euclidean n→ℝ)(η:ℝ)(z:Euclidean n):Prop :=
  0<q z ∧
  Δ w z=-angularEuclideanDot q w z/q z-Q z/2-2*Tk z ∧
  Δ ψ z=-angularEuclideanDot q ψ z/q z+4*angularEuclideanDot w ψ z ∧
  4*(V z)^4*Tk z=η^2*angularEuclideanDot ψ ψ z

private theorem plane_angularDot {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (gs:ContDiff ℝ ∞ g)(z:E₂):
    angularEuclideanDot (f∘euclideanPlane) (g∘euclideanPlane) z=
      conformalDot 1 f g (euclideanPlane z):=by
  simp only [angularEuclideanDot,Fin.sum_univ_two,plane_partial (fs.differentiable (by simp) _),
    plane_partial (gs.differentiable (by simp) _),flatDot1]

private theorem plane_angularLap {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(z:E₂):
    Δ (f∘euclideanPlane) z=flatRadialLaplacian false false f (euclideanPlane z):=by
  have H:ContDiffOn ℝ ∞ (f∘euclideanPlane) univ:=(fs.comp euclideanPlane.contDiff).contDiffOn
  have E:(f∘euclideanPlane)∘microscopicEuclidean=f:=by
    funext x; simp [Function.comp_def,microscopicEuclidean_plane]
  have L:=retainedPacked_laplacianOn isOpen_univ H (p:=euclideanPlane z) (mem_univ _)
  rw [E,microscopicEuclidean_leftInv] at L
  simpa [flatRadialLaplacian,flatRadialCoefficientX,flatRadialCoefficientY] using L.symm

/-- Native positive interior patch, without a radial coordinate. -/
theorem unitPhysical_angular_system2 (S:Space)(T:GlobalTwist S)
    (c:ℝ){d r:ℝ}(Yc:ℝ){η:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi)(hη:0<η)
    {z:E₂}(hp:unitPhysicalChart S false false false false c d (euclideanPlane z)∈Exterior)
    (hy:|(euclideanPlane z).2|<r):
    let A:=unitPhysicalChart S false false false false c d
    let q:=unitPhysicalQ S false false false false c d
    let w:=unitPhysicalAngularLog S false false c d r
    let ψ:=unitPhysicalAngularTwist S T false false c d Yc η
    let Q:=fun p=>2*S.Λ*Real.exp (2*S.a (A p))
    let Tk:=twistEnergy S T∘A
    let V:=S.V∘A
    AngularEuclideanSystem (q∘euclideanPlane) (w∘euclideanPlane) (ψ∘euclideanPlane)
      (Q∘euclideanPlane) (Tk∘euclideanPlane) (V∘euclideanPlane) η z:=by
  dsimp only
  have qs:=unitPhysicalQ_smooth S false false false false c d
  have ws:=unitPhysicalAngularLog_smooth S false false c hr hd hd'
  have ψs:=unitPhysicalAngularTwist_smooth S T false false c d Yc η
  unfold AngularEuclideanSystem
  rw [plane_angularLap ws,plane_angularLap ψs,plane_angularDot qs ws,
    plane_angularDot qs ψs,plane_angularDot ws ψs,plane_angularDot ψs ψs]
  exact ⟨unitPhysicalQ_pos S false false false false c d hp (by simp) (by simp),
    unitPhysical_angular_equations S T false false c Yc hr hd hd' hη hp (by simp) hy⟩

private theorem lift3_angularDot {f g:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(fe:∀x y,f (-x,y)=f (x,y))
    (gs:ContDiff ℝ ∞ g)(ge:∀x y,g (-x,y)=g (x,y))(z:E₃):
    angularEuclideanDot (lift3 f) (lift3 g) z=conformalDot 1 f g (radialPoint z):=by
  rw [angularEuclideanDot,lift3_gradientDot_regular fs fe gs ge,flatDot1]

private theorem flat_angularDot_continuous {f g:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g):Continuous (conformalDot 1 f g):=by
  simp only [show conformalDot 1 f g=fun p=>orbD 0 f p*orbD 0 g p+
    orbD 1 f p*orbD 1 g p from funext (flatDot1 f g)]
  exact ((orbD_smooth fs 0).continuous.mul (orbD_smooth gs 0).continuous).add
    ((orbD_smooth fs 1).continuous.mul (orbD_smooth gs 1).continuous)

/-- The genuine unweighted three-dimensional system on a closed
meridional box. The positive-radius equation determines its axis values. -/
theorem angular_system_lift3 {q w ψ Q Tk V:OrbitPlane→ℝ}{η X r:ℝ}
    (hX:0<X)(hr:0<r)
    (qs:ContDiff ℝ ∞ q)(qe:∀x y,q (-x,y)=q (x,y))
    (ws:ContDiff ℝ ∞ w)(we:∀x y,w (-x,y)=w (x,y))
    (ψs:ContDiff ℝ ∞ ψ)(ψe:∀x y,ψ (-x,y)=ψ (x,y))
    (Qc:Continuous Q)(Tc:Continuous Tk)(Vc:Continuous V)
    (hq:∀p∈Icc (0:ℝ) X×ˢIcc (-r) r,0<q p)
    (hEq:∀p∈Ioo (0:ℝ) X×ˢIoo (-r) r,
      flatRadialLaplacian true false w p=-conformalDot 1 q w p/q p-Q p/2-2*Tk p ∧
      flatRadialLaplacian true false ψ p=-conformalDot 1 q ψ p/q p+4*conformalDot 1 w ψ p ∧
      4*(V p)^4*Tk p=η^2*conformalDot 1 ψ ψ p):
    ∀z:E₃,(radialPoint z).1≤X→(radialPoint z).2∈Icc (-r) r→
      AngularEuclideanSystem (lift3 q) (lift3 w) (lift3 ψ) (lift3 Q) (lift3 Tk) (lift3 V) η z:=by
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient ws we
  obtain ⟨h,hs,he,hh⟩:=even_normal_derivative_quotient ψs ψe
  let K:=Icc (0:ℝ) X×ˢIcc (-r) r
  let D(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=conformalDot 1 q f p/q p
  have Dc {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f):ContinuousOn (D f) K:=
    (flat_angularDot_continuous qs fs).continuousOn.div qs.continuous.continuousOn
      (fun p hp=>(hq p hp).ne')
  have W:EqOn (regularLift3Trace w g) (fun p=>-D w p-Q p/2-2*Tk p) K:=by
    apply continuous_twist_rect_eq hX (show -r<r by linarith)
      (regularLift3Trace_continuous ws gs)
      (((Dc ws).neg.sub (Qc.div_const _).continuousOn).sub
        (continuous_const.mul Tc).continuousOn)
    intro p hp
    have H:=(hEq p hp).1
    rw [regularLift3Trace_eq gs hg hp.1.1] at H
    change regularLift3Trace w g p= -D w p-Q p/2-2*Tk p
    simpa [D,neg_div] using H
  have Ψ:EqOn (regularLift3Trace ψ h) (fun p=>-D ψ p+4*conformalDot 1 w ψ p) K:=by
    apply continuous_twist_rect_eq hX (show -r<r by linarith)
      (regularLift3Trace_continuous ψs hs)
      ((Dc ψs).neg.add (continuous_const.mul (flat_angularDot_continuous ws ψs)).continuousOn)
    intro p hp
    have H:=(hEq p hp).2.1
    rw [regularLift3Trace_eq hs hh hp.1.1] at H
    change regularLift3Trace ψ h p= -D ψ p+4*conformalDot 1 w ψ p
    simpa [D,neg_div] using H
  have En:EqOn (fun p=>4*(V p)^4*Tk p) (fun p=>η^2*conformalDot 1 ψ ψ p) K:=
    continuous_twist_rect_eq hX (show -r<r by linarith)
      ((continuous_const.mul (Vc.pow 4)).mul Tc)
      (continuous_const.mul (flat_angularDot_continuous ψs ψs)).continuousOn
      (fun p hp=>(hEq p hp).2.2)
  intro z hz hy
  have H:radialPoint z∈K:=⟨⟨norm_nonneg _,hz⟩,hy⟩
  unfold AngularEuclideanSystem
  rw [lift3_laplacian_regular ws we gs ge hg,lift3_laplacian_regular ψs ψe hs he hh,
    lift3_angularDot qs qe ws we,lift3_angularDot qs qe ψs ψe,
    lift3_angularDot ws we ψs ψe,lift3_angularDot ψs ψe ψs ψe]
  refine ⟨hq _ H,?_,?_,En H⟩
  · simpa [lift3,D,neg_div] using W H
  · simpa [lift3,D,neg_div] using Ψ H

/-- Actual positive angular patch at either horizon, including its
radial axis. Division by the density is performed only where positive. -/
theorem unitPhysical_angular_system3 (S:Space)(T:GlobalTwist S)(right:Bool)
    {d r X:ℝ}(Yc:ℝ){η:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi)
    (hη:0<η)(hX:0<X)(hXm:X<S.μ*Real.pi):
    let A:=unitPhysicalChart S true false right false 0 d
    let q:=unitPhysicalQ S true false right false 0 d
    let w:=unitPhysicalAngularLog S true right 0 d r
    let ψ:=unitPhysicalAngularTwist S T true right 0 d Yc η
    let Q:=fun p=>2*S.Λ*Real.exp (2*S.a (A p))
    let Tk:=twistEnergy S T∘A
    let V:=S.V∘A
    ∀z:E₃,(radialPoint z).1≤X→(radialPoint z).2∈Icc (-r) r→
      AngularEuclideanSystem (lift3 q) (lift3 w) (lift3 ψ)
        (lift3 Q) (lift3 Tk) (lift3 V) η z:=by
  let A:=unitPhysicalChart S true false right false 0 d
  let q:=unitPhysicalQ S true false right false 0 d
  let w:=unitPhysicalAngularLog S true right 0 d r
  let ψ:=unitPhysicalAngularTwist S T true right 0 d Yc η
  let Q:=fun p=>2*S.Λ*Real.exp (2*S.a (A p))
  let Tk:=twistEnergy S T∘A
  let V:=S.V∘A
  have hA(p:OrbitPlane):A p=horizonOrbit S right (p.1,d+p.2):=by
    unfold A;rw [unitPhysicalChart_coords];rfl
  have hqE(p:OrbitPlane):q p=horizonDensityProfile S right (p.1,d+p.2):=
    unitPhysicalQ_horizon S right false 0 d p
  have As:=unitPhysicalChart_smooth S true false right false 0 d
  have qs:=unitPhysicalQ_smooth S true false right false 0 d
  have qe(x y:ℝ):q (-x,y)=q (x,y):=by rw [hqE,hqE]; exact horizonDensityProfile_even S right x (d+y)
  have ws:=unitPhysicalAngularLog_smooth S true right 0 hr hd hd'
  have we:=unitPhysicalAngularLog_even S right 0 d r
  have ψs:=unitPhysicalAngularTwist_smooth S T true right 0 d Yc η
  have ψe:=unitPhysicalAngularTwist_even S T right 0 d Yc η
  have Qc:Continuous Q:=continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (S.a_smooth.continuous.comp As.continuous)))
  have Tc:Continuous Tk:=twistComposition_continuous S T As.continuous
  have Vc:Continuous V:=(V_smooth S).continuous.comp As.continuous
  apply angular_system_lift3 hX hr qs qe ws we ψs ψe Qc Tc Vc
  · intro p hp
    change 0<q p
    rw [hqE]
    exact horizonDensityProfile_pos S right ⟨hp.1.1,hp.1.2.trans_lt hXm⟩
      ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  · intro p hp
    have hPhys:A p∈Exterior:=by
      rw [hA]
      exact horizonOrbit_exterior S right ⟨hp.1.1,hp.1.2.trans hXm⟩
        ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    exact unitPhysical_angular_equations S T true right 0 Yc hr hd hd' hη
      hPhys (fun _=>hp.1.1) (abs_lt.mpr hp.2)

/-- The actual Euclidean scalings have the requisite quadratic factor,
regardless of the dimension or the original patch radius. -/
theorem angularEuclideanDot_scale {n:ℕ}{f g:Euclidean n→ℝ}
    (fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(r:ℝ)(z:Euclidean n):
    angularEuclideanDot (fun x=>f (r•x)) (fun x=>g (r•x)) z =
      r^2*angularEuclideanDot f g (r•z):=by
  have P(h:Euclidean n→ℝ)(hs:ContDiff ℝ ∞ h)(i:Fin n):
      partialDeriv i (fun x=>h (r•x)) z=r*partialDeriv i h (r•z):=by
    have H:HasFDerivAt (fun x:Euclidean n=>r•x) (r•ContinuousLinearMap.id ℝ (Euclidean n)) z:=
      (r•ContinuousLinearMap.id ℝ (Euclidean n)).hasFDerivAt
    unfold partialDeriv
    change (fderiv ℝ (h∘fun x:Euclidean n=>r•x) z) (stdBasis i)=_
    rw [((hs.differentiable (by simp) (r•z)).hasFDerivAt.comp z H).fderiv,
      ContinuousLinearMap.comp_apply]
    simp [smul_eq_mul]
  simp only [angularEuclideanDot,P f fs,P g gs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem angularEuclideanSystem_scale {n:ℕ}{q w ψ Q Tk V:Euclidean n→ℝ}
    (qs:ContDiff ℝ ∞ q)(ws:ContDiff ℝ ∞ w)(ψs:ContDiff ℝ ∞ ψ)
    {η r:ℝ}{z:Euclidean n}(H:AngularEuclideanSystem q w ψ Q Tk V η (r•z)):
    AngularEuclideanSystem (fun x=>q (r•x)) (fun x=>w (r•x)) (fun x=>ψ (r•x))
      (fun x=>r^2*Q (r•x)) (fun x=>r^2*Tk (r•x)) (fun x=>V (r•x)) η z:=by
  have L(f:Euclidean n→ℝ)(fs:ContDiff ℝ ∞ f):
      Δ (fun x=>f (r•x)) z=r^2*Δ f (r•z):=by
    have E:scaledAt (0:Euclidean n) r f=fun x=>f (r•x):=by funext x; simp [scaledAt]
    rw [←E]
    simpa only [add_zero] using euclidean_scaled_laplacian f fs (0:Euclidean n) r z
  obtain ⟨Hq,Hw,Hp,HT⟩:=H
  unfold AngularEuclideanSystem
  rw [L w ws,L ψ ψs,angularEuclideanDot_scale qs ws,angularEuclideanDot_scale qs ψs,
    angularEuclideanDot_scale ws ψs,angularEuclideanDot_scale ψs ψs,Hw,Hp]
  refine ⟨Hq,?_,?_,?_⟩
  · ring
  · ring
  · linear_combination r^2*HT

theorem AngularEuclideanSystem.energy_le {n:ℕ}{q w ψ Q Tk V:Euclidean n→ℝ}
    {η m:ℝ}{z:Euclidean n}(H:AngularEuclideanSystem q w ψ Q Tk V η z)
    (hm:0<m)(hη:0<η)(hV:m*Real.sqrt η≤V z):
    Tk z≤(4*m^4)⁻¹*angularEuclideanDot ψ ψ z:=by
  have hV0:0<V z:=lt_of_lt_of_le (mul_pos hm (Real.sqrt_pos.2 hη)) hV
  have hP:0≤angularEuclideanDot ψ ψ z:=by
    unfold angularEuclideanDot
    exact Finset.sum_nonneg (fun k _=>mul_self_nonneg _)
  have hpow:m^4*η^2≤(V z)^4:=by
    have h:=pow_le_pow_left₀ (mul_nonneg hm.le (Real.sqrt_nonneg _)) hV 4
    rw [mul_pow,show (Real.sqrt η)^4=η^2 by
      rw [show (Real.sqrt η)^4=((Real.sqrt η)^2)^2 by ring,Real.sq_sqrt hη.le]] at h
    exact h
  have hT:0≤Tk z:=by
    have H':0≤4*(V z)^4*Tk z:=H.2.2.2 ▸ mul_nonneg (sq_nonneg η) hP
    exact nonneg_of_mul_nonneg_right H' (by positivity : 0<4*(V z)^4)
  have h:=mul_le_mul_of_nonneg_right hpow hT
  have hh:4*m^4*Tk z*η^2≤angularEuclideanDot ψ ψ z*η^2:=by
    calc
      _=4*((m^4*η^2)*Tk z):=by ring
      _≤4*((V z)^4*Tk z):=mul_le_mul_of_nonneg_left h (by norm_num)
      _=angularEuclideanDot ψ ψ z*η^2:=by
        linear_combination H.2.2.2
  have h1:4*m^4*Tk z≤angularEuclideanDot ψ ψ z:=
    le_of_mul_le_mul_right hh (sq_pos_of_pos hη)
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ (by positivity : 0<4*m^4)).2
  linarith only [h1,show Tk z*(4*m^4)=4*m^4*Tk z by ring]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
