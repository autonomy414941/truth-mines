/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualInteriorAxialHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowHigherSourceAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSmoothTwistEnergyLifts
import all TruthMines.Results.KerrDeSitterUniqueness.NativePositiveAngularLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualInteriorAxialHolder
import Mathlib.Tactic

/-! Literal density and kinetic source matching in the two
charts without a polar axis. The centered density is normalized
at its actual positive center, the twist is raw Y, and the
original local logarithm cutoff is unchanged. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem horizonTranslatedDensity_even (S:Space)(right:Bool)(d x y:ℝ):
    horizonTranslatedDensity S right d (-x,y)=horizonTranslatedDensity S right d (x,y):=
  horizonDensityProfile_even S right x (d+y)

private theorem horizonTranslatedDensity_pos (S:Space)(right:Bool){d:ℝ}{p:OrbitPlane}
    (hx:|p.1|<S.μ*Real.pi)(hy:d+p.2∈Ioo (0:ℝ) Real.pi):
    0<horizonTranslatedDensity S right d p:=by
  have H:0<horizonDensityProfile S right (|p.1|,d+p.2):=
    horizonDensityProfile_pos S right ⟨abs_nonneg _,hx⟩ hy
  rcases le_total 0 p.1 with h|h
  · simpa only [abs_of_nonneg h,horizonTranslatedDensity] using H
  · rw [abs_of_nonpos h,horizonDensityProfile_even] at H
    exact H

/-- Literal normalized divided density, including the full
four-dimensional radial axis. -/
theorem horizonWindow_density_source (S:Space)(T:GlobalTwist S)(right:Bool){d:ℝ}
    (hd:0<d)(hd':d<Real.pi):
    let q:=horizonTranslatedDensity S right d∘euclideanPlane
    let qN:=densityNormalizedAt q 0
    let Q:=fun z:E₂=>2*S.Λ*Real.exp (2*S.a (horizonTranslatedOrbit S right d (euclideanPlane z)))
    ContDiff ℝ ∞ qN∧qN 0=1∧
    (∀x y:ℝ,qN (microscopicEuclidean (-x,y))=qN (microscopicEuclidean (x,y)))∧
    (∀z:E₂,|z 0|<S.μ*Real.pi→d+z 1∈Ioo (0:ℝ) Real.pi→0<qN z)∧
    (∀z:E₄,(radialPoint4 z).1<S.μ*Real.pi→d+(radialPoint4 z).2∈Ioo (0:ℝ) Real.pi→
      0<lift4 (qN∘microscopicEuclidean) z∧
      Δ (lift4 (qN∘microscopicEuclidean)) z=
        -lift4 (Q∘microscopicEuclidean) z*lift4 (qN∘microscopicEuclidean) z):=by
  let q:=horizonTranslatedDensity S right d∘euclideanPlane
  let qN:=densityNormalizedAt q 0
  let Q:=fun z:E₂=>2*S.Λ*Real.exp (2*S.a (horizonTranslatedOrbit S right d (euclideanPlane z)))
  have qs:ContDiff ℝ ∞ q:=(horizonTranslatedDensity_smooth S right d).comp euclideanPlane.contDiff
  have hq0:0<q 0:=by
    change 0<horizonTranslatedDensity S right d (0,0)
    apply horizonTranslatedDensity_pos S right
    · simpa using mul_pos S.μ_pos Real.pi_pos
    · simpa using (show d∈Ioo (0:ℝ) Real.pi from ⟨hd,hd'⟩)
  have qNs:ContDiff ℝ ∞ qN:=qs.div_const _
  have hpos(z:E₂)(hx:|z 0|<S.μ*Real.pi)(hy:d+z 1∈Ioo (0:ℝ) Real.pi):0<qN z:=
    div_pos (horizonTranslatedDensity_pos S right hx hy) hq0
  refine ⟨qNs,div_self hq0.ne',?_,hpos,?_⟩
  · intro x y
    change q (microscopicEuclidean (-x,y))/q 0=q (microscopicEuclidean (x,y))/q 0
    simp only [q,Function.comp_apply,microscopicEuclidean_plane,horizonTranslatedDensity_even]
  let c:=nativeOpenHorizonCenter4 d
  have hshift(z:E₄):radialPoint4 (z+c)=((radialPoint4 z).1,d+(radialPoint4 z).2):=by
    unfold radialPoint4
    rw [map_add,nativeOpenHorizonCenter4_radial,add_zero]
    change (‖radialProj4 z‖,z 3+d)=(‖radialProj4 z‖,d+z 3)
    rw [add_comm (z 3)]
  let F:=fun z:E₄=>horizonDensityLift4 S right (z+c)
  have Fs:ContDiff ℝ ∞ F:=(horizonDensityLift4_smooth S right).comp (contDiff_id.add contDiff_const)
  have E:lift4 (qN∘microscopicEuclidean)=(q 0)⁻¹•F:=by
    funext z
    change q (microscopicEuclidean (radialPoint4 z))/q 0=(q 0)⁻¹*F z
    simp only [q,Function.comp_apply,microscopicEuclidean_plane]
    unfold F horizonDensityLift4 lift4
    rw [hshift]
    simp [horizonTranslatedDensity,div_eq_mul_inv,mul_comm]
  intro z hx hy
  have hz:z+c∈horizonDensityDomain4 S:=by
    change ‖radialProj4 (z+c)‖<S.μ*Real.pi∧(z+c) 3∈Ioo (0:ℝ) Real.pi
    rw [map_add,nativeOpenHorizonCenter4_radial,add_zero]
    exact ⟨hx,by simpa [c, PiLp.add_apply,nativeOpenHorizonCenter4,radialPoint4,add_comm] using hy⟩
  have hp:0<qN (microscopicEuclidean (radialPoint4 z)):=hpos _
    (by rw [show |(microscopicEuclidean (radialPoint4 z)) 0|=‖radialProj4 z‖ from abs_of_nonneg (norm_nonneg _)];exact hx)
    hy
  refine ⟨hp,?_⟩
  rw [E,InnerProductSpace.laplacian_smul _ (Fs.contDiffAt.of_le (by simp))]
  unfold F
  rw [euclidean_laplacian_translate,horizonDensityLift4_equation S T right hz]
  have hQ:lift4 (Q∘microscopicEuclidean) z=horizonDensityPotential4 S right (z+c):=by
    change 2*S.Λ*Real.exp (2*S.a (horizonTranslatedOrbit S right d
      (euclideanPlane (microscopicEuclidean (radialPoint4 z)))))=
      horizonDensityPotential S right (radialPoint4 (z+c))
    rw [microscopicEuclidean_plane,hshift]
    rfl
  rw [hQ]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- Actual normalized density equation in the ordinary physical
interior (no radial coefficient). -/
theorem interiorWindow_density_source (S:Space)(T:GlobalTwist S)(c:E₂)
    (hc:interiorAxialChart S c 0∈Exterior):
    let q:=interiorAxialDensity S c
    let qN:=densityNormalizedAt q 0
    let Q:=fun z:E₂=>2*S.Λ*Real.exp (2*S.a (interiorAxialChart S c z))
    ContDiff ℝ ∞ qN∧qN 0=1∧
    (∀z:E₂,interiorAxialChart S c z∈Exterior→0<qN z)∧
    ∀z:E₂,Δ qN z=-Q z*qN z:=by
  let q:=interiorAxialDensity S c
  let qN:=densityNormalizedAt q 0
  let Q:=fun z:E₂=>2*S.Λ*Real.exp (2*S.a (interiorAxialChart S c z))
  have qs:ContDiff ℝ ∞ q:=(nativeOpenAxisNormalDensity_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have hpos(z:E₂)(hz:interiorAxialChart S c z∈Exterior):0<q z:=
    mul_pos (U_pos S hz) (V_pos S hz)
  have hq0:=hpos 0 hc
  refine ⟨qs.div_const _,div_self hq0.ne',fun z hz=>div_pos (hpos z hz) hq0,?_⟩
  intro z
  have E:qN=(q 0)⁻¹•q:=by funext x;change q x/q 0=(q 0)⁻¹*q x;ring
  change Δ qN z=-Q z*qN z
  rw [E,InnerProductSpace.laplacian_smul _ (qs.contDiffAt.of_le (by simp))]
  change (q 0)⁻¹*Δ (fun w=>nativeOpenAxisNormalDensity S true 0 (w+c)) z=_
  rw [euclidean_laplacian_translate,nativeOpenAxisNormalDensity_equation S T true 0]
  change _= -(nativeOpenAxisNormalPotential S true 0 (z+c))*((q 0)⁻¹*q z)
  ring_nf
  rfl

private theorem horizonWindow_chart_eq (S:Space)(right:Bool)(d:ℝ):
    unitPhysicalChart S true false right false 0 d=horizonTranslatedOrbit S right d:=by
  funext p
  rw [unitPhysicalChart_coords]
  rfl

/-- Raw actual horizon angular system, not a divided fourth twist.
The exact original radial equation already closes on the axis. -/
theorem horizonWindow_raw_angular_system (S:Space)(T:GlobalTwist S)(right:Bool)
    {d r X:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi)(hX:0<X)(hXm:X<S.μ*Real.pi):
    let A:=horizonTranslatedOrbit S right d
    let q:=horizonTranslatedDensity S right d
    let v:=horizonTranslatedVLog S right d r
    let Y:=T.Y∘A
    let Q:=fun p=>2*S.Λ*Real.exp (2*S.a (A p))
    let Tk:=twistEnergy S T∘A
    let V:=S.V∘A
    ∀z:E₃,(radialPoint z).1≤X→(radialPoint z).2∈Icc (-r) r→
      AngularEuclideanSystem (lift3 q) (lift3 v) (lift3 Y) (lift3 Q) (lift3 Tk) (lift3 V) 1 z:=by
  have hA:=horizonWindow_chart_eq S right d
  have hq:unitPhysicalQ S true false right false 0 d=horizonTranslatedDensity S right d:=
    funext (unitPhysicalQ_horizon S right false 0 d)
  have hv:unitPhysicalAngularLog S true right 0 d r=horizonTranslatedVLog S right d r:=by
    funext p
    simp only [unitPhysicalAngularLog,horizonTranslatedVLog,hA]
  have hY:unitPhysicalAngularTwist S T true right 0 d 0 1=T.Y∘horizonTranslatedOrbit S right d:=by
    funext p
    simp [unitPhysicalAngularTwist,hA]
  have H:=unitPhysical_angular_system3 S T right (d:=d) (r:=r) (X:=X) 0
    (η:=1) hr hd hd' (by norm_num) hX hXm
  dsimp only at H
  rw [hq,hv,hY,hA] at H
  exact H

private theorem interiorSwapPull_angularDot {f g:E₂→ℝ}
    (fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(p:OrbitPlane):
    conformalDot 1 (interiorSwapPull f) (interiorSwapPull g) p=
      angularEuclideanDot f g (microscopicEuclidean (p.2,p.1)):=by
  rw [flatDot1,interiorSwapPull_partial fs 0,interiorSwapPull_partial fs 1,
    interiorSwapPull_partial gs 0,interiorSwapPull_partial gs 1,
    angularEuclideanDot,Fin.sum_univ_two]
  simp
  ring

private theorem interiorWindow_chart_eq (S:Space)(c:E₂)(p:OrbitPlane):
    unitPhysicalChart S false false false false (c 1) (c 0) p=
      interiorAxialChart S c (microscopicEuclidean (p.2,p.1)):=by
  rw [unitPhysicalChart_coords,interiorAxialChart,nativeOpenAxisNormalChart_coords]
  simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,PiLp.add_apply]
  change ((c 1+p.1)/S.μ,c 0+p.2)=((p.1+c 1)/S.μ,p.2+c 0)
  rw [add_comm (c 1),add_comm (c 0)]

/-- Raw actual interior angular system in the same normal-first
coordinates as the H1 and H2 fields. -/
theorem interiorWindow_raw_angular_system (S:Space)(T:GlobalTwist S)(c:E₂)
    {r:ℝ}(hr:0<r)(hd:2*r<c 0)(hd':c 0+2*r<Real.pi)
    {z:E₂}(hz:|z 0|<r)(hphys:interiorAxialChart S c z∈Exterior):
    let A:=interiorAxialChart S c
    let q:=interiorAxialDensity S c
    let v:=interiorAxialVLog S c r
    let Y:=T.Y∘A
    let Q:=fun w=>2*S.Λ*Real.exp (2*S.a (A w))
    let Tk:=twistEnergy S T∘A
    let V:=S.V∘A
    AngularEuclideanSystem q v Y Q Tk V 1 z:=by
  let A:=interiorAxialChart S c
  let q:=interiorAxialDensity S c
  let v:=interiorAxialVLog S c r
  let Y:=T.Y∘A
  let p:OrbitPlane:=(z 1,z 0)
  have hp:microscopicEuclidean (p.2,p.1)=z:=microscopicEuclidean_leftInv z
  have As:ContDiff ℝ ∞ A:=(nativeOpenAxisNormalChart_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have qs:ContDiff ℝ ∞ q:=(nativeOpenAxisNormalDensity_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have vs:=interiorAxialVLog_smooth S c hr hd hd'
  have Ys:=T.smooth.comp As
  have hA(w:OrbitPlane):unitPhysicalChart S false false false false (c 1) (c 0) w=A (microscopicEuclidean (w.2,w.1)):=
    interiorWindow_chart_eq S c w
  have hqo:unitPhysicalQ S false false false false (c 1) (c 0)=interiorSwapPull q:=by
    funext w
    change _=S.U (A (microscopicEuclidean (w.2,w.1)))*S.V (A (microscopicEuclidean (w.2,w.1)))
    rw [←hA w]
    rfl
  have hvo:unitPhysicalAngularLog S false false (c 1) (c 0) r=interiorSwapPull v:=by
    funext w
    unfold unitPhysicalAngularLog interiorSwapPull
    rw [hA]
    rfl
  have hYo:unitPhysicalAngularTwist S T false false (c 1) (c 0) 0 1=interiorSwapPull Y:=by
    funext w
    simp [unitPhysicalAngularTwist,hA,interiorSwapPull,Y]
  have hphys':unitPhysicalChart S false false false false (c 1) (c 0) p∈Exterior:=by
    rw [hA p,hp];exact hphys
  have H:=unitPhysical_angular_equations S T false false (c 1) 0 hr hd hd'
    (η:=1) (by norm_num) hphys' (by simp) hz
  dsimp only at H
  rw [hqo,hvo,hYo,interiorSwapPull_lap vs,interiorSwapPull_lap Ys,
    interiorSwapPull_angularDot qs vs,interiorSwapPull_angularDot qs Ys,
    interiorSwapPull_angularDot vs Ys,interiorSwapPull_angularDot Ys Ys,hA p,hp] at H
  change AngularEuclideanSystem q v Y (fun w=>2*S.Λ*Real.exp (2*S.a (A w))) (twistEnergy S T∘A) (S.V∘A) 1 z
  have Eq:interiorSwapPull q p=q z:=by rw [interiorSwapPull,hp]
  rw [Eq] at H
  exact ⟨mul_pos (U_pos S hphys) (V_pos S hphys),H⟩

private theorem even_flatDot {f g:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)
    (fe:∀x y,f (-x,y)=f (x,y))(ge:∀x y,g (-x,y)=g (x,y))(x y:ℝ):
    conformalDot 1 f g (-x,y)=conformalDot 1 f g (x,y):=by
  obtain ⟨a,as0,ae,ha⟩:=even_normal_derivative_quotient fs fe
  obtain ⟨b,bs0,be,hb⟩:=even_normal_derivative_quotient gs ge
  rw [flatDot1,flatDot1,ha,ha,hb,hb,ae,be,even_angular_derivative fs fe,even_angular_derivative gs ge]
  ring

/-- The physical kinetic source is the literal raw-Y source on
the whole signed horizon patch, including the radial axis. -/
theorem horizonWindow_kinetic_source (S:Space)(T:GlobalTwist S)(right:Bool)
    {d r X:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi)(hX:0<X)(hXm:X<S.μ*Real.pi):
    let A:=horizonTranslatedOrbit S right d
    let v:=horizonTranslatedVLog S right d r∘euclideanPlane
    let Y:=T.Y∘A∘euclideanPlane
    let Tk:=twistEnergy S T∘A∘euclideanPlane
    ∀z:E₂,|z 0|≤X→|z 1|≤r→Tk z=unitWindowKineticSource false 0 v Y z:=by
  let A:=horizonTranslatedOrbit S right d
  let v:=horizonTranslatedVLog S right d r
  let Y:=T.Y∘A
  let Tk:=twistEnergy S T∘A
  have Ys:=T.smooth.comp (horizonTranslatedOrbit_smooth S right d)
  have Ye:∀x y,Y (-x,y)=Y (x,y):=fun x y=>horizonTwist_even S T right x (d+y)
  have Te:=horizonPhysicalTwistEnergy_even S T right d
  have ve:=horizonTranslatedVLog_even S right d r
  change ∀z:E₂,|z 0|≤X→|z 1|≤r→(Tk∘euclideanPlane) z=
    unitWindowKineticSource false 0 (v∘euclideanPlane) (Y∘euclideanPlane) z
  intro z hx hy
  let w:=staticRegularSection3 z
  have hw:radialPoint w=(|z 0|,z 1):=staticRegularSection3_radialPoint z
  have H:=horizonWindow_raw_angular_system S T right hr hd hd' hX hXm w
    (by rw [hw];exact hx) (by rw [hw];exact abs_le.mp hy)
  have HT:=H.2.2.2
  change 4*(S.V (A (radialPoint w)))^4*Tk (radialPoint w)=1^2*angularEuclideanDot (lift3 Y) (lift3 Y) w at HT
  rw [lift3_angularDot Ys Ye Ys Ye,hw] at HT
  have hAbs:∀f:OrbitPlane→ℝ,(∀x y,f (-x,y)=f (x,y))→
      f (|z 0|,z 1)=f (z 0,z 1):=by
    intro f hf
    rcases le_total 0 (z 0) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,hf]
  have hdot:conformalDot 1 Y Y (|z 0|,z 1)=conformalDot 1 Y Y (z 0,z 1):=
    hAbs (conformalDot 1 Y Y) (even_flatDot Ys Ys Ye Ye)
  have hV:0<S.V (A (|z 0|,z 1)):=mul_pos
    (Real.sin_pos_of_pos_of_lt_pi (by change 0<d+z 1;linarith [(abs_le.mp hy).1])
      (by change d+z 1<Real.pi;linarith [(abs_le.mp hy).2])) (vProfile_pos S _)
  have hvEq:v (|z 0|,z 1)=Real.log (S.V (A (|z 0|,z 1))):=by
    unfold v horizonTranslatedVLog TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    rw [horizonPositiveSine_eq hr hy]
    rfl
  have hExp:Real.exp (-4*v (z 0,z 1))=(S.V (A (|z 0|,z 1)))⁻¹^4:=by
    rw [←hAbs v ve,hvEq]
    rw [show -4*Real.log (S.V (A (|z 0|,z 1)))=-(4*Real.log (S.V (A (|z 0|,z 1)))) by ring,
      Real.exp_neg,show 4*Real.log (S.V (A (|z 0|,z 1)))=Real.log ((S.V (A (|z 0|,z 1)))^4) by rw [Real.log_pow];norm_num,
      Real.exp_log (by positivity:0<(S.V (A (|z 0|,z 1)))^4),inv_pow]
  change Tk (z 0,z 1)=unitWindowKineticSource false 0 (v∘euclideanPlane) (Y∘euclideanPlane) z
  unfold unitWindowKineticSource
  change _=(Real.exp (-4*v (z 0,z 1))/4)*unitWindowJetDot (Y∘euclideanPlane) (Y∘euclideanPlane) z
  rw [show unitWindowJetDot (Y∘euclideanPlane) (Y∘euclideanPlane) z=
    conformalDot 1 Y Y (z 0,z 1) from plane_angularDot Ys Ys z,hExp,←hdot,←hAbs Tk Te]
  field_simp [hV.ne']
  nlinarith only [HT]

/-- Literal raw-Y kinetic source on the physical interior. -/
theorem interiorWindow_kinetic_source (S:Space)(T:GlobalTwist S)(c:E₂)
    {r:ℝ}(hr:0<r)(hd:2*r<c 0)(hd':c 0+2*r<Real.pi)
    {z:E₂}(hz:|z 0|<r)(hphys:interiorAxialChart S c z∈Exterior):
    let A:=interiorAxialChart S c
    let v:=interiorAxialVLog S c r
    let Y:=T.Y∘A
    twistEnergy S T (A z)=unitWindowKineticSource false 0 v Y z:=by
  let A:=interiorAxialChart S c
  let v:=interiorAxialVLog S c r
  let Y:=T.Y∘A
  have H:=interiorWindow_raw_angular_system S T c hr hd hd' hz hphys
  have HT:=H.2.2.2
  have hV:=V_pos S hphys
  have hExp:Real.exp (-4*v z)=(S.V (A z))⁻¹^4:=by
    change Real.exp (-4*interiorAxialVLog S c r z)=_
    rw [interiorAxialVLog_eq S c hr hz.le]
    change Real.exp (-4*Real.log (S.V (A z)))=_
    rw [show -4*Real.log (S.V (A z))=-(4*Real.log (S.V (A z))) by ring,
      Real.exp_neg,show 4*Real.log (S.V (A z))=Real.log ((S.V (A z))^4) by rw [Real.log_pow];norm_num,
      Real.exp_log (by positivity:0<(S.V (A z))^4),inv_pow]
  change twistEnergy S T (A z)=unitWindowKineticSource false 0 v Y z
  unfold unitWindowKineticSource
  rw [hExp]
  simp only [Bool.false_eq_true,ite_false]
  change 4*(S.V (A z))^4*twistEnergy S T (A z)=1^2*unitWindowJetDot Y Y z at HT
  have hvpos:0<S.V (A z):=hV
  have he:(S.V (A z))⁻¹^4/4*unitWindowJetDot Y Y z=
      unitWindowJetDot Y Y z/(4*(S.V (A z))^4):=by rw [inv_pow];ring
  rw [he]
  apply (eq_div_iff (show 4*(S.V (A z))^4≠0 by positivity)).2
  nlinarith only [HT]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
