/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonInteriorDensityKineticSource
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonInteriorDensityKineticSource
import all TruthMines.Results.KerrDeSitterUniqueness.NativePositiveAngularLift
import Mathlib.Tactic

/-! The actual no-angular-normal regular axial logarithm and raw
twist source, in the same centered density gauge used by H1 and H2.
These are literal source identities for the induction, not estimates. -/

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

/-- The drift is invariant under a genuine positive constant
density normalization. -/
theorem unitWindow_normalizedJetDot_div {q f:E₂→ℝ}(qs:ContDiff ℝ ∞ q)
    (hq0:0<q 0){z:E₂}(hz:0<q z):
    unitWindowJetDot (densityNormalizedAt q 0) f z/densityNormalizedAt q 0 z=
      unitWindowJetDot q f z/q z:=by
  let qN:=densityNormalizedAt q 0
  have E:qN=(q 0)⁻¹•q:=by
    funext x
    change q x/q 0=(q 0)⁻¹*q x
    ring
  have hD(i:Fin 2):partialDeriv i qN z=(q 0)⁻¹*partialDeriv i q z:=by
    unfold partialDeriv
    rw [E,((qs.differentiable (by simp) z).hasFDerivAt.const_smul ((q 0)⁻¹)).fderiv]
    rfl
  change unitWindowJetDot qN f z/qN z=_
  unfold unitWindowJetDot
  simp only [hD,Fin.sum_univ_two]
  change ((q 0)⁻¹*partialDeriv 0 q z*partialDeriv 0 f z+
    (q 0)⁻¹*partialDeriv 1 q z*partialDeriv 1 f z)/(q z/q 0)=_
  field_simp [hq0.ne',hz.ne']

private theorem horizonMeridian_angularDot {f g:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(fe:∀x y,f (-x,y)=f (x,y))
    (gs:ContDiff ℝ ∞ g)(ge:∀x y,g (-x,y)=g (x,y))(z:E₃):
    angularEuclideanDot (lift3 f) (lift3 g) z=
      unitWindowJetDot (f∘euclideanPlane) (g∘euclideanPlane) (microscopicEuclidean (radialPoint z)):=by
  rw [lift3_angularDot fs fe gs ge]
  change _=angularEuclideanDot (f∘euclideanPlane) (g∘euclideanPlane) (microscopicEuclidean (radialPoint z))
  rw [plane_angularDot fs gs,microscopicEuclidean_plane]

private theorem lift3_packed (f:OrbitPlane→ℝ):
    lift3 ((f∘euclideanPlane)∘microscopicEuclidean)=lift3 f:=by
  funext z
  exact congrArg f (microscopicEuclidean_plane (radialPoint z))

/-- The two literal normalized source identities on the actual
horizon lift, including its radial axis. -/
theorem horizonWindow_regular_sources (S:Space)(T:GlobalTwist S)(right:Bool)
    {d r X:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi)(hX:0<X)(hXm:X<S.μ*Real.pi):
    let A:=horizonTranslatedOrbit S right d
    let q:=horizonTranslatedDensity S right d∘euclideanPlane
    let qN:=densityNormalizedAt q 0
    let v:=horizonTranslatedVLog S right d r∘euclideanPlane
    let Y:=T.Y∘A∘euclideanPlane
    let Q:=fun z:E₂=>2*S.Λ*Real.exp (2*S.a (A (euclideanPlane z)))
    let Tk:=twistEnergy S T∘A∘euclideanPlane
    ∀z:E₃,(radialPoint z).1≤X→(radialPoint z).2∈Icc (-r) r→
      Δ (lift3 (v∘microscopicEuclidean)) z=
        lift3 (unitWindowRegularLogSource false qN v Q Tk 0∘microscopicEuclidean) z∧
      Δ (lift3 (Y∘microscopicEuclidean)) z=
        lift3 (unitWindowFourthTwistSource qN v Y 0 0∘microscopicEuclidean) z:=by
  let A:=horizonTranslatedOrbit S right d
  let qo:=horizonTranslatedDensity S right d
  let vo:=horizonTranslatedVLog S right d r
  let Yo:=T.Y∘A
  let q:=qo∘euclideanPlane
  let qN:=densityNormalizedAt q 0
  let v:=vo∘euclideanPlane
  let Y:=Yo∘euclideanPlane
  let Q:=fun z:E₂=>2*S.Λ*Real.exp (2*S.a (A (euclideanPlane z)))
  let Tk:=twistEnergy S T∘A∘euclideanPlane
  have qs:=horizonTranslatedDensity_smooth S right d
  have vs:=horizonTranslatedVLog_smooth S right hr hd hd'
  have Ys:=T.smooth.comp (horizonTranslatedOrbit_smooth S right d)
  have qe:=horizonTranslatedDensity_even S right d
  have ve:=horizonTranslatedVLog_even S right d r
  have Ye:∀x y,Yo (-x,y)=Yo (x,y):=fun x y=>horizonTwist_even S T right x (d+y)
  have hq0:0<q 0:=by
    change 0<horizonTranslatedDensity S right d (0,0)
    exact horizonTranslatedDensity_pos S right (by simpa using mul_pos S.μ_pos Real.pi_pos)
      (by simp;constructor <;> linarith)
  change ∀z:E₃,(radialPoint z).1≤X→(radialPoint z).2∈Icc (-r) r→
    Δ (lift3 (v∘microscopicEuclidean)) z=
      lift3 (unitWindowRegularLogSource false qN v Q Tk 0∘microscopicEuclidean) z∧
    Δ (lift3 (Y∘microscopicEuclidean)) z=
      lift3 (unitWindowFourthTwistSource qN v Y 0 0∘microscopicEuclidean) z
  intro z hx hy
  let p:=microscopicEuclidean (radialPoint z)
  have H:=horizonWindow_raw_angular_system S T right hr hd hd' hX hXm z hx hy
  have hp:0<q p:=by
    change 0<qo (euclideanPlane (microscopicEuclidean (radialPoint z)))
    rw [microscopicEuclidean_plane]
    exact H.1
  have hD(f:E₂→ℝ):unitWindowJetDot qN f p/qN p=unitWindowJetDot q f p/q p:=
    unitWindow_normalizedJetDot_div (qs.comp euclideanPlane.contDiff) hq0 hp
  have Hv:Δ (lift3 vo) z=-angularEuclideanDot (lift3 qo) (lift3 vo) z/lift3 qo z-
      Q p/2-2*Tk p:=by
    have H0:=H.2.1
    simpa only [Q,Tk,Function.comp_apply,microscopicEuclidean_plane,p,lift3] using H0
  have HY:Δ (lift3 Yo) z=-angularEuclideanDot (lift3 qo) (lift3 Yo) z/lift3 qo z+
      4*angularEuclideanDot (lift3 vo) (lift3 Yo) z:=H.2.2.1
  have eqD:lift3 qo z=q p:=by simp only [q,p,lift3,Function.comp_apply,microscopicEuclidean_plane]
  rw [horizonMeridian_angularDot qs qe vs ve,eqD] at Hv
  rw [horizonMeridian_angularDot qs qe Ys Ye,horizonMeridian_angularDot vs ve Ys Ye,eqD] at HY
  rw [show v=vo∘euclideanPlane from rfl,show Y=Yo∘euclideanPlane from rfl]
  rw [lift3_packed,lift3_packed,Hv,HY]
  change (-unitWindowJetDot q v p/q p-Q p/2-2*Tk p=
    unitWindowRegularLogSource false qN v Q Tk 0 p)∧
    (-unitWindowJetDot q Y p/q p+4*unitWindowJetDot v Y p=
      unitWindowFourthTwistSource qN v Y 0 0 p)
  constructor
  · unfold unitWindowRegularLogSource
    rw [hD v]
    simp
    ring
  · unfold unitWindowFourthTwistSource
    rw [neg_div,neg_div,hD Y]
    simp

/-- The same two literal sources in the true ordinary interior. -/
theorem interiorWindow_regular_sources (S:Space)(T:GlobalTwist S)(c:E₂)
    {r:ℝ}(hr:0<r)(hd:2*r<c 0)(hd':c 0+2*r<Real.pi)
    (hc:interiorAxialChart S c 0∈Exterior)
    {z:E₂}(hz:|z 0|<r)(hphys:interiorAxialChart S c z∈Exterior):
    let A:=interiorAxialChart S c
    let q:=interiorAxialDensity S c
    let qN:=densityNormalizedAt q 0
    let v:=interiorAxialVLog S c r
    let Y:=T.Y∘A
    let Q:=fun w=>2*S.Λ*Real.exp (2*S.a (A w))
    let Tk:=twistEnergy S T∘A
    Δ v z=unitWindowRegularLogSource false qN v Q Tk 0 z∧
    Δ Y z=unitWindowFourthTwistSource qN v Y 0 0 z:=by
  let A:=interiorAxialChart S c
  let q:=interiorAxialDensity S c
  let qN:=densityNormalizedAt q 0
  let v:=interiorAxialVLog S c r
  let Y:=T.Y∘A
  let Q:=fun w=>2*S.Λ*Real.exp (2*S.a (A w))
  let Tk:=twistEnergy S T∘A
  have qs:ContDiff ℝ ∞ q:=(nativeOpenAxisNormalDensity_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have hq0:0<q 0:=mul_pos (U_pos S hc) (V_pos S hc)
  have H:=interiorWindow_raw_angular_system S T c hr hd hd' hz hphys
  have hp:0<q z:=H.1
  have hD(f:E₂→ℝ):unitWindowJetDot qN f z/qN z=unitWindowJetDot q f z/q z:=
    unitWindow_normalizedJetDot_div qs hq0 hp
  have Hv:Δ v z=-unitWindowJetDot q v z/q z-Q z/2-2*Tk z:=H.2.1
  have HY:Δ Y z=-unitWindowJetDot q Y z/q z+4*unitWindowJetDot v Y z:=H.2.2.1
  change Δ v z=unitWindowRegularLogSource false qN v Q Tk 0 z∧Δ Y z=unitWindowFourthTwistSource qN v Y 0 0 z
  constructor
  · rw [Hv]
    unfold unitWindowRegularLogSource
    rw [hD v]
    simp
    ring
  · rw [HY]
    unfold unitWindowFourthTwistSource
    rw [neg_div,neg_div,hD Y]
    simp

private theorem packed_even_jetDot {f g:E₂→ℝ}(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)
    (fe:∀x y:ℝ,f (microscopicEuclidean (-x,y))=f (microscopicEuclidean (x,y)))
    (ge:∀x y:ℝ,g (microscopicEuclidean (-x,y))=g (microscopicEuclidean (x,y)))(x y:ℝ):
    unitWindowJetDot f g (microscopicEuclidean (-x,y))=
      unitWindowJetDot f g (microscopicEuclidean (x,y)):=by
  let fo:=f∘microscopicEuclidean
  let go:=g∘microscopicEuclidean
  have E:fo∘euclideanPlane=f:=by funext z;simp [fo,Function.comp_apply,microscopicEuclidean_leftInv]
  have F:go∘euclideanPlane=g:=by funext z;simp [go,Function.comp_apply,microscopicEuclidean_leftInv]
  rw [←E,←F]
  change angularEuclideanDot (fo∘euclideanPlane) (go∘euclideanPlane) _=
    angularEuclideanDot (fo∘euclideanPlane) (go∘euclideanPlane) _
  rw [plane_angularDot (fs.comp microscopicEuclidean_smooth) (gs.comp microscopicEuclidean_smooth),
    plane_angularDot (fs.comp microscopicEuclidean_smooth) (gs.comp microscopicEuclidean_smooth),
    microscopicEuclidean_plane,microscopicEuclidean_plane]
  exact even_flatDot (fs.comp microscopicEuclidean_smooth) (gs.comp microscopicEuclidean_smooth) fe ge x y

/-- The normalized density, kinetic and two differential sources
retain the actual even normal parity required to lift finite jets. -/
theorem horizonWindow_sources_even (S:Space)(T:GlobalTwist S)(right:Bool)
    {d r:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi):
    let A:=horizonTranslatedOrbit S right d
    let q:=horizonTranslatedDensity S right d∘euclideanPlane
    let qN:=densityNormalizedAt q 0
    let v:=horizonTranslatedVLog S right d r∘euclideanPlane
    let Y:=T.Y∘A∘euclideanPlane
    let Q:=fun z:E₂=>2*S.Λ*Real.exp (2*S.a (A (euclideanPlane z)))
    let Tk:=twistEnergy S T∘A∘euclideanPlane
    let Fq:=fun z=> -Q z*qN z
    let Fv:=unitWindowRegularLogSource false qN v Q Tk 0
    let FY:=unitWindowFourthTwistSource qN v Y 0 0
    ∀x y:ℝ,Fq (microscopicEuclidean (-x,y))=Fq (microscopicEuclidean (x,y))∧
      Fv (microscopicEuclidean (-x,y))=Fv (microscopicEuclidean (x,y))∧
      FY (microscopicEuclidean (-x,y))=FY (microscopicEuclidean (x,y)):=by
  let A:=horizonTranslatedOrbit S right d
  let q:=horizonTranslatedDensity S right d∘euclideanPlane
  let qN:=densityNormalizedAt q 0
  let v:=horizonTranslatedVLog S right d r∘euclideanPlane
  let Y:=T.Y∘A∘euclideanPlane
  let Q:=fun z:E₂=>2*S.Λ*Real.exp (2*S.a (A (euclideanPlane z)))
  let Tk:=twistEnergy S T∘A∘euclideanPlane
  have qs:ContDiff ℝ ∞ qN:=((horizonTranslatedDensity_smooth S right d).comp euclideanPlane.contDiff).div_const _
  have vs:ContDiff ℝ ∞ v:=(horizonTranslatedVLog_smooth S right hr hd hd').comp euclideanPlane.contDiff
  have Ys:ContDiff ℝ ∞ Y:=(T.smooth.comp (horizonTranslatedOrbit_smooth S right d)).comp euclideanPlane.contDiff
  have qe(x y:ℝ):qN (microscopicEuclidean (-x,y))=qN (microscopicEuclidean (x,y)):=by
    simp [qN,densityNormalizedAt,q,Function.comp_apply,microscopicEuclidean_plane,horizonTranslatedDensity_even]
  have ve(x y:ℝ):v (microscopicEuclidean (-x,y))=v (microscopicEuclidean (x,y)):=by
    simp only [v,Function.comp_apply,microscopicEuclidean_plane,horizonTranslatedVLog_even]
  have Ye(x y:ℝ):Y (microscopicEuclidean (-x,y))=Y (microscopicEuclidean (x,y)):=by
    simp only [Y,Function.comp_apply,microscopicEuclidean_plane]
    exact horizonTwist_even S T right x (d+y)
  have Qe(x y:ℝ):Q (microscopicEuclidean (-x,y))=Q (microscopicEuclidean (x,y)):=by
    simp only [Q,microscopicEuclidean_plane]
    rw [show S.a (A (-x,y))=S.a (A (x,y)) from horizonOrbit_even S right S.a_reflected x (d+y)]
  have Te(x y:ℝ):Tk (microscopicEuclidean (-x,y))=Tk (microscopicEuclidean (x,y)):=by
    simp only [Tk,Function.comp_apply,microscopicEuclidean_plane]
    exact horizonPhysicalTwistEnergy_even S T right d x y
  change ∀x y:ℝ, -Q (microscopicEuclidean (-x,y))*qN (microscopicEuclidean (-x,y))=
    -Q (microscopicEuclidean (x,y))*qN (microscopicEuclidean (x,y))∧
    unitWindowRegularLogSource false qN v Q Tk 0 (microscopicEuclidean (-x,y))=
      unitWindowRegularLogSource false qN v Q Tk 0 (microscopicEuclidean (x,y))∧
    unitWindowFourthTwistSource qN v Y 0 0 (microscopicEuclidean (-x,y))=
      unitWindowFourthTwistSource qN v Y 0 0 (microscopicEuclidean (x,y))
  intro x y
  refine ⟨by rw [Qe,qe],?_,?_⟩
  · unfold unitWindowRegularLogSource
    rw [Qe,Te,qe,packed_even_jetDot qs vs qe ve]
    simp only [Pi.zero_apply]
  · unfold unitWindowFourthTwistSource
    rw [qe,Ye,packed_even_jetDot qs Ys qe Ye,packed_even_jetDot vs Ys ve Ye]
    simp only [Pi.zero_apply]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
