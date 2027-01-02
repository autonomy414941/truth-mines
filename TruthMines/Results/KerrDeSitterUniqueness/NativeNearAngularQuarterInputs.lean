/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularQuarterMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedRegularC1
import Mathlib.Tactic

/-! Actual B4 raw system and B2/B3 cutoff source data, obtained only
by shrinking an admitted physical radius by four. The large safe
logarithm is retained. This is the geometric input to the separate
coupled Newton absorption theorem, not its conclusion. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The actual analytic data (but not any estimate obtained from its
subsequent Newton decomposition). The system and pointwise values
hold on B4; the zero-extended source majorants cover B3. -/
structure QuarterAngularInputs {n:ℕ}(proj:Euclidean n→E₂)
    (q w ψ Q Tk V:Euclidean n→ℝ)(B P:E₂→ℝ)(η m a U ε NB MQ:ℝ):Prop where
  q_smooth : ContDiff ℝ ∞ q
  w_smooth : ContDiff ℝ ∞ w
  ψ_smooth : ContDiff ℝ ∞ ψ
  Q_smooth : ContDiff ℝ ∞ Q
  P_measurable : Measurable P
  P_nonneg : ∀z,0≤P z
  P_bounded : ∃K≥0,∀z,P z≤K
  P_moment : flatPotentialMomentThreeHalves P≤ENNReal.ofReal MQ
  Q_majorized : ∀z∈ball (0:Euclidean n) 3,|Q z|≤P (proj z)
  B_measurable : Measurable B
  B_nonneg : ∀z,0≤B z
  B_moment : flatPotentialMomentFive B≤ENNReal.ofReal NB
  drift_majorized : ∀z∈ball (0:Euclidean n) 3,‖fderiv ℝ (fun x=>Real.log (q x)) z‖≤B (proj z)
  system : ∀z∈ball (0:Euclidean n) 4,AngularEuclideanSystem q w ψ Q Tk V η z
  radius_floor : ∀z∈ball (0:Euclidean n) 4,m*Real.sqrt η≤V z
  log_bound : ∀z∈ball (0:Euclidean n) 4,|w z-a|≤U
  twist_bound : ∀z∈ball (0:Euclidean n) 4,|ψ z|≤ε

theorem quarterAngularInputs_of_large {n:ℕ}(i:Bool)(proj:Euclidean n→E₂)
    (hproj:∀z∈ball (0:Euclidean n) 3,proj z∈angularMeridianBall i 3)
    (hscale:∀z,proj ((1/4:ℝ)•z)=(1/4:ℝ)•proj z)
    {q w ψ Q Tk V:Euclidean n→ℝ}{qF QF:E₂→ℝ}{η m a U ε Nb NQ:ℝ}
    (qs:ContDiff ℝ ∞ q)(ws:ContDiff ℝ ∞ w)(ψs:ContDiff ℝ ∞ ψ)(Qs:ContDiff ℝ ∞ Q)
    (qFs:ContDiff ℝ ∞ qF)(QFc:Continuous QF)
    (hqF:∀z∈nearAngularUnitMeridian i,0<qF z)
    (hg:∀z∈ball (0:Euclidean n) 1,‖fderiv ℝ (fun x=>Real.log (q x)) z‖=
      ‖fderiv ℝ (fun x=>Real.log (qF x)) (proj z)‖)
    (hQ:∀z,Q z=QF (proj z))
    (hBI:IntegrableOn (fun z=>‖fderiv ℝ (fun x=>Real.log (qF x)) z‖^5) (nearAngularUnitMeridian i))
    (hBM:(∫z in nearAngularUnitMeridian i,‖fderiv ℝ (fun x=>Real.log (qF x)) z‖^5)≤Nb)
    (hQI:IntegrableOn (fun z=>|QF z|^(3/2:ℝ)) (nearAngularUnitMeridian i))
    (hQM:(∫z in nearAngularUnitMeridian i,|QF z|^(3/2:ℝ))≤NQ)
    (hEq:∀z∈ball (0:Euclidean n) 1,AngularEuclideanSystem q w ψ Q Tk V η z)
    (hV:∀z∈ball (0:Euclidean n) 1,m*Real.sqrt η≤V z)
    (hw:∀z∈ball (0:Euclidean n) 1,|w z-a|≤U)
    (hψ:∀z∈ball (0:Euclidean n) 1,|ψ z|≤ε):
    QuarterAngularInputs proj (quarterAngularPull q) (quarterAngularPull w) (quarterAngularPull ψ)
      (quarterAngularSource Q) (quarterAngularSource Tk) (quarterAngularPull V)
      (quarterAngularB i qF) (quarterAngularV i QF) η m a U ε (Nb/64) (NQ/4):=by
  obtain ⟨hBm,hB0,hBMo⟩:=quarterAngularB_moment i qFs hqF hBI hBM
  obtain ⟨hPm,hP0,hPMo,hPB⟩:=quarterAngularV_moment i QFc hQI hQM
  have hsm(f:Euclidean n→ℝ)(fs:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (quarterAngularPull f):=
    fs.comp (contDiff_id.const_smul (1/4:ℝ))
  refine ⟨hsm q qs,hsm w ws,hsm ψ ψs,contDiff_const.mul (hsm Q Qs),
    hPm,hP0,hPB,hPMo,?_,hBm,hB0,hBMo,?_,?_,?_,?_,?_⟩
  · intro z hz
    have H:=hproj z hz
    unfold quarterAngularV
    rw [indicator_of_mem H]
    unfold quarterAngularSource
    rw [hQ,hscale]
  · intro z hz
    have H:=hproj z hz
    have hz':(1/4:ℝ)•z∈ball (0:Euclidean n) 1:=quarterAngular_ball (ball_subset_ball (by norm_num) hz)
    have hp:0<q ((1/4:ℝ)•z):=(hEq _ hz').1
    unfold quarterAngularB
    rw [indicator_of_mem H,quarterAngular_log_grad_norm qs hp,
      quarterAngular_log_grad_norm qFs (hqF _ (quarterAngular_meridian i H)),hg _ hz',hscale]
  · intro z hz
    have H:=angularEuclideanSystem_scale qs ws ψs (hEq _ (quarterAngular_ball hz))
    have E:(1/4:ℝ)^2=1/16:=by norm_num
    change AngularEuclideanSystem (fun x=>q ((1/4:ℝ)•x)) (fun x=>w ((1/4:ℝ)•x))
      (fun x=>ψ ((1/4:ℝ)•x)) (fun x=>(1/16:ℝ)*Q ((1/4:ℝ)•x))
      (fun x=>(1/16:ℝ)*Tk ((1/4:ℝ)•x)) (fun x=>V ((1/4:ℝ)•x)) η z
    simpa only [E] using H
  · intro z hz;exact hV _ (quarterAngular_ball hz)
  · intro z hz;exact hw _ (quarterAngular_ball hz)
  · intro z hz;exact hψ _ (quarterAngular_ball hz)

theorem nearAngularPotential_smooth (S:Space)(i right north:Bool)(c d r:ℝ):
    ContDiff ℝ ∞ (nearAngularPotential S i right north c d r):=by
  have A:ContDiff ℝ ∞ (nearAngularOrbitMap S i right north c d r):=
    (unitPhysicalChart_smooth S i false right false c (nearAngularCenter north d)).comp
      (euclideanPlane.contDiff.comp (contDiff_id.const_smul r))
  exact contDiff_const.mul (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul (S.a_smooth.comp A))))

theorem nearAngularPotential_horizon_smooth (S:Space)(right north:Bool)(d r:ℝ):
    ContDiff ℝ ∞ (nearAngularPotential S true right north 0 d r∘radialSignedFlatProjection 0):=by
  let A:=unitPhysicalChart S true false right false 0 (nearAngularCenter north d)
  let F:=fun p:OrbitPlane=>r^2*(2*S.Λ*Real.exp (2*S.a (A (r•p))))
  have As:=unitPhysicalChart_smooth S true false right false 0 (nearAngularCenter north d)
  have Fs:ContDiff ℝ ∞ F:=contDiff_const.mul (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul (S.a_smooth.comp (As.comp (contDiff_id.const_smul r))))))
  have Fe(x y:ℝ):F (-x,y)=F (x,y):=by
    have H(p:OrbitPlane):A p=horizonOrbit S right (p.1,nearAngularCenter north d+p.2):=by
      unfold A;rw [unitPhysicalChart_coords];rfl
    unfold F
    change r^2*(2*S.Λ*Real.exp (2*S.a (A (r*(-x),r*y))))=
      r^2*(2*S.Λ*Real.exp (2*S.a (A (r*x,r*y))))
    rw [H,H,mul_neg,horizonOrbit_even S right S.a_reflected]
  have E:nearAngularPotential S true right north 0 d r∘radialSignedFlatProjection 0=lift3 F:=by
    funext z
    change nearAngularPotential S true right north 0 d r (radialSignedFlatProjection 0 z)=F (radialPoint z)
    unfold nearAngularPotential nearAngularOrbitMap F A
    rw [map_smul,radialSignedFlatProjection3_eq,microscopicEuclidean_plane]
  rw [E]
  exact lift3_smooth Fs Fe

/-- For the true lifted projection, the smaller ball stays inside
its actual nonnegative meridian, and positive dilation commutes. -/
theorem quarterAngular_horizon_projection :
    (∀z∈ball (0:E₃) 3,radialSignedFlatProjection 0 z∈angularMeridianBall true 3)∧
    (∀z:E₃,radialSignedFlatProjection 0 ((1/4:ℝ)•z)=(1/4:ℝ)•radialSignedFlatProjection 0 z):=by
  constructor
  · intro z hz
    refine ⟨?_,fun _=>radialSignedFlatProjection3_nonneg z⟩
    rw [mem_ball_zero_iff,radialSignedFlatProjection3_norm]
    exact mem_ball_zero_iff.mp hz
  · intro z
    rw [radialSignedFlatProjection3_eq,nearAngular_radialPoint_scale (by norm_num : 0<(1/4:ℝ)),
      microscopicEuclidean_leftInv]

/-- Actual positive flat meridian density inherited from the true
horizon equation, by an isometric section. -/
theorem nearAngular_horizon_flat_positive {S:Space}{T:GlobalTwist S}
    {right north:Bool}{d r m U C Nb NQ:ℝ}
    (H:NearAngularFlatInputs S T true right north 0 d r m U C Nb NQ)
    (hd:0<d)(hd8:d≤1/8)(hr:0<r)(hrd:r≤d/8)(hrx:r<S.μ*Real.pi)(hm:0<m):
    ∀z∈nearAngularUnitMeridian true,0<nearAngularDensity S true right north 0 d r z:=by
  have HH:=H.horizon_system hd hd8 hr hrd hrx hm
  intro z hz
  let x:=staticRegularSection3 z
  have hx:x∈ball (0:E₃) 1:=by
    rw [mem_ball_zero_iff,staticRegularSection3_norm];exact mem_ball_zero_iff.mp hz.1
  have E:radialSignedFlatProjection 0 x=z:=by
    rw [radialSignedFlatProjection3_eq,staticRegularSection3_radialPoint,abs_of_nonneg (hz.2 rfl)]
    exact microscopicEuclidean_leftInv z
  have h:0<nearAngularDensity S true right north 0 d r (radialSignedFlatProjection 0 x):=
    (HH.2.2.2 x hx).1.1
  rwa [E] at h

/-- Actual case I on the smaller unit disk, with the entire B3
available to the cutoff Newton potential. -/
theorem NearAngularFlatInputs.interior_quarter {S:Space}{T:GlobalTwist S}
    {north:Bool}{c d r m U C Nb NQ:ℝ}
    (H:NearAngularFlatInputs S T false false north c d r m U C Nb NQ)
    (hd:0<d)(hd8:d≤1/8)(hr:0<r)(hrd:r≤d/8)(hc:r<c)(hc':c+r<S.μ*Real.pi)(hm:0<m):
    let q:=nearAngularDensity S false false north c d r
    let w:=nearAngularLog S false false north c d r
    let ψ:=nearAngularTwist S T false false north c d r
    let Q:=nearAngularPotential S false false north c d r
    let Tk:=fun z=>r^2*twistEnergy S T (nearAngularOrbitMap S false false north c d r z)
    let V:=fun z=>S.V (nearAngularOrbitMap S false false north c d r z)
    QuarterAngularInputs (id:E₂→E₂) (quarterAngularPull q) (quarterAngularPull w)
      (quarterAngularPull ψ) (quarterAngularSource Q) (quarterAngularSource Tk) (quarterAngularPull V)
      (quarterAngularB false q) (quarterAngularV false Q) (d^2) m (Real.log d) U (C*d^2) (Nb/64) (NQ/4):=by
  have HH:=H.interior_system hd hd8 hr hrd hc hc' hm
  have Qs:=nearAngularPotential_smooth S false false north c d r
  apply quarterAngularInputs_of_large false id
    (fun z hz=>⟨hz,by simp⟩) (fun z=>rfl) HH.1 HH.2.1 HH.2.2.1 Qs HH.1 Qs.continuous
  · intro z hz;exact (HH.2.2.2 z hz.1).1.1
  · intro z hz; rfl
  · intro z; rfl
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · intro z hz;exact (HH.2.2.2 z hz).1
  · intro z hz
    rw [Real.sqrt_sq hd.le];exact (H.2.2.2.2 z ⟨hz,by simp⟩).1
  · intro z hz;exact (HH.2.2.2 z hz).2.2.1
  · intro z hz;exact (HH.2.2.2 z hz).2.2.2

/-- Actual case H on the smaller lifted unit ball, including its
axis. The underlying flat data are precisely the two-dimensional
meridional indicators, not a higher-dimensional moment proxy. -/
theorem NearAngularFlatInputs.horizon_quarter {S:Space}{T:GlobalTwist S}
    {right north:Bool}{d r m U C Nb NQ:ℝ}
    (H:NearAngularFlatInputs S T true right north 0 d r m U C Nb NQ)
    (hd:0<d)(hd8:d≤1/8)(hr:0<r)(hrd:r≤d/8)(hrx:r<S.μ*Real.pi)(hm:0<m):
    let P:=radialSignedFlatProjection 0
    let q:=nearAngularDensity S true right north 0 d r∘P
    let w:=nearAngularLog S true right north 0 d r∘P
    let ψ:=nearAngularTwist S T true right north 0 d r∘P
    let Q:=nearAngularPotential S true right north 0 d r∘P
    let Tk:=fun z=>r^2*twistEnergy S T (nearAngularOrbitMap S true right north 0 d r (P z))
    let V:=fun z=>S.V (nearAngularOrbitMap S true right north 0 d r (P z))
    QuarterAngularInputs P (quarterAngularPull q) (quarterAngularPull w) (quarterAngularPull ψ)
      (quarterAngularSource Q) (quarterAngularSource Tk) (quarterAngularPull V)
      (quarterAngularB true (nearAngularDensity S true right north 0 d r))
      (quarterAngularV true (nearAngularPotential S true right north 0 d r))
      (d^2) m (Real.log d) U (C*d^2) (Nb/64) (NQ/4):=by
  have HH:=H.horizon_system hd hd8 hr hrd hrx hm
  have pp:=quarterAngular_horizon_projection
  apply quarterAngularInputs_of_large true (radialSignedFlatProjection 0) pp.1 pp.2
    HH.1 HH.2.1 HH.2.2.1 (nearAngularPotential_horizon_smooth S right north d r)
    (nearAngularDensity_smooth S true right north 0 d r)
    (nearAngularPotential_smooth S true right north 0 d r).continuous
  · exact nearAngular_horizon_flat_positive H hd hd8 hr hrd hrx hm
  · intro z hz; exact (HH.2.2.2 z hz).2.2.2.2
  · intro z; rfl
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · intro z hz;exact (HH.2.2.2 z hz).1
  · intro z hz
    rw [Real.sqrt_sq hd.le]
    exact (H.2.2.2.2 _ (nearAngular_radial_projection hr hz).1).1
  · intro z hz;exact (HH.2.2.2 z hz).2.2.1
  · intro z hz;exact (HH.2.2.2 z hz).2.2.2.1


/-- The scaled meridian is the literal physical chart of radius R/4.
No chart reflection or angular center is changed. -/
theorem nearAngularQuarter_orbitMap (S:Space)(i right north:Bool)(c d R:ℝ)(z:E₂):
    nearAngularOrbitMap S i right north c d R ((1/4:ℝ)•z)=
      nearAngularOrbitMap S i right north c d (R/4) z:=by
  unfold nearAngularOrbitMap
  rw [smul_smul,show R*(1/4:ℝ)=R/4 by ring]

theorem nearAngularQuarter_density (S:Space)(i right north:Bool)(c d R:ℝ)(z:E₂):
    quarterAngularPull (nearAngularDensity S i right north c d R) z=
      nearAngularDensity S i right north c d (R/4) z:=by
  unfold quarterAngularPull nearAngularDensity
  rw [smul_smul,show R*(1/4:ℝ)=R/4 by ring]

theorem nearAngularQuarter_log_actual (S:Space)(i right north:Bool)(c d:ℝ){R:ℝ}
    (hR:0<R){z:E₂}(hz:z∈angularMeridianBall i 4):
    quarterAngularPull (nearAngularLog S i right north c d R) z=
      Real.log (S.V (nearAngularOrbitMap S i right north c d (R/4) z)):=by
  have hh:(1/4:ℝ)•z∈nearAngularUnitMeridian i:=
    ⟨quarterAngular_ball hz.1,fun h=>mul_nonneg (by norm_num) (hz.2 h)⟩
  rw [←nearAngularQuarter_orbitMap]
  exact nearAngularLog_actual S i right north c d hR hh

theorem nearAngularQuarter_twist_actual (S:Space)(T:GlobalTwist S)(i right north:Bool)
    (c d R:ℝ)(z:E₂):
    quarterAngularPull (nearAngularTwist S T i right north c d R) z=
      (T.Y (nearAngularOrbitMap S i right north c d (R/4) z)-relativeAxisTwistValue T north)/d^2:=by
  change (T.Y (nearAngularOrbitMap S i right north c d R ((1/4:ℝ)•z))-relativeAxisTwistValue T north)/d^2=_
  rw [nearAngularQuarter_orbitMap]

theorem nearAngularQuarter_potential (S:Space)(i right north:Bool)(c d R:ℝ)(z:E₂):
    quarterAngularSource (nearAngularPotential S i right north c d R) z=
      nearAngularPotential S i right north c d (R/4) z:=by
  unfold quarterAngularSource nearAngularPotential
  rw [nearAngularQuarter_orbitMap]
  ring

theorem nearAngularQuarter_Tkin (S:Space)(T:GlobalTwist S)(i right north:Bool)(c d R:ℝ)(z:E₂):
    quarterAngularSource (fun y=>R^2*twistEnergy S T (nearAngularOrbitMap S i right north c d R y)) z=
      (R/4)^2*twistEnergy S T (nearAngularOrbitMap S i right north c d (R/4) z):=by
  unfold quarterAngularSource
  change (1/16:ℝ)*(R^2*twistEnergy S T (nearAngularOrbitMap S i right north c d R ((1/4:ℝ)•z)))=_
  rw [nearAngularQuarter_orbitMap]
  ring

/-- Projection commutes with this same positive dilation, for all
lifted points, including the horizon radial center. -/
theorem quarterAngularPull_horizon_projection (f:E₂→ℝ):
    quarterAngularPull (f∘radialSignedFlatProjection 0)=
      quarterAngularPull f∘radialSignedFlatProjection 0:=by
  funext z
  change f (radialSignedFlatProjection 0 ((1/4:ℝ)•z))=f ((1/4:ℝ)•radialSignedFlatProjection 0 z)
  rw [quarterAngular_horizon_projection.2]

theorem quarterAngularSource_horizon_projection (f:E₂→ℝ):
    quarterAngularSource (f∘radialSignedFlatProjection 0)=
      quarterAngularSource f∘radialSignedFlatProjection 0:=by
  funext z
  change (1/16:ℝ)*f (radialSignedFlatProjection 0 ((1/4:ℝ)•z))=
    (1/16:ℝ)*f ((1/4:ℝ)•radialSignedFlatProjection 0 z)
  rw [quarterAngular_horizon_projection.2]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
