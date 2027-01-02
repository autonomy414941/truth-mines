/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularDensityFactors
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularPatchValues
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityGradientL5
import Mathlib.Tactic

/-! # Uniform actual fifth drift moment on near-axis rescaled patches

Use the verified ordinary-axis or corner meridional density bound on a
containing fixed ball. The two coordinate factors on a positive angular
patch have logarithmic derivative at most one in the actual rescaling.
No elliptic absorption or twist gradient estimate is invoked. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem nearAngular_scaledCoord_lt {r:ℝ}(hr:0<r){z:E₂}
    (hz:z∈ball 0 1)(i:Fin 2):|(r•z) i|<r:=by
  have H:‖r•z‖<r:=by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr
  exact (show |(r•z) i|≤‖r•z‖ by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (r•z) i)).trans_lt H

private theorem nearAngularNormal_smooth (north:Bool)(d r:ℝ):
    ContDiff ℝ ∞ (nearAngularNormal north d r):=by
  cases north
  · change ContDiff ℝ ∞ (fun x:E₂=>d+ -((r•x) 1))
    exact contDiff_const.add ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.comp
      (contDiff_id.const_smul r)).neg
  · change ContDiff ℝ ∞ (fun x:E₂=>d+(r•x) 1)
    exact contDiff_const.add ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.comp
      (contDiff_id.const_smul r))

private theorem nearAngularNormal_log_grad (north:Bool){d r:ℝ}
    (hd:0<d)(hr:0<r)(hrd:r≤d/8){z:E₂}(hz:z∈ball 0 1):
    ‖fderiv ℝ (fun x=>Real.log (nearAngularNormal north d r x)) z‖≤1:=by
  have H:=nearAngularNormal_bounds hd hr hrd north hz
  have hp:0<nearAngularNormal north d r z:=(by positivity : 0<d/2).trans_le H.1
  have E:=signed_coordinate_log_grad_le d (!north) (1:Fin 2) hr
    (z:=z) (by cases north <;> simpa [nearAngularNormal] using hp)
  have E':‖fderiv ℝ (fun x=>Real.log (nearAngularNormal north d r x)) z‖≤
      r/(nearAngularNormal north d r z):=by cases north <;> simpa [nearAngularNormal] using E
  exact E'.trans ((div_le_iff₀ hp).2 (by linarith [H.1]))

private theorem nearAngularCornerInward_coords (S:Space)(right north baseRight:Bool)
    (c d r:ℝ)(z:E₂):
    ((nearAngularCornerAffine S false right north baseRight c d).equiv (r•z)) 0=
      (if baseRight then S.μ*Real.pi-c else c)+(if baseRight then -(r•z) 0 else (r•z) 0):=by
  have H:=angularMeridianAffine_coords
    (if baseRight then S.μ*Real.pi-c else c) d baseRight (!north) false (r•z)
  cases baseRight <;> simpa [nearAngularCornerAffine,nearAngularXCenter] using H.1

private theorem nearAngularCornerInward_bounds (S:Space)(right north baseRight:Bool)
    {c d r:ℝ}(hr:0<r)(hc:2*r≤c)(hc':c+2*r≤S.μ*Real.pi)
    {z:E₂}(hz:z∈ball 0 1):
    r≤((nearAngularCornerAffine S false right north baseRight c d).equiv (r•z)) 0:=by
  rw [nearAngularCornerInward_coords]
  have H:=abs_lt.mp (nearAngular_scaledCoord_lt hr hz 0)
  cases baseRight <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith

private theorem nearAngularCornerInward_smooth (S:Space)(right north baseRight:Bool)(c d r:ℝ):
    ContDiff ℝ ∞ (fun z=>((nearAngularCornerAffine S false right north baseRight c d).equiv (r•z)) 0):=
  (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff.comp
    ((nearAngularCornerAffine S false right north baseRight c d).smooth.comp (contDiff_id.const_smul r))

private theorem nearAngularCornerInward_log_grad (S:Space)(right north baseRight:Bool)
    {c d r:ℝ}(hr:0<r)(hc:2*r≤c)(hc':c+2*r≤S.μ*Real.pi)
    {z:E₂}(hz:z∈ball 0 1):
    ‖fderiv ℝ (fun x=>Real.log (((nearAngularCornerAffine S false right north baseRight c d).equiv (r•x)) 0)) z‖≤1:=by
  let a:=if baseRight then S.μ*Real.pi-c else c
  have hp:0<a+(if baseRight then -(r•z) 0 else (r•z) 0):=by
    rw [←nearAngularCornerInward_coords S right north baseRight c d r z]
    exact hr.trans_le (nearAngularCornerInward_bounds S right north baseRight hr hc hc' hz)
  have H:=signed_coordinate_log_grad_le a baseRight (0:Fin 2) hr (z:=z) hp
  simp_rw [nearAngularCornerInward_coords]
  exact H.trans ((div_le_iff₀ hp).2 (by
    rw [←nearAngularCornerInward_coords S right north baseRight c d r z]
    simpa only [one_mul] using (nearAngularCornerInward_bounds S right north baseRight (d:=d) hr hc hc' hz)))

private theorem nearAngular_meridian_norm_le_sum (z:E₂):‖z‖≤|z 0|+|z 1|:=by
  have H:=microscopicEuclidean_norm_le (euclideanPlane z)
  rw [microscopicEuclidean_leftInv] at H
  exact H

/-- Actual uniform fifth moment on a full or half unit meridian.
The small center scale is chosen only from the already proved fixed
corner and ordinary-axis gradient moment radii. -/
theorem fixedSpin_nearAngular_logDensity_L5 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃dmax>0,∃N≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ → T.J=J →
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → ∀i right north:Bool,∀c d r:ℝ,
      0<d → d≤dmax → 0<r → r≤d/8 →
      (i=true → r<S.μ*Real.pi) → (i=false → 2*r≤c ∧ c+2*r≤S.μ*Real.pi) →
      let q:=nearAngularDensity S i right north c d r
      IntegrableOn (fun z=>‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5) (nearAngularUnitMeridian i) ∧
      (∫z in nearAngularUnitMeridian i,‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5)≤N:=by
  obtain ⟨Rc,hRc,Nc,hNc,HC⟩:=fixedSpin_corner_physical_logDensity_L5 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Ra,hRa,hRac,Na,hNa,HA⟩:=fixedSpin_axis_physical_logDensity_L5_with_radius_cap
    (A:=A) hΛ hJ hδ hδπ (Rcap:=Rc/64) (by positivity)
  let dmax:=min (Ra/16) (min (Rc/64) (1/8))
  have hdmax:0<dmax:=by dsimp [dmax];positivity
  let N:=32*(max Nc Na+32*Real.pi)
  have hN:0≤N:=by unfold N; positivity
  refine ⟨dmax,hdmax,N,hN,?_⟩
  intro S T hS hT hL hR i right north c d r hd hdm hr hrd hH hI q
  let D:=nearAngularUnitMeridian i
  have hD:MeasurableSet D:=nearAngularUnitMeridian_measurable i
  have hDb:D⊆ball 0 1:=inter_subset_left
  have hdRa:d≤Ra/16:=hdm.trans (min_le_left _ _)
  have hdRc:d≤Rc/64:=hdm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd8:d≤1/8:=hdm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr1:r≤1:=by linarith
  let y:=nearAngularNormal north d r
  have ys:=nearAngularNormal_smooth north d r
  have hy(z:E₂)(hz:z∈D):0<y z:=
    (by positivity : 0<d/2).trans_le (nearAngularNormal_bounds hd hr hrd north hz.1).1
  have hgy(z:E₂)(hz:z∈D):‖fderiv ℝ (fun x=>Real.log (y x)) z‖≤1:=
    nearAngularNormal_log_grad north hd hr hrd hz.1
  have Hones(z:E₂)(hz:z∈D):‖fderiv ℝ (fun _:E₂=>Real.log (1:ℝ)) z‖≤1:=by simp
  have Hcorner(baseRight:Bool)(e:AngularMeridianAffine)(_he:e=nearAngularCornerAffine S i right north baseRight c d)
      (hmap:MapsTo (fun z=>e.equiv (r•z)) D (physicalDensityQuarterWindow (Rc/2)))
      (a:E₂ → ℝ)(as:ContDiff ℝ ∞ a)
      (ha:∀z∈D,0<a z)(hga:∀z∈D,‖fderiv ℝ (fun x=>Real.log (a x)) z‖≤1)
      (hEq:∀z,q z=a z*y z*cornerPhysicalDensityProfile S baseRight north (euclideanPlane (e.equiv (r•z)))) :
      IntegrableOn (fun z=>‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5) D ∧
        (∫z in D,‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5)≤N:=by
    let B:=cornerPhysicalDensityProfile S baseRight north∘euclideanPlane
    have Bs:ContDiff ℝ ∞ B:=(cornerPhysicalDensityProfile_smooth S baseRight north).comp euclideanPlane.contDiff
    obtain ⟨hB0,hCmp,hInt,hMom⟩:=HC S T hS hT hL hR baseRight north
    have hPos(z:E₂)(hz:z∈D):0<B (e.equiv (r•z)):=by
      have H:=hmap hz
      have H':e.equiv (r•z)∈physicalDensityQuarterWindow Rc:=
        ⟨closedBall_subset_closedBall (by linarith) H.1,H.2⟩
      exact (div_pos hB0 (by norm_num [euclideanNewtonHarnackConstant])).trans_le (hCmp _ H').1
    have H:=scaledAngular_logDensity_moment_le hr hr1 (le_trans hNc (le_max_left Nc Na))
      e hD (physicalDensityQuarterWindow_measurable _) hDb B q a y Bs as ys
      hEq hmap (fun z hz=>⟨hPos z hz,ha z hz,hy z hz⟩) hga hgy hInt
      (hMom.trans (le_max_left Nc Na))
    exact H
  cases i
  · by_cases hmid:4*Ra≤c ∧ c+4*Ra≤S.μ*Real.pi
    · let e:=nearAngularAxisAffine north d
      let B:=axisPhysicalDensityProfile S north c∘euclideanPlane
      have Bs:ContDiff ℝ ∞ B:=(axisPhysicalDensityProfile_smooth S north c).comp euclideanPlane.contDiff
      obtain ⟨hB0,hCmp,hInt,hMom⟩:=HA S T hS hT hL hR north c hmid.1 hmid.2
      have hmap:MapsTo (fun z=>e.equiv (r•z)) D (physicalDensityHalfWindow 0 (Ra/2)):=by
        intro z hz
        have G:=nearAngularAxisAffine_coords north d r z
        have HY:=nearAngularNormal_bounds hd hr hrd north hz.1
        have Hx:=nearAngular_scaledCoord_lt hr hz.1 0
        have zeroEq:microscopicEuclidean (0,0)=0:=by ext k;fin_cases k <;> rfl
        refine ⟨?_,?_⟩
        · rw [mem_closedBall,zeroEq,dist_zero_right]
          apply (nearAngular_meridian_norm_le_sum _).trans
          rw [G.1,G.2,abs_of_pos (hy z hz)]
          linarith
        · change 0≤(e.equiv (r•z)) 0
          rw [G.1];exact (hy z hz).le
      have hPos(z:E₂)(hz:z∈D):0<B (e.equiv (r•z)):=by
        have H:=hmap hz
        have H':e.equiv (r•z)∈physicalDensityHalfWindow 0 Ra:=
          ⟨closedBall_subset_closedBall (by linarith) H.1,H.2⟩
        exact (div_pos hB0 (by norm_num [euclideanNewtonHarnackConstant])).trans_le (hCmp _ H').1
      have Eq(z:E₂):q z=1*y z*B (e.equiv (r•z)):=by
        rw [one_mul];exact nearAngularDensity_axis_factor S right north c d r z
      exact scaledAngular_logDensity_moment_le hr hr1 (le_trans hNa (le_max_right Nc Na))
        e hD (physicalDensityHalfWindow_measurable _ _) hDb B q (fun _=>1) y Bs contDiff_const ys
        Eq hmap (fun z hz=>⟨hPos z hz,zero_lt_one,hy z hz⟩) Hones hgy hInt (hMom.trans (le_max_right Nc Na))
    · let br:=decide (4*Ra≤c)
      let e:=nearAngularCornerAffine S false right north br c d
      have hdX:(if br then S.μ*Real.pi-c else c)≤4*Ra:=by
        by_cases h:4*Ra≤c
        · have hh:c+4*Ra>S.μ*Real.pi:=lt_of_not_ge (fun H=>hmid ⟨h,H⟩)
          simp [br,h];linarith
        · simp [br,h];linarith
      have hmap:MapsTo (fun z=>e.equiv (r•z)) D (physicalDensityQuarterWindow (Rc/2)):=by
        intro z hz
        have Hx:=nearAngularCornerInward_bounds S right north br (d:=d) hr (hI rfl).1 (hI rfl).2 hz.1
        have HY:=nearAngularNormal_bounds hd hr hrd north hz.1
        have H0:=abs_lt.mp (nearAngular_scaledCoord_lt hr hz.1 0)
        have G:=nearAngularCornerAffine_coords S false right north br c d r z
        refine ⟨?_,Hx.trans' hr.le,?_⟩
        · rw [mem_closedBall,dist_zero_right]
          apply (nearAngular_meridian_norm_le_sum _).trans
          rw [abs_of_nonneg (Hx.trans' hr.le),G.2,abs_of_pos (hy z hz),
            nearAngularCornerInward_coords]
          have HY':y z≤2*d:=HY.2
          cases hbr:br <;> simp only [hbr,Bool.false_eq_true,ite_false,ite_true] at hdX ⊢ <;> linarith [HY',H0.1,H0.2]
        · rw [G.2];exact (hy z hz).le
      exact Hcorner br e rfl hmap
        (fun z=>(e.equiv (r•z)) 0) (nearAngularCornerInward_smooth S right north br c d r)
        (fun z hz=>hr.trans_le (nearAngularCornerInward_bounds S right north br (d:=d) hr (hI rfl).1 (hI rfl).2 hz.1))
        (fun z hz=>nearAngularCornerInward_log_grad S right north br hr (hI rfl).1 (hI rfl).2 hz.1)
        (fun z=>nearAngularDensity_corner_interior_factor S right north br c d r z)
  · let e:=nearAngularCornerAffine S true right north right c d
    have hmap:MapsTo (fun z=>e.equiv (r•z)) D (physicalDensityQuarterWindow (Rc/2)):=by
      intro z hz
      have HX:0≤(r•z) 0:=mul_nonneg hr.le (hz.2 rfl)
      have H0:=nearAngular_scaledCoord_lt hr hz.1 0
      have HY:=nearAngularNormal_bounds hd hr hrd north hz.1
      have G:=nearAngularCornerAffine_coords S true right north right c d r z
      refine ⟨?_,?_,?_⟩
      · rw [mem_closedBall,dist_zero_right]
        apply (nearAngular_meridian_norm_le_sum _).trans
        rw [nearAngularCornerAffine_horizon,G.2,abs_of_nonneg HX,abs_of_pos (hy z hz)]
        linarith [(abs_lt.mp H0).2]
      · rw [nearAngularCornerAffine_horizon];exact HX
      · rw [G.2];exact (hy z hz).le
    exact Hcorner right e rfl hmap (fun _=>1) contDiff_const (fun _ _=>zero_lt_one)
      Hones (fun z=>by rw [one_mul];exact nearAngularDensity_corner_horizon_factor S right north c d r z)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
