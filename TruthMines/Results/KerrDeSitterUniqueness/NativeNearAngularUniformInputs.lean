/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularLiftInput
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalUnitWindowPotential
import Mathlib.Tactic

/-! # Genuine near-axis geometric input package for Theorem D

The actual normalized log-density slope, source moment, axial logarithm
and relative twist value use one small center scale, independently of
the solution and its physical strip length. No gradient absorption
or pointwise twist derivative bound is asserted. -/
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

def nearAngularLog (S:Space)(i right north:Bool)(c d r:ℝ)(z:E₂):ℝ :=
  unitPhysicalAngularLog S i right c (nearAngularCenter north d) r (euclideanPlane (r•z))

def nearAngularTwist (S:Space)(T:GlobalTwist S)(i right north:Bool)(c d r:ℝ)(z:E₂):ℝ :=
  unitPhysicalAngularTwist S T i right c (nearAngularCenter north d)
    (relativeAxisTwistValue T north) (d^2) (euclideanPlane (r•z))

def nearAngularPotential (S:Space)(i right north:Bool)(c d r:ℝ)(z:E₂):ℝ :=
  r^2*(2*S.Λ*Real.exp (2*S.a (nearAngularOrbitMap S i right north c d r z)))

def NearAngularFlatInputs (S:Space)(T:GlobalTwist S)(i right north:Bool)
    (c d r m M C Nb NQ:ℝ):Prop :=
  let D:=nearAngularUnitMeridian i
  let q:=nearAngularDensity S i right north c d r
  let Q:=nearAngularPotential S i right north c d r
  let w:=nearAngularLog S i right north c d r
  let ψ:=nearAngularTwist S T i right north c d r
  IntegrableOn (fun z=>‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5) D  ∧
  (∫z in D,‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5)≤Nb  ∧
  IntegrableOn (fun z=>|Q z|^(3/2:ℝ)) D  ∧
  (∫z in D,|Q z|^(3/2:ℝ))≤NQ  ∧
  ∀z∈D,m*d≤S.V (nearAngularOrbitMap S i right north c d r z) ∧
    |w z-Real.log d|≤M ∧ |ψ z|≤C*d^2

theorem fixedSpin_nearAngular_flat_inputs {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃dmax>0,2*dmax≤min δ (1/4) ∧ ∃m>0,∃M≥0,∃C≥0,∃Nb≥0,∃NQ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ → T.J=J →
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → ∀i right north:Bool,∀c d r:ℝ,
      0<d → d≤dmax → 0<r → r≤d/8 →
      (i=true → r<S.μ*Real.pi) → (i=false → 2*r≤c ∧ c+2*r≤S.μ*Real.pi) →
      NearAngularFlatInputs S T i right north c d r m M C Nb NQ:=by
  obtain ⟨dB,hdB,Nb,hNb,HB⟩:=fixedSpin_nearAngular_logDensity_L5 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨m,hm,M,hM,C,hC,HV⟩:=fixedSpin_nearAngular_value_bounds (A:=A) hΛ hJ hδ hδπ
  obtain ⟨NQ,hNQ,HQ⟩:=fixedSpin_nearAngular_potential_moment (A:=A) hΛ hJ
  let dmax:=min dB (min δ (1/4)/2)
  have hdmax:0<dmax:=by dsimp [dmax];positivity
  have hsmall:2*dmax≤min δ (1/4):=by have H:=min_le_right dB (min δ (1/4)/2);linarith
  refine ⟨dmax,hdmax,hsmall,m,hm,M,hM,C,hC,Nb,hNb,NQ,hNQ,?_⟩
  intro S T hS hT hL hR i right north c d r hd hdm hr hrd hH hI
  have hsmall':2*d≤min δ (1/4):=by linarith
  have hI':i=false → r<c ∧ c+r<S.μ*Real.pi:=by
    intro h; constructor <;> linarith [(hI h).1,(hI h).2]
  have hd8:d≤1/8:=by linarith [hsmall'.trans (min_le_right _ _)]
  obtain ⟨hBI,hBM⟩:=HB S T hS hT hL hR i right north c d r hd
    (hdm.trans (min_le_left _ _)) hr hrd hH hI
  obtain ⟨hQI,hQM⟩:=HQ S T hS hT hL hR i right north c d r hd hd8 hr hrd hH hI'
  exact ⟨hBI,hBM,hQI,hQM,HV S T hS hT hL hR i right north c d r hd hsmall' hr hrd hH hI'⟩

/-- Actual interior Euclidean unit-ball equation and value inputs. -/
theorem NearAngularFlatInputs.interior_system {S:Space}{T:GlobalTwist S}
    {north:Bool}{c d r m M C Nb NQ:ℝ}
    (H:NearAngularFlatInputs S T false false north c d r m M C Nb NQ)
    (hd:0<d)(hd8:d≤1/8)(hr:0<r)(hrd:r≤d/8)(hc:r<c)(hc':c+r<S.μ*Real.pi)(hm:0<m):
    let q:=nearAngularDensity S false false north c d r
    let w:=nearAngularLog S false false north c d r
    let ψ:=nearAngularTwist S T false false north c d r
    let Q:=nearAngularPotential S false false north c d r
    let Tk:=fun z=>r^2*twistEnergy S T (nearAngularOrbitMap S false false north c d r z)
    let V:=fun z=>S.V (nearAngularOrbitMap S false false north c d r z)
    ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ ψ ∧
      ∀z∈ball (0:E₂) 1,AngularEuclideanSystem q w ψ Q Tk V (d^2) z ∧
        Tk z≤(4*m^4)⁻¹*angularEuclideanDot ψ ψ z ∧
        |w z-Real.log d|≤M ∧ |ψ z|≤C*d^2:=by
  have hmarg:=nearAngularCenter_margins north hd hd8 hr hrd
  have hV(z:E₂)(hz:z∈ball 0 1):m*Real.sqrt (d^2)≤
      S.V (unitPhysicalChart S false false false false c (nearAngularCenter north d) (euclideanPlane (r•z))):=by
    have h:=H.2.2.2.2 z ⟨hz,by simp⟩
    rw [Real.sqrt_sq hd.le]; exact h.1
  have HH:=unitPhysical_angular_unit_system2 S T (c:=c) (d:=nearAngularCenter north d) (relativeAxisTwistValue T north)
    hr hc hc' hmarg.1 hmarg.2 (sq_pos_of_pos hd) hm hV
  refine ⟨?_,?_,?_,?_⟩
  · exact nearAngularDensity_smooth S false false north c d r
  · exact (unitPhysicalAngularLog_smooth S false false c hr hmarg.1 hmarg.2).comp
      (euclideanPlane.contDiff.comp (contDiff_id.const_smul r))
  · exact (unitPhysicalAngularTwist_smooth S T false false c (nearAngularCenter north d)
      (relativeAxisTwistValue T north) (d^2)).comp
      (euclideanPlane.contDiff.comp (contDiff_id.const_smul r))
  · intro z hz
    have h:=HH.2.2.2 z hz
    have h' := H.2.2.2.2 z ⟨hz,by simp⟩
    exact ⟨h.2.1,h.2.2,h'.2⟩

/-- Actual unweighted three-dimensional horizon system, using the
same meridional value and source inputs and actual radial projection. -/
theorem NearAngularFlatInputs.horizon_system {S:Space}{T:GlobalTwist S}
    {right north:Bool}{d r m M C Nb NQ:ℝ}
    (H:NearAngularFlatInputs S T true right north 0 d r m M C Nb NQ)
    (hd:0<d)(hd8:d≤1/8)(hr:0<r)(hrd:r≤d/8)(hrx:r<S.μ*Real.pi)(hm:0<m):
    let P:=radialSignedFlatProjection 0
    let q:=nearAngularDensity S true right north 0 d r∘P
    let w:=nearAngularLog S true right north 0 d r∘P
    let ψ:=nearAngularTwist S T true right north 0 d r∘P
    let Q:=nearAngularPotential S true right north 0 d r∘P
    let Tk:=fun z=>r^2*twistEnergy S T (nearAngularOrbitMap S true right north 0 d r (P z))
    let V:=fun z=>S.V (nearAngularOrbitMap S true right north 0 d r (P z))
    ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ ψ ∧
      ∀z∈ball (0:E₃) 1,AngularEuclideanSystem q w ψ Q Tk V (d^2) z ∧
        Tk z≤(4*m^4)⁻¹*angularEuclideanDot ψ ψ z ∧
        |w z-Real.log d|≤M ∧ |ψ z|≤C*d^2 ∧
        ‖fderiv ℝ (fun x=>Real.log (q x)) z‖=
          ‖fderiv ℝ (fun x=>Real.log (nearAngularDensity S true right north 0 d r x)) (P z)‖:=by
  have hmarg:=nearAngularCenter_margins north hd hd8 hr hrd
  have hV(z:E₃)(hz:z∈ball 0 1):m*Real.sqrt (d^2)≤
      S.V (unitPhysicalChart S true false right false 0 (nearAngularCenter north d) (radialPoint (r•z))):=by
    have hh:=nearAngular_radial_projection hr hz
    have h:=H.2.2.2.2 _ hh.1
    rw [hh.2,Real.sqrt_sq hd.le]
    exact h.1
  have HH:=unitPhysical_angular_unit_system3 S T right (relativeAxisTwistValue T north)
    hr hrx hmarg.1 hmarg.2 (sq_pos_of_pos hd) hm hV
  have he(z:E₃):radialPoint (r•z)=euclideanPlane (r•radialSignedFlatProjection 0 z):=
    nearAngular_radialPoint_scale hr z
  simp_rw [he] at HH
  refine ⟨HH.1,HH.2.1,HH.2.2.1,?_⟩
  intro z hz
  have h:=HH.2.2.2 z hz
  have h' :=H.2.2.2.2 _ (nearAngular_radial_projection hr hz).1
  refine ⟨h.2.1,h.2.2,h'.2.1,h'.2.2,?_⟩
  have E:(nearAngularDensity S true right north 0 d r∘radialSignedFlatProjection 0)=
      fun x=>unitPhysicalQ S true false right false 0 (nearAngularCenter north d) (radialPoint (r•x)):=by
    funext x;rw [he];rfl
  rw [E]
  exact nearAngular_horizon_logDensity_gradient_eq S right north 0 d hr z h.2.1.1

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
