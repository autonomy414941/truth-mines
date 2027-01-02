/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialHolderComplete
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalAxialProduct22
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveAngularLift
import Mathlib.Tactic

/-! Theorem F, the sector with large angular coordinate. Only the
inward longitudinal coordinate is lifted into a two-dimensional
radial block. The other coordinate remains strictly positive, so the
one remaining singular coefficient is a genuine smooth local drift. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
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

def cornerSectorDomain (L a:ℝ):Set E₃:=
  {z| ‖radialProj z‖<L∧0<z 2∧z 2<a}

theorem cornerSectorDomain_open (L a:ℝ):IsOpen (cornerSectorDomain L a):=
  (isOpen_lt radialProj.continuous.norm continuous_const).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (2:Fin 3)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (2:Fin 3)).continuous continuous_const))

def cornerSectorEquationRHS (sgn:ℝ)(q f Q T:E₃→ℝ)(z:E₃):ℝ:=
  -angularEuclideanDot q f z/q z-(z 2)⁻¹*partialDeriv 2 f z-Q z/2+
    sgn*2*T z-partialDeriv 2 q z/(z 2*q z)

private theorem cornerSector_partial_continuous {f:E₃→ℝ}(fs:ContDiff ℝ ∞ f)(i:Fin 3):
    Continuous (partialDeriv i f):=
  ((fs.fderiv_right (m:=∞) (by simp)).continuous.clm_apply continuous_const)

theorem cornerSectorEquationRHS_continuousOn {q f Q T:E₃→ℝ}{D:Set E₃}
    (qs:ContDiff ℝ ∞ q)(fs:ContDiff ℝ ∞ f)(Qc:Continuous Q)(Tc:Continuous T)
    (hq:∀z∈D,0<q z)(hu:∀z∈D,0<z 2)(sgn:ℝ):
    ContinuousOn (cornerSectorEquationRHS sgn q f Q T) D:=by
  have hd:Continuous (fun z=>angularEuclideanDot q f z):=by
    unfold angularEuclideanDot
    exact continuous_finsetSum _ (fun i _=>(cornerSector_partial_continuous qs i).mul (cornerSector_partial_continuous fs i))
  have hc:Continuous (fun z:E₃=>z 2):=(EuclideanSpace.proj (2:Fin 3)).continuous
  have hci:ContinuousOn (fun z:E₃=>(z 2)⁻¹) D:=hc.continuousOn.inv₀ (fun z hz=>(hu z hz).ne')
  have hT:Continuous (fun z=>sgn*2*T z):=continuous_const.mul Tc
  unfold cornerSectorEquationRHS
  exact ((((hd.continuousOn.neg.div qs.continuous.continuousOn (fun z hz=>(hq z hz).ne')).sub
    (hci.mul (cornerSector_partial_continuous fs 2).continuousOn)).sub (Qc.continuousOn.div_const _)).add
    hT.continuousOn).sub
    ((cornerSector_partial_continuous qs 2).continuousOn.div
      (hc.mul qs.continuous).continuousOn (fun z hz=>mul_ne_zero (hu z hz).ne' (hq z hz).ne'))

theorem cornerPhysical_axialSector_equation (S:Space)(T:GlobalTwist S)(right north:Bool):
    let q:=lift3 (cornerPhysicalDensityProfile S right north)
    let v:=lift3 (cornerPhysicalVLog S right north)
    let Q:=lift3 (cornerPhysicalDensityPotential S right north)
    let Tkin:=lift3 (twistEnergy S T∘cornerPhysicalOrbit S right north)
    ∀z∈cornerSectorDomain (S.μ*Real.pi) (1/4),
      0<q z∧Δ v z=cornerSectorEquationRHS (-1) q v Q Tkin z:=by
  let q0:=cornerPhysicalDensityProfile S right north
  let v0:=cornerPhysicalVLog S right north
  let Q0:=cornerPhysicalDensityPotential S right north
  let A:=cornerPhysicalOrbit S right north
  let q:=lift3 q0
  let v:=lift3 v0
  let Q:=lift3 Q0
  let Tkin:=lift3 (twistEnergy S T∘A)
  let D:=cornerSectorDomain (S.μ*Real.pi) (1/4)
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have vs:=cornerPhysicalVLog_smooth S right north
  have ve:=cornerPhysicalVLog_even S right north
  have qLs:ContDiff ℝ ∞ q:=lift3_smooth qs qe.1
  have vLs:ContDiff ℝ ∞ v:=lift3_smooth vs ve.1
  have Qc:Continuous Q:=(cornerPhysicalDensityPotential_smooth S right north).continuous.comp radialPoint_continuous
  have Tc:Continuous Tkin:=(twistComposition_continuous S T (cornerPhysicalOrbit_smooth S right north).continuous).comp radialPoint_continuous
  have hpos(z:E₃)(hz:z∈D):0<q z:=
    cornerPhysicalDensityProfile_pos S right north ⟨norm_nonneg _,hz.1⟩
      ⟨hz.2.1.le,hz.2.2.trans (by linarith [Real.pi_gt_three])⟩
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient vs ve.1
  obtain ⟨h,hs,he,hh⟩:=even_normal_derivative_quotient qs qe.1
  have Eq(z:E₃)(hz:z∈D)(hr:0<(radialPoint z).1):Δ v z=cornerSectorEquationRHS (-1) q v Q Tkin z:=by
    let p:=radialPoint z
    have hPhys:A p∈Exterior:=cornerPhysicalOrbit_exterior S right north
      ⟨hr,hz.1⟩ ⟨hz.2.1,hz.2.2.trans (by linarith [Real.pi_gt_three])⟩
    have hA:unitPhysicalChart S true true right north 0 0 p=A p:=by
      change unitPhysicalChart S true true right north 0 0 p=cornerPhysicalOrbit S right north p
      rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords]
      rfl
    have hqEq:unitPhysicalQ S true true right north 0 0=q0:=funext (unitPhysicalQ_corner S right north 0 0)
    have hvg:v0=ᶠ[𝓝 p]unitPhysicalVLog S true true right north 0 0:=by
      have O:IsOpen {w:OrbitPlane | |w.2|<1/4}:=isOpen_lt continuous_snd.abs continuous_const
      filter_upwards [O.mem_nhds (show |p.2|<1/4 by rw [abs_of_pos (show 0<p.2 from hz.2.1)];exact hz.2.2)] with w hw
      exact cornerPhysicalVLog_eq S right north 0 0 hw.le
    have E:=(unitPhysical_regular_equations S T true true right north 0 0
      (p:=p) (hA.symm ▸ hPhys) (fun _=>hr) (fun _=>hz.2.1)).1
    rw [hqEq,hA,←flatLap_germ true true hvg] at E
    have D0:orbD 0 v0 p=orbD 0 (unitPhysicalVLog S true true right north 0 0) p:=
      (orbD_eventuallyEq hvg 0).eq_of_nhds
    have D1:orbD 1 v0 p=orbD 1 (unitPhysicalVLog S true true right north 0 0) p:=
      (orbD_eventuallyEq hvg 1).eq_of_nhds
    have hdot:conformalDot 1 q0 (unitPhysicalVLog S true true right north 0 0) p=
        conformalDot 1 q0 v0 p:=by
      change (1:ℝ)⁻¹^2*(orbD 0 q0 p*orbD 0 (unitPhysicalVLog S true true right north 0 0) p)+
        orbD 1 q0 p*orbD 1 (unitPhysicalVLog S true true right north 0 0) p=
        (1:ℝ)⁻¹^2*(orbD 0 q0 p*orbD 0 v0 p)+orbD 1 q0 p*orbD 1 v0 p
      rw [←D0,←D1]
    rw [hdot] at E
    have Eflat:flatRadialLaplacian true true v0 p=
        flatRadialLaplacian true false v0 p+(p.2)⁻¹*orbD 1 v0 p:=by
      unfold flatRadialLaplacian flatRadialCoefficientY
      simp
    rw [Eflat] at E
    have hLap:Δ v z=flatRadialLaplacian true false v0 p:=by
      change Δ (lift3 v0) z=_
      rw [lift3_laplacian_regular vs ve.1 gs ge hg,regularLift3Trace_eq gs hg hr]
    have hDot:angularEuclideanDot q v z=conformalDot 1 q0 v0 p:=by
      unfold angularEuclideanDot
      rw [lift3_gradientDot_regular qs qe.1 vs ve.1]
      change orbD 0 q0 p*orbD 0 v0 p+orbD 1 q0 p*orbD 1 v0 p=
        (1:ℝ)⁻¹^2*(orbD 0 q0 p*orbD 0 v0 p)+orbD 1 q0 p*orbD 1 v0 p
      norm_num
    have hpv:partialDeriv 2 v z=orbD 1 v0 p:=by
      rw [lift3_partial_regular vs hg];rfl
    have hpq:partialDeriv 2 q z=orbD 1 q0 p:=by
      rw [lift3_partial_regular qs hh];rfl
    rw [hLap,cornerSectorEquationRHS,hDot,hpv,hpq]
    change flatRadialLaplacian true false v0 p=
       -conformalDot 1 q0 v0 p/q0 p-(p.2)⁻¹*orbD 1 v0 p-Q0 p/2+
        (-1)*2*twistEnergy S T (A p)-orbD 1 q0 p/(p.2*q0 p)
    change flatRadialLaplacian true false v0 p+(p.2)⁻¹*orbD 1 v0 p+
        conformalDot 1 q0 v0 p/q0 p= -Q0 p/2-2*twistEnergy S T (A p)-orbD 1 q0 p/(p.2*q0 p) at E
    linear_combination E
  have hAE:Δ v=ᵐ[(volume:Measure E₃).restrict D] cornerSectorEquationRHS (-1) q v Q Tkin:=by
    have hOpen:IsOpen D:=cornerSectorDomain_open _ _
    filter_upwards [ae_restrict_mem hOpen.measurableSet,
      ae_restrict_of_ae radialSignedFlatProjection3_normal_ae_ne_zero] with z hz hr
    have H:0<(radialPoint z).1:=by
      have hE:(radialSignedFlatProjection 0 z) 0=(radialPoint z).1:=by rw [radialSignedFlatProjection3_eq];rfl
      exact lt_of_le_of_ne (norm_nonneg _) (by rw [←hE];exact Ne.symm hr)
    exact Eq z hz H
  have EE:EqOn (Δ v) (cornerSectorEquationRHS (-1) q v Q Tkin) D:=
    Measure.eqOn_open_of_ae_eq hAE (cornerSectorDomain_open _ _)
      (euclideanWeakSchauder_laplacian_continuous (vLs.of_le (by simp))).continuousOn
      (cornerSectorEquationRHS_continuousOn qLs vLs Qc Tc hpos (fun z hz=>hz.2.1) (-1))
  exact fun z hz=>⟨hpos z hz,EE hz⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
