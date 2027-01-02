/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerSectorVEquation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalRadialLogSub
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalAxialProduct22
import Mathlib.Tactic

/-! The other sector of Theorem F lifts only the angular radius,
with the inward longitudinal coordinate strictly positive. Its
literal complementary lapse logarithm is smooth on the actual
positive density domain and satisfies the exact signed equation
there, including the collapsed angular axis. -/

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

private theorem cornerSector_partial_continuousOn {f:E₃→ℝ}{D:Set E₃}
    (hD:IsOpen D)(fs:ContDiffOn ℝ ∞ f D)(i:Fin 3):ContinuousOn (partialDeriv i f) D:=by
  intro z hz
  exact ((fs.contDiffAt (hD.mem_nhds hz)).fderiv_right (m:=∞) (by simp)).continuousAt.clm_apply
    continuousAt_const |>.continuousWithinAt

private theorem cornerSector_laplacian_continuousOn {f:E₃→ℝ}{D:Set E₃}
    (hD:IsOpen D)(fs:ContDiffOn ℝ ∞ f D):ContinuousOn (Δ f) D:=by
  intro z hz
  have H:ContinuousAt (iteratedFDeriv ℝ 2 f) z:=
    ((fs.contDiffAt (hD.mem_nhds hz)).iteratedFDeriv_right (m:=∞) (i:=2) (by simp)).continuousAt
  have E(i:Fin 3):ContinuousAt (fun w=>iteratedFDeriv ℝ 2 f w
      ![EuclideanSpace.basisFun (Fin 3) ℝ i,EuclideanSpace.basisFun (Fin 3) ℝ i]) z :=
    (ContinuousMultilinearMap.apply ℝ (fun _:Fin 2=>E₃) ℝ
      ![EuclideanSpace.basisFun (Fin 3) ℝ i,EuclideanSpace.basisFun (Fin 3) ℝ i]).continuous.continuousAt.comp H
  rw [show Δ f=fun w=>∑i:Fin 3, iteratedFDeriv ℝ 2 f w
    ![EuclideanSpace.basisFun (Fin 3) ℝ i,EuclideanSpace.basisFun (Fin 3) ℝ i] from
    funext fun w=>congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin 3) ℝ)) w]
  exact (by simpa only [Fin.sum_univ_three,Pi.add_def] using ((E 0).add (E 1)).add (E 2) :
      ContinuousAt _ z).continuousWithinAt

theorem cornerSectorEquationRHS_continuousOn_local {q f Q T:E₃→ℝ}{D:Set E₃}
    (hD:IsOpen D)(qs:ContDiffOn ℝ ∞ q D)(fs:ContDiffOn ℝ ∞ f D)(Qc:Continuous Q)(Tc:Continuous T)
    (hq:∀z∈D,0<q z)(hu:∀z∈D,0<z 2)(sgn:ℝ):
    ContinuousOn (cornerSectorEquationRHS sgn q f Q T) D:=by
  have hpc:=cornerSector_partial_continuousOn hD qs
  have hpf:=cornerSector_partial_continuousOn hD fs
  have hd:ContinuousOn (fun z=>angularEuclideanDot q f z) D:=by
    simp only [angularEuclideanDot,Fin.sum_univ_three]
    exact (((hpc 0).mul (hpf 0)).add ((hpc 1).mul (hpf 1))).add ((hpc 2).mul (hpf 2))
  have hc:Continuous (fun z:E₃=>z 2):=(EuclideanSpace.proj (2:Fin 3)).continuous
  have hci:ContinuousOn (fun z:E₃=>(z 2)⁻¹) D:=hc.continuousOn.inv₀ (fun z hz=>(hu z hz).ne')
  have hT:Continuous (fun z=>sgn*2*T z):=continuous_const.mul Tc
  unfold cornerSectorEquationRHS
  exact ((((hd.neg.div qs.continuousOn (fun z hz=>(hq z hz).ne')).sub
    (hci.mul (hpf 2))).sub (Qc.continuousOn.div_const _)).add hT.continuousOn).sub
    ((hpc 2).div (hc.continuousOn.mul qs.continuousOn) (fun z hz=>mul_ne_zero (hu z hz).ne' (hq z hz).ne'))

theorem cornerPhysical_lapseSector_equation (S:Space)(T:GlobalTwist S)(right north:Bool):
    let q0:=fun p:OrbitPlane=>cornerPhysicalDensityProfile S right north (p.2,p.1)
    let v0:=fun p:OrbitPlane=>cornerPhysicalVLog S right north (p.2,p.1)
    let q:=lift3 q0
    let ell:=lift3 (fun p=>Real.log (q0 p)-v0 p)
    let Q:=lift3 (fun p=>cornerPhysicalDensityPotential S right north (p.2,p.1))
    let Tkin:=lift3 (fun p=>twistEnergy S T (cornerPhysicalOrbit S right north (p.2,p.1)))
    let D:=cornerSectorDomain (1/4) (S.μ*Real.pi)
    ContDiffOn ℝ ∞ ell D∧∀z∈D,0<q z∧Δ ell z=cornerSectorEquationRHS 1 q ell Q Tkin z:=by
  let qP:=cornerPhysicalDensityProfile S right north
  let vP:=cornerPhysicalVLog S right north
  let QP:=cornerPhysicalDensityPotential S right north
  let A:=cornerPhysicalOrbit S right north
  let q0:=fun p:OrbitPlane=>qP (p.2,p.1)
  let v0:=fun p:OrbitPlane=>vP (p.2,p.1)
  let ell0:=fun p:OrbitPlane=>Real.log (q0 p)-v0 p
  let q:=lift3 q0
  let ell:=lift3 ell0
  let Q:=lift3 (fun p=>QP (p.2,p.1))
  let Tkin:=lift3 (fun p=>twistEnergy S T (A (p.2,p.1)))
  let D:=cornerSectorDomain (1/4) (S.μ*Real.pi)
  have hOpen:IsOpen D:=cornerSectorDomain_open _ _
  have qsP:=cornerPhysicalDensityProfile_smooth S right north
  have vsP:=cornerPhysicalVLog_smooth S right north
  have qs:ContDiff ℝ ∞ q0:=qsP.comp (contDiff_snd.prodMk contDiff_fst)
  have vs:ContDiff ℝ ∞ v0:=vsP.comp (contDiff_snd.prodMk contDiff_fst)
  have qe:∀x y,q0 (-x,y)=q0 (x,y):=fun x y=>(cornerPhysicalDensityProfile_even S right north).2 y x
  have ve:∀x y,v0 (-x,y)=v0 (x,y):=fun x y=>(cornerPhysicalVLog_even S right north).2 y x
  have qLs:ContDiff ℝ ∞ q:=lift3_smooth qs qe
  have hpos(z:E₃)(hz:z∈D):0<q z:=
    cornerPhysicalDensityProfile_pos S right north
      ⟨hz.2.1.le,hz.2.2⟩ ⟨norm_nonneg _,hz.1.trans (by linarith [Real.pi_gt_three])⟩
  have fs:ContDiffOn ℝ ∞ ell D:=by
    change ContDiffOn ℝ ∞ (fun z=>Real.log (q z)-lift3 v0 z) D
    exact (qLs.contDiffOn.log (fun z hz=>(hpos z hz).ne')).sub
      (lift3_smooth vs ve).contDiffOn
  have Qc:Continuous Q:=
    ((cornerPhysicalDensityPotential_smooth S right north).continuous.comp (continuous_snd.prodMk continuous_fst)).comp radialPoint_continuous
  have Tc:Continuous Tkin:=((twistComposition_continuous S T (cornerPhysicalOrbit_smooth S right north).continuous).comp
    (continuous_snd.prodMk continuous_fst)).comp radialPoint_continuous
  have Eq(z:E₃)(hz:z∈D)(hr:0<(radialPoint z).1):Δ ell z=cornerSectorEquationRHS 1 q ell Q Tkin z:=by
    let p:=radialPoint z
    let P:OrbitPlane:=(p.2,p.1)
    let ellP:=fun w:OrbitPlane=>Real.log (qP w)-vP w
    let e:=radialLogSubEnvelope (q0 p) q0 v0
    have hqp:0<q0 p:=hpos z hz
    have es:ContDiff ℝ ∞ e:=radialLogSubEnvelope_smooth hqp qs vs
    have he:e=ᶠ[𝓝 p]ell0:=radialLogSubEnvelope_germ hqp qs.continuous (by linarith)
    have hsw:Continuous (fun p:OrbitPlane=>(p.2,p.1)):=continuous_snd.prodMk continuous_fst
    have heP:(fun w:OrbitPlane=>e (w.2,w.1))=ᶠ[𝓝 P]ellP:=
      he.comp_tendsto hsw.continuousAt.tendsto
    have hPhys:A P∈Exterior:=cornerPhysicalOrbit_exterior S right north
      ⟨hz.2.1,hz.2.2⟩ ⟨hr,hz.1.trans (by linarith [Real.pi_gt_three])⟩
    have hA:unitPhysicalChart S true true right north 0 0=A:=by
      funext w
      change unitPhysicalChart S true true right north 0 0 w=cornerPhysicalOrbit S right north w
      rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords]
      rfl
    have hqEq:unitPhysicalQ S true true right north 0 0=qP:=funext (unitPhysicalQ_corner S right north 0 0)
    have hvg:vP=ᶠ[𝓝 P]unitPhysicalVLog S true true right north 0 0:=by
      have O:IsOpen {w:OrbitPlane | |w.2|<1/4}:=isOpen_lt continuous_snd.abs continuous_const
      filter_upwards [O.mem_nhds (show |P.2|<1/4 by rw [abs_of_pos (show 0<P.2 from hr)];exact hz.1)] with w hw
      exact cornerPhysicalVLog_eq S right north 0 0 hw.le
    have hDom:∀ᶠ w in 𝓝 P,A w∈Exterior:=
      (cornerPhysicalOrbit_smooth S right north).continuous.continuousAt.tendsto.eventually
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hPhys)
    have hX:∀ᶠ w:OrbitPlane in 𝓝 P,0<w.1:=continuous_fst.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (show 0<P.1 from hz.2.1))
    have hY:∀ᶠ w:OrbitPlane in 𝓝 P,0<w.2:=continuous_snd.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (show 0<P.2 from hr))
    have hE:ellP=ᶠ[𝓝 P]unitPhysicalLambdaLog S true true right north 0 0:=by
      filter_upwards [hDom,hX,hY,hvg] with w hw hx hy hv
      have H:=unitPhysicalLambdaLog_eq_logQ_sub S true true right north 0 0
        (p:=w) (hA.symm ▸ hw) (fun _=>hx) (fun _=>hy)
      rw [hqEq,←hv] at H
      exact H.symm
    have E:=(unitPhysical_regular_equations S T true true right north 0 0
      (p:=P) (hA.symm ▸ hPhys) (fun _=>hz.2.1) (fun _=>hr)).2.2
    rw [hqEq,hA,←flatLap_germ true true hE] at E
    have D0:orbD 0 ellP P=orbD 0 (unitPhysicalLambdaLog S true true right north 0 0) P:=
      (orbD_eventuallyEq hE 0).eq_of_nhds
    have D1:orbD 1 ellP P=orbD 1 (unitPhysicalLambdaLog S true true right north 0 0) P:=
      (orbD_eventuallyEq hE 1).eq_of_nhds
    have hdot:conformalDot 1 qP (unitPhysicalLambdaLog S true true right north 0 0) P=
        conformalDot 1 qP ellP P:=by
      change (1:ℝ)⁻¹^2*(orbD 0 qP P*orbD 0 (unitPhysicalLambdaLog S true true right north 0 0) P)+
        orbD 1 qP P*orbD 1 (unitPhysicalLambdaLog S true true right north 0 0) P=
        (1:ℝ)⁻¹^2*(orbD 0 qP P*orbD 0 ellP P)+orbD 1 qP P*orbD 1 ellP P
      rw [←D0,←D1]
    rw [hdot] at E
    have Eflat:flatRadialLaplacian true true ellP P=
        flatRadialLaplacian false true ellP P+(P.1)⁻¹*orbD 0 ellP P:=by
      unfold flatRadialLaplacian flatRadialCoefficientX
      simp
      ring
    have Etrace:flatRadialLaplacian false true ellP P=flatRadialLaplacian true false ell0 p:=by
      rw [←flatLap_germ false true heP,meridianSwap_lap es,flatLap_germ true false he]
    have hL0:orbD 0 ellP P=orbD 1 ell0 p:=by
      rw [←(orbD_eventuallyEq heP 0).eq_of_nhds,meridianSwap_orbD es]
      exact (orbD_eventuallyEq he 1).eq_of_nhds
    have hL1:orbD 1 ellP P=orbD 0 ell0 p:=by
      rw [←(orbD_eventuallyEq heP 1).eq_of_nhds,meridianSwap_orbD es]
      exact (orbD_eventuallyEq he 0).eq_of_nhds
    have hQ0:orbD 0 qP P=orbD 1 q0 p:=by rw [meridianSwap_orbD qsP];rfl
    have hQ1:orbD 1 qP P=orbD 0 q0 p:=by rw [meridianSwap_orbD qsP];rfl
    have hDS:conformalDot 1 qP ellP P=conformalDot 1 q0 ell0 p:=by
      change (1:ℝ)⁻¹^2*(orbD 0 qP P*orbD 0 ellP P)+orbD 1 qP P*orbD 1 ellP P=
        (1:ℝ)⁻¹^2*(orbD 0 q0 p*orbD 0 ell0 p)+orbD 1 q0 p*orbD 1 ell0 p
      rw [hL0,hL1,hQ0,hQ1]
      norm_num
      ring
    rw [Eflat,Etrace,hL0,hQ0,hDS] at E
    obtain ⟨hfs,hLap,hDot,hpe,hpq⟩:=lift3_local_logSub_trace qs qe vs ve hqp hr
    change Δ ell z=_
    rw [cornerSectorEquationRHS]
    change Δ ell z= -angularEuclideanDot q ell z/q z-(z 2)⁻¹*partialDeriv 2 ell z-
      Q z/2+1*2*Tkin z-partialDeriv 2 q z/(z 2*q z)
    have hDot':angularEuclideanDot q ell z=conformalDot 1 q0 ell0 p:=hDot
    rw [hLap,hDot',hpe,hpq]
    change flatRadialLaplacian true false ell0 p=
      -conformalDot 1 q0 ell0 p/q0 p-(p.2)⁻¹*orbD 1 ell0 p-QP P/2+
        1*2*twistEnergy S T (A P)-orbD 1 q0 p/(p.2*q0 p)
    change flatRadialLaplacian true false ell0 p+(p.2)⁻¹*orbD 1 ell0 p+
        conformalDot 1 q0 ell0 p/q0 p= -QP P/2+2*twistEnergy S T (A P)-orbD 1 q0 p/(p.2*q0 p) at E
    linear_combination E
  have hAE:Δ ell=ᵐ[(volume:Measure E₃).restrict D]cornerSectorEquationRHS 1 q ell Q Tkin:=by
    filter_upwards [ae_restrict_mem hOpen.measurableSet,
      ae_restrict_of_ae radialSignedFlatProjection3_normal_ae_ne_zero] with z hz hr
    have H:0<(radialPoint z).1:=by
      have hE:(radialSignedFlatProjection 0 z) 0=(radialPoint z).1:=by rw [radialSignedFlatProjection3_eq];rfl
      exact lt_of_le_of_ne (norm_nonneg _) (by rw [←hE];exact Ne.symm hr)
    exact Eq z hz H
  have EE:EqOn (Δ ell) (cornerSectorEquationRHS 1 q ell Q Tkin) D:=
    Measure.eqOn_open_of_ae_eq hAE hOpen (cornerSector_laplacian_continuousOn hOpen fs)
      (cornerSectorEquationRHS_continuousOn_local hOpen qLs.contDiffOn fs Qc Tc hpos (fun z hz=>hz.2.1) 1)
  exact ⟨fs,fun z hz=>⟨hpos z hz,EE hz⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
