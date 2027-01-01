/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonAreaCompetitors
import Mathlib.Tactic

  /-! # Equality of the true stable marginal-horizon lapse collar

The monotonicity of H/U starts from its proved limiting value zero,
and the actual area distance supplies the reverse area inequality.
Thus the whole collar has equal area and its actual second form
and normal twist vanish. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

def inverseLogTime (_F:MarginalHorizonGraph S x d) (s t:ℝ):OrbitPlane:=(s,Real.log t/marginalKappa S x)

theorem inverseLogTime_mem {s t:ℝ}(hs:s∈Ioo 0 Real.pi)(ht:t∈Ioo 0 F.δ):
    F.inverseLogTime s t∈F.logTimeDomain:=by
  exact ⟨hs,(div_lt_div_iff_of_pos_right (marginalKappa_pos S x)).2 (Real.log_lt_log ht.1 ht.2)⟩

theorem logTimePoint_inverseLogTime {s t:ℝ}(ht:0<t):
    F.logTimePoint (F.inverseLogTime s t)=(s,t):=by
  unfold logTimePoint inverseLogTime
  congr 1
  rw [show marginalKappa S x*(Real.log t/marginalKappa S x)=Real.log t by
    field_simp [(marginalKappa_pos S x).ne'],Real.exp_log ht]

theorem regularExpansion_deriv (W:GlobalTwist S){s t:ℝ}(hs:s∈Ioo 0 Real.pi)
    (ht:t∈Ioo 0 F.δ)(hx:x=0∨x=Real.pi):
    HasDerivAt (fun r=>F.regularExpansion (s,r))
      ((-lapseFlowSecondFormSq S W F.normalFlow (F.inverseLogTime s t)-
        2*(lapseFlowTwistNormal S W F.normalFlow (F.inverseLogTime s t))^2)/(marginalKappa S x*t)) t:=by
  let z:=F.inverseLogTime s t
  have E:HasDerivAt (fun r=>Real.log r/marginalKappa S x) (t⁻¹/marginalKappa S x) t:=
    (Real.hasDerivAt_log ht.1.ne').div_const _
  have D:HasDerivAt (fun τ=>lapseFlowExpansion S W F.normalFlow (s,τ)) _ (Real.log t/marginalKappa S x):=
    (F.normalFlow_rates W (F.inverseLogTime_mem hs ht) hx).1
  have H:=D.comp t E
  have H':HasDerivAt (fun r=>lapseFlowExpansion S W F.normalFlow (F.inverseLogTime s r)) _ t:=H
  have hEq:(fun r=>lapseFlowExpansion S W F.normalFlow (F.inverseLogTime s r))=ᶠ[𝓝 t]
      (fun r=>F.regularExpansion (s,r)):=by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    rw [F.normalFlow_expansion_eq W (F.inverseLogTime_mem hs hr) hx,F.logTimePoint_inverseLogTime hr.1]
  convert H'.congr_of_eventuallyEq hEq.symm using 1
  field_simp [(marginalKappa_pos S x).ne',ht.1.ne']

theorem regularExpansion_antitone (W:GlobalTwist S){s:ℝ}(hs:s∈Ioo 0 Real.pi)(hx:x=0∨x=Real.pi):
    AntitoneOn (fun t=>F.regularExpansion (s,t)) (Ioo 0 F.δ):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · intro t ht;exact (F.regularExpansion_deriv W hs ht hx).continuousAt.continuousWithinAt
  · intro t ht; rw [isOpen_Ioo.interior_eq] at ht
    exact (F.regularExpansion_deriv W hs ht hx).differentiableAt.differentiableWithinAt
  · intro t ht;rw [isOpen_Ioo.interior_eq] at ht
    rw [(F.regularExpansion_deriv W hs ht hx).deriv]
    have A:0≤lapseFlowSecondFormSq S W F.normalFlow (F.inverseLogTime s t):=by
      unfold lapseFlowSecondFormSq;positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (lapseFlowTwistNormal S W F.normalFlow (F.inverseLogTime s t))])
      (mul_nonneg (marginalKappa_pos S x).le ht.1.le)

theorem regularExpansion_nonpos (W:GlobalTwist S){s t:ℝ}(hs:s∈Ioo 0 Real.pi)
    (ht:t∈Ioo 0 F.δ)(hx:x=0∨x=Real.pi)(hn:graphJacobiResidual S x d s=0):
    F.regularExpansion (s,t)≤0:=by
  apply ge_of_tendsto (F.regularExpansion_limit hs hx hn)
  have A:∀ᶠ r in 𝓝[>] (0:ℝ),r∈Ioi 0:=self_mem_nhdsWithin
  have B:∀ᶠ r in 𝓝[>] (0:ℝ),r<t:=
    (eventually_lt_nhds ht.1).filter_mono nhdsWithin_le_nhds
  filter_upwards [A,B] with r hr hr'
  exact F.regularExpansion_antitone W hs hx ⟨hr,hr'.trans ht.2⟩ ht hr'.le

theorem characteristicDensity_le_initial (W:GlobalTwist S){s t:ℝ}(hs:s∈Ioo 0 Real.pi)
    (ht:t∈Ioo 0 F.δ)(hx:x=0∨x=Real.pi)(hn:graphJacobiResidual S x d s=0):
    F.characteristicDensity (s,t)≤F.characteristicDensity (s,0):=by
  let a:=fun r=>F.characteristicDensity (s,r)
  have reg(r:ℝ)(hr:r∈Icc 0 t):ContDiffAt ℝ ∞ F.characteristicDensity (s,r):=
    F.characteristicDensity_regular (F.source_sub
      (show (s,r)∈graphProjectionDomain F.δ from
        ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,
          (neg_lt_zero.mpr F.δ_pos).trans_le hr.1,hr.2.trans_lt ht.2⟩))
  have M:AntitoneOn a (Icc 0 t):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro r hr
      exact (((reg r hr).comp r (contDiffAt_const.prodMk contDiffAt_id)).continuousAt).continuousWithinAt
    · intro r hr; rw [interior_Icc] at hr
      exact ((orbitD_time_section ((reg r (Ioo_subset_Icc_self hr)).differentiableAt (by simp))).differentiableAt).differentiableWithinAt
    · intro r hr;rw [interior_Icc] at hr
      rw [(orbitD_time_section ((reg r (Ioo_subset_Icc_self hr)).differentiableAt (by simp))).deriv]
      have hr':r∈Ioo 0 F.δ:=⟨hr.1,hr.2.trans ht.2⟩
      have e:=F.regularExpansion_nonpos W hs hr' hx hn
      have u:0<S.U (F.physical (s,r)):=U_pos S (F.physical_interior ⟨hs,hr'⟩ hx)
      have b:0<F.characteristicDensity (s,r):=F.characteristicDensity_pos ⟨hs,hr'⟩ hx
      unfold regularExpansion at e
      have P:0<(S.U (F.physical (s,r)))^2*F.characteristicDensity (s,r):=by positivity
      have h: marginalKappa S x*r*orbitD 1 F.characteristicDensity (s,r)≤0:=
        ((div_nonpos_iff.mp e).resolve_left (fun h=>P.not_ge h.2)).1
      exact nonpos_of_mul_nonpos_right h (mul_pos (marginalKappa_pos S x) hr.1)
  exact M ⟨le_rfl,ht.1.le⟩ ⟨ht.1.le,le_rfl⟩ ht.1.le

theorem marginal_area_density_equality (W:GlobalTwist S)(hx:minimumHorizon S x)
    (hn:∀s∈Icc 0 Real.pi,graphJacobiResidual S x d s=0){t:ℝ}(ht:t∈Ioo 0 F.δ):
    (∫s in (0:ℝ)..Real.pi,F.characteristicDensity (s,t))=
      (∫s in (0:ℝ)..Real.pi,F.characteristicDensity (s,0)) ∧
    ∀s∈Ioo 0 Real.pi,F.characteristicDensity (s,t)=F.characteristicDensity (s,0):=by
  have h0:(0:ℝ)∈Ioo (-F.δ) F.δ:=⟨neg_lt_zero.mpr F.δ_pos,F.δ_pos⟩
  have ht':t∈Ioo (-F.δ) F.δ:=⟨(neg_lt_zero.mpr F.δ_pos).trans ht.1,ht.2⟩
  let D:=fun s=>F.characteristicDensity (s,0)-F.characteristicDensity (s,t)
  have C:ContinuousOn D (Icc 0 Real.pi):=
    (F.characteristicDensity_continuousOn h0).sub (F.characteristicDensity_continuousOn ht')
  have I:IntegrableOn D (Ioo 0 Real.pi):=(C.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have nn:∀ᵐs∂(volume.restrict (Ioo (0:ℝ) Real.pi)),0≤D s:=by
    apply (ae_restrict_mem measurableSet_Ioo).mono
    intro s hs
    exact sub_nonneg.mpr (F.characteristicDensity_le_initial W hs ht hx.1 (hn s (Ioo_subset_Icc_self hs)))
  have A:(∫s in Ioo (0:ℝ) Real.pi,D s)=
      (∫s in (0:ℝ)..Real.pi,F.characteristicDensity (s,0))-
      (∫s in (0:ℝ)..Real.pi,F.characteristicDensity (s,t)) := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le Real.pi_pos.le]
    exact intervalIntegral.integral_sub
      ((F.characteristicDensity_continuousOn h0).intervalIntegrable_of_Icc Real.pi_pos.le)
      ((F.characteristicDensity_continuousOn ht').intervalIntegrable_of_Icc Real.pi_pos.le)
  have z:(∫s in Ioo (0:ℝ) Real.pi,D s)=0:=
    le_antisymm (A.trans_le (sub_nonpos.mpr (F.actual_area_minimum_lower W hx ht))) (integral_nonneg_of_ae nn)
  refine ⟨by linarith only [A,z],?_⟩
  have ae:D=ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)] fun _=>0:=
    (integral_eq_zero_iff_of_nonneg_ae nn I).mp z
  have Eq:=Measure.eqOn_open_of_ae_eq ae isOpen_Ioo
    (C.mono Ioo_subset_Icc_self) continuous_const.continuousOn
  intro s hs
  exact (sub_eq_zero.mp (Eq hs)).symm

theorem marginalHorizon_rigid (W:GlobalTwist S)(hx:minimumHorizon S x)
    (hn:∀s∈Icc 0 Real.pi,graphJacobiResidual S x d s=0):
    (∀t∈Ioo 0 F.δ,(∫s in (0:ℝ)..Real.pi,F.characteristicDensity (s,t))=
      ∫s in (0:ℝ)..Real.pi,F.characteristicDensity (s,0)) ∧
    ∀z∈F.logTimeDomain,lapseFlowMean S W F.normalFlow z=0∧
      lapseFlowSecondFormSq S W F.normalFlow z=0∧
      lapseFlowTwistNormal S W F.normalFlow z=0∧lapseFlowAngular S F.normalFlow z=0:=by
  have Eq(t:ℝ)(ht:t∈Ioo 0 F.δ):=F.marginal_area_density_equality W hx hn ht
  refine ⟨fun t ht=>(Eq t ht).1,?_⟩
  have H(z:OrbitPlane)(hz:z∈F.logTimeDomain):lapseFlowMean S W F.normalFlow z=0:=by
    have hs:z.1∈Ioo 0 Real.pi:=hz.1
    have D:HasDerivAt (fun τ=>lapseFlowDensity S W F.normalFlow (z.1,τ)) 0 z.2:=
      (hasDerivAt_const z.2 (F.characteristicDensity (z.1,0))).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Iio.mem_nhds hz.2] with τ hτ
        have h:(z.1,τ)∈F.logTimeDomain:=⟨hs,hτ⟩
        rw [F.normalFlow_density_eq W h hx.1]
        exact (Eq (F.logTimePoint (z.1,τ)).2 (F.logTimePoint_mem h).2).2 z.1 hs)
    have E: S.U (F.normalFlow z)*lapseFlowMean S W F.normalFlow z*lapseFlowDensity S W F.normalFlow z=0:=
      (F.normalFlow_rates W hz hx.1).2.unique D
    have p:0<lapseFlowDensity S W F.normalFlow z:=by
      rw [F.normalFlow_density_eq W hz hx.1]
      exact F.characteristicDensity_pos (F.logTimePoint_mem hz) hx.1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_right p.ne')).resolve_left
      (U_pos S (F.normalFlow_interior hz hx.1)).ne'
  intro z hz
  have R(τ:ℝ)(hτ:τ∈Iio (Real.log F.δ/marginalKappa S x)):lapseFlowExpansion S W F.normalFlow (z.1,τ)=0:=
    (mul_eq_zero.mp (H (z.1,τ) ⟨hz.1,hτ⟩)).resolve_left
      (U_pos S (F.normalFlow_interior (show (z.1,τ)∈F.logTimeDomain from ⟨hz.1,hτ⟩) hx.1)).ne'
  have D:HasDerivAt (fun τ=>lapseFlowExpansion S W F.normalFlow (z.1,τ)) 0 z.2:=
    (hasDerivAt_const z.2 (0:ℝ)).congr_of_eventuallyEq
      ((show ∀ᶠ τ in 𝓝 z.2,τ∈Iio (Real.log F.δ/marginalKappa S x) from isOpen_Iio.mem_nhds hz.2).mono R)
  have E:=(F.normalFlow_rates W hz hx.1).1.unique D
  have A:0≤lapseFlowSecondFormSq S W F.normalFlow z:=by unfold lapseFlowSecondFormSq;positivity
  have B:0≤(lapseFlowTwistNormal S W F.normalFlow z)^2:=sq_nonneg _
  have hII:lapseFlowSecondFormSq S W F.normalFlow z=0:=by linarith only [E,A,B]
  have hB:lapseFlowTwistNormal S W F.normalFlow z=0:=by nlinarith only [E,A,B]
  have hAngular:lapseFlowAngular S F.normalFlow z=0:=by
    unfold lapseFlowSecondFormSq at hII
    nlinarith only [hII,sq_nonneg (lapseFlowMean S W F.normalFlow z-lapseFlowAngular S F.normalFlow z)]
  exact ⟨H z hz,hII,hB,hAngular⟩

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
