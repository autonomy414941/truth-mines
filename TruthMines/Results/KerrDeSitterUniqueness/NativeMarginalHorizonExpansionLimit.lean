/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonDensityJets
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonDensityJets
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # Actual lapse expansion tends to zero at the marginal horizon

The characteristic area density is the physical meridional area
speed. The logarithmic-time expansion is exactly κ t D_t/(U²D).
The true Jacobi residual kills the second initial jet of D, and
the regular smooth lapse factorization gives a nonzero U/t limit.
Consequently the actual H/U tends to zero from within the collar,
rather than being imposed as an initial boundary value. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

theorem physical_characteristic_density (W:GlobalTwist S){w:OrbitPlane}
    (hw:w∈graphProjectionDomain F.δ)
    (hp:F.physical w∈closedOrbitRect2):
    areaSpeed S.μ (comparisonFields S W) (F.physical w) (planeD 0 F.physical w)=
      F.characteristicDensity w := by
  have N:0≤meridianDensity S (F.physical w):=by
    unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2)
      (vProfile_pos S _).le) (Real.exp_nonneg _)
  have J:0<orbitD 0 (graphCharY F.X) w:=(F.project_pos w (F.source_proj_closed hw)).1
  rw [F.physical_s_direction hw,areaSpeed_smul S.μ (comparisonFields S W) _ _ J.le]
  unfold areaSpeed characteristicDensity physicalSpan physicalGraphNorm
  change orbitD 0 (graphCharY F.X) w*(|meridianDensity S (F.physical w)| *
    Real.sqrt ((S.μ*(horizonInwardSign x*(w.2*graphCharP F.X w)/S.μ))^2+1^2))=_
  rw [abs_of_nonneg N,show S.μ*(horizonInwardSign x*(w.2*graphCharP F.X w)/S.μ)=
    horizonInwardSign x*(w.2*graphCharP F.X w) by field_simp [S.μ_pos.ne'],mul_pow,
    horizonInwardSign_sq,one_mul,mul_pow,one_pow,add_comm]
  ring

theorem normalFlow_density_eq (W:GlobalTwist S){z:OrbitPlane}(hz:z∈F.logTimeDomain)
    (hx:x=0∨x=Real.pi):
    lapseFlowDensity S W F.normalFlow z=F.characteristicDensity (F.logTimePoint z) := by
  unfold lapseFlowDensity normalFlow
  rw [show planeD 0 (fun w=>F.physical (F.logTimePoint w)) z=planeD 0 F.physical (F.logTimePoint z) from
    F.normalFlow_space_derivative hz]
  have hp:=F.physical_interior (F.logTimePoint_mem hz) hx
  exact F.physical_characteristic_density W (F.logTimePoint_source hz)
    ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩

theorem characteristicDensity_pos {w:OrbitPlane}(hw:w∈Ioo 0 Real.pi×ˢIoo 0 F.δ)
    (hx:x=0∨x=Real.pi):0<F.characteristicDensity w:=by
  have hp:=F.physical_interior hw hx
  have hW:w∈graphProjectionDomain F.δ:=⟨⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,
    (neg_lt_zero.mpr F.δ_pos).trans hw.2.1,hw.2.2⟩
  unfold characteristicDensity meridianDensity physicalGraphNorm
  exact mul_pos (mul_pos (mul_pos (V_pos S hp) (Real.exp_pos _)) (Real.sqrt_pos.mpr (by positivity)))
    (F.project_pos w (F.source_proj_closed hW)).1

/-- The expression for H/U in regular time. -/
def regularExpansion (z:OrbitPlane):ℝ:=
  marginalKappa S x*z.2*orbitD 1 F.characteristicDensity z/
    ((S.U (F.physical z))^2*F.characteristicDensity z)

theorem normalFlow_expansion_eq (W:GlobalTwist S){z:OrbitPlane}(hz:z∈F.logTimeDomain)
    (hx:x=0∨x=Real.pi):
    lapseFlowExpansion S W F.normalFlow z=F.regularExpansion (F.logTimePoint z) := by
  let E:=lapseFlowSquaredSpeed S W F.normalFlow
  let D:=F.characteristicDensity
  let w:=F.logTimePoint z
  have win:∀ᶠ a in 𝓝 z,a∈F.logTimeDomain:=
    (isOpen_Ioo.prod isOpen_Iio).mem_nhds hz
  have e:E=ᶠ[𝓝 z] fun a=>D (F.logTimePoint a)^2:=by
    filter_upwards [win] with a ha
    have h:=areaSpeed_sq S.μ (comparisonFields S W)
      (show 0<S.V (F.normalFlow a) from V_pos S (F.normalFlow_interior ha hx)) (planeD 0 F.normalFlow a)
    change lapseFlowDensity S W F.normalFlow a ^2=E a at h
    rw [F.normalFlow_density_eq W ha hx] at h
    exact h.symm
  have dc:=F.characteristicDensity_regular (F.source_sub (F.logTimePoint_source hz))
  have c:ContDiffAt ℝ ∞ F.logTimePoint z:=
    contDiffAt_fst.prodMk ((contDiffAt_const.mul contDiffAt_snd).exp)
  have de:DifferentiableAt ℝ (fun a=>D (F.logTimePoint a)^2) z:=
    (((dc.comp z c).pow 2).differentiableAt (by simp))
  have d0:=orbitD_time_section (dc.differentiableAt (by simp))
  have T:=((hasDerivAt_id z.2).const_mul (marginalKappa S x)).exp
  have A:=d0.comp z.2 T
  have B:=A.pow 2
  have dd:orbitD 1 (fun a=>D (F.logTimePoint a)^2) z=
      2*D w*(marginalKappa S x*w.2*orbitD 1 D w) := by
    change HasDerivAt (fun r=>D (F.logTimePoint (z.1,r))^2) _ z.2 at B
    have eq:=(orbitD_time_section de).unique B
    simpa [Function.comp_def,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,logTimePoint,w,D,mul_comm,mul_left_comm,mul_assoc] using eq
  have dE:orbitD 1 E z=2*D w*(marginalKappa S x*w.2*orbitD 1 D w):=by
    unfold orbitD
    rw [e.fderiv_eq]
    exact dd
  have E0:E z=D w^2:=e.self_of_nhds
  unfold lapseFlowExpansion regularExpansion
  change orbitD 1 E z/(2*(S.U (F.physical w))^2*E z)=
    marginalKappa S x*w.2*orbitD 1 D w/((S.U (F.physical w))^2*D w)
  rw [dE,E0]
  have u0:S.U (F.physical w)≠0:=(U_pos S (F.normalFlow_interior hz hx)).ne'
  have d0:D w≠0:=(F.characteristicDensity_pos (F.logTimePoint_mem hz) hx).ne'
  field_simp [u0,d0]

/-- Actual positive first-order lapse coefficient at t=0. -/
theorem lapse_div_time_limit {s:ℝ}(hs:s∈Ioo 0 Real.pi)(hx:x=0∨x=Real.pi):
    Tendsto (fun t=>S.U (F.physical (s,t))/t) (𝓝[>] (0:ℝ))
      (𝓝 (d s*marginalKappa S x*Real.exp (S.a (x,s)))) := by
  let B:=fun t=>graphCharV F.X (s,t)*
    (marginalKappa S x+(t*graphCharV F.X (s,t))^2*
      F.C (graphCharY F.X (s,t),t*graphCharV F.X (s,t)))*Real.exp (S.a (F.physical (s,t)))
  have hs':s∈Icc (-1) (Real.pi+1):=⟨by linarith [hs.1],by linarith [hs.2]⟩
  have reg:=F.family.regular (s,0) ⟨hs',neg_lt_zero.mpr F.family.time_pos,F.family.time_pos⟩
  have vC:ContinuousAt (fun t=>graphCharV F.X (s,t)) 0:=
    reg.snd.snd.fst.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have yC:ContinuousAt (fun t=>graphCharY F.X (s,t)) 0:=
    reg.snd.fst.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have rC:ContinuousAt (fun t=>t*graphCharV F.X (s,t)) 0:=continuousAt_id.mul vC
  have cC:ContinuousAt (fun t=>F.C (graphCharY F.X (s,t),t*graphCharV F.X (s,t))) 0:=
    F.C_smooth.continuous.continuousAt.comp (yC.prodMk rC)
  have aC:ContinuousAt (fun t=>Real.exp (S.a (F.physical (s,t)))) 0:=
    Real.continuous_exp.continuousAt.comp (((S.a_smooth.continuous.continuousAt.comp (F.physical_regular
      (show (s,0)∈graphCharSource F.ε from ⟨hs',neg_lt_zero.mpr F.family.time_pos,F.family.time_pos⟩)).continuousAt).comp
        (continuous_const.prodMk continuous_id).continuousAt))
  have BC:ContinuousAt B 0:=
    (vC.mul (continuousAt_const.add ((rC.pow 2).mul cC))).mul aC
  have B0:B 0=d s*marginalKappa S x*Real.exp (S.a (x,s)):=by
    unfold B graphCharV
    rw [F.family.initial s hs',F.physical_initial hs']
    simp [graphCharInitial]
  have lim:=BC.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  rw [B0] at lim
  apply lim.congr'
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioi 0 from self_mem_nhdsWithin] with t ht
  have E:=marginalLapse_factor_literal S hx (graphCharY F.X (s,t)) (t*graphCharV F.X (s,t))
  rw [F.C_eq] at E
  change S.U (F.physical (s,t))*Real.exp (-S.a (F.physical (s,t)))=
    (t*graphCharV F.X (s,t))*(marginalKappa S x+(t*graphCharV F.X (s,t))^2*
      F.C (graphCharY F.X (s,t),t*graphCharV F.X (s,t))) at E
  rw [Real.exp_neg] at E
  have h:0<t:=ht
  unfold B
  field_simp [h.ne',(Real.exp_pos _).ne'] at E ⊢
  linear_combination -E

theorem regularExpansion_limit {s:ℝ}(hs:s∈Ioo 0 Real.pi)(hx:x=0∨x=Real.pi)
    (hn:graphJacobiResidual S x d s=0):
    Tendsto (fun t=>F.regularExpansion (s,t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let a:=fun t=>F.characteristicDensity (s,t)
  let D:=fun t=>orbitD 1 F.characteristicDensity (s,t)
  let U:=fun t=>S.U (F.physical (s,t))
  let k:=marginalKappa S x
  let B:=d s*k*Real.exp (S.a (x,s))
  have hs':s∈Ioo (-1) (Real.pi+1):=⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hz:(s,0)∈graphCharSource F.ε:=⟨Ioo_subset_Icc_self hs',neg_lt_zero.mpr F.family.time_pos,F.family.time_pos⟩
  have reg:=F.characteristicDensity_regular hz
  have ar:ContDiffAt ℝ ∞ a 0:=reg.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have J:=F.initial_characteristic_density_jets hs' hx
  rw [hn,mul_zero] at J
  have DD:HasDerivAt (deriv a) 0 0:=by
    have H:=((local_deriv_regular ar).differentiableAt (by simp)).hasDerivAt
    rwa [J.2] at H
  have slope: Tendsto (fun t=>deriv a t/t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have L:=DD.tendsto_slope
    apply (L.mono_left (nhdsWithin_mono 0 (show Ioi (0:ℝ)⊆({0}ᶜ:Set ℝ) from fun r hr=>ne_of_gt hr))).congr'
    filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioi 0 from self_mem_nhdsWithin] with t ht
    have a1:deriv a 0=0:=J.1
    simp [slope_def_field,a1]
  have Eq:deriv a=ᶠ[𝓝 (0:ℝ)] D:=by
    have h:∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ 1 F.characteristicDensity (s,t):=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
        ((reg.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by norm_num))
    exact h.mono fun t ht=>(orbitD_time_section (ht.differentiableAt (by norm_num))).deriv
  have Ld:Tendsto (fun t=>D t/t) (𝓝[>] (0:ℝ)) (𝓝 0):=
    slope.congr' ((Eq.filter_mono nhdsWithin_le_nhds).mono fun t h=>congrArg (fun r=>r/t) h)
  have a0:a 0=meridianDensity S (x,s):=F.initial_characteristic_density hs'
  have a0p:0<a 0:=by
    rw [a0]
    exact mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2) (vProfile_pos S _)) (Real.exp_pos _)
  have b0:0<B:=mul_pos (mul_pos (F.d_pos s) (marginalKappa_pos S x)) (Real.exp_pos _)
  have LU:Tendsto (fun t=>U t/t) (𝓝[>] (0:ℝ)) (𝓝 B):=F.lapse_div_time_limit hs hx
  have La:Tendsto a (𝓝[>] (0:ℝ)) (𝓝 (a 0)):=ar.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have L: Tendsto (fun t=>k*(D t/t)/((U t/t)^2*a t)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have K:Tendsto (fun _:ℝ=>k) (𝓝[>] (0:ℝ)) (𝓝 k):=tendsto_const_nhds
    have M:=(K.mul Ld).div ((LU.pow 2).mul La) (mul_ne_zero (pow_ne_zero _ b0.ne') a0p.ne')
    change Tendsto (fun t=>k*(D t/t)/((U t/t)^2*a t)) _ (𝓝 (k*0/(B^2*a 0))) at M
    simpa only [mul_zero,zero_div] using M
  apply L.congr'
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioi 0 from self_mem_nhdsWithin] with t ht
  change k*(D t/t)/((U t/t)^2*a t)=k*t*D t/((U t)^2*a t)
  rw [div_pow]
  field_simp [ne_of_gt ht]

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
