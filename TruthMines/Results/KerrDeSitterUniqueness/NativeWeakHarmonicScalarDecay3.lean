/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHarmonicKernelScaling3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanWeyl
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCampanatoRepresentative
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCampanatoRepresentative
import Mathlib.Tactic

/-! # Actual scalar weak harmonic ball decay in dimension three

Ambrosio §5 equations (5.1) and (5.2), for the scalar Laplacian.
The already verified weak harmonic representative theorem provides
a globally smooth representative on the smaller ball. Its genuine
radial mean reproduces its values there. Bounds for the kernel and
its derivative yield the two scaling estimates on the smaller
balls; the remaining radii use monotonicity. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory MeasureTheory.Measure Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.Campanato

local notation "E" => Euclidean 3
local notation "κ" => euclideanRadialKernel (n:=3)

def ballEnergy (f:E→ℝ)(c:E)(R:ℝ):ℝ:=∫z in closedBall c R,(f z)^2

private theorem scalar_ball_l1_sq {R:ℝ}(c:E){f:E→ℝ}
    (hf:MemLp f 2 (volume.restrict (closedBall c R))):
    (∫z in closedBall c R,|f z|)^2≤volume.real (closedBall c R)*ballEnergy f c R:=by
  let μ:=volume.restrict (closedBall c R)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hn:MemLp (fun z=>|f z|) 2 μ:=hf.norm
  let m:=average μ (fun z=>|f z|)
  have H:=l2Average_square_distance μ hn (0:ℝ)
  simp only [sub_zero,Real.norm_eq_abs,sq_abs] at H
  have hM:(∫z,|f z| ∂μ)=μ.real univ*m:=by
    rw [←measure_smul_average μ (fun z=>|f z|),smul_eq_mul]
  rw [show volume.real (closedBall c R)=μ.real univ from (measureReal_restrict_apply_univ _).symm]
  change (∫z,|f z| ∂μ)^2≤μ.real univ*(∫z,(f z)^2 ∂μ)
  rw [hM]
  change μ.real univ*m^2≤∫z,(f z)^2 ∂μ at H
  nlinarith [mul_le_mul_of_nonneg_left H (show 0≤μ.real univ by positivity)]

/-- Kernel mean estimates on one true interior ball. The representative
and its original L² data are linked by actual a.e. equality. -/
private theorem harmonic_representative_mean_bounds {R K:ℝ}(hR:0<R)(hK:0≤K)
    (hkb:∀r:ℝ,0<r→∀z:E,|κ r z|≤K/r^3∧‖fderiv ℝ (κ r) z‖≤K/r^4)
    (c:E)(f v:E→ℝ)
    (hf:MemLp f 2 (volume.restrict (closedBall c R)))
    (hv:ContDiff ℝ ∞ v)
    (he:f=ᵐ[volume.restrict (ball c (R/4))] v)
    (hLap:∀x∈ball c (R/4),Δ v x=0):
    let I:=∫z in closedBall c R,|f z|
    let s:=R/16
    (∀x∈closedBall c (R/8),|v x|≤K/s^3*I)∧
    (∀x∈closedBall c (R/8),∀y∈closedBall c (R/8),|v x-v y|≤K/s^4*I*dist x y):=by
  intro I s
  have hs:0<s:=by dsimp [s];positivity
  let W:=ball c (R/4)
  let fc:=W.indicator f
  let kr:=κ s
  have hWsub:W⊆closedBall c R:=fun z hz=>ball_subset_closedBall (ball_subset_ball (by linarith) hz)
  let :IsFiniteMeasure (volume.restrict W):=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let :IsFiniteMeasure (volume.restrict (closedBall c R)):=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hfW:=hf.mono_measure (Measure.restrict_mono hWsub le_rfl)
  have hfc:Integrable fc:=(integrable_indicator_iff measurableSet_ball).2 (hfW.integrable (by norm_num))
  have hfcI:(∫z,|fc z|)≤I:=by
    have E0:(fun z=>|fc z|)=W.indicator (fun z=>|f z|):=by
      funext z
      by_cases hz:z∈W <;> simp [fc,indicator_of_mem,indicator_of_notMem,hz]
    rw [E0,integral_indicator measurableSet_ball]
    exact setIntegral_mono_set (hf.norm.integrable (by norm_num)) (Eventually.of_forall fun _=>abs_nonneg _) hWsub.eventuallySubset
  have krS:ContDiff ℝ ∞ kr:=euclideanRadialKernel_smooth s
  have krC:HasCompactSupport kr:=euclideanRadialKernel_compact hs
  have krT:tsupport kr⊆closedBall (0:E) s:=euclideanRadialKernel_support hs
  have hLip(x y:E):|kr x-kr y|≤K/s^4*dist x y:=by
    have H:=convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _=>krS.differentiable (by simp) z) (fun z _=>(hkb s hs z).2)
      (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs,dist_eq_norm] using H
  have hconv(x:E)(hx:x∈closedBall c (R/8)):euclideanConvolution fc kr x=v x:=by
    have hae:(∀ᵐ y∂volume,y∈W→f y=v y):=(ae_restrict_iff' measurableSet_ball).mp he
    calc
      _=euclideanConvolution v kr x:=by
        apply integral_congr_ae
        filter_upwards [hae] with y hy
        by_cases hyW:y∈W
        · rw [show fc y=v y from (indicator_of_mem hyW f).trans (hy hyW)]
        · have hzero:kr (x-y)=0:=by
            by_contra h
            have ht:=krT (subset_tsupport kr h)
            rw [mem_closedBall,dist_zero_right] at ht
            have A:=dist_triangle y x c
            have B:dist y x≤s:=by rw [dist_comm,dist_eq_norm];exact ht
            have D:=mem_closedBall.mp hx
            apply hyW
            rw [mem_ball]
            dsimp [s] at B
            linarith
          rw [hzero,smul_zero,smul_zero]
      _=v x:=by
        rw [euclideanConvolution_scalar_swap]
        have H:=euclideanRadialKernel_harmonic_mean_at (n:=3) (by norm_num) hs hv x
          (fun z hz=>hLap z (by
            rw [mem_ball] at hz ⊢
            have D:=dist_triangle z x c
            have J:=mem_closedBall.mp hx
            dsimp [s] at hz
            linarith))
        simpa [euclideanConvolution,kr,smul_eq_mul,mul_comm] using H
  have hIprod(x:E):Integrable (fun z=>fc z*kr (x-z)):=
    euclideanConvolution_integrable hfc.locallyIntegrable krS.continuous krC x
  constructor
  · intro x hx
    rw [←hconv x hx]
    change |∫z,fc z*kr (x-z)|≤_
    calc
      _≤∫z,|fc z*kr (x-z)|:=by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=volume) (fun z=>fc z*kr (x-z)))
      _≤∫z,(K/s^3)*|fc z|:=integral_mono (hIprod x).abs (hfc.abs.const_mul _)
        (fun z=>by rw [abs_mul];exact (mul_le_mul_of_nonneg_left (hkb s hs (x-z)).1 (abs_nonneg _)).trans_eq (mul_comm _ _))
      _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hfcI (by positivity)
  · intro x hx y hy
    rw [←hconv x hx,←hconv y hy]
    change |(∫z,fc z*kr (x-z))-(∫z,fc z*kr (y-z))|≤_
    rw [←integral_sub (hIprod x) (hIprod y)]
    calc
      _≤∫z,|fc z*kr (x-z)-fc z*kr (y-z)|:=by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=volume) (fun z=>fc z*kr (x-z)-fc z*kr (y-z)))
      _≤∫z,((K/s^4)*dist x y)*|fc z|:=
        integral_mono ((hIprod x).sub (hIprod y)).abs (hfc.abs.const_mul _) (fun z=>by
          rw [←mul_sub,abs_mul]
          have H:=hLip (x-z) (y-z)
          rw [dist_eq_norm,show (x-z)-(y-z)=x-y by abel,←dist_eq_norm] at H
          exact (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans_eq (mul_comm _ _))
      _≤_:=by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left hfcI (by positivity)).trans_eq (by ring)

/-- Actual scalar harmonic decay for the weak L² field, without
asserting a classical representative on the entire outer ball.
The two inequalities are the scalar Laplace case of (5.1)–(5.2). -/
theorem weakHarmonic_scalar_ball_decay_three:
    ∃C≥0,∀(c:E){R:ℝ},0<R→∀f:E→ℝ,
      MemLp f 2 (volume.restrict (closedBall c R))→
      (∀φ,IsSmoothTestOn (ball c R) φ→(∫z,f z*Δ φ z)=0)→
      ∀ρ:ℝ,0<ρ→ρ≤R→
        ballEnergy f c ρ≤C*(ρ/R)^3*ballEnergy f c R∧
        ballL2Oscillation f c ρ≤C*(ρ/R)^5*ballL2Oscillation f c R:=by
  obtain ⟨K,hK,hkb⟩:=harmonicKernel_three_bounds
  let b:=ballUnitVolume3
  let C:=max (8^5:ℝ) (K^2*16^8*b^2)
  have hC:0≤C:=le_trans (by norm_num) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro c R hR f hf hweak ρ hρ hρR
  have hEnN:0≤ballEnergy f c R:=integral_nonneg fun _=>sq_nonneg _
  have hOscN:=ballL2Oscillation_nonneg f c R
  by_cases hsmall:ρ≤R/8
  · have hI:IntegrableOn f (ball c (4*(R/4))):=by
      let :IsFiniteMeasure (volume.restrict (closedBall c R)):=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
      have hfi:IntegrableOn f (closedBall c R):=hf.integrable (by norm_num)
      apply hfi.mono_set
      rw [show 4*(R/4)=R by ring]
      exact ball_subset_closedBall
    obtain ⟨v,hv,he,hvLap⟩:=weak_harmonic_local_smooth_representative (by norm_num:0<3)
      (show 0<R/4 by positivity) c f hI (by simpa only [show 4*(R/4)=R by ring] using hweak)
    have hinside:closedBall c ρ⊆ball c (R/4):=fun z hz=>mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith))
    have hEae:f=ᵐ[volume.restrict (closedBall c ρ)] v:=
      ae_mono (Measure.restrict_mono hinside le_rfl) he
    have H:=harmonic_representative_mean_bounds hR hK hkb c f v hf hv he hvLap
    let I:=∫z in closedBall c R,|f z|
    let s:=R/16
    have hs:0<s:=by dsimp [s];positivity
    have hI0:0≤I:=integral_nonneg fun _=>abs_nonneg _
    have hIsq:I^2≤b*R^3*ballEnergy f c R:=by
      simpa only [I,ballVolume3_real hR.le] using scalar_ball_l1_sq c hf
    have hV(x:E)(hx:x∈closedBall c ρ):v x^2≤(K/s^3*I)^2:=by
      have J:=H.1 x (closedBall_subset_closedBall hsmall hx)
      have J0:0≤K/s^3*I:=by positivity
      nlinarith [sq_abs (v x),abs_nonneg (v x)]
    have hE:ballEnergy f c ρ≤b*ρ^3*((K/s^3*I)^2):=by
      unfold ballEnergy
      rw [integral_congr_ae (hEae.mono fun z hz=>by rw [hz])]
      have hvI:IntegrableOn (fun z=>v z^2) (closedBall c ρ):=
        (hv.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      have J:=setIntegral_mono_on hvI (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall hV
      rw [setIntegral_const,smul_eq_mul,ballVolume3_real hρ.le] at J
      exact J
    constructor
    · calc
        _≤b*ρ^3*((K/s^3)^2*(b*R^3*ballEnergy f c R)):=hE.trans (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIsq (sq_nonneg _))
            (mul_nonneg ballUnitVolume3_pos.le (pow_nonneg hρ.le _)))
        _=(K^2*16^6*b^2)*(ρ/R)^3*ballEnergy f c R:=by dsimp [s];field_simp [hR.ne']
        _≤_:=by
          apply mul_le_mul_of_nonneg_right _ hEnN
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (div_nonneg hρ.le hR.le) _)
          exact (by nlinarith [sq_nonneg K,sq_nonneg b] : K^2*16^6*b^2≤K^2*16^8*b^2).trans (le_max_right _ _)
    · let m:=ballL2Mean f c R
      let f':=fun z=>f z-m
      let v':=fun z=>v z-m
      let :IsFiniteMeasure (volume.restrict (closedBall c R)):=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
      have hf':MemLp f' 2 (volume.restrict (closedBall c R)):=hf.sub (memLp_const _)
      have hv':ContDiff ℝ ∞ v':=hv.sub contDiff_const
      have he':f'=ᵐ[volume.restrict (ball c (R/4))] v':=he.mono fun z hz=>by simp [f',v',hz]
      have hLap':∀z∈ball c (R/4),Δ v' z=0:=by
        intro z hz
        exact ((hv.contDiffAt.of_le (by simp)).laplacian_sub (contDiffAt_const (c:=m))).trans (by simp [hvLap z hz])
      have J:=harmonic_representative_mean_bounds hR hK hkb c f' v' hf' hv' he' hLap'
      let I':=∫z in closedBall c R,|f' z|
      have hI'0:0≤I':=integral_nonneg fun _=>abs_nonneg _
      have hI'sq:I'^2≤b*R^3*ballL2Oscillation f c R:=by
        simpa only [I',ballVolume3_real hR.le,ballEnergy,ballL2Oscillation,f',m,Real.norm_eq_abs,sq_abs]
          using scalar_ball_l1_sq c hf'
      have hPt(x:E)(hx:x∈closedBall c ρ):(v x-v c)^2≤(K/s^4*I'*ρ)^2:=by
        have A:=J.2 x (closedBall_subset_closedBall hsmall hx) c (by simp; positivity)
        change |v' x-v' c|≤K/s^4*I'*dist x c at A
        rw [show v' x-v' c=v x-v c by unfold v';ring] at A
        have D:=A.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (by positivity))
        nlinarith [sq_abs (v x-v c),abs_nonneg (v x-v c),show 0≤K/s^4*I'*ρ by positivity]
      have hfρ:=hf.mono_measure (Measure.restrict_mono (closedBall_subset_closedBall hρR) le_rfl)
      have hOsc:ballL2Oscillation f c ρ≤b*ρ^3*(K/s^4*I'*ρ)^2:=by
        refine (ballL2Oscillation_minimal hfρ (v c)).trans ?_
        rw [integral_congr_ae (hEae.mono fun z hz=>by rw [hz])]
        have hvI:IntegrableOn (fun z=>(v z-v c)^2) (closedBall c ρ):=
          ((hv.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
        have H:=setIntegral_mono_on hvI (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall hPt
        rw [setIntegral_const,smul_eq_mul,ballVolume3_real hρ.le] at H
        simpa only [Real.norm_eq_abs,sq_abs] using H
      calc
        _≤b*ρ^3*((K/s^4)^2*(b*R^3*ballL2Oscillation f c R)*ρ^2):=hOsc.trans (by
          simp only [mul_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hI'sq (sq_nonneg _)) (sq_nonneg _))
            (mul_nonneg ballUnitVolume3_pos.le (pow_nonneg hρ.le _)))
        _=(K^2*16^8*b^2)*(ρ/R)^5*ballL2Oscillation f c R:=by dsimp [s];field_simp [hR.ne']
        _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (pow_nonneg (div_nonneg hρ.le hR.le) _)) hOscN
  · have hratio:(1/8:ℝ)≤ρ/R:=(le_div_iff₀ hR).2 (by linarith)
    have H3:1≤C*(ρ/R)^3:=by
      have J:=pow_le_pow_left₀ (by norm_num:0≤(1/8:ℝ)) hratio 3
      exact (show 1≤(8^5:ℝ)*(1/8)^3 by norm_num).trans
        ((mul_le_mul_of_nonneg_left J (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (div_nonneg hρ.le hR.le) _)))
    have H5:1≤C*(ρ/R)^5:=by
      have J:=pow_le_pow_left₀ (by norm_num:0≤(1/8:ℝ)) hratio 5
      exact (show 1≤(8^5:ℝ)*(1/8)^5 by norm_num).trans
        ((mul_le_mul_of_nonneg_left J (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (div_nonneg hρ.le hR.le) _)))
    refine ⟨?_,?_⟩
    · unfold ballEnergy at *
      refine (setIntegral_mono_set hf.integrable_sq (Eventually.of_forall fun _=>sq_nonneg _)
        (closedBall_subset_closedBall hρR).eventuallySubset).trans ?_
      exact le_mul_of_one_le_left hEnN H3
    · exact (ballL2Oscillation_mono (closedBall_subset_closedBall hρR) hf).trans
        (le_mul_of_one_le_left hOscN H5)

end TruthMines.Results.KerrDeSitterUniqueness.Campanato
