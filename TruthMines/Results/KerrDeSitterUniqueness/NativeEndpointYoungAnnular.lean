/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanConvolutionYoung
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLogKernel
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! # The L¹-kernel endpoint and the local annular inverse kernel

Weighted Hölder followed by Tonelli gives the actual positive
L¹-kernel convolution inequality at exponent five. The norm bound
applies to the literal Bochner convolution, with almost-everywhere
integrable fibers. On a disk of radius r/4 about a point of radius r,
the weighted source is bounded by 4/(3r) times the local unweighted
source; the truncated inverse kernel has mass 2πr. This is a local
annular estimate, not a global L⁵ bound for the weighted source.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 350000
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- The exact endpoint of the previously proved interior Young
inequality, in positive Lebesgue integral form. -/
theorem positiveEuclideanConvolution_young_one_five {n:ℕ}
    {f k:Euclidean n→ℝ≥0∞}(hf:Measurable f)(hk:Measurable k):
    (∫⁻ x,positiveEuclideanConvolution f k x^(5:ℝ))≤
      (∫⁻ y,f y^(5:ℝ))*(∫⁻ y,k y)^(5:ℝ):=by
  let A:=∫⁻ y,k y
  let B:=∫⁻ y,f y^(5:ℝ)
  let J(x:Euclidean n):=∫⁻ y,f y^(5:ℝ)*k (x-y)
  have hJm:Measurable J:=positiveEuclideanConvolution_measurable (hf.pow_const _) hk
  have hpoint(x:Euclidean n):positiveEuclideanConvolution f k x^(5:ℝ)≤J x*A^(4:ℝ):=by
    let g:Fin 2→Euclidean n→ℝ≥0∞:=![fun y=>f y^(5:ℝ)*k (x-y),fun y=>k (x-y)]
    let e:Fin 2→ℝ:=![1/5,4/5]
    have hg:∀i∈Finset.univ,AEMeasurable (g i) volume:=by
      intro i _
      have hm:Measurable (fun y=>k (x-y)):=hk.comp (measurable_const.sub measurable_id)
      fin_cases i
      · exact ((hf.pow_const _).mul hm).aemeasurable
      · exact hm.aemeasurable
    have he:∑ i:Fin 2,e i=1:=by norm_num [e,Fin.sum_univ_two]
    have he0:∀i∈Finset.univ,0≤e i:=by intro i _;fin_cases i <;> norm_num [e]
    have H:=ENNReal.lintegral_prod_norm_pow_le Finset.univ hg he he0
    have E(y:Euclidean n):(∏ i:Fin 2,g i y ^ e i)=f y*k (x-y):=by
      simp only [Fin.prod_univ_two,g,e,Matrix.cons_val_zero,Matrix.cons_val_one]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(1/5:ℝ)),
        ←ENNReal.rpow_mul,show (5:ℝ)*(1/5)=1 by norm_num,ENNReal.rpow_one,
        mul_assoc,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0≤(1/5:ℝ))
          (by norm_num : 0≤(4/5:ℝ)),show (1/5:ℝ)+4/5=1 by norm_num,ENNReal.rpow_one]
    simp_rw [E] at H
    simp only [Fin.prod_univ_two,g,e,Matrix.cons_val_zero,Matrix.cons_val_one] at H
    have hshift:(∫⁻ y,k (x-y))=A:=
      ((volume:Measure (Euclidean n)).measurePreserving_sub_left x).lintegral_comp hk
    rw [hshift] at H
    change positiveEuclideanConvolution f k x≤J x^(1/5:ℝ)*A^(4/5:ℝ) at H
    have Hp:=ENNReal.rpow_le_rpow H (by norm_num : 0≤(5:ℝ))
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(5:ℝ)),
      ←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      show (1/5:ℝ)*5=1 by norm_num,ENNReal.rpow_one,
      show (4/5:ℝ)*5=4 by norm_num] at Hp
  have hJ:(∫⁻ x,J x)=B*A:=by
    unfold J
    rw [lintegral_lintegral_swap]
    · have E(y:Euclidean n):(∫⁻ x,f y^(5:ℝ)*k (x-y))=f y^(5:ℝ)*A:=by
        have hm:Measurable (fun x:Euclidean n=>k (x-y)):=hk.comp (measurable_id.sub measurable_const)
        rw [lintegral_const_mul _ hm]
        congr 1
        simpa only [sub_eq_add_neg,Function.comp_apply] using
          (measurePreserving_add_right (volume:Measure (Euclidean n)) (-y)).lintegral_comp hk
      simp_rw [E]
      rw [lintegral_mul_const _ (hf.pow_const _)]
    · exact ((hf.comp measurable_snd).pow_const _ |>.mul
        (hk.comp (measurable_fst.sub measurable_snd))).aemeasurable
  calc
    _≤∫⁻ x,J x*A^(4:ℝ):=lintegral_mono hpoint
    _=(B*A)*A^(4:ℝ):=by rw [lintegral_mul_const _ hJm,hJ]
    _=B*A^(5:ℝ):=by
      rw [mul_assoc,show A*A^(4:ℝ)=A^(1:ℝ)*A^(4:ℝ) by rw [ENNReal.rpow_one],
        ←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),show (1:ℝ)+4=5 by norm_num]

variable {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]

/-- The literal kernel convolution has almost-everywhere integrable
fibers and the true L⁵ endpoint norm bound. This includes real and
finite Euclidean vector sources. -/
theorem bochner_convolution_young_one_five {n:ℕ}[CompleteSpace F]
    {k:Euclidean n→ℝ}{f:Euclidean n→F}
    (hk:Measurable k)(hkI:Integrable k)(hf:StronglyMeasurable f)(hf5:MemLp f 5 volume):
    let G:=fun x:Euclidean n=>∫ y,k (x-y) • f y
    (∀ᵐ x ∂volume,Integrable (fun y=>k (x-y) • f y)) ∧
      MemLp G 5 volume ∧ lpNorm G 5 volume≤(∫ y,|k y|)*lpNorm f 5 volume:=by
  let G(x:Euclidean n):F:=∫ y,k (x-y) • f y
  let K(y:Euclidean n):ℝ≥0∞:=‖k y‖ₑ
  let V(y:Euclidean n):ℝ≥0∞:=‖f y‖ₑ
  let A:=∫⁻ y,K y
  let B:=∫⁻ y,V y^(5:ℝ)
  let H:=positiveEuclideanConvolution V K
  have hKm:Measurable K:=hk.enorm
  have hVm:Measurable V:=hf.enorm
  have hA:A<⊤:=hasFiniteIntegral_iff_enorm.mp hkI.hasFiniteIntegral
  have hB:B<⊤:=by
    simpa [B,V] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (5:ℝ≥0∞)≠0) (by norm_num : (5:ℝ≥0∞)≠⊤) hf5.eLpNorm_lt_top
  have hY:(∫⁻ x,H x^(5:ℝ))≤B*A^(5:ℝ):=
    positiveEuclideanConvolution_young_one_five hVm hKm
  have hBA:B*A^(5:ℝ)<⊤:=by finiteness
  have hHfin:∀ᵐ x ∂volume,H x<⊤:=by
    have he:=ae_lt_top ((positiveEuclideanConvolution_measurable hVm hKm).pow_const (5:ℝ))
      (hY.trans_lt hBA).ne
    filter_upwards [he] with x hx
    by_contra! h
    have htop:H x=⊤:=top_unique h
    change H x^(5:ℝ)<⊤ at hx
    rw [htop,ENNReal.top_rpow_of_pos (by norm_num)] at hx
    exact (lt_irrefl _) hx
  have hH(x:Euclidean n):(∫⁻ y,‖k (x-y) • f y‖ₑ)=H x:=by
    unfold H positiveEuclideanConvolution K V
    simp_rw [enorm_smul,mul_comm]
  have hfib:∀ᵐ x ∂volume,Integrable (fun y=>k (x-y) • f y):=by
    filter_upwards [hHfin] with x hx
    exact ⟨((hk.comp (measurable_const.sub measurable_id)).stronglyMeasurable.smul hf).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr (by rwa [hH])⟩
  have hGm:AEStronglyMeasurable G volume:=by
    have hprod:StronglyMeasurable (fun p:Euclidean n×Euclidean n=>k (p.1-p.2) • f p.2):=
      (hk.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.smul (hf.comp_measurable measurable_snd)
    exact hprod.integral_prod_right'.aestronglyMeasurable
  have hpt(x:Euclidean n):‖G x‖ₑ≤H x:=
    (enorm_integral_le_lintegral_enorm _).trans_eq (hH x)
  have hGpow:(∫⁻ x,‖G x‖ₑ^(5:ℝ))≤B*A^(5:ℝ):=
    (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hpt x) (by norm_num))).trans hY
  have hG5:MemLp G 5 volume:=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hGm).mpr
      (by simpa using hGpow.trans_lt hBA)
  have hnorm:eLpNorm G 5 volume≤A*eLpNorm f 5 volume:=by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hGm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf5.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    change (∫⁻ x,‖G x‖ₑ^(5:ℝ))^(1/5:ℝ)≤A*B^(1/5:ℝ)
    calc
      _≤(B*A^(5:ℝ))^(1/5:ℝ):=ENNReal.rpow_le_rpow hGpow (by norm_num)
      _=A*B^(1/5:ℝ):=by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(1/5:ℝ)),←ENNReal.rpow_mul,
          show (5:ℝ)*(1/5)=1 by norm_num,ENNReal.rpow_one,mul_comm]
  refine ⟨hfib,hG5,?_⟩
  have hfin:A*eLpNorm f 5 volume≠⊤:=(ENNReal.mul_lt_top hA hf5.eLpNorm_lt_top).ne
  have E:=ENNReal.toReal_mono hfin hnorm
  rw [ENNReal.toReal_mul,toReal_eLpNorm,toReal_eLpNorm] at E
  have hAeq:A.toReal=∫ y,|k y|:=by
    rw [←integral_norm_eq_lintegral_enorm hkI.aestronglyMeasurable]
    simp [Real.norm_eq_abs]
  rwa [hAeq] at E

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

variable {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]

/-- The actual locally truncated inverse-distance kernel. The
normalization at zero is the ordinary totalized real reciprocal;
the singular point is null in the true area integral. -/
def endpointInverseKernel (r:ℝ)(z:Plane):ℝ:=
  (ball (0:Plane) r).indicator (fun w=>‖w‖⁻¹) z

theorem endpointInverseKernel_measurable (r:ℝ):Measurable (endpointInverseKernel r):=
  continuous_norm.measurable.inv.indicator measurableSet_ball

theorem endpointInverseKernel_mass {r:ℝ}(hr:0<r):
    Integrable (endpointInverseKernel r) ∧ (∫ z,|endpointInverseKernel r z|)=surfaceMass*r:=by
  have h:IntegrableOn (fun z:Plane=>‖z‖⁻¹) (ball 0 r):=by
    simpa [Real.rpow_neg (norm_nonneg _),Real.rpow_one] using
      integrableOn_norm_rpow hr (p:=1) (by norm_num)
  refine ⟨(integrable_indicator_iff measurableSet_ball).mpr h,?_⟩
  have hn(z:Plane):0≤endpointInverseKernel r z:=indicator_nonneg (fun _ _=>inv_nonneg.mpr (norm_nonneg _)) _
  simp_rw [abs_of_nonneg (hn _)]
  unfold endpointInverseKernel
  rw [integral_indicator measurableSet_ball]
  simpa [Real.rpow_neg (norm_nonneg _),Real.rpow_one,show (2:ℝ)-1=1 by norm_num] using integral_norm_rpow hr (p:=1) (by norm_num)

/-- On the small annular disk the reciprocal weight is literally
bounded by 4/(3r). The unweighted L⁵ input is only required on that
disk. The bound concerns the actual restricted Bochner potential
with the two inverse-distance factors; in particular it does not
assert L⁵ integrability of the global weighted source. -/
theorem annular_inverse_potential_L5 {z0:Plane}{h:Plane→F}
    (hr:0<‖z0‖)(hh:StronglyMeasurable h)
    (h5:MemLp h 5 (volume.restrict (ball z0 (‖z0‖/4)))):
    let r:=‖z0‖
    let D:=ball z0 (r/4)
    let G:=fun z:Plane=>∫ y in D, ‖z-y‖⁻¹ • (‖y‖⁻¹ • h y)
    (∀ᵐ z ∂volume.restrict D,IntegrableOn (fun y=>‖z-y‖⁻¹ • (‖y‖⁻¹ • h y)) D) ∧
      MemLp G 5 (volume.restrict D) ∧
      lpNorm G 5 (volume.restrict D)≤(4/3:ℝ)*surfaceMass*lpNorm h 5 (volume.restrict D):=by
  let r:=‖z0‖
  let D:=ball z0 (r/4)
  let a:ℝ:=4/(3*r)
  let f:Plane→F:=D.indicator (fun y=>‖y‖⁻¹ • h y)
  let hd:Plane→F:=D.indicator h
  let W:Plane→F:=fun z=>∫ y,endpointInverseKernel r (z-y) • f y
  let G:Plane→F:=fun z=>∫ y in D, ‖z-y‖⁻¹ • (‖y‖⁻¹ • h y)
  have ha:0≤a:=by dsimp [a];positivity
  have hd5:MemLp hd 5 volume:=(memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr h5
  have hfm:StronglyMeasurable f:=
    (continuous_norm.measurable.inv.stronglyMeasurable.smul hh).indicator measurableSet_ball
  have hybound(y:Plane)(hy:y∈D):3*r/4≤‖y‖:=by
    have H:‖y-z0‖<r/4:=by simpa [D,dist_eq_norm] using hy
    have htri:‖z0‖≤‖y‖+‖y-z0‖:=by
      calc
        _=‖y+(z0-y)‖:=by congr 1;abel
        _≤‖y‖+‖z0-y‖:=norm_add_le _ _
        _=_:=by rw [norm_sub_rev]
    dsimp [r] at H ⊢
    linarith
  have hnorm(y:Plane):‖f y‖≤a*‖hd y‖:=by
    by_cases hy:y∈D
    · have hpos:0<‖y‖:=(by linarith : 0<3*r/4).trans_le (hybound y hy)
      have hinv:‖y‖⁻¹≤a:=by
        dsimp [a]
        exact (inv_le_iff_one_le_mul₀ hpos).mpr (by
          have E:=mul_le_mul_of_nonneg_left (hybound y hy) (show 0≤4/(3*r) by positivity)
          have H:4/(3*r)*(3*r/4)=1:=by field_simp [show r≠0 from hr.ne']
          rwa [H] at E)
      dsimp only [f,hd]
      rw [indicator_of_mem hy,indicator_of_mem hy,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    · simp [f,hd,indicator_of_notMem hy]
  have hdom:MemLp (fun y=>a*‖hd y‖) 5 volume:=hd5.norm.const_mul a
  have hf5:MemLp f 5 volume:=hdom.mono' hfm.aestronglyMeasurable (Eventually.of_forall hnorm)
  have hfLp:lpNorm f 5 volume≤a*lpNorm hd 5 volume:=by
    have H:=lpNorm_mono_real hdom hnorm
    refine H.trans_eq ?_
    change lpNorm (a • (fun y=>‖hd y‖)) 5 volume=_
    rw [lpNorm_const_smul,lpNorm_norm hd5.aestronglyMeasurable,coe_nnnorm,Real.norm_of_nonneg ha]
  have hdLp:lpNorm hd 5 volume=lpNorm h 5 (volume.restrict D):=by
    rw [←toReal_eLpNorm,←toReal_eLpNorm,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  obtain ⟨hkI,hkA⟩:=endpointInverseKernel_mass hr
  obtain ⟨hWfib,hW5,hWlp⟩:=bochner_convolution_young_one_five
    (endpointInverseKernel_measurable r) hkI hfm hf5
  have hfiber_eq(z y:Plane)(hz:z∈D):
      endpointInverseKernel r (z-y) • f y=
        D.indicator (fun y=>‖z-y‖⁻¹ • (‖y‖⁻¹ • h y)) y:=by
    by_cases hy:y∈D
    · have hzy:‖z-y‖<r:=by
        have hZ:‖z-z0‖<r/4:=by simpa [D,dist_eq_norm] using hz
        have hY:‖y-z0‖<r/4:=by simpa [D,dist_eq_norm] using hy
        have H:‖z-y‖≤‖z-z0‖+‖y-z0‖:=by
          calc
            _=‖(z-z0)+(z0-y)‖:=by congr 1;abel
            _≤‖z-z0‖+‖z0-y‖:=norm_add_le _ _
            _=_:=by rw [norm_sub_rev z0 y]
        linarith
      dsimp only [f,endpointInverseKernel]
      rw [indicator_of_mem hy,indicator_of_mem hy,
        indicator_of_mem (mem_ball_zero_iff.mpr hzy)]
    · dsimp only [f]
      rw [indicator_of_notMem hy,indicator_of_notMem hy,smul_zero]
  have hGW:∀ᵐ z ∂volume.restrict D,G z=W z:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    unfold G W
    rw [←integral_indicator measurableSet_ball]
    exact integral_congr_ae (ae_of_all _ (fun y=>(hfiber_eq z y hz).symm))
  have hlocalF:∀ᵐ z ∂volume.restrict D,IntegrableOn (fun y=>‖z-y‖⁻¹ • (‖y‖⁻¹ • h y)) D:=by
    filter_upwards [ae_mono Measure.restrict_le_self hWfib,ae_restrict_mem measurableSet_ball] with z hzI hz
    apply (integrable_indicator_iff measurableSet_ball).mp
    exact hzI.congr (ae_of_all _ (fun y=>hfiber_eq z y hz))
  have hG5:MemLp G 5 (volume.restrict D):=by
    change eLpNorm G 5 (volume.restrict D)<⊤
    rw [eLpNorm_congr_ae hGW]
    exact hW5.mono_measure Measure.restrict_le_self
  have hGnorm:lpNorm G 5 (volume.restrict D)≤lpNorm W 5 volume:=by
    rw [←toReal_eLpNorm,←toReal_eLpNorm,eLpNorm_congr_ae hGW]
    exact ENNReal.toReal_mono hW5.eLpNorm_ne_top (eLpNorm_mono_measure W Measure.restrict_le_self)
  refine ⟨hlocalF,hG5,hGnorm.trans (hWlp.trans ?_)⟩
  rw [hkA]
  calc
    _≤(surfaceMass*r)*(a*lpNorm hd 5 volume):=mul_le_mul_of_nonneg_left hfLp
      (mul_nonneg surfaceMass_pos.le hr.le)
    _=(4/3:ℝ)*surfaceMass*lpNorm h 5 (volume.restrict D):=by
      rw [hdLp]
      dsimp [a]
      field_simp [show r≠0 from hr.ne']

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
