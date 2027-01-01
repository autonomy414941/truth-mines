/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialConvolution
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanRadialPowers
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic

/-! # The actual continuously differentiable Newton potential

For genuine L¹ and Lp data with p>n, the cutoff value and derivative
convolutions converge uniformly by their true translated local radial
moments. The uniform derivative limit is the actual Fréchet derivative.
No regularity theorem for arbitrary weak solutions is asserted here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

variable {n:ℕ}

/-- A true compact radial defect dominated by a locally integrable
Hölder-conjugate power. This lemma concerns the cutoff error, not
differences of a kernel at two distinct centers. -/
private theorem radialDefect_bound {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]
    [MeasurableSpace F][BorelSpace F][SecondCountableTopology F]
    (hn:0<n){p q b R C:ℝ}(hpq:p.HolderConjugate q)(hR:0<R)(hb:0<(n:ℝ)+b*q)(hC:0≤C)
    {f:E n→ℝ}(hf:MemLp f (ENNReal.ofReal p) volume)
    {D:E n→F}(hD:Measurable D)
    (hsize:∀z≠0,‖D z‖≤C*radialPower (Ioo 0 R) b z)(x:E n):
    Integrable (fun y=>f y • D (x-y)) ∧
      ‖euclideanConvolution f D x‖≤
        C*(∫y,|f y|^p)^(1/p)*(euclideanSurfaceMass n/((n:ℝ)+b*q))^(1/q)*R^(((n:ℝ)+b*q)/q):=by
  have : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  have : Nontrivial (E n):=inferInstance
  let W:=fun y:E n=>radialPower (Ioo 0 R) b (x-y)
  have hRP:=radialPower_inner (n:=n) hn hR hb
  obtain ⟨hW,hWI⟩:=radialPower_translated_Lq measurableSet_Ioo hpq.symm.pos hRP.1 x
  have hW0(y:E n):0≤W y:=radialPower_nonneg _ _ _
  let :ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q):=hpq.ennrealOfReal
  have hP:Integrable (fun y=>abs (f y)*W y):=by
    have H:=hf.norm.integrable_mul hW
    change Integrable (fun y=>‖f y‖*W y) at H
    simpa only [Real.norm_eq_abs] using H
  have hB:∀ᵐ y ∂(volume:Measure (E n)),‖f y • D (x-y)‖≤C*(abs (f y)*W y):=by
    filter_upwards [(volume:Measure (E n)).ae_ne x] with y hy
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _≤abs (f y)*(C*W y):=mul_le_mul_of_nonneg_left (hsize (x-y) (sub_ne_zero.mpr (Ne.symm hy))) (abs_nonneg _)
      _=_:=by ring
  have hI:Integrable (fun y=>f y • D (x-y)):=
    (hP.const_mul C).mono' (hf.aestronglyMeasurable.smul
      (hD.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable) hB
  have hHolder:(∫y,abs (f y)*W y)≤(∫y,|f y|^p)^(1/p)*(∫y,‖W y‖^q)^(1/q):=by
    have J:=integral_mul_norm_le_Lp_mul_Lq hpq hf hW
    have H:(∫y,abs (f y)*W y)=∫y,‖f y‖*‖W y‖:=by
      simp_rw [Real.norm_eq_abs,abs_of_nonneg (hW0 _)]
    rw [←H] at J
    simpa only [Real.norm_eq_abs] using J
  have hPower:(∫y,‖W y‖^q)^(1/q)=
      (euclideanSurfaceMass n/((n:ℝ)+b*q))^(1/q)*R^(((n:ℝ)+b*q)/q):=by
    change (∫y,‖radialPower (Ioo 0 R) b (x-y)‖^q)^(1/q)=_
    rw [hWI,hRP.2]
    rw [show euclideanSurfaceMass n*(R^((n:ℝ)+b*q)/((n:ℝ)+b*q))=
      (euclideanSurfaceMass n/((n:ℝ)+b*q))*R^((n:ℝ)+b*q) by ring,
      Real.mul_rpow (by positivity [euclideanSurfaceMass_pos hn]) (Real.rpow_nonneg hR.le _),
      ←Real.rpow_mul hR.le]
    congr 2;ring
  refine ⟨hI,?_⟩
  unfold euclideanConvolution
  calc
    _≤∫y,‖f y • D (x-y)‖:=norm_integral_le_integral_norm _
    _≤∫y,C*(abs (f y)*W y):=integral_mono_ae hI.norm (hP.const_mul C) hB
    _=C*(∫y,abs (f y)*W y):=integral_const_mul _ _
    _≤C*((∫y,|f y|^p)^(1/p)*(∫y,‖W y‖^q)^(1/q)):=mul_le_mul_of_nonneg_left hHolder hC
    _=_:=by rw [hPower];ring

private def cutoffScale (j:ℕ):ℝ:=1/((j:ℝ)+1)

private theorem cutoffScale_pos (j:ℕ):0<cutoffScale j:=by unfold cutoffScale;positivity

private theorem cutoffPower_tendsto {b:ℝ}(hb:0<b)(C:ℝ):
    Tendsto (fun j=>C*(3*cutoffScale j)^b) atTop (𝓝 0):=by
  have hs:Tendsto cutoffScale atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have ht:Tendsto (fun j=>3*cutoffScale j) atTop (𝓝 (0:ℝ)):=by
    have hc:Tendsto (fun _:ℕ=>(3:ℝ)) atTop (𝓝 3):=tendsto_const_nhds
    have J:=hc.mul hs
    change Tendsto (fun j=>3*cutoffScale j) atTop (𝓝 (3*(0:ℝ))) at J
    simpa only [mul_zero] using J
  have H:ContinuousAt (fun r:ℝ=>r^b) 0:=Real.continuousAt_rpow_const 0 b (Or.inr hb.le)
  have ht':Tendsto (fun j=> (3*cutoffScale j)^b) atTop (𝓝 0):=by
    have J:=H.tendsto.comp ht
    change Tendsto (fun j=>(3*cutoffScale j)^b) atTop (𝓝 ((0:ℝ)^b)) at J
    simpa only [Real.zero_rpow hb.ne'] using J
  have hc:Tendsto (fun _:ℕ=>C) atTop (𝓝 C):=tendsto_const_nhds
  have J:=hc.mul ht'
  change Tendsto (fun j=>C*(3*cutoffScale j)^b) atTop (𝓝 (C*(0:ℝ))) at J
  simpa only [mul_zero] using J

/-- The actual Newton potential of L¹∩Lp data, p>n, is genuinely C¹
and its real Fréchet derivative is the literal gradient convolution.
Both defining volume integrals are ordinary integrable at every point. -/
theorem gamma_convolution_C1 (hn:3≤n){p q:ℝ}(hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)
    {f:E n→ℝ}(hf:MemLp f (ENNReal.ofReal p) volume)(hfI:Integrable f):
    let u:=euclideanConvolution f (gamma n)
    let v:=euclideanConvolution f (fderiv ℝ (gamma n))
    (∀x,Integrable (fun y=>f y • gamma n (x-y)))∧
    (∀x,Integrable (fun y=>f y • fderiv ℝ (gamma n) (x-y)))∧
    ContDiff ℝ 1 u∧fderiv ℝ u=v:=by
  obtain ⟨A,hA,B,hB,hDef⟩:=cutGamma_defect_bounds hn
  have hq:=hpq.symm.pos
  have hp0:=hpq.pos
  have hα:0<1-(n:ℝ)/p:=sub_pos.mpr ((div_lt_one hp0).2 hp)
  have hInv:(n:ℝ)/q=(n:ℝ)-(n:ℝ)/p:=by
    have H:=hpq.one_div_add_one_div
    norm_num at H
    linear_combination (n:ℝ)*H
  let a:ℝ:=(n:ℝ)+(1-(n:ℝ))*q
  let d:ℝ:=(n:ℝ)+(2-(n:ℝ))*q
  have haQ:a/q=1-(n:ℝ)/p:=by
    unfold a
    rw [add_div,mul_div_cancel_right₀ _ hq.ne',hInv]
    ring
  have ha:0<a:=(div_pos_iff_of_pos_right hq).mp (haQ ▸ hα)
  have hd:0<d:=by unfold d a at *;nlinarith
  let N:ℝ:=(∫y,|f y|^p)^(1/p)
  let CV:=A*N*(euclideanSurfaceMass n/d)^(1/q)
  let CD:=B*N*(euclideanSurfaceMass n/a)^(1/q)
  have hgm:Measurable (gamma n):=by unfold gamma;fun_prop
  have hGm:Measurable (fderiv ℝ (gamma n)):=measurable_fderiv ℝ (gamma n)
  have hV (ε:ℝ)(hε:0<ε)(x:E n):
      Integrable (fun y=>f y • (gamma n (x-y)-cutGamma ε (x-y)))∧
      ‖euclideanConvolution f (fun z=>gamma n z-cutGamma ε z) x‖≤CV*(3*ε)^(d/q):=by
    apply radialDefect_bound (by omega:0<n) hpq (by positivity:0<3*ε) hd hA hf
      (hgm.sub (cutGamma_smooth hε).continuous.measurable) _ x
    intro z hz
    change ‖gamma n z-cutGamma ε z‖≤A*radialPower (Ioo 0 (3*ε)) ((2:ℝ)-n) z
    rw [Real.norm_eq_abs]
    by_cases h:‖z‖<3*ε
    · rw [radialPower,indicator_of_mem (show ‖z‖∈Ioo 0 (3*ε) from ⟨norm_pos_iff.mpr hz,h⟩)]
      exact (hDef ε hε z hz).1
    · have E:=cutGamma_outer_germ hε (show 2*ε<‖z‖ by linarith [le_of_not_gt h])
      rw [E.eq_of_nhds,sub_self,abs_zero]
      exact mul_nonneg hA (radialPower_nonneg _ _ _)
  have hD (ε:ℝ)(hε:0<ε)(x:E n):
      Integrable (fun y=>f y • (fderiv ℝ (gamma n) (x-y)-fderiv ℝ (cutGamma ε) (x-y)))∧
      ‖euclideanConvolution f (fun z=>fderiv ℝ (gamma n) z-fderiv ℝ (cutGamma ε) z) x‖≤CD*(3*ε)^(a/q):=by
    apply radialDefect_bound (by omega:0<n) hpq (by positivity:0<3*ε) ha hB hf
      (hGm.sub ((cutGamma_smooth hε).continuous_fderiv (by simp)).measurable) _ x
    intro z hz
    change ‖fderiv ℝ (gamma n) z-fderiv ℝ (cutGamma ε) z‖≤B*radialPower (Ioo 0 (3*ε)) (1-(n:ℝ)) z
    by_cases h:‖z‖<3*ε
    · rw [radialPower,indicator_of_mem (show ‖z‖∈Ioo 0 (3*ε) from ⟨norm_pos_iff.mpr hz,h⟩)]
      exact (hDef ε hε z hz).2
    · have E:=cutGamma_outer_germ hε (show 2*ε<‖z‖ by linarith [le_of_not_gt h])
      rw [E.fderiv_eq,sub_self,norm_zero]
      exact mul_nonneg hB (radialPower_nonneg _ _ _)
  have hUI(x:E n):Integrable (fun y=>f y • gamma n (x-y)):=by
    have I:=((cutGamma_convolution hn one_pos hfI).1 x).add (hV 1 one_pos x).1
    apply I.congr
    filter_upwards with y
    change f y • cutGamma 1 (x-y)+f y • (gamma n (x-y)-cutGamma 1 (x-y))=_
    rw [←smul_add]
    congr 1;ring
  have hDI(x:E n):Integrable (fun y=>f y • fderiv ℝ (gamma n) (x-y)):=by
    have I:=((cutGamma_convolution hn one_pos hfI).2.1 x).add (hD 1 one_pos x).1
    apply I.congr
    filter_upwards with y
    change f y • fderiv ℝ (cutGamma 1) (x-y)+f y • (fderiv ℝ (gamma n) (x-y)-fderiv ℝ (cutGamma 1) (x-y))=_
    rw [←smul_add]
    congr 1;abel
  let u:=euclideanConvolution f (gamma n)
  let v:=euclideanConvolution f (fderiv ℝ (gamma n))
  let U:=fun j=>euclideanConvolution f (cutGamma (cutoffScale j))
  let V:=fun j=>euclideanConvolution f (fderiv ℝ (cutGamma (cutoffScale j)))
  have hUV(j:ℕ)(x:E n):‖u x-U j x‖≤CV*(3*cutoffScale j)^(d/q):=by
    unfold u U euclideanConvolution
    rw [←integral_sub (hUI x) ((cutGamma_convolution hn (cutoffScale_pos j) hfI).1 x)]
    simp_rw [←smul_sub]
    exact (hV (cutoffScale j) (cutoffScale_pos j) x).2
  have hDV(j:ℕ)(x:E n):‖v x-V j x‖≤CD*(3*cutoffScale j)^(a/q):=by
    unfold v V euclideanConvolution
    rw [←integral_sub (hDI x) ((cutGamma_convolution hn (cutoffScale_pos j) hfI).2.1 x)]
    simp_rw [←smul_sub]
    exact (hD (cutoffScale j) (cutoffScale_pos j) x).2
  have hu:TendstoUniformly U u atTop:=by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    filter_upwards [(cutoffPower_tendsto (div_pos hd hq) CV).eventually (Iio_mem_nhds hη)] with j hj x
    rw [dist_eq_norm]
    exact (hUV j x).trans_lt hj
  have hv:TendstoUniformly V v atTop:=by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    filter_upwards [(cutoffPower_tendsto (div_pos ha hq) CD).eventually (Iio_mem_nhds hη)] with j hj x
    rw [dist_eq_norm]
    exact (hDV j x).trans_lt hj
  have hPer(j:ℕ): (∀x,HasFDerivAt (U j) (V j x) x)∧Continuous (V j):=
    (cutGamma_convolution hn (cutoffScale_pos j) hfI).2.2
  have hF(x:E n):HasFDerivAt u (v x) x:=
    hasFDerivAt_of_tendstoUniformly hv (fun j=> (hPer j).1) (fun x=>hu.tendsto_at x) x
  exact ⟨hUI,hDI,contDiff_one_iff_hasFDerivAt.mpr ⟨v,hv.continuous ((Eventually.of_forall fun j=>(hPer j).2).frequently),hF⟩,
    funext fun x=>(hF x).fderiv⟩

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end
