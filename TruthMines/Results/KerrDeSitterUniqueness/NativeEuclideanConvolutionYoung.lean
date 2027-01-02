/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanRadialPowers
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! # Young's convolution inequality for the unweighted flat kernels

The proof uses the three-factor form of Hölder and the literal
translation-invariant Lebesgue integral. Nonnegative extended densities
are used first, so no pointwise finiteness of a convolution is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

/-- The actual positive convolution, with the physical Lebesgue measure. -/
def positiveEuclideanConvolution (f k:Euclidean n→ℝ≥0∞)(x:Euclidean n):ℝ≥0∞:=
  ∫⁻ y,f y*k (x-y)

theorem positiveEuclideanConvolution_measurable {f k:Euclidean n→ℝ≥0∞}
    (hf:Measurable f)(hk:Measurable k):
    Measurable (positiveEuclideanConvolution f k):=
  Measurable.lintegral_prod_right' ((hf.comp measurable_snd).mul
    (hk.comp (measurable_fst.sub measurable_snd)))

/-- Young's strong integral inequality at finite interior exponents.
The actual density convolution is finite almost everywhere when the two
input moments are finite. -/
theorem positiveEuclideanConvolution_young {p q r:ℝ}
    (hp:1<p)(hq:1<q)(hpr:p<r)(hqr:q<r)
    (hex:1/p+1/q=1+1/r){f k:Euclidean n→ℝ≥0∞}
    (hf:Measurable f)(hk:Measurable k):
    (∫⁻ x,positiveEuclideanConvolution f k x ^ r)≤
      (∫⁻ y,f y ^ p) ^ (r/p)*(∫⁻ y,k y ^ q) ^ (r/q):=by
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hr:0<r:=hp0.trans hpr
  let a:ℝ:=1/r
  let b:ℝ:=1/p-a
  let c:ℝ:=1/q-a
  have ha:0≤a:=by dsimp[a];positivity
  have hb:0≤b:=by dsimp[b,a];exact sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hpr.le)
  have hc:0≤c:=by dsimp[c,a];exact sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hqr.le)
  have habc:a+b+c=1:=by dsimp[a,b,c];linarith
  have hpa:p*a+p*b=1:=by dsimp[a,b];field_simp;ring
  have hqc:q*a+q*c=1:=by dsimp[a,c];field_simp;ring
  have har:a*r=1:=by dsimp[a];field_simp
  have hbr:1+b*r=r/p:=by dsimp[b,a];field_simp;ring
  have hcr:1+c*r=r/q:=by dsimp[c,a];field_simp;ring
  let A:=∫⁻ y,f y^p
  let B:=∫⁻ y,k y^q
  let J:=fun x:Euclidean n=>∫⁻ y,f y^p*k (x-y)^q
  have hJm:Measurable J:=positiveEuclideanConvolution_measurable (hf.pow_const _) (hk.pow_const _)
  have hK(x:Euclidean n):(∫⁻ y,k (x-y)^q)=B:=by
    exact ((volume:Measure (Euclidean n)).measurePreserving_sub_left x).lintegral_comp
      ((hk.pow_const _))
  have hpoint(x:Euclidean n):positiveEuclideanConvolution f k x ^ r≤
      J x * A^(b*r)*B^(c*r):=by
    let g:Fin 3→Euclidean n→ℝ≥0∞:=![fun y=>f y^p*k (x-y)^q,
      fun y=>f y^p,fun y=>k (x-y)^q]
    let e:Fin 3→ℝ:=![a,b,c]
    have hg:∀i∈Finset.univ, AEMeasurable (g i) volume:=by
      intro i _
      have hx:Measurable (fun y=>k (x-y)):=hk.comp (measurable_const.sub measurable_id)
      fin_cases i
      · exact ((hf.pow_const _).mul (hx.pow_const _)).aemeasurable
      · exact (hf.pow_const _).aemeasurable
      · exact (hx.pow_const _).aemeasurable
    have he:∑ i:Fin 3,e i=1:=by simpa [Fin.sum_univ_three,e] using habc
    have he0:∀i∈Finset.univ,0≤e i:=by intro i _;fin_cases i <;> assumption
    have g0:g 0=(fun y=>f y^p*k (x-y)^q):=rfl
    have g1:g 1=(fun y=>f y^p):=rfl
    have g2:g 2=(fun y=>k (x-y)^q):=rfl
    have e0:e 0=a:=rfl
    have e1:e 1=b:=rfl
    have e2:e 2=c:=rfl
    have H:=ENNReal.lintegral_prod_norm_pow_le Finset.univ hg he he0
    have E(y:Euclidean n): (∏ i:Fin 3,g i y ^ e i)=f y*k (x-y):=by
      simp only [Fin.prod_univ_three,g0,g1,g2,e0,e1,e2]
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
        ←ENNReal.rpow_mul,←ENNReal.rpow_mul]
      calc
        _=f y^(p*a)*f y^(p*b)*(k (x-y)^(q*a)*k (x-y)^(q*c)):=by ac_rfl
        _=_:=by rw [←ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp0.le ha) (mul_nonneg hp0.le hb),
          ←ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hq0.le ha) (mul_nonneg hq0.le hc),hpa,hqc,ENNReal.rpow_one,ENNReal.rpow_one]
    simp_rw [E] at H
    simp only [Fin.prod_univ_three,g0,g1,g2,e0,e1,e2] at H
    rw [hK] at H
    change positiveEuclideanConvolution f k x≤J x^a*A^b*B^c at H
    have Hp:=ENNReal.rpow_le_rpow H hr.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hr.le,ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul,har,ENNReal.rpow_one] at Hp
  have hJ:(∫⁻ x,J x)=A*B:=by
    unfold J
    rw [lintegral_lintegral_swap]
    · have E(y:Euclidean n):(∫⁻ x,f y^p*k (x-y)^q)=f y^p*B:=by
        have hm:Measurable (fun x:Euclidean n=>k (x-y)^q):=(hk.comp (measurable_id.sub measurable_const)).pow_const _
        rw [lintegral_const_mul _ hm]
        have hT:(∫⁻ x,k (x-y)^q)=B:=by
          simpa only [sub_eq_add_neg,Function.comp_apply] using
            (measurePreserving_add_right (volume:Measure (Euclidean n)) (-y)).lintegral_comp (hk.pow_const q)
        rw [hT]
      -- The remaining translate uses x-y, not y-x.
      simp_rw [E]
      rw [lintegral_mul_const _ (hf.pow_const _)]
    · exact ((hf.comp measurable_snd).pow_const _ |>.mul
        ((hk.comp (measurable_fst.sub measurable_snd)).pow_const _)).aemeasurable
  calc
    _≤∫⁻ x,J x*A^(b*r)*B^(c*r):=lintegral_mono hpoint
    _=(A*B)*A^(b*r)*B^(c*r):=by
      have hm:Measurable (fun x=>J x*A^(b*r)):=hJm.mul measurable_const
      rw [lintegral_mul_const _ hm,lintegral_mul_const _ hJm,hJ]
    _=A*A^(b*r)*(B*B^(c*r)):=by ac_rfl
    _=A^(r/p)*B^(r/q):=by
      nth_rw 1 [←ENNReal.rpow_one A]
      nth_rw 1 [←ENNReal.rpow_one B]
      rw [←ENNReal.rpow_add_of_nonneg _ _ zero_le_one (mul_nonneg hb hr.le),
        ←ENNReal.rpow_add_of_nonneg _ _ zero_le_one (mul_nonneg hc hr.le),hbr,hcr]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
