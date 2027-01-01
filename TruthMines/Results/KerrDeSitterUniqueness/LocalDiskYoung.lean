/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLogKernel
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The planar L²-to-L^q Young estimate

The three-factor Hölder proof uses the native nonnegative-integral
inequality and Haar translation invariance. The kernel exponent is
r=2q/(q+2), and the argument includes q=2. No regularity or boundedness
of the actual singular kernel is postulated.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def planarConv (K f : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, K (x-y)*f y

theorem planarConv_measurable {K f : Plane → ℝ≥0∞} (hK : Measurable K)
    (hf : Measurable f) : Measurable (planarConv K f) := by
  unfold planarConv
  exact Measurable.lintegral_prod_right' ((hK.comp (measurable_fst.sub measurable_snd)).mul
    (hf.comp measurable_snd))

theorem lintegral_translate_sub (K : Plane → ℝ≥0∞) (hK : Measurable K) (x : Plane) :
    (∫⁻ y, K (x-y)) = ∫⁻ y, K y := by
  have hmp : MeasurePreserving (fun y : Plane => x-y) volume volume := by
    have := (measurePreserving_add_left (volume:Measure Plane) x).comp
      (Measure.measurePreserving_neg (volume:Measure Plane))
    simpa [sub_eq_add_neg, Function.comp_def] using this
  exact hmp.lintegral_comp hK

theorem lintegral_sub_translate (K : Plane → ℝ≥0∞) (hK : Measurable K) (y : Plane) :
    (∫⁻ x, K (x-y)) = ∫⁻ x, K x := by
  have h := (measurePreserving_add_right (volume:Measure Plane) (-y)).lintegral_comp hK
  simpa [sub_eq_add_neg] using h

def youngExponent (q : ℝ) : ℝ := 2*q/(q+2)

theorem youngExponent_pos {q : ℝ} (hq : 2 ≤ q) : 0 < youngExponent q := by
  unfold youngExponent
  positivity

theorem youngExponent_lt_two {q : ℝ} (hq : 2 ≤ q) : youngExponent q < 2 := by
  unfold youngExponent
  apply (div_lt_iff₀ (by positivity : 0 < q+2)).2
  linarith

/-- Young's inequality expressed directly in terms of powers of the true
nonnegative integrals (no finite/infinite norm cases need to be hidden). -/
theorem planarConv_young_rpow {K f : Plane → ℝ≥0∞} (hK : Measurable K) (hf : Measurable f)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫⁻ x, (planarConv K f x)^q) ≤
      (∫⁻ x, K x ^ youngExponent q)^(q/2+1) * (∫⁻ y, f y^(2:ℝ))^(q/2) := by
  let r := youngExponent q
  let A := ∫⁻ x, K x^r
  let B := ∫⁻ y, f y^(2:ℝ)
  let J (x : Plane) := ∫⁻ y, K (x-y)^r * f y^(2:ℝ)
  have hq0 : 0 < q := by linarith
  have hr : 0 < r := youngExponent_pos hq
  have hw : 0 ≤ 1/2-1/q := by
    have h := (div_le_iff₀ hq0).2 (by linarith : 1 ≤ (1/2:ℝ)*q)
    linarith
  have hrid : r*(1/q)+r*(1/2)=1 := by
    dsimp [r,youngExponent]
    field_simp
    ring
  have hJ : Measurable J := by
    unfold J
    exact Measurable.lintegral_prod_right' (((hK.comp (measurable_fst.sub measurable_snd)).pow_const r).mul
      ((hf.comp measurable_snd).pow_const 2))
  have hpt (x : Plane) : planarConv K f x ≤ J x^(1/q)*A^(1/2:ℝ)*B^(1/2-1/q) := by
    let F : Fin 3 → Plane → ℝ≥0∞ :=
      ![fun y => K (x-y)^r*f y^(2:ℝ), fun y => K (x-y)^r, fun y => f y^(2:ℝ)]
    let w : Fin 3 → ℝ := ![1/q,1/2,1/2-1/q]
    have hm : ∀ i, AEMeasurable (F i) volume := by
      intro i
      fin_cases i
      · exact (((hK.comp (measurable_const.sub measurable_id)).pow_const r).mul (hf.pow_const 2)).aemeasurable
      · exact ((hK.comp (measurable_const.sub measurable_id)).pow_const r).aemeasurable
      · exact (hf.pow_const 2).aemeasurable
    have hsum : ∑ i : Fin 3, w i = 1 := by simp [w,Fin.sum_univ_three]; ring
    have hpos : ∀ i : Fin 3, 0 ≤ w i := by
      intro i
      fin_cases i
      · exact div_nonneg (by norm_num) hq0.le
      · norm_num [w]
      · exact hw
    have h := ENNReal.lintegral_prod_norm_pow_le (μ:=(volume:Measure Plane))
      (Finset.univ : Finset (Fin 3)) (fun i _ => hm i) hsum (fun i _ => hpos i)
    simp only [Fin.prod_univ_three,F,w,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two] at h
    have hshift : (∫⁻ y, K (x-y)^r) = A :=
      lintegral_translate_sub (fun y => K y^r) (hK.pow_const r) x
    rw [hshift] at h
    change (∫⁻ y, (K (x-y)^r * f y^(2:ℝ))^(1/q) *
      (K (x-y)^r)^(1/2:ℝ) * (f y^(2:ℝ))^(1/2-1/q)) ≤ J x^(1/q)*A^(1/2:ℝ)*B^(1/2-1/q) at h
    convert h using 1
    apply lintegral_congr
    intro y
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/q)]
    simp only [← ENNReal.rpow_mul]
    rw [show K (x-y)^(r*(1/q)) * f y^(2*(1/q)) *
        K (x-y)^(r*(1/2:ℝ)) * f y^(2*(1/2-1/q)) =
      (K (x-y)^(r*(1/q))*K (x-y)^(r*(1/2:ℝ)))*
      (f y^(2*(1/q))*f y^(2*(1/2-1/q))) by ac_rfl,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg (by norm_num) hw),
      hrid,show 2*(1/q)+2*(1/2-1/q)=1 by ring,ENNReal.rpow_one,ENNReal.rpow_one]
  have hpow (x : Plane) : (planarConv K f x)^q ≤ J x * A^(q/2)*B^(q/2-1) := by
    have h := ENNReal.rpow_le_rpow (hpt x) hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show 1/q*q=1 by field_simp, ENNReal.rpow_one,
      show (1/2:ℝ)*q=q/2 by ring,
      show (1/2-1/q)*q=q/2-1 by field_simp] at h
    exact h
  have hJS : (∫⁻ x, J x) = A*B := by
    unfold J
    rw [lintegral_lintegral_swap (by
      exact (((hK.comp (measurable_fst.sub measurable_snd)).pow_const r).mul
        ((hf.comp measurable_snd).pow_const 2)).aemeasurable)]
    calc
      _ = ∫⁻ y, A*f y^(2:ℝ) := by
        apply lintegral_congr
        intro y
        have hm : AEMeasurable (fun x : Plane => K (x-y)^r) volume :=
          ((hK.comp (measurable_id.sub measurable_const)).pow_const r).aemeasurable
        rw [lintegral_mul_const'' _ hm]
        congr 1
        exact lintegral_sub_translate (fun x => K x^r) (hK.pow_const r) y
      _ = _ := lintegral_const_mul'' A (hf.pow_const 2).aemeasurable
  calc
    _ ≤ ∫⁻ x, J x*A^(q/2)*B^(q/2-1) := lintegral_mono hpow
    _ = (A*B)*A^(q/2)*B^(q/2-1) := by
      rw [lintegral_mul_const'' _ (hJ.mul_const _).aemeasurable,
        lintegral_mul_const'' _ hJ.aemeasurable,hJS]
    _ = _ := by
      rw [show (A*B)*A^(q/2)*B^(q/2-1) =
        (A^(q/2)*A^(1:ℝ))*(B^(q/2-1)*B^(1:ℝ)) by simp; ac_rfl,
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num),show q/2-1+1=q/2 by ring]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
