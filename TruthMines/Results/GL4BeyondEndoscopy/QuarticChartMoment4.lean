-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.PolynomialAreaMajorant4

/-! # From independent gap singularities to the full discriminant moment -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4→ℝ

def regularRpow4 (x q : ℝ) : ℝ := if x=0 then 0 else |x| ^ q

theorem regularRpow4_nonneg (x q : ℝ) : 0≤regularRpow4 x q := by
  unfold regularRpow4
  split_ifs <;> positivity

theorem measurable_regularRpow4 (q : ℝ) : Measurable (fun x=>regularRpow4 x q) := by
  have he : (fun x=>regularRpow4 x q)=fun x : ℝ=>if x=0 then 0 else Real.exp (Real.log |x| * q) := by
    funext x
    unfold regularRpow4
    split_ifs with hx
    · rfl
    · exact Real.rpow_def_of_pos (abs_pos.mpr hx) _
  rw [he]
  exact measurable_const.ite (measurableSet_singleton 0)
    (Real.continuous_exp.measurable.comp ((Real.measurable_log.comp continuous_abs.measurable).mul_const _))

private theorem ae_linear_coordinate_ne4 (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L.det≠0) :
    ∀ᵐ x : V4 ∂volume,∀ i,(L*ᵥx) i≠0 := by
  let T := Matrix.toLin' L
  have hT : Measurable T := T.continuous_on_pi.measurable
  apply ae_all_iff.mpr
  intro i
  have h : ∀ᵐ x : V4 ∂volume,x i≠0 :=
    Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure ℝ)) i 0
  have hh : ∀ᵐ x : V4 ∂Measure.map T volume,x i≠0 := by
    rw [show Measure.map T volume=ENNReal.ofReal |L.det⁻¹| • (volume:Measure V4) from
      Real.map_matrix_volume_pi_eq_smul_volume_pi hL]
    exact h.filter_mono (ae_smul_measure_le _)
  exact (ae_map_iff hT.aemeasurable
    ((measurable_pi_apply i) (measurableSet_singleton 0)).compl).mp hh

/-- A compact real root chart with three independent gap variables gives
absolute integrability of the entire Vandermonde to exponent q>-1/2. -/
theorem integrableOn_quarticGapPower4 (A : V4→ℝ) (hA : Continuous A)
    (S : Set V4) (hS : IsCompact S)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L.det≠0)
    (R q : ℝ) (hR : 0≤R) (hq : -(1:ℝ)/2<q)
    (hbox : ∀ x∈S,∀ i,|(L*ᵥx) i| ≤R)
    (hgap : ∀ x∈S,(|(L*ᵥx) 1| * |(L*ᵥx) 2| * |(L*ᵥx) 3|)^2≤|A x|) :
    IntegrableOn (fun x=>regularRpow4 (A x) q) S := by
  have hm := (measurable_regularRpow4 q).comp hA.measurable
  by_cases hq₀ : 0≤q
  · have hI : IntegrableOn (fun x=>|A x| ^ q) S :=
      ((Real.continuous_rpow_const hq₀).comp hA.abs).continuousOn.integrableOn_compact hS
    apply hI.mono' hm.aestronglyMeasurable
    filter_upwards with x
    change ‖regularRpow4 (A x) q‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (regularRpow4_nonneg _ _)]
    unfold regularRpow4
    split_ifs
    · positivity
    · exact le_rfl
  · have hI : IntegrableOn (fun x=>rootGapMajorant4 R (2*q) (L*ᵥx)) S :=
      (integrable_rootGapMajorant4_comp R (2*q) hR (by linarith) L hL).integrableOn
    apply hI.mono' hm.aestronglyMeasurable
    have hz := (ae_linear_coordinate_ne4 L hL).filter_mono
      (ae_mono (Measure.restrict_le_self (s:=S)))
    filter_upwards [ae_restrict_mem hS.measurableSet,hz] with x hx hnez
    change ‖regularRpow4 (A x) q‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (regularRpow4_nonneg _ _)]
    by_cases hn : A x=0
    · rw [regularRpow4,ite_eq_left hn]
      exact rootGapMajorant4_nonneg _ _ _
    · rw [regularRpow4,ite_eq_right hn]
      let P := |(L*ᵥx) 1| * |(L*ᵥx) 2| * |(L*ᵥx) 3|
      have hp : 0<P := by
        dsimp [P]
        exact mul_pos (mul_pos (abs_pos.mpr (hnez 1)) (abs_pos.mpr (hnez 2))) (abs_pos.mpr (hnez 3))
      calc
        _ ≤ (P^2)^q := Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero hp.ne')
            (hgap x hx) (not_le.mp hq₀).le
        _ = P^(2*q) := by rw [Real.rpow_mul hp.le,Real.rpow_two]
        _ ≤ _ := rootGapMajorant4_dominates R (2*q) (L*ᵥx) (hbox x hx)

/-- For the actual coefficient map with |D|=V² and |Jac|=c|V|, the
full weighted area integral equals the genuine gap power with exponent
2w+1. This yields the boundary -3/4, not an artificial smaller strip. -/
theorem quarticChartMoment_weighted4 (f : V4→V4) (df : V4→(V4→L[ℝ]V4))
    (A : V4→ℝ) (S : Set V4) (hS : MeasurableSet S) (c w : ℝ) (hc : 0≤c)
    (hD : ∀ x∈S,|fullDisc4 (f x)|=(A x)^2)
    (hJ : ∀ x∈S,|(df x).det|=c*|A x|)
    (hI : IntegrableOn (fun x=>regularRpow4 (A x) (2*w+1)) S) :
    (∫⁻ x in S,ENNReal.ofReal |(df x).det| *
        ENNReal.ofReal (regularRpow4 (fullDisc4 (f x)) w))<⊤ := by
  have hEq : (fun x=>ENNReal.ofReal |(df x).det| *
        ENNReal.ofReal (regularRpow4 (fullDisc4 (f x)) w))=ᵐ[volume.restrict S]
      (fun x=>ENNReal.ofReal (c*regularRpow4 (A x) (2*w+1))) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [hJ x hx,←ENNReal.ofReal_mul (mul_nonneg hc (abs_nonneg _))]
    have hzero : fullDisc4 (f x)=0↔A x=0 := by
      rw [←abs_eq_zero,hD x hx]
      exact pow_eq_zero_iff (by decide)
    by_cases h : A x=0
    · rw [regularRpow4,ite_eq_left ((hzero).mpr h),regularRpow4,ite_eq_left h,h,abs_zero,mul_zero,mul_zero]
    · rw [regularRpow4,ite_eq_right (mt hzero.mp h),regularRpow4,ite_eq_right h,hD x hx]
      congr 1
      have hp : 0 < |A x| := abs_pos.mpr h
      have h₂ : ((A x)^2)^w=|A x|^(2*w) := by
        rw [←sq_abs (A x),←Real.rpow_two,←Real.rpow_mul hp.le]
      have hcomb : |A x| * |A x|^(2*w)=|A x|^(2*w+1) := by
        calc
          _ = |A x|^(1:ℝ)*|A x|^(2*w) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hp]; congr 1; ring
      rw [h₂,mul_assoc,hcomb]
  rw [lintegral_congr_ae hEq]
  exact (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x=>mul_nonneg hc (regularRpow4_nonneg _ _))).mp (hI.const_mul c).2

end TruthMines.Results.GL4BeyondEndoscopy
