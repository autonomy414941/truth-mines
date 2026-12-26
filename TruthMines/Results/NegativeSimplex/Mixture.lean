module

public import TruthMines.Results.NegativeSimplex.Grid

/-!
# Lifting a finite transport plan to the original marginals
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Finset
variable {μ ν : Measure E} {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem triple (x y a b m : E) :
    ‖y-x-m‖^2 ≤ 3 * (‖x-a‖^2 + ‖y-b‖^2 + ‖b-a-m‖^2) := by
  have hh : ‖y-x-m‖ ≤ ‖x-a‖ + ‖y-b‖ + ‖b-a-m‖ := by
    conv_lhs => rw [show y-x-m = (-(x-a)+(y-b))+(b-a-m) by abel]
    refine le_trans (norm_add_le _ _) (add_le_add_left ?_ _)
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  nlinarith [sq_nonneg (‖x-a‖ - ‖y-b‖), sq_nonneg (‖x-a‖ - ‖b-a-m‖),
    sq_nonneg (‖y-b‖ - ‖b-a-m‖)]

private theorem prod_cost [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b m : E) (ha : Integrable (fun x => ‖x-a‖^2) μ)
    (hb : Integrable (fun y => ‖y-b‖^2) ν) :
    let c := fun z : E × E => ‖z.2-z.1-m‖^2
    Integrable c (μ.prod ν) ∧ (∫ z, c z ∂μ.prod ν) ≤
      3 * ((∫ x, ‖x-a‖^2 ∂μ) + (∫ y, ‖y-b‖^2 ∂ν) + ‖b-a-m‖^2) := by
  intro c
  have h := (((ha.comp_fst ν).fun_add (hb.comp_snd μ)).fun_add
    (integrable_const (‖b-a-m‖^2))).const_mul 3
  have hi : Integrable c (μ.prod ν) := by
    refine Integrable.mono' h (by unfold c; fun_prop) (ae_of_all _ fun z => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact triple ..
  refine ⟨hi, le_trans (integral_mono hi h fun _ => triple ..) (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_add ((ha.comp_fst ν).fun_add (hb.comp_snd μ))
    (integrable_const _), integral_add (ha.comp_fst ν) (hb.comp_snd μ),
    expect_map measurePreserving_fst (show Measurable (fun x => ‖x-a‖^2) by fun_prop),
    expect_map measurePreserving_snd (show Measurable (fun y => ‖y-b‖^2) by fun_prop)]
  simp

private theorem map_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ξ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    Measure.map f (∑ i, ξ i) = ∑ i, Measure.map f (ξ i) := by
  rw [← Measure.sum_fintype, Measure.map_sum hf.aemeasurable, Measure.sum_fintype]

theorem assemble (A : Grid μ ι) (D : Grid ν κ) (w : ι → κ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = A.p i)
    (hc : ∀ j, ∑ i, w i j = D.p j) (m : E) :
    ∃ P : Measure (E × E), MeasurePreserving Prod.fst P μ ∧ MeasurePreserving Prod.snd P ν ∧
      (∫ z, ‖z.2-z.1-m‖^2 ∂P) ≤
        6 + 3 * ∑ i, ∑ j, w i j * ‖D.x j-A.x i-m‖^2 := by
  have := A.prob
  have := D.prob
  let ξ i j := ENNReal.ofReal (w i j) • (A.part i).prod (D.part j)
  let c (z : E × E) := ‖z.2-z.1-m‖^2
  refine ⟨∑ i, ∑ j, ξ i j, ⟨measurable_fst,?_⟩, ⟨measurable_snd,?_⟩, ?_⟩
  · rw [map_sum _ measurable_fst]
    refine (sum_congr rfl fun i _ => ?_).trans A.mix
    rw [map_sum _ measurable_fst, ← hr i, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw _ _),
      sum_smul]
    exact sum_congr rfl fun j _ => (Measure.map_smul _ measurable_fst.aemeasurable).trans
      (by rw [measurePreserving_fst.map_eq])
  · rw [sum_comm, map_sum _ measurable_snd]
    refine (sum_congr rfl fun j _ => ?_).trans D.mix
    rw [map_sum _ measurable_snd, ← hc j, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw _ _),
      sum_smul]
    exact sum_congr rfl fun i _ => (Measure.map_smul _ measurable_snd.aemeasurable).trans
      (by rw [measurePreserving_snd.map_eq])
  · have hi i j := prod_cost _ _ m (A.finite i) (D.finite j)
    have hξ (i j) : Integrable c (ξ i j) := (hi i j).1.smul_measure ENNReal.ofReal_ne_top
    change (∫ z, c z ∂∑ i, ∑ j, ξ i j) ≤ _
    rw [integral_finsetSum_measure (fun i _ =>
      integrable_finsetSum_measure.mpr (fun j _ => hξ i j))]
    simp_rw [integral_finsetSum_measure (fun j _ => hξ _ j)]
    let a i := ∫ x, ‖x-A.x i‖^2 ∂A.part i
    let b j := ∫ y, ‖y-D.x j‖^2 ∂D.part j
    have H (i j) : (∫ z, c z ∂ξ i j) ≤
        3*(w i j * a i + w i j * b j + w i j * ‖D.x j-A.x i-m‖^2) := by
      unfold ξ
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i j),
        smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (hi i j).2 (hw i j)).trans
        (le_of_eq (by unfold a b; ring))
    refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => H i j))) ?_
    have he : (∑ i, ∑ j, w i j * b j) = ∑ j, D.p j * b j := by
      rw [sum_comm]
      simp_rw [← sum_mul, hc]
    simp only [← mul_sum, sum_add_distrib]
    rw [he]
    simp_rw [← sum_mul, hr]
    change 3*((∑ i, A.p i * a i) + (∑ j, D.p j * b j) + _) ≤ _
    linarith only [show ∑ i, A.p i*a i ≤ 1 from A.error, show ∑ j, D.p j*b j ≤ 1 from D.error]
