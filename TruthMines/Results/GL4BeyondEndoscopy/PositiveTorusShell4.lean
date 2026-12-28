-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.SplitCartanIwasawa4

/-! # Exact mass of the positive Iwasawa diagonal shell

Ordinary positive multiplicative Lebesgue on the four diagonal
coordinates assigns unit mass to the fourfold shell [1,e]^4. This
is the signed torus calibration after quotienting by its finite signs. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

def positiveTorusShell4 : Set (positiveDiagonal 4) :=
  {a | ∀ i : Fin 4, a.val i ∈ Icc (1:ℝ) (Real.exp 1)}

theorem measurableSet_positiveTorusShell4 : MeasurableSet positiveTorusShell4 := by
  rw [show positiveTorusShell4 =
      ⋂ i : Fin 4, (fun a : positiveDiagonal 4 => a.val i) ⁻¹' Icc 1 (Real.exp 1) by
        ext a; simp [positiveTorusShell4]]
  exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_subtype_coe) measurableSet_Icc

private def positiveScalarShell4 (x : ℝ) : ℝ≥0∞ :=
  (Icc (1:ℝ) (Real.exp 1)).indicator (fun y => ENNReal.ofReal y⁻¹) x

private theorem measurable_positiveScalarShell4 : Measurable positiveScalarShell4 :=
  (measurable_id.inv.ennreal_ofReal).indicator measurableSet_Icc

private theorem positiveScalarShell4_lintegral : (∫⁻ x, positiveScalarShell4 x) = 1 := by
  let e := Real.exp 1
  have he : 1 ≤ e := by
    simpa only [e,Real.exp_zero] using (Real.exp_le_exp.mpr (show (0:ℝ)≤1 by norm_num))
  have hI : IntegrableOn (fun x : ℝ => x⁻¹) (Icc 1 e) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact continuous_id.continuousOn.inv₀
      fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1)
  change (∫⁻ x, (Icc 1 e).indicator (fun x => ENNReal.ofReal x⁻¹) x) = _
  rw [lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal hI
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => inv_nonneg.mpr (zero_le_one.trans hx.1)),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le he,
    integral_inv (by rw [uIcc_of_le he]; simp),div_one]
  change ENNReal.ofReal (Real.log (Real.exp 1)) = _
  rw [Real.log_exp,ENNReal.ofReal_one]

private def positivePairShell4 (p : ℝ × ℝ) : ℝ≥0∞ :=
  positiveScalarShell4 p.1 * positiveScalarShell4 p.2

private theorem measurable_positivePairShell4 : Measurable positivePairShell4 :=
  (measurable_positiveScalarShell4.comp measurable_fst).mul (measurable_positiveScalarShell4.comp measurable_snd)

private theorem positivePairShell4_lintegral : (∫⁻ p, positivePairShell4 p) = 1 := by
  change (∫⁻ p : ℝ × ℝ, positiveScalarShell4 p.1 * positiveScalarShell4 p.2 ∂(volume : Measure ℝ).prod volume) = _
  rw [lintegral_prod_mul measurable_positiveScalarShell4.aemeasurable
    measurable_positiveScalarShell4.aemeasurable,positiveScalarShell4_lintegral,one_mul]

private theorem positiveFourShell4_lintegral : (∫⁻ a : Fin 4 → ℝ, ∏ i : Fin 4,
    positiveScalarShell4 (a i)) = 1 := by
  have he (a : Fin 4 → ℝ) : (∏ i : Fin 4, positiveScalarShell4 (a i)) =
      positivePairShell4 (realPairChart4 a).1 * positivePairShell4 (realPairChart4 a).2 := by
    rw [Fin.prod_univ_four,realPairChart4_apply]
    change positiveScalarShell4 (a 0)*positiveScalarShell4 (a 1)*positiveScalarShell4 (a 2)*
      positiveScalarShell4 (a 3) = positiveScalarShell4 (a 0)*positiveScalarShell4 (a 1)*
      (positiveScalarShell4 (a 2)*positiveScalarShell4 (a 3))
    ac_rfl
  have hm : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => positivePairShell4 q.1*positivePairShell4 q.2) :=
    (measurable_positivePairShell4.comp measurable_fst).mul
      (measurable_positivePairShell4.comp measurable_snd)
  calc
    _ = ∫⁻ a, positivePairShell4 (realPairChart4 a).1 * positivePairShell4 (realPairChart4 a).2 :=
      lintegral_congr he
    _ = ∫⁻ q : (ℝ × ℝ) × (ℝ × ℝ), positivePairShell4 q.1*positivePairShell4 q.2 :=
      measurePreserving_realPairChart4.lintegral_comp hm
    _ = _ := by
      change (∫⁻ q : (ℝ × ℝ) × (ℝ × ℝ), positivePairShell4 q.1*positivePairShell4 q.2 ∂
        (volume : Measure (ℝ × ℝ)).prod volume) = _
      rw [lintegral_prod_mul measurable_positivePairShell4.aemeasurable
        measurable_positivePairShell4.aemeasurable,positivePairShell4_lintegral,one_mul]

/-- The product of the four ordinary positive torus densities has unit
mass on the exact compact shell. -/
theorem positiveTorusShell4_lintegral :
    (∫⁻ a in positiveTorusShell4, positiveTorusDensity4 a ∂positiveDiagonalLebesgue 4) = 1 := by
  let e : positiveDiagonal 4 → Fin 4 → ℝ := Subtype.val
  have hE : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe
    (isOpen_positiveDiagonal 4).measurableSet
  let F (a : Fin 4 → ℝ) := ∏ i : Fin 4, positiveScalarShell4 (a i)
  have hF : Measurable F := Finset.measurable_prod _ fun i _ =>
    measurable_positiveScalarShell4.comp (measurable_pi_apply i)
  have hpt (a : positiveDiagonal 4) :
      positiveTorusShell4.indicator positiveTorusDensity4 a = F a.val := by
    by_cases ha : a ∈ positiveTorusShell4
    · rw [Set.indicator_of_mem ha,positiveTorusDensity4,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (a.property i).le)]
      apply Finset.prod_congr rfl
      intro i _
      exact (Set.indicator_of_mem (ha i) (fun y : ℝ => ENNReal.ofReal y⁻¹)).symm
    · rw [Set.indicator_of_notMem ha]
      symm
      obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i : Fin 4, a.val i ∈ Icc (1:ℝ) (Real.exp 1) from ha)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Set.indicator_of_notMem hi (fun y : ℝ => ENNReal.ofReal y⁻¹)
  rw [← lintegral_indicator measurableSet_positiveTorusShell4]
  calc
    _ = ∫⁻ a : positiveDiagonal 4, F (e a) ∂positiveDiagonalLebesgue 4 := lintegral_congr hpt
    _ = ∫⁻ a, F a ∂(volume : Measure (Fin 4 → ℝ)).restrict (positiveDiagonal 4) := by
      rw [← hE.lintegral_map,positiveDiagonalLebesgue,hE.map_comap]
      rw [show range e = positiveDiagonal 4 by
        ext a; constructor
        · rintro ⟨b,rfl⟩; exact b.property
        · intro ha; exact ⟨⟨a,ha⟩,rfl⟩]
    _ = ∫⁻ a, F a := by
      rw [← lintegral_indicator (isOpen_positiveDiagonal 4).measurableSet]
      apply lintegral_congr
      intro a
      by_cases ha : a ∈ positiveDiagonal 4
      · exact Set.indicator_of_mem ha _
      · rw [Set.indicator_of_notMem ha]
        symm
        obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i : Fin 4, 0 < a i from ha)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact Set.indicator_of_notMem (fun (h : a i ∈ Icc (1:ℝ) (Real.exp 1)) => hi (zero_lt_one.trans_le h.1))
          (fun y : ℝ => ENNReal.ofReal y⁻¹)
    _ = 1 := positiveFourShell4_lintegral

end TruthMines.Results.GL4BeyondEndoscopy
