/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DressedFluxPageCocycle

/-! # Actual four-page cycle estimate

An L² slice kernel, including a conditional root-mean-square page
kernel, has a four-cycle integral bounded by the square of its L²
mass. The estimate is obtained by AM–GM on opposite edges, with
literal cyclic permutation of the product slice measure.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

open MeasureTheory
variable {X : Type*} [MeasurableSpace X]

/-- Shift the four independently integrated slices by one position. -/
def cycleShift : ((X × X) × (X × X)) ≃ᵐ ((X × X) × (X × X)) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodAssoc.symm).trans
      (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc))

theorem cycleShift_apply (z : (X × X) × (X × X)) :
    cycleShift z = ((z.1.2,z.2.1),(z.2.2,z.1.1)) := rfl

theorem measurePreserving_cycleShift (ν : Measure X) [SFinite ν] :
    MeasurePreserving (cycleShift : ((X × X) × (X × X)) ≃ᵐ _) ((ν.prod ν).prod (ν.prod ν))
      ((ν.prod ν).prod (ν.prod ν)) := by
  have h1 := measurePreserving_prodAssoc ν ν (ν.prod ν)
  have h2 := (MeasurePreserving.id ν).prod
    (measurePreserving_prodAssoc ν ν ν).symm
  have h3 := Measure.measurePreserving_swap (μ:=ν) (ν:=(ν.prod ν).prod ν)
  have h4 := measurePreserving_prodAssoc (ν.prod ν) ν ν
  exact h4.comp (h3.comp (h2.comp h1))

/-- Four-cycle integral on the actual product measure. -/
theorem fourCycle_le_sq_integral (ν : Measure X) [SFinite ν]
    (K : X × X → ℝ) (hK : Measurable K) (h0 : ∀ z, 0 ≤ K z)
    (h2 : Integrable (fun z => K z^2) (ν.prod ν)) :
    (∫ z : (X × X) × (X × X),
      K z.1*K (z.1.2,z.2.1)*K z.2*K (z.2.2,z.1.1) ∂(ν.prod ν).prod (ν.prod ν))
      ≤ (∫ z, K z^2 ∂ν.prod ν)^2 := by
  let μ := (ν.prod ν).prod (ν.prod ν)
  let A : (X × X) × (X × X) → ℝ := fun z => K z.1^2*K z.2^2
  let B : (X × X) × (X × X) → ℝ := fun z => A (cycleShift z)
  let F : (X × X) × (X × X) → ℝ :=
    fun z => K z.1*K (z.1.2,z.2.1)*K z.2*K (z.2.2,z.1.1)
  have hAi : Integrable A μ := h2.mul_prod h2
  have hshift := measurePreserving_cycleShift ν
  have hBi : Integrable B μ := hshift.integrable_comp_of_integrable hAi
  have hAB : ∀ z, F z ≤ (A z+B z)/2 := by
    intro z
    dsimp only [F,A,B]
    rw [cycleShift_apply]
    nlinarith only [sq_nonneg (K z.1*K z.2-K (z.1.2,z.2.1)*K (z.2.2,z.1.1))]
  have hFi : Integrable F μ := by
    apply ((hAi.add hBi).div_const 2).mono'
    · exact (show Measurable F by dsimp [F]; fun_prop).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [F]; exact mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _)) (h0 _))]
      exact hAB z
  change (∫ z, F z ∂μ) ≤ _
  calc
    _ ≤ ∫ z, (A z+B z)/2 ∂μ :=
      integral_mono hFi ((hAi.add hBi).div_const 2) hAB
    _ = _ := by
      rw [integral_div,integral_add hAi hBi]
      have hBe : (∫ z, B z ∂μ)=(∫ z, A z ∂μ) := hshift.integral_comp' A
      have hAe : (∫ z, A z ∂μ)=(∫ z, K z^2 ∂ν.prod ν)^2 := by
        unfold A μ
        rw [integral_prod_mul (fun z => K z^2) (fun z => K z^2),pow_two]
      rw [hBe,hAe]
      ring

end TruthMines.Results.YangMills4DMassGap.DressedFlux
