/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.CosinePolynomial
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.RadialBounded

/-! # Bounded double radial lift of cosine polynomials -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped ContDiff NNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [Nontrivial X] [Nontrivial Y]
  {m : ℕ} {α : ℝ≥0}

private def swapLinear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : E × F →L[ℝ] F × E :=
  (ContinuousLinearMap.snd ℝ E F).prod (ContinuousLinearMap.fst ℝ E F)

private theorem swapLinear_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ‖(swapLinear : E × F →L[ℝ] F × E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  simp [swapLinear,Prod.norm_def,max_comm]

private def swapHolder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hα : α ≤ 1)
    (u : BoundedHolder (E × F) ℝ m α) : BoundedHolder (F × E) ℝ m α :=
  BoundedHolder.affineHolder swapLinear 0 swapLinear_norm_le hα u

private theorem swapHolder_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hα : α ≤ 1)
    (u : BoundedHolder (E × F) ℝ m α) (z : F × E) : swapHolder hα u z = u (z.2,z.1) := by
  simp [swapHolder,swapLinear]

private theorem swapHolder_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hα : α ≤ 1)
    (u : BoundedHolder (E × F) ℝ m α) : ‖swapHolder hα u‖ ≤ 2*‖u‖ :=
  BoundedHolder.norm_affineHolder_le _ _ _ _ _

/-- The actual double radial extension of any cosine polynomial has
uniform Hölder norm in terms of the original actual angular Hölder
norm. -/
theorem exists_doubleRadial_bound (m : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BoundedHolder (ℝ × ℝ) ℝ m α,
      IsCosinePolynomial (u : ℝ × ℝ → ℝ) →
      ∃ v : BoundedHolder (X × Y) ℝ m α, (v : X × Y → ℝ) = doubleRadial u ∧
        ‖v‖ ≤ C*‖u‖ := by
  obtain ⟨A,hA,hX⟩ := exists_radialBoundedHolder_bound (X := X) (P := Y) m α hα hα₁
  obtain ⟨B,hB,hY⟩ := exists_radialBoundedHolder_bound (X := Y) (P := ℝ) m α hα hα₁
  refine ⟨4*A*B,by positivity,?_⟩
  intro u hu
  let s := swapHolder hα₁ u
  have hs : (s : ℝ × ℝ → ℝ) = fun z => u (z.2,z.1) :=
    funext (swapHolder_apply hα₁ u)
  have hss : ContDiff ℝ ω (s : ℝ × ℝ → ℝ) := by
    rw [hs]
    exact hu.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
  have hSR : ContDiff ℝ m (radialExtend s : Y × ℝ → ℝ) := by
    rw [hs]
    exact ((hu.singleRadial_contDiff (Y := Y)).comp (contDiff_snd.prodMk contDiff_fst)).of_le (by simp)
  have hse (z : ℝ × ℝ) : s (-z.1,z.2) = s z := by
    rw [hs]
    exact hu.period_even.2.2.2 z.2 z.1
  obtain ⟨v,hv,hvnorm⟩ := hY s hss hSR hse
  let t := swapHolder hα₁ v
  have ht : (t : ℝ × Y → ℝ) = fun z => u (z.1,‖z.2‖) := by
    funext z
    rw [swapHolder_apply,hv,radialExtend,hs]
  have hts : ContDiff ℝ ω (t : ℝ × Y → ℝ) := ht ▸ hu.singleRadial_contDiff
  have htR : ContDiff ℝ m (radialExtend t : X × Y → ℝ) := by
    rw [ht]
    exact hu.doubleRadial_contDiff.of_le (by simp)
  have hte (z : ℝ × Y) : t (-z.1,z.2) = t z := by
    rw [ht]
    exact hu.period_even.2.2.1 z.1 ‖z.2‖
  obtain ⟨w,hw,hwnorm⟩ := hX t hts htR hte
  refine ⟨w,?_,?_⟩
  · rw [hw,ht]
    rfl
  · have htNorm : ‖t‖ ≤ 2*(B*(2*‖u‖)) :=
      (swapHolder_norm_le hα₁ v).trans (mul_le_mul_of_nonneg_left
        (hvnorm.trans (mul_le_mul_of_nonneg_left (swapHolder_norm_le hα₁ u) hB)) (by norm_num))
    exact hwnorm.trans ((mul_le_mul_of_nonneg_left htNorm hA).trans_eq (by ring))

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
