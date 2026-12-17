import TruthMines.PlanarPhoton.Kernel
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Parseval's formula for two kernels
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

variable {ι : Type} (b : HilbertBasis ι ℝ H)

include b in
theorem basis_countable : Countable ι := by
  have hd : IsDiscrete (range b) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨{x : H | 0 < ⟪x,b i⟫_ℝ}, isOpen_lt continuous_const
      (continuous_id.inner continuous_const), ?_⟩
    ext x
    constructor
    · rintro ⟨h, j, rfl⟩
      by_cases e : j = i
      · simp [e]
      exact False.elim ((b.orthonormal.inner_eq_zero e).not_gt h)
    · rintro rfl
      exact ⟨by simp [b.orthonormal.norm_eq_one], mem_range_self i⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let := ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd).to_subtype
  exact (show Function.Injective (rangeFactorization b) from
    fun _ _ he => b.orthonormal.linearIndependent.injective (congrArg Subtype.val he)).countable

namespace Sq

variable {k l : Kernel} (hk : Sq k) (hl : Sq l)
include b hk

private theorem basis_row [Countable ι] : ∀ᵐ x ∂unit,
    ∃ r : H, (⇑r =ᵐ[unit] k x) ∧ ∀ i, op hk (b i) x = ⟪r, b i⟫_ℝ := by
  filter_upwards [row_mem hk, ae_all_iff.mpr (fun i => op_apply hk (b i))] with x hx he
  exact ⟨hx.toLp _, hx.coeFn_toLp, fun i => (he i).trans (inner_toLp hx (b i)).symm⟩

private theorem basis_squares [Countable ι] :
    ∀ᵐ x ∂unit, HasSum (fun i => (op hk (b i) x)^2) (∫ y, k x y ^ 2 ∂unit) := by
  filter_upwards [basis_row b hk] with x hx
  obtain ⟨r, hr, he⟩ := hx
  have h : ⟪r,r⟫_ℝ = ∫ y, k x y ^ 2 ∂unit := by
    rw [inner_int]
    apply integral_congr_ae
    filter_upwards [hr] with y hy
    rw [hy,sq]
  rw [← h]
  exact (b.hasSum_inner_mul_inner r r).congr_fun fun i => by
    rw [he, sq, real_inner_comm (b i) r]

include hl

theorem basis_expansion :
    HasSum (fun i => ⟪op hk (b i), op hl (b i)⟫_ℝ)
      (∫ x, ∫ y, k x y * l x y ∂unit ∂unit) := by
  let := basis_countable b
  let M (i : ι) (x : ℝ) := op hk (b i) x ^ 2 + op hl (b i) x ^ 2
  have hs : ∀ᵐ x ∂unit, HasSum (fun i => M i x)
      ((∫ y, k x y ^ 2 ∂unit) + ∫ y, l x y ^ 2 ∂unit) := by
    filter_upwards [basis_squares b hk, basis_squares b hl] with x h j
    exact h.add j
  simp only [inner_int]
  apply hasSum_integral_of_dominated_convergence M
  · intro i
    exact (Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)
  · intro i
    filter_upwards with x
    dsimp only [M]
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (op hk (b i) x + op hl (b i) x),
      sq_nonneg (op hk (b i) x - op hl (b i) x)]
  · exact hs.mono fun _ h => h.summable
  · apply ((row_norm hk).add (row_norm hl)).congr
    filter_upwards [hs] with x h
    exact h.tsum_eq.symm
  · filter_upwards [basis_row b hk, basis_row b hl] with x hk' hl'
    obtain ⟨r, hr, er⟩ := hk'
    obtain ⟨s, hs', es⟩ := hl'
    have h : ⟪r,s⟫_ℝ = ∫ y, k x y * l x y ∂unit := by
      rw [inner_int]
      apply integral_congr_ae
      filter_upwards [hr,hs'] with y hy hz
      rw [hy,hz]
    rw [← h]
    exact (b.hasSum_inner_mul_inner r s).congr_fun fun i => by
      rw [er, es, real_inner_comm (b i) s]

end Sq

end TruthMines.PlanarPhoton
