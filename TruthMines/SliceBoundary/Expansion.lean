import TruthMines.InseparableSlice.Factors
import TruthMines.SliceBoundary.Lift

/-! Expand all three arguments in powers of the simple generator. -/

open Module Finset Matrix TruthMines.InseparableSlice

namespace TruthMines.SliceBoundary

noncomputable section

variable {ι : Type} [Fintype ι] {K E : Type} [Field K] [Field E] [Algebra K E] {m : ℕ}

theorem extend_form (T : Table ι K) (x y z : ι → K) :
    form (changeField T) (embed E x) (embed E y) (embed E z) =
      algebraMap K E (form T x y z) := by
  simp only [form, contraction, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, of_apply, embed, changeField, map_mul, map_sum]

theorem form_smul (T : Table ι K) (x y z : ι → K) (a b c : K) :
    form T (a • x) (b • y) (c • z) = a * b * c * form T x y z := by
  have he : contraction T (a • x) = a • contraction T x := by
    simp [contraction, Finset.smul_sum, mul_smul]
  rw [form, he, smul_mulVec, mulVec_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, form, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ac_rfl

theorem form_sum {J : Type} [Fintype J] (T : Table ι K) (x y z : J → ι → K) :
    form T (∑ i, x i) (∑ i, y i) (∑ i, z i) = ∑ i, ∑ j, ∑ k, form T (x i) (y j) (z k) := by
  have he : contraction T (∑ i, x i) = ∑ i, contraction T (x i) := by
    simp only [contraction, Finset.sum_apply, Finset.sum_smul]
    exact sum_comm
  rw [form, he, sum_mulVec, sum_dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mulVec_sum, sum_dotProduct]
  rfl

theorem expansion (T : Table ι K) (α : E) (p q r : Blocks ι K m) :
    form (changeField T) (ev α m p) (ev α m q) (ev α m r) =
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      form T (p i) (q j) (r k) • α ^ (i.val+j.val+k.val) := by
  change form _ (∑ i, α ^ i.val • embed E (p i)) (∑ j, α ^ j.val • embed E (q j))
    (∑ k, α ^ k.val • embed E (r k)) = _
  rw [form_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [form_smul, extend_form, Algebra.smul_def, pow_add, pow_add, mul_comm]

end
end TruthMines.SliceBoundary
