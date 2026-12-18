import TruthMines.MultilinearStrength.Budgets
import TruthMines.Core.Algebra.PartitionRank

/-! Coordinates in eight dimensions per block. Use the existing tensor
partition rank and associated coefficient polynomial. -/

namespace TruthMines.MultilinearStrength
open Module LinearMap Finset TruthMines.Core.Algebra.PartitionRank
noncomputable section

abbrev Idx (I : Type) := I × (Fin 4 ⊕ Fin 4)
abbrev Array4 (I K : Type) := Tensor 3 (Idx I) (Idx I) K

variable {K I : Type} [Field K] [Fintype I]

def coord : Space I K ≃ₗ[K] (Idx I → K) where
  toFun x p := Sum.elim (x p.1).1 (x p.1).2 p.2
  invFun v i := (fun j => v (i,.inl j), fun j => v (i,.inr j))
  left_inv := fun _ => rfl
  right_inv v := by funext p; rcases p with ⟨i,j|j⟩ <;> rfl
  map_add' x y := by funext p; rcases p with ⟨i,j|j⟩ <;> rfl
  map_smul' c x := by funext p; rcases p with ⟨i,j|j⟩ <;> rfl

open scoped Classical in
def unit (i : Idx I) : Space I K := coord.symm (Pi.single i 1)

def table (I K : Type) [Fintype I] [Field K] : Array4 I K :=
  fun f l => tensor (unit (f 0)) (unit (f 1)) (unit (f 2)) (unit l)

def value (T : Array4 I K) (x y z w : Space I K) :=
  ∑ i, ∑ j, ∑ k, ∑ l, coord x i * coord y j * coord z k * coord w l * T ![i,j,k] l

theorem units (x : Space I K) : ∑ i, coord x i • unit i = x := by
  classical
  apply coord.injective
  simp [unit,map_sum,show ∀ i, coord x i • Pi.single i (1 : K) = Pi.single i (coord x i) by
    intro i; ext a; simp [Pi.single_apply,mul_ite],univ_sum_single]

theorem tensor_expand (x y z w : Space I K) :
    tensor x y z w = ∑ j, coord y j * tensor x (unit j) z w := by
  unfold tensor
  rw [show (∑ j, coord y j * ∑ i, block (x i) (unit j i) (z i) (w i)) =
    ∑ i, ∑ j, coord y j * block (x i) (unit j i) (z i) (w i) by
      simp only [mul_sum]; rw [sum_comm]]
  apply sum_congr rfl
  intro i _
  have he : ∑ j, coord y j • unit j i = y i := by
    simpa [Finset.sum_apply] using congrFun (units y) i
  change test K (raw (x i) (y i)) (blades (z i) (w i)) = _
  rw [← he,map_sum,map_sum,LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem eval_table (x y z w : Space I K) : value (table I K) x y z w = tensor x y z w := by
  have he (a b c d : Space I K) :
      tensor a b c d = ∑ i, coord a i * tensor (unit i) b c d := by
    rw [tensor_alt b a,tensor_expand b a]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [tensor_alt b (unit i),mul_neg]
  have hw (a b c d : Space I K) :
      tensor a b c d = ∑ i, coord d i * tensor a b c (unit i) := by
    rw [transpose,tensor_expand]
    exact sum_congr rfl fun i _ => congrArg (coord d i * ·) (transpose _ _ _ _)
  unfold value
  rw [he x y z w]
  apply sum_congr rfl
  intro i _
  rw [tensor_expand (unit i) y,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [transpose (unit i) (unit j) z w,he z,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [transpose (unit k) w (unit i) (unit j),hw,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro l _
  simp [table,mul_assoc]

end
end TruthMines.MultilinearStrength
