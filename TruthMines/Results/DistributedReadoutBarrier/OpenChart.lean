module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Scales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the clean Bell sector of an open subcircuit

The normalized contraction of the remaining boundary indices is a diagonal
sum. Cauchy–Schwarz uses only the dimension of the transmitted code, since
all other summands vanish.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G : Op α} {s t : α → Bool} {μ ρ : ℝ}


private theorem diagonal_bound {m r a : ℕ} (K : Finset (Fin (r+1)))
    (u : OpenIndex m r a → ℂ) (hs : ∀ x ∉ K, ∀ y z, u (0,x,y,z) = 0) :
    (∑ z : Fin a, ‖∑ x : Fin (r+1), u (0,x,x,z)‖^2) ≤
      (K.card : ℝ) * atBond u 0 := by
  calc
    _ ≤ ∑ z : Fin a, (K.card : ℝ) * ∑ x ∈ K, ‖u (0,x,x,z)‖^2 := by
      apply sum_le_sum
      intro z _
      rw [← sum_subset (subset_univ K) (fun x _ hx => hs x hx x z)]
      apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
      simpa using sum_mul_sq_le_sq_mul_sq K (fun _ => (1:ℝ)) (fun x => ‖u (0,x,x,z)‖)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ x, ∑ z, ‖u (0,x,x,z)‖^2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ _ := by
          apply sum_le_sum
          intro x _
          exact single_le_sum (f := fun y => ∑ z, ‖u (0,x,y,z)‖^2)
            (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ x)

public theorem chart_bound (hc : openChart G s μ) {v : α → ℂ} (hv : G *ᵥ v = 0) :
    sector s v ≤ μ * vectorNormSq v := by
  obtain ⟨m,r,a,K,U,hd,hn,hb,hr⟩ := hc
  obtain ⟨he,hs⟩ := hr v hv
  have hm : (m+1 : ℝ) * atBond (U *ᵥ v) 0 = vectorNormSq v := by
    calc
      _ = ∑ _i : Fin (m+1), atBond (U *ᵥ v) 0 := by simp
      _ = ∑ i : Fin (m+1), atBond (U *ᵥ v) i := sum_congr rfl (fun i _ => he 0 i)
      _ = vectorNormSq (U *ᵥ v) := by
        simp only [atBond, vectorNormSq, Fintype.sum_prod_type]
      _ = _ := hn v
  have hnon : 0 ≤ atBond (U *ᵥ v) 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r+1 by positivity)
  rw [hb]
  apply le_trans (diagonal_bound K _ hs)
  calc
    _ ≤ μ * (r+1 : ℝ) * (m+1 : ℝ) * atBond (U *ᵥ v) 0 :=
      mul_le_mul_of_nonneg_right hd hnon
    _ = _ := by rw [mul_assoc, hm]; ring

end
end TruthMines.Results.DistributedReadoutBarrier
