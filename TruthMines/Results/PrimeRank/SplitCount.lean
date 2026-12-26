module

public import TruthMines.Results.PrimeRank.Axis

/-! Summing the split fiber sizes over the first Gaussian parameter. -/

@[expose] public section

namespace TruthMines.Results.PrimeRank
open Finset SharpBias
noncomputable section

variable {F : Type} [Field F] [Fintype F]

private theorem separated (a a' : F) :
    (∑ v : G F, ∑ w : G F, ∑ z : G F,
      ind (Axis a a' v z.1 ∧ Axis a' a w z.2)) = size a a' * size a' a := by
  simp_rw [ind_and]
  have he (v w : G F) :
      (∑ z : G F, ind (Axis a a' v z.1) * ind (Axis a' a w z.2)) =
        (∑ d, ind (Axis a a' v d)) * ∑ d, ind (Axis a' a w d) := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
  simp_rw [he]
  rw [size,size,sum_mul_sum]

theorem split_count (h : IsSquare (-1 : F)) (h₂ : (2 : F) ≠ 0) :
    (zeroCount (tensor F) : ℝ) = 2*(Fintype.card F : ℝ)^5 + 3*(Fintype.card F : ℝ)^4 -
      6*(Fintype.card F : ℝ)^3 + 2*(Fintype.card F : ℝ)^2 := by
  obtain ⟨t,ht⟩ := h
  have ht' : t^2 = -1 := by rw [sq,ht]
  rw [count (reorder (split ht' h₂))]
  simp only [criterion ht' h₂, separated]
  rw [Fintype.sum_prod_type]
  let q : ℝ := Fintype.card F
  refine (one_rest _ ((q*(2*q-1))^2 + (q-1)*(q^2)^2)
    ((q^2)^2 + (q-1)*q^2) ?_ ?_).trans ?_
  · apply one_rest _ ((q*(2*q-1))^2) ((q^2)^2)
    · rw [size_zero,sq]
    · intro a ha
      rw [size_left ha,size_right ha,sq (q^2)]
  · intro a ha
    apply one_rest _ ((q^2)^2) (q^2)
    · rw [size_left ha,size_right ha,sq (q^2)]
    · intro b hb
      rw [size_both ha hb,size_both hb ha,sq]
  · unfold q
    ring

end
end TruthMines.Results.PrimeRank
