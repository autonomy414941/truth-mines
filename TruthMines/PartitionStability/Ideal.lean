import TruthMines.PartitionStability.Recovery

/-!
The scaled tensor polynomial lies in the ideal of pivot errors. Use a
nonzero point of the common denominator and translate the pivot coordinates
to make those errors vanish there.
-/

open Finset MvPolynomial

namespace TruthMines.PartitionStability

noncomputable section

variable {V K ι ο : Type} [Field K] [Fintype ι] {n : ℕ}

theorem point [Infinite K] (q : Fin n → MvPolynomial V K) (hq : ∀ i, q i ≠ 0) :
    ∃ b : V → K, ∀ i, eval b (q i) ≠ 0 := by
  by_contra! h
  have he : ∏ i, q i = 0 := by
    refine MvPolynomial.funext fun b => ?_
    obtain ⟨i,hi⟩ := h b
    rw [map_prod, map_zero]
    exact prod_eq_zero (mem_univ i) hi
  exact (prod_ne_zero_iff.mpr fun i _ => hq i) he

omit [Fintype ι] in
theorem errors [Infinite K] (e : Fin n × ι → V) (y : Fin n → ι → MvPolynomial V K)
    (q : Fin n → MvPolynomial V K) (t : Finset (Fin n × ι)) (hq : ∀ i, q i ≠ 0)
    (hy : ∀ i j, (i,j) ∉ t → y i j = q i * X (e (i,j))) :
    ∃ (b : V → K) (a : Fin n → ι → K) (R : ↥t → MvPolynomial V K),
      eval b (∏ i, q i) ≠ 0 ∧ (∀ k, eval b (R k) = 0) ∧
      ∀ i j, q i * shift e a i j - y i j ∈ Ideal.span (Set.range R) := by
  obtain ⟨b,hb⟩ := point q hq
  let a i j := eval b (y i j) / eval b (q i) - b (e (i,j))
  let R (k : ↥t) := q k.val.1 * shift e a k.val.1 k.val.2 - y k.val.1 k.val.2
  refine ⟨b,a,R,by rw [map_prod]; exact prod_ne_zero_iff.mpr fun i _ => hb i,?_,?_⟩
  · intro k
    simp only [R,shift,a,map_sub,map_mul,map_add,eval_X,eval_C,add_sub_cancel]
    rw [mul_div_cancel₀ _ (hb _),sub_self]
  intro i j
  by_cases h : (i,j) ∈ t
  · exact Ideal.subset_span ⟨⟨(i,j),h⟩,rfl⟩
  have ha : a i j = 0 := by
    simp [a,hy i j h,mul_div_cancel_left₀ _ (hb i)]
  simp [shift,ha,hy i j h]

theorem ideal_member (T : Tensor n ι ο K) (e : Fin n × ι → V)
    (y : Fin n → ι → MvPolynomial V K) (q : Fin n → MvPolynomial V K)
    (a : Fin n → ι → K) (J : Ideal (MvPolynomial V K))
    (h : ∀ i j, q i * shift e a i j - y i j ∈ J) (o : ο) (hy : polynomial T y o = 0) :
    (∏ i, q i) * polynomial T (shift e a) o ∈ J := by
  let g := Ideal.Quotient.mk J
  have he (f : Fin n → ι) :
      g ((∏ i, q i) * ∏ i, shift e a i (f i)) = g (∏ i, y i (f i)) := by
    rw [← prod_mul_distrib, map_prod, map_prod]
    exact prod_congr rfl fun i _ => Ideal.Quotient.eq.mpr (h i (f i))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change g _ = 0
  rw [← map_zero g, ← hy, polynomial, polynomial, mul_sum, map_sum, map_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_left_comm, map_mul, he, ← map_mul]

end
end TruthMines.PartitionStability
