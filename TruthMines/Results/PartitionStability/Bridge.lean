module

public import TruthMines.Results.PartitionStability.Factors
public import TruthMines.Results.PartitionStability.LowDegree

@[expose] public section

/-!
Project a lower-degree product decomposition onto the multidegree
(1,...,1). The bound is valid for arbitrary factors, in all characteristics.
-/

open Finset MvPolynomial TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionStability

noncomputable section

variable {ι ο K : Type} [Field K] [Fintype ι] [Fintype ο] {n : ℕ}

theorem output (T : Tensor n ι ο K) (o : ο) :
    pderiv (Sum.inr o) (multilinear T) = polynomial T (shift Sum.inl 0) o := by
  classical
  have hh (f : Fin n → ι) (s : Finset (Fin n)) :
      pderiv (Sum.inr o) (∏ j ∈ s, (X (Sum.inl (j,f j)) : Form n ι ο K)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [prod_insert hj,pderiv_mul,ih]; simp
  have he (k : ο) : pderiv (Sum.inr o) (polynomial T (shift Sum.inl 0) k) = 0 := by
    simp [polynomial,shift,map_sum,hh]
  rw [multilinear,map_sum,sum_eq_single o]
  · rw [pderiv_mul,he,pderiv_X_self,one_mul,mul_zero,add_zero]
  · intro j _ hj
    rw [pderiv_mul,he,pderiv_X_of_ne (show (Sum.inr j : Variables n ι ο) ≠ Sum.inr o by simpa),
      zero_mul,mul_zero,zero_add]
  · simp

theorem rank_of_products (hn : 0 < n) (T : Tensor n ι ο K) {r : ℕ}
    (h : Products (n+1) (multilinear T) r) : rank T ≤ 2^(n+1) * r := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let P : Empty → Piece n ι ο K := Empty.elim
    have hh : Represents P T := fun x => isEmptyElim (x ⟨0,hn⟩)
    exact (rank_le hh).trans (by simp)
  | inr hι =>
    obtain ⟨I,hI,L,R,hc,hd,hP⟩ := h
    let B : I ⊕ I → Form n ι ο K := Sum.elim (fun i => center (R i)) (fun i => center (L i))
    let H (o : ο) : I ⊕ I → Form n ι ο K :=
      Sum.elim (fun i => pderiv (Sum.inr o) (L i)) (fun i => pderiv (Sum.inr o) (R i))
    have hb (j) : eval 0 (B j) = 0 := by cases j <;> simp [B,center]
    refine (decompose hn Sum.inl T 0 B H hb ?_).trans ?_
    · intro x o
      have hh := recover (V := Variables n ι ο) (e := Sum.inl) Sum.inl_injective T 0 x o
      rw [← output, hP,map_sum,diff_sum] at hh
      rw [← map_sum,Fintype.sum_sum_type,← sum_add_distrib]
      refine Eq.trans (show T x o = eval (0 : Variables n ι ο → K) (C (T x o)) by simp) ?_
      rw [← hh]
      refine congrArg (eval _) (sum_congr rfl fun i _ => ?_)
      simp only [B,H,Sum.elim_inl,Sum.elim_inr,pderiv_mul,diff_add,
        centered _ _ _ _ (hd i).1,centered _ _ _ _ (hd i).2]
      rw [mul_comm (pderiv _ (L i))]
    · rw [Fintype.card_sum,pow_succ,← two_mul]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hc)).trans (le_of_eq (by ac_rfl))

theorem rank_le_schmidt (hn : 0 < n) (T : Tensor n ι ο K) :
    rank T ≤ 2^(n+1) * schmidt (n+1) (multilinear T) :=
  rank_of_products hn T (Nat.sInf_mem (s := {r | Products (n+1) (multilinear T) r})
    ⟨_,products_of_rank hn T⟩)

end
end TruthMines.Results.PartitionStability
