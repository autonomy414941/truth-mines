import TruthMines.PartitionStability.Schmidt

/-! A partition product is a product of two lower-degree polynomials. -/

open Finset MvPolynomial

namespace TruthMines.PartitionStability

noncomputable section

variable {ι ο K : Type} [Field K] [Fintype ι] [Fintype ο] {n : ℕ}

theorem Piece.factor (P : Piece n ι ο K) :
    multilinear P.entry = P.leftForm * P.rightForm := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ P.mask) (fun _ => ι)
  let a (f : ↥P.mask → ι) : Form n ι ο K :=
    C (P.coeff f) * ∏ i : ↥P.mask, X (Sum.inl (i.val,f i))
  let b (o : ο) (g : {i // i ∉ P.mask} → ι) : Form n ι ο K :=
    C (P.other g o) * ∏ i : {i // i ∉ P.mask}, X (Sum.inl (i.val,g i))
  rw [multilinear,Piece.rightForm,mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_left_comm P.leftForm]
  refine congrArg (X (Sum.inr o) * ·) ?_
  calc
    _ = ∑ f, a (e f).1 * b o (e f).2 := by
      refine sum_congr rfl fun f _ => ?_
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ P.mask)]
      simp only [entry,map_mul,shift,Pi.zero_apply,map_zero,add_zero]
      rw [mul_mul_mul_comm]
      unfold a b
      congr! 4
    _ = ∑ fg : (↥P.mask → ι) × ({i // i ∉ P.mask} → ι), a fg.1 * b o fg.2 :=
      e.sum_comp (fun fg => a fg.1 * b o fg.2)
    _ = (∑ f, a f) * ∑ g, b o g := by
      rw [Fintype.sum_prod_type,sum_mul]
      simp only [mul_sum]

theorem products_of_rank (hn : 0 < n) (T : Tensor n ι ο K) :
    Products (n+1) (multilinear T) (rank T) := by
  obtain ⟨I,hI,P,hc,hP⟩ := attained hn T
  refine ⟨I,hI,fun i => (P i).leftForm,fun i => (P i).rightForm,hc,
    fun i => (P i).degree,?_⟩
  unfold Represents at hP
  simp only [← Piece.factor,multilinear,polynomial,hP,map_sum,sum_mul]
  rw [sum_comm (f := fun i o => X (Sum.inr o) * ∑ f, C ((P i).entry f o) *
    ∏ j, shift Sum.inl 0 j (f j))]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm, mul_sum]

theorem schmidt_le (hn : 0 < n) (T : Tensor n ι ο K) :
    schmidt (n+1) (multilinear T) ≤ rank T :=
  Nat.sInf_le (s := {r | Products (n+1) (multilinear T) r}) (products_of_rank hn T)

end
end TruthMines.PartitionStability
