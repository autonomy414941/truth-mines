module

public import TruthMines.Results.SliceProduct.Descent
public import TruthMines.Results.SliceProduct.Squares

/-! A field-by-field classification. It suffices to test squares of
multiplication tables to detect uniform slice-rank descent. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Module Core.Algebra.SliceRank Core.FieldTheory.InseparableGeneration
noncomputable section

variable {K : Type} [Field K] {d p : ℕ} [NeZero d]

theorem product_of_descent (hd : 2 ≤ d) (h : DescentBound d K) : ProductBound d K := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro I J _ _ T U hU
  obtain ⟨L,hL,hA,hD,D,b,hne,rfl⟩ := hU
  let : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  rw [full_aux _ D hne b, kronecker_aux T D hne b]
  exact (Nat.mul_le_mul_right (finrank K L) (hC I L T)).trans (le_of_eq (by ac_rfl))

theorem square_of_product (h : ProductBound d K) : SquareBound d K := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun N T hT _ => hC (Fin N) (Fin N) T T hT⟩

variable [Fact p.Prime] [CharP K p]

theorem finite_of_square (hd : 3 ≤ d) (h : SquareBound d K) : ∃ b : List K, Generates p b := by
  obtain ⟨C,hC⟩ := h
  by_contra hf
  obtain ⟨N,T,hT,he,hu⟩ := failure_aux hd hf C
  exact hu.not_ge (hC N T hT he)

variable [Infinite K]

theorem descent_of_finite (h : ∃ b : List K, Generates p b) : DescentBound d K := by
  obtain ⟨b,hb⟩ := h
  exact ⟨d^(b.length+1),fun _ L _ _ _ T => descent_aux L b hb T⟩

theorem classification_aux (hd : 3 ≤ d) :
    (DescentBound d K ↔ ∃ b : List K, Generates p b) ∧
    (ProductBound d K ↔ ∃ b : List K, Generates p b) ∧
    (SquareBound d K ↔ ∃ b : List K, Generates p b) := by
  have hd' : 2 ≤ d := by omega
  have h : ProductBound d K → ∃ b : List K, Generates p b :=
    fun hu => finite_of_square hd (square_of_product hu)
  exact ⟨⟨fun hu => h (product_of_descent hd' hu),descent_of_finite⟩,
    ⟨h,fun hu => product_of_descent hd' (descent_of_finite hu)⟩,
    ⟨finite_of_square hd,fun hu => square_of_product (product_of_descent hd' (descent_of_finite hu))⟩⟩

end
end TruthMines.Results.SliceProduct
