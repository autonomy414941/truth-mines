module

public import TruthMines.Results.PlaneRank.Edges

/-!
# An exterior square witnessed by the compressed outputs

Form the matrix whose rows are exterior products of rows of A and B.
If the rows of A are independent combinations of the rows of B, it
contains the exterior square on the row labels of A as a restriction.
The identity minor below also works in characteristic two.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace TruthMines.Results.PlaneRank

variable {K P L D : Type*} [Field K]

def exterior (A : Matrix D P K) (B : Matrix L P K) : Matrix (D × L) (P × P) K :=
  A ⊗ₖ B - (A ⊗ₖ B).submatrix id Prod.swap

theorem exterior_entry (A : Matrix D P K) (B : Matrix L P K) (i : D) (j : L) (x y : P) :
    exterior A B (i,j) (x,y) = A i x * B j y - A i y * B j x := rfl

variable [Fintype D] [Fintype P] [Fintype L]

omit [Fintype P] in
private theorem left_exterior [DecidableEq D] (A : Matrix D P K) (B : Matrix L P K)
    (U : Matrix D L K) :
    ((1 : Matrix D D K) ⊗ₖ U) * exterior A B = exterior A (U * B) := by
  let V := (1 : Matrix D D K) ⊗ₖ U
  have he : V * (A ⊗ₖ B).submatrix id Prod.swap =
      (V * (A ⊗ₖ B)).submatrix id Prod.swap :=
    (submatrix_mul V (A ⊗ₖ B) id id Prod.swap Function.bijective_id).symm
  unfold exterior
  rw [Matrix.mul_sub, he]
  simp only [V, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype D] [Fintype P] in
private theorem self_exterior (A : Matrix D P K) :
    exterior A A = A ⊗ₖ A - (A ⊗ₖ A).submatrix Prod.swap id := by
  ext ⟨i,j⟩ ⟨x,y⟩
  rw [exterior_entry]
  simp only [Matrix.sub_apply, kroneckerMap_apply, submatrix_apply,
    Prod.swap_prod_mk, id_eq]
  rw [mul_comm (A i y)]

omit [Fintype D] in
private theorem right_exterior (A : Matrix D P K) (Z : Matrix P D K) :
    exterior A A * (Z ⊗ₖ Z) = exterior (A * Z) (A * Z) := by
  have he : (A ⊗ₖ A).submatrix Prod.swap id * (Z ⊗ₖ Z) =
      (A ⊗ₖ A * (Z ⊗ₖ Z)).submatrix Prod.swap id :=
    (submatrix_mul (A ⊗ₖ A) (Z ⊗ₖ Z) Prod.swap id id Function.bijective_id).symm
  rw [self_exterior, self_exterior, Matrix.sub_mul, he, ← mul_kronecker_mul]

private theorem unit_exterior (K D : Type*) [Field K] [Fintype D] [DecidableEq D] :
    Fintype.card D * (Fintype.card D - 1) ≤
      2 * (exterior (1 : Matrix D D K) (1 : Matrix D D K)).rank := by
  rcases hn : Fintype.card D with _|n
  · simp
  let e := (Fintype.equivFinOfCardEq hn).symm
  let f (t : Edge n) := (e (Edge.left t), e (Edge.right t))
  let A := (1 : Matrix D D K)
  have he : (exterior A A).submatrix f f = 1 := by
    ext i j
    rw [submatrix_apply, Matrix.one_apply]
    change exterior A A (_,_) (_,_) = _
    rw [exterior_entry]
    have hrev : A (e (Edge.left i)) (e (Edge.right j)) *
        A (e (Edge.right i)) (e (Edge.left j)) = 0 := by
      by_cases h : Edge.left i = Edge.right j
      · have h' : Edge.right i ≠ Edge.left j := ((Edge.lt j).trans (h ▸ Edge.lt i)).ne'
        simp [A, Matrix.one_apply, e.injective.eq_iff, h']
      · simp [A, Matrix.one_apply, e.injective.eq_iff, h]
    rw [hrev, sub_zero]
    by_cases h : i = j
    · subst j
      simp [A]
    by_cases h' : Edge.left i = Edge.left j
    · have hne : Edge.right i ≠ Edge.right j := fun hr => h (Edge.ext h' hr)
      simp [A, Matrix.one_apply, e.injective.eq_iff, h, hne]
    · simp [A, Matrix.one_apply, e.injective.eq_iff, h, h']
  have hr := (exterior A A).rank_submatrix_le f f
  rw [he, rank_one] at hr
  have hd := Edge.twice_card n
  change _ ≤ 2 * (exterior A A).rank
  rw [Nat.succ_sub_one]
  omega

theorem exterior_bound [DecidableEq D] (U : Matrix D L K) (B : Matrix L P K)
    (Z : Matrix P D K) (h : U * B * Z = 1) :
    Fintype.card D * (Fintype.card D - 1) ≤ 2 * (exterior (U * B) B).rank := by
  have h₁ := rank_mul_le_right ((1 : Matrix D D K) ⊗ₖ U) (exterior (U * B) B)
  rw [left_exterior] at h₁
  have h₂ := rank_mul_le_left (exterior (U * B) (U * B)) (Z ⊗ₖ Z)
  rw [right_exterior, h] at h₂
  exact (unit_exterior K D).trans (Nat.mul_le_mul_left 2 (h₂.trans h₁))

end TruthMines.Results.PlaneRank
