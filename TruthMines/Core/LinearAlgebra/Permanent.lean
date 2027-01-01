module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# Shared Matrix Permanent Helpers

Reusable lemmas for `Matrix.permanent` over arbitrary commutative semirings:
reindexing and permutation invariance, ring-homomorphism and conjugate-transpose compatibility,
zero-row vanishing, diagonal scaling, block-diagonal multiplicativity, and `2 × 2` expansion.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.LinearAlgebra

section Basic

variable {m n o R S : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype o] [DecidableEq o] [CommSemiring R] [CommSemiring S]

/-- Permuting both rows and columns preserves the permanent. -/
theorem permanent_submatrix_perm (σ τ : Equiv.Perm n) (M : Matrix n n R) :
    (M.submatrix σ τ).permanent = M.permanent := by
  have h1 : M.submatrix σ τ = (M.submatrix σ id).submatrix id τ := by
    ext i j; rfl
  rw [h1, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

/-- Reindexing both rows and columns by the same equivalence preserves the permanent. -/
theorem permanent_reindex (e : m ≃ n) (M : Matrix m m R) :
    (M.reindex e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.permCongr e).symm _ _ fun σ => ?_
  refine Fintype.prod_equiv e.symm _ _ fun i => ?_
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.permCongr_symm, Equiv.permCongr_apply]

/-- Pulling back a matrix along an equivalence on both indices preserves the permanent. -/
theorem permanent_submatrix_equiv (e : m ≃ n) (M : Matrix n n R) :
    (M.submatrix e e).permanent = M.permanent := by
  simpa [Matrix.reindex_apply] using permanent_reindex e.symm M

/-- Ring homomorphisms commute with `Matrix.permanent`. -/
theorem permanent_map (f : R →+* S) (M : Matrix n n R) :
    (M.map f).permanent = f M.permanent := by
  unfold Matrix.permanent
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_prod]
  rfl

/-- Entrywise `star` commutes with `Matrix.permanent` on a commutative `StarRing`. -/
theorem permanent_map_star {A : Type*} [CommSemiring A] [StarRing A] (M : Matrix n n A) :
    (M.map star).permanent = star M.permanent := by
  unfold Matrix.permanent
  rw [star_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [star_prod]
  rfl

/-- Conjugate transpose takes the permanent to its `star`. -/
theorem permanent_conjTranspose {A : Type*} [CommSemiring A] [StarRing A] (M : Matrix n n A) :
    Mᴴ.permanent = star M.permanent := by
  have h : Mᴴ = Mᵀ.map star := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [h, permanent_map_star, Matrix.permanent_transpose]

/-- A matrix with a zero row has zero permanent. -/
theorem permanent_eq_zero_of_row_zero (M : Matrix n n R) (i : n) (hi : ∀ j, M i j = 0) :
    M.permanent = 0 := by
  unfold Matrix.permanent
  refine Finset.sum_eq_zero fun σ _ => ?_
  refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_
  simp [hi]

/-- A matrix with a zero column has zero permanent. -/
theorem permanent_eq_zero_of_col_zero (M : Matrix n n R) (j : n) (hj : ∀ i, M i j = 0) :
    M.permanent = 0 := by
  rw [← Matrix.permanent_transpose]
  exact permanent_eq_zero_of_row_zero Mᵀ j hj

/-- Multiplying on the left by a diagonal matrix scales the permanent by the product of the
diagonal entries. -/
theorem permanent_diagonal_mul (d : n → R) (M : Matrix n n R) :
    (Matrix.diagonal d * M).permanent = (∏ i, d i) * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ i : n, (Matrix.diagonal d * M) (σ i) i =
      (∏ i : n, d (σ i)) * ∏ i : n, M (σ i) i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Matrix.diagonal_mul]
  rw [hprod, Equiv.prod_comp σ d]

/-- Multiplying on the right by a diagonal matrix scales the permanent by the product of the
diagonal entries. -/
theorem permanent_mul_diagonal (M : Matrix n n R) (d : n → R) :
    (M * Matrix.diagonal d).permanent = M.permanent * ∏ i, d i := by
  rw [← Matrix.permanent_transpose, Matrix.transpose_mul, Matrix.diagonal_transpose,
    permanent_diagonal_mul, Matrix.permanent_transpose, mul_comm]

/-- The permanent of a `2 × 2` block-diagonal matrix `fromBlocks A 0 0 B` is the product of the
permanents of the blocks. -/
theorem permanent_fromBlocks_zero (A : Matrix m m R) (B : Matrix n n R) :
    (Matrix.fromBlocks A 0 0 B).permanent = A.permanent * B.permanent := by
  unfold Matrix.permanent
  let P : Equiv.Perm (m ⊕ n) → Prop := fun σ => ∀ i : m, (σ (Sum.inl i)).isLeft
  have hzero : ∀ σ : Equiv.Perm (m ⊕ n), ¬ P σ →
      ∏ x : m ⊕ n, Matrix.fromBlocks A 0 0 B (σ x) x = 0 := by
    intro σ hnot
    dsimp only [P] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) ?_
    cases h : σ (Sum.inl i) with
    | inl a => simp [h] at hi
    | inr b => simp
  have hsub : ∑ σ : Equiv.Perm (m ⊕ n),
      ∏ x : m ⊕ n, Matrix.fromBlocks A 0 0 B (σ x) x =
      ∑ σ ∈ Finset.univ.filter P,
      ∏ x : m ⊕ n, Matrix.fromBlocks A 0 0 B (σ x) x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot => ?_
    exact hzero σ (by simpa using hnot)
  rw [hsub, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Finset.sum_nbij (fun p : Equiv.Perm m × Equiv.Perm n => Equiv.sumCongr p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp⟩
  · intro p _ q _ heq
    refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun j => ?_)
    · have := congrFun (congrArg DFunLike.coe heq) (Sum.inl i)
      simpa using this
    · have := congrFun (congrArg DFunLike.coe heq) (Sum.inr j)
      simpa using this
  · intro σ hσ
    have hP : P σ := (Finset.mem_filter.mp hσ).2
    have hL : ∀ i : m, ∃ j : m, σ (Sum.inl i) = Sum.inl j := fun i => by
      cases hx : σ (Sum.inl i) with
      | inl j => exact ⟨j, rfl⟩
      | inr j => exfalso; simpa [hx] using hP i
    choose f hf using hL
    have hf_inj : Function.Injective f := fun i₁ i₂ heq =>
      Sum.inl.inj (σ.injective (by rw [hf, hf, heq]))
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    have hR : ∀ j : n, ∃ l : n, σ (Sum.inr j) = Sum.inr l := fun j => by
      cases hx : σ (Sum.inr j) with
      | inr l => exact ⟨l, rfl⟩
      | inl a =>
        exfalso
        obtain ⟨i, hi⟩ := hf_bij.2 a
        exact Sum.inl_ne_inr (σ.injective (by rw [hf, hi, hx]))
    choose g hg using hR
    have hg_inj : Function.Injective g := fun j₁ j₂ heq =>
      Sum.inr.inj (σ.injective (by rw [hg, hg, heq]))
    have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
    refine ⟨(Equiv.ofBijective f hf_bij, Equiv.ofBijective g hg_bij), Finset.mem_univ _, ?_⟩
    ext (i | j)
    · exact (hf i).symm
    · exact (hg j).symm
  · intro p _
    rw [Fintype.prod_sum_type]
    simp

/-- The permanent of a family block-diagonal matrix `Matrix.blockDiagonal M` is the product of
the permanents of its blocks. -/
theorem permanent_blockDiagonal (M : o → Matrix m m R) :
    (Matrix.blockDiagonal M).permanent = ∏ k : o, (M k).permanent := by
  unfold Matrix.permanent
  let P : Equiv.Perm (m × o) → Prop := fun σ => ∀ p : m × o, (σ p).2 = p.2
  have hzero : ∀ σ : Equiv.Perm (m × o), ¬ P σ →
      ∏ p : m × o, Matrix.blockDiagonal M (σ p) p = 0 := by
    intro σ hnot
    dsimp only [P] at hnot
    push Not at hnot
    obtain ⟨p, hp⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    simp [Matrix.blockDiagonal_apply, hp]
  have hsub : ∑ σ : Equiv.Perm (m × o), ∏ p : m × o, Matrix.blockDiagonal M (σ p) p =
      ∑ σ ∈ Finset.univ.filter P, ∏ p : m × o, Matrix.blockDiagonal M (σ p) p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot => ?_
    exact hzero σ (by simpa using hnot)
  rw [hsub, Fintype.prod_sum]
  symm
  let embed : (o → Equiv.Perm m) → Equiv.Perm (m × o) := fun f =>
    { toFun := fun p => (f p.2 p.1, p.2)
      invFun := fun p => ((f p.2).symm p.1, p.2)
      left_inv := fun ⟨i, k⟩ => by simp
      right_inv := fun ⟨i, k⟩ => by simp }
  refine Finset.sum_nbij embed ?_ ?_ ?_ ?_
  · intro f _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p => rfl⟩
  · intro f₁ _ f₂ _ heq
    funext k
    ext i
    have := congrArg Prod.fst (congrFun (congrArg DFunLike.coe heq) (i, k))
    simpa [embed] using this
  · intro σ hσ
    have hP : P σ := (Finset.mem_filter.mp hσ).2
    have hbij : ∀ k : o, Function.Bijective (fun i : m => (σ (i, k)).1) := fun k => by
      refine Finite.injective_iff_bijective.mp fun i₁ i₂ heq => ?_
      have hpair : σ (i₁, k) = σ (i₂, k) := Prod.ext heq (by rw [hP (i₁, k), hP (i₂, k)])
      exact congrArg Prod.fst (σ.injective hpair)
    refine ⟨fun k => Equiv.ofBijective (fun i => (σ (i, k)).1) (hbij k), Finset.mem_univ _, ?_⟩
    ext ⟨i, k⟩
    · rfl
    · exact (hP (i, k)).symm
  · intro f _
    rw [Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => ?_
    simp [embed, Matrix.blockDiagonal_apply]

/-- Explicit expansion of a `2 × 2` permanent. -/
theorem permanent_fin2 (M : Matrix (Fin 2) (Fin 2) R) :
    M.permanent = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  unfold Matrix.permanent
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

end Basic

section Order

variable {n R : Type*} [Fintype n] [DecidableEq n]
  [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- The permanent of an entrywise nonnegative matrix is nonnegative. -/
theorem permanent_nonneg {M : Matrix n n R} (hM : ∀ i j, 0 ≤ M i j) :
    0 ≤ M.permanent :=
  Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun i _ => hM (σ i) i

/-- The permanent of an entrywise nonnegative matrix is at least the product of its diagonal
entries. -/
theorem prod_diag_le_permanent {M : Matrix n n R} (hM : ∀ i j, 0 ≤ M i j) :
    ∏ i, M i i ≤ M.permanent := by
  unfold Matrix.permanent
  have h1 : (∏ i : n, M ((1 : Equiv.Perm n) i) i) = ∏ i, M i i := by simp
  rw [← h1]
  exact Finset.single_le_sum (fun σ _ => Finset.prod_nonneg fun i _ => hM (σ i) i)
    (Finset.mem_univ (1 : Equiv.Perm n))

end Order

end TruthMines.Core.LinearAlgebra
