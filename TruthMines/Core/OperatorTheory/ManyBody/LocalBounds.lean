/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.LocalHamiltonian

/-! The Hilbert–Schmidt bound for a local matrix lifted by the identity. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody

variable {α β σ ι : Type*}

theorem inner_matrix_entries [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    inner ℂ z (A.toEuclideanLin z) = ∑ i, ∑ j, A i j * z j * star (z i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, A i j * z j) * star (z i) = _
  exact Finset.sum_mul ..

theorem norm_inner_matrix_le_hs [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    ‖inner ℂ z (A.toEuclideanLin z)‖ ≤ Real.sqrt (hsNormSq A) * ‖z‖ ^ 2 := by
  let f : ι × ι → ℝ := fun i => ‖A i.1 i.2‖
  let g : ι × ι → ℝ := fun i => ‖z i.1‖ * ‖z i.2‖
  have h₁ : (∑ i, f i ^ 2) = hsNormSq A := by
    rw [Fintype.sum_prod_type]
    rfl
  have h₂ : (∑ i, g i ^ 2) = (‖z‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, pow_two, Fintype.sum_prod_type, Finset.sum_mul]
    simp_rw [g, mul_pow, Finset.mul_sum]
  have h₃ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [h₁, h₂] at h₃
  have hsum : (∑ i, f i * g i) ≤ Real.sqrt (hsNormSq A) * ‖z‖ ^ 2 := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt (hsNormSq_nonneg A)]
    exact h₃
  refine le_trans ?_ hsum
  rw [inner_matrix_entries, Fintype.sum_prod_type]
  calc
    ‖∑ i, ∑ j, A i j * z j * star (z i)‖ ≤ ∑ i, ‖∑ j, A i j * z j * star (z i)‖ :=
      norm_sum_le ..
    _ ≤ ∑ i, ∑ j, f (i, j) * g (i, j) := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le ..).trans_eq ?_
      apply Finset.sum_congr rfl
      intro j _
      simp only [norm_mul, norm_star, f, g]
      ring

theorem liftLocal_split_apply (sites : α ↪ β) (A : Matrix (α → σ) (α → σ) ℂ)
    (u v : (α → σ) × ({i : β // i ∉ Set.range sites} → σ)) :
    liftLocal sites A ((splitConfigurations sites).symm u) ((splitConfigurations sites).symm v) =
      (by classical exact if u.2 = v.2 then A u.1 v.1 else 0) := by
  classical
  rw [liftLocal_apply, sameSpectators_iff]
  simp only [Equiv.apply_symm_apply]
  rw [← splitConfigurations_fst, ← splitConfigurations_fst]
  simp

theorem norm_inner_liftLocal_le_hs [Fintype α] [Fintype β] [Fintype σ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ]
    (sites : α ↪ β) (A : Matrix (α → σ) (α → σ) ℂ) (z : EuclideanSpace ℂ (β → σ)) :
    ‖inner ℂ z ((liftLocal sites A).toEuclideanLin z)‖ ≤ Real.sqrt (hsNormSq A) * ‖z‖ ^ 2 := by
  classical
  let e : (β → σ) ≃ (α → σ) × ({i : β // i ∉ Set.range sites} → σ) := splitConfigurations sites
  let w : ({i : β // i ∉ Set.range sites} → σ) → EuclideanSpace ℂ (α → σ) :=
    fun s => WithLp.toLp 2 fun u => z (e.symm (u, s))
  have hInner : inner ℂ z ((liftLocal sites A).toEuclideanLin z) =
      ∑ s, inner ℂ (w s) (A.toEuclideanLin (w s)) := by
    simp only [inner_matrix_entries]
    calc
      _ = ∑ x, ∑ y, liftLocal sites A (e.symm x) (e.symm y) *
          z (e.symm y) * star (z (e.symm x)) := by
        rw [← e.symm.sum_comp (fun x => ∑ y, liftLocal sites A x y * z y * star (z x))]
        apply Finset.sum_congr rfl
        intro x _
        exact (e.symm.sum_comp (fun y => liftLocal sites A (e.symm x) y *
          z y * star (z (e.symm x)))).symm
      _ = ∑ u, ∑ s, ∑ v, ∑ t, liftLocal sites A (e.symm (u, s)) (e.symm (v, t)) *
          z (e.symm (v, t)) * star (z (e.symm (u, s))) := by
        simp only [Fintype.sum_prod_type]
      _ = ∑ u, ∑ s, ∑ v, A u v * w s v * star (w s u) := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_eq_single s]
        · simp [e, liftLocal_split_apply, w]
        · intro t _ hts
          simp [e, liftLocal_split_apply, Ne.symm hts]
        · simp
      _ = _ := Finset.sum_comm
  have hNorm : (∑ s, ‖w s‖ ^ 2) = ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← e.symm.sum_comp (fun x => ‖z x‖ ^ 2), Fintype.sum_prod_type, Finset.sum_comm]
  calc
    ‖inner ℂ z ((liftLocal sites A).toEuclideanLin z)‖ ≤
        ∑ s, ‖inner ℂ (w s) (A.toEuclideanLin (w s))‖ := by
      rw [hInner]
      exact norm_sum_le ..
    _ ≤ ∑ s, Real.sqrt (hsNormSq A) * ‖w s‖ ^ 2 :=
      Finset.sum_le_sum (fun s _ => norm_inner_matrix_le_hs A (w s))
    _ = _ := by rw [← Finset.mul_sum, hNorm]

end TruthMines.Core.OperatorTheory.ManyBody
