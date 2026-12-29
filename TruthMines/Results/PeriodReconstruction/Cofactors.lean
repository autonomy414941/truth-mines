module

public import TruthMines.Results.PeriodReconstruction.Statement
public import TruthMines.Results.PeriodReconstruction.Relations
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Cofactor comparison for two matrices giving the same row equations. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

variable [Fintype σ] [DecidableEq σ]

/-- Cramer's identity, evaluated in any target ring. -/
theorem cramer_image {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (M : Matrix σ σ A) (x : σ → A) (k : σ) :
    ∑ r, f (M.adjugate k r) * f ((M *ᵥ x) r) = f M.det * f (x k) := by
  simp only [← map_mul, ← map_sum]
  apply congrArg f
  change (M.adjugate *ᵥ M *ᵥ x) k = _
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]

private theorem swap {R : Type*} [CommRing R] (f : MvPolynomial σ K →+* R)
    (A : Matrix σ σ (MvPolynomial σ K)) (h : ∀ r, f ((A *ᵥ X) r) = 0) (i j k : σ) :
    f (X j) * f (A.adjugate k i) = f (X k) * f (A.adjugate j i) := by
  let M := A.updateRow i (Pi.single j 1)
  have hi : (M *ᵥ X) i = (X j : MvPolynomial σ K) := by
    simp [M, mulVec, dotProduct, Pi.single_apply]
  have ha : M.adjugate k i = A.adjugate k i := by
    simp only [M, adjugate_apply, updateRow_idem]
  have hs := cramer_image f M X k
  rw [sum_eq_single i, hi, ha, show M.det = A.adjugate j i from
    (A.adjugate_apply j i).symm] at hs
  · simpa [mul_comm] using hs
  · intro r _ hr
    have ht : (M *ᵥ X) r = (A *ᵥ X) r := by
      simp only [M, mulVec, updateRow_ne hr]
    rw [ht, h r, mul_zero]
  · simp

private theorem same_row [CharZero K] {R : Type*} [CommRing R] (f : MvPolynomial σ K →+* R)
    (A : Matrix σ σ (MvPolynomial σ K)) (h : ∀ r, f ((A *ᵥ X) r) = 0) (i : σ) (u : σ → MvPolynomial σ K)
    (hu : ∑ k, u k * X k = (A *ᵥ X) i) :
    f (A.updateRow i u).det = f A.det := by
  have hz : ∑ k, (u k - A i k) * X k = 0 := by
    simp_rw [sub_mul, sum_sub_distrib, hu]
    exact sub_self _
  have he := relation f (fun k => f (A.adjugate k i))
    (fun k j => swap f A h i j k) _ hz
  simp only [map_sub, sub_mul, sum_sub_distrib, sub_eq_zero] at he
  rw [det_eq_sum_mul_adjugate_row _ i, det_eq_sum_mul_adjugate_row A i]
  simp only [updateRow_self, adjugate_apply, updateRow_idem, map_sum, map_mul]
  simp only [adjugate_apply] at he
  exact he

/-- A row-wise determinant comparison independent of homogeneity. -/
theorem same_image [CharZero K] {R : Type*} [CommRing R] (f : MvPolynomial σ K →+* R)
    (A B : Matrix σ σ (MvPolynomial σ K)) (h : ∀ r, f ((A *ᵥ X) r) = 0)
    (hAB : A *ᵥ X = B *ᵥ X) : f A.det = f B.det := by
  suffices aux : ∀ s : Finset σ, ∀ C : Matrix σ σ (MvPolynomial σ K),
      C *ᵥ X = A *ᵥ X → (∀ i ∉ s, C i = B i) → f C.det = f B.det from
    aux univ A rfl (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro C _ he
    have hCB : C = B := by
      refine Matrix.ext ?_
      intro i j
      exact congrFun (he i (notMem_empty _)) j
    rw [hCB]
  | @insert i s _hi ih =>
    intro C hC he
    have hB : ∑ k, B i k * X k = (C *ᵥ X) i := by
      rw [hC, hAB]
      rfl
    rw [← same_row f C (by simpa only [hC] using h) i (B i) hB]
    apply ih
    · rw [← hC]
      funext j
      by_cases hj : j = i
      · subst j
        simpa only [mulVec, dotProduct, updateRow_self] using hB
      · simp only [mulVec, updateRow_ne hj]
    · intro j hj
      by_cases hi' : j = i
      · subst j
        exact updateRow_self
      · rw [updateRow_ne hi']
        exact he _ (by simp [hi', hj])

end TruthMines.Results.PeriodReconstruction
