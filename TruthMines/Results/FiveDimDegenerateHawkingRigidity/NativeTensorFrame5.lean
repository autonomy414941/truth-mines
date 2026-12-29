/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeTensorCurvature5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationReference5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity.TensorPull5

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def frameTensor (B : Matrix ι ι ℝ) (T : ι→(κ→ι)→ℝ) : ι→(κ→ι)→ℝ :=
  vectorPush (fun a b=>B⁻¹ a b) (lowerPull (fun a b=>B a b) T)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma vectorPush_matrix_mul (A B : Matrix ι ι ℝ) (T : ι→(κ→ι)→ℝ) :
    vectorPush (fun a b=>(A*B) a b) T=
      vectorPush (fun a b=>A a b) (vectorPush (fun a b=>B a b) T) := by
  funext k i
  unfold vectorPush
  simp_rw [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _=>Finset.sum_congr rfl fun t _=>by ring

omit [DecidableEq ι] in
lemma lowerWeight_matrix_mul (A B : Matrix ι ι ℝ) (i j : κ→ι) :
    lowerWeight (fun a b=>(A*B) a b) i j=
      ∑ l,lowerWeight (fun a b=>B a b) i l*lowerWeight (fun a b=>A a b) l j := by
  unfold lowerWeight
  simp_rw [Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun l _=>by rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun t _=>mul_comm _ _

omit [DecidableEq ι] in
lemma lowerPull_matrix_mul (A B : Matrix ι ι ℝ) (T : ι→(κ→ι)→ℝ) :
    lowerPull (fun a b=>(A*B) a b) T=
      lowerPull (fun a b=>B a b) (lowerPull (fun a b=>A a b) T) := by
  funext k i
  unfold lowerPull
  simp_rw [lowerWeight_matrix_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun j _=>by ring

omit [DecidableEq ι] in
lemma vectorPush_lowerPull_comm (A B : Matrix ι ι ℝ) (T : ι→(κ→ι)→ℝ) :
    vectorPush (fun a b=>A a b) (lowerPull (fun a b=>B a b) T)=
      lowerPull (fun a b=>B a b) (vectorPush (fun a b=>A a b) T) := by
  funext k i
  unfold vectorPush lowerPull
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun s _=>by ring

omit [Fintype ι] [DecidableEq κ] in
lemma lowerWeight_one (i j : κ→ι) :
    lowerWeight (fun a b=>(1:Matrix ι ι ℝ) a b) i j=if j=i then 1 else 0 := by
  unfold lowerWeight
  by_cases h : j=i
  · subst j; simp
  · obtain ⟨t,ht⟩ : ∃ t,j t≠i t := by
      by_contra! he
      exact h (funext he)
    simp only [h,ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    exact Matrix.one_apply_ne ht

lemma lowerPull_one (T : ι→(κ→ι)→ℝ) :
    lowerPull (fun a b=>(1:Matrix ι ι ℝ) a b) T=T := by
  classical
  funext k i
  unfold lowerPull
  simp [lowerWeight_one]

omit [Fintype κ] [DecidableEq κ] in
lemma vectorPush_one (T : ι→(κ→ι)→ℝ) :
    vectorPush (fun a b=>(1:Matrix ι ι ℝ) a b) T=T := by
  funext k i
  unfold vectorPush
  simp [Matrix.one_apply]

/-- Transfer from a genuinely transformed coordinate tensor to the
boosted frame, using only the bounded change-of-frame Q and inverse.
No bound on the singular coordinate Jacobian is used. -/
theorem frameTensor_transfer (B Q J : Matrix ι ι ℝ) (T U : ι→(κ→ι)→ℝ)
    (hB : B.det≠0) (hQ : Q.det≠0) (hJ : J=B*Q)
    (he : vectorPush (fun a b=>J a b) T=lowerPull (fun a b=>J a b) U) :
    frameTensor B U=lowerPull (fun a b=>Q⁻¹ a b) (vectorPush (fun a b=>Q a b) T) := by
  have h₁ := congrArg (vectorPush (fun a b=>B⁻¹ a b)) he
  rw [hJ,←vectorPush_matrix_mul,←Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),Matrix.one_mul,
    lowerPull_matrix_mul,vectorPush_lowerPull_comm] at h₁
  have h₂ := congrArg (lowerPull (fun a b=>Q⁻¹ a b)) h₁
  rw [←lowerPull_matrix_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ),lowerPull_one] at h₂
  exact h₂.symm

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma lowerWeight_bound {J : ι→ι→ℝ} {C : ℝ}
    (hJ : ∀ a b,|J a b|≤C) (i j : κ→ι) :
    |lowerWeight J i j|≤C^(Fintype.card κ) := by
  unfold lowerWeight
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ t : κ,C := Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun t _=>hJ (j t) (i t))
    _ = _ := by simp

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma vectorPush_bound {J : ι→ι→ℝ} {T : ι→(κ→ι)→ℝ} {C D : ℝ}
    (hC : 0≤C) (hJ : ∀ a b,|J a b|≤C) (hT : ∀ a i,|T a i|≤D)
    (k : ι) (i : κ→ι) :
    |vectorPush J T k i|≤(Fintype.card ι:ℝ)*C*D := by
  unfold vectorPush
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι,C*D := Finset.sum_le_sum fun s _=>by
      rw [abs_mul]
      exact mul_le_mul (hJ k s) (hT s i) (abs_nonneg _) hC
    _ = _ := by simp [mul_assoc]

omit [DecidableEq ι] in
lemma lowerPull_bound {J : ι→ι→ℝ} {T : ι→(κ→ι)→ℝ} {C D : ℝ}
    (hC : 0≤C) (hJ : ∀ a b,|J a b|≤C) (hT : ∀ a i,|T a i|≤D)
    (k : ι) (i : κ→ι) :
    |lowerPull J T k i|≤(Fintype.card (κ→ι):ℝ)*C^(Fintype.card κ)*D := by
  unfold lowerPull
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : κ→ι,C^(Fintype.card κ)*D := Finset.sum_le_sum fun j _=>by
      rw [abs_mul]
      exact mul_le_mul (lowerWeight_bound hJ i j) (hT k j) (abs_nonneg _) (pow_nonneg hC _)
    _ = _ := by simp [mul_assoc]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity.TensorPull5
