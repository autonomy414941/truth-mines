/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionGrading

/-! # Coefficients of the total grading on the completed normal algebra

The coefficient of S^j in a homogeneous element of total degree n belongs
to the actual (n-j)th conormal piece, and is zero for j>n. Conversely these
coefficient conditions characterize membership, including in degree zero. -/
@[expose] public noncomputable section
open Polynomial
open scoped Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "P" => (normalRing I)[X]

private def coefficientCondition (n : ℕ) (p : P) : Prop :=
  (∀ j ≤ n, p.coeff j ∈ normalHomogeneous I (n-j)) ∧ (∀ j > n, p.coeff j = 0)

private theorem condition_add {n : ℕ} {p q : P}
    (hp : coefficientCondition I n p) (hq : coefficientCondition I n q) :
    coefficientCondition I n (p+q) := by
  exact ⟨fun j h ↦ by rw [coeff_add]; exact Submodule.add_mem _ (hp.1 j h) (hq.1 j h),
    fun j h ↦ by rw [coeff_add,hp.2 j h,hq.2 j h,add_zero]⟩

private theorem condition_mul {n m : ℕ} {p q : P}
    (hp : coefficientCondition I n p) (hq : coefficientCondition I m q) :
    coefficientCondition I (n+m) (p*q) := by
  constructor
  · intro j _
    rw [coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨a,b⟩ hab
    have e : a+b=j := Finset.mem_antidiagonal.mp hab
    by_cases ha : a ≤ n
    · by_cases hb : b ≤ m
      · rw [show n + m - j = (n-a) + (m-b) by omega,←normalHomogeneous_mul]
        exact Submodule.mul_mem_mul (hp.1 a ha) (hq.1 b hb)
      · rw [hq.2 b (by omega),mul_zero]; exact Submodule.zero_mem _
    · rw [hp.2 a (by omega),zero_mul]; exact Submodule.zero_mem _
  · intro j hj
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    have e : a+b=j := Finset.mem_antidiagonal.mp hab
    by_cases ha : a ≤ n
    · rw [hq.2 b (by omega),mul_zero]
    · rw [hp.2 a (by omega),zero_mul]

private theorem condition_monomial {d : ℕ} {x : normalRing I}
    (hx : x ∈ normalHomogeneous I d) (j : ℕ) :
    coefficientCondition I (d+j) (monomial j x) := by
  constructor
  · intro k hk
    by_cases he : j=k
    · subst k; simpa [coeff_monomial] using hx
    · simp [coeff_monomial,he]
  · intro k hk
    simp [coeff_monomial,show j ≠ k by omega]

private theorem linear_condition {p : P} (hp : p ∈ completionLinear I) :
    coefficientCondition I 1 p := by
  obtain ⟨v,⟨z,hz,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw
  apply condition_add
  · change coefficientCondition I 1 (C z)
    simpa only [Nat.add_zero,monomial_zero_left] using condition_monomial I hz 0
  · have h : algebraMap (R ⧸ I) (normalRing I) s ∈ normalHomogeneous I 0 := by
      rw [normalHomogeneous_zero,Submodule.mem_one]; exact ⟨s,rfl⟩
    rw [Algebra.smul_def]
    change coefficientCondition I 1 (C (algebraMap (R ⧸ I) (normalRing I) s) * X)
    simpa only [Nat.zero_add,C_mul_X_eq_monomial] using condition_monomial I h 1

private theorem condition_of_component {n : ℕ} {p : P} (hp : p ∈ completionComponent I n) :
    coefficientCondition I n p := by
  induction n generalizing p with
  | zero =>
    rw [completionComponent,pow_zero,Submodule.mem_one] at hp
    obtain ⟨s,rfl⟩ := hp
    have h : algebraMap (R ⧸ I) (normalRing I) s ∈ normalHomogeneous I 0 := by
      rw [normalHomogeneous_zero,Submodule.mem_one]; exact ⟨s,rfl⟩
    change coefficientCondition I 0 (C (algebraMap (R ⧸ I) (normalRing I) s))
    simpa only [Nat.add_zero,monomial_zero_left] using condition_monomial I h 0
  | succ n ih =>
    change p ∈ (completionLinear I)^(n+1) at hp
    rw [pow_succ] at hp
    exact Submodule.mul_induction_on (C := coefficientCondition I (n+1)) hp
      (fun _ hx _ hy ↦ condition_mul I (ih hx) (linear_condition I hy))
      (fun _ _ ↦ condition_add I)

theorem C_mem_component {d : ℕ} {x : normalRing I} (hx : x ∈ normalHomogeneous I d) :
    C x ∈ completionComponent I d := by
  let F := Polynomial.CAlgHom (R := R ⧸ I) (A := normalRing I)
  have h : (normalHomogeneous I d).map F.toLinearMap ≤ completionComponent I d := by
    rw [←normalHomogeneous_pow,Submodule.map_pow,completionComponent]
    refine pow_le_pow_left' ?_ d
    rw [normalHomogeneous_one_range]; exact le_sup_left
  exact h ⟨x,hx,rfl⟩

/-- The nth piece is exactly the standard total grading of gr(I)[S],
not a grading obtained by transport from the conclusion. -/
theorem completionComponent_coeff_iff (n : ℕ) (p : P) :
    p ∈ completionComponent I n ↔
      (∀ j ≤ n, p.coeff j ∈ normalHomogeneous I (n-j)) ∧
      (∀ j > n, p.coeff j = 0) := by
  refine ⟨condition_of_component I,fun h ↦ ?_⟩
  rw [p.as_sum_support_C_mul_X_pow]
  apply Submodule.sum_mem
  intro j hj
  have hjn : j ≤ n := by
    by_contra! H; exact (Polynomial.mem_support_iff.mp hj) (h.2 j H)
  have hx : (X : P) ∈ completionLinear I :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hs : (X : P)^j ∈ (completionLinear I)^j := Submodule.pow_mem_pow _ hx j
  have ht := Submodule.mul_mem_mul (C_mem_component I (h.1 j hjn)) hs
  simpa only [completionComponent,←pow_add,Nat.sub_add_cancel hjn] using ht

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
