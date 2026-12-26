module

public import TruthMines.Results.CholletBipartiteCorrelations.FischerMoments
public import TruthMines.Results.BapatQPermanent.Statement

/-!
# The inversion statistic as a signed pair of marked rows

Use three copies of the variable alphabet. A fourth copy handles coincident
marks, whose sign is zero. The Fischer norm of the signed sum counts pairs
of marked products whose ordered marks correspond under a permutation.
This gives the endpoint derivative without any complementary minors.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.BapatQPermanent

open TruthMines.Results.CholletBipartiteCorrelations
open MvPolynomial

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

def qPermanent (A : Matrix (Fin n) (Fin n) ℂ) (q : ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), q ^ inversions σ * ∏ i, A (σ i) i

def orientation (i j : Fin n) : ℂ := if i < j then 1 else if j < i then -1 else 0

theorem orientation_sum (σ : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j, orientation (σ i) (σ j) * orientation i j =
      (n : ℂ) * (n - 1) - 4 * inversions σ := by
  let a (i j : Fin n) : ℂ := if i < j ∧ σ j < σ i then 1 else 0
  have ha : (∑ i, ∑ j, a i j) = (inversions σ : ℂ) := by
    simp [inversions, a]
  have hs : (∑ i, ∑ j, a j i) = (inversions σ : ℂ) := by
    rw [Finset.sum_comm]
    exact ha
  have h (i j : Fin n) : orientation (σ i) (σ j) * orientation i j =
      (1 - (if i = j then 1 else 0)) - 2 * a i j - 2 * a j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases (σ.injective.ne hij.ne).lt_or_gt with h | h <;>
        simp [orientation, a, hij, hij.ne, hij.not_gt, h, h.not_gt]
      norm_num
    · simp [orientation, a]
    · rcases (σ.injective.ne hji.ne).lt_or_gt with h | h <;>
        simp [orientation, a, hji, hji.ne', hji.not_gt, h, h.not_gt]
      norm_num
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [ha, hs]
  simp
  ring

def tag (i j t : Fin n) : Bool × Bool := (decide (t = i), decide (t = j))

def marked (v : Fin n → κ → ℂ) (i j t : Fin n) (x : (Bool × Bool) × κ) : ℂ :=
  if x.1 = tag i j t then v t x.2 else 0

def signedForm (v : Fin n → κ → ℂ) : MvPolynomial ((Bool × Bool) × κ) ℂ :=
  ∑ i, ∑ j, C (orientation i j) * ∏ t, linForm (marked v i j t)

def productForm (v : Fin n → κ → ℂ) : MvPolynomial κ ℂ :=
  ∏ t, linForm (v t)

def gramMatrix (v : Fin n → κ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => gram (v i) (v j)

omit [DecidableEq κ] in
private theorem marked_gram (v w : Fin n → κ → ℂ) (i j k l a b : Fin n) :
    gram (marked v i j a) (marked w k l b) =
      if tag i j a = tag k l b then gram (v a) (w b) else 0 := by
  unfold gram
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (tag i j a)]
  · split <;> simp [marked, *]
  · intro t _ ht
    simp [marked, ht]
  · simp

omit [DecidableEq κ] in
private theorem marked_term (v w : Fin n → κ → ℂ) (i j k l : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    ∏ t, gram (marked v i j (σ t)) (marked w k l t) =
      if i = σ k ∧ j = σ l then ∏ t, gram (v (σ t)) (w t) else 0 := by
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      simp [marked_gram, tag]
  · next h =>
      by_cases hi : i = σ k
      · have hj : σ l ≠ j := fun he => h ⟨hi, he.symm⟩
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [marked_gram, tag, hj])
      · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [marked_gram, tag, Ne.symm hi])

theorem signed_inner_cross (v w : Fin n → κ → ℂ) :
    fischerInner (signedForm v) (signedForm w) =
      ∑ σ : Equiv.Perm (Fin n), ((n : ℂ) * (n - 1) - 4 * inversions σ) *
        ∏ t, gram (v (σ t)) (w t) := by
  have hs (i j : Fin n) : star (orientation i j) = orientation i j := by
    unfold orientation
    split_ifs <;> simp
  unfold signedForm
  simp_rw [fischerInner_sum_left, fischerInner_sum_right, fischerInner_C_mul_left,
    fischerInner_C_mul_right, hs, fischerInner_prod_linForm, Matrix.permanent,
    Matrix.of_apply, marked_term, Finset.mul_sum]
  conv_lhs =>
    enter [2, i, 2, j, 2, k]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, i, 2, j]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← orientation_sum, Finset.sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp [ite_and, Finset.sum_mul, mul_assoc]

theorem signed_inner (v : Fin n → κ → ℂ) :
    (fischerNormSq (signedForm v) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ((n : ℂ) * (n - 1) - 4 * inversions σ) *
        ∏ t, gram (v (σ t)) (v t) := by
  rw [← fischerInner_self, signed_inner_cross]

/-- Endpoint identity for the actual inversion-weighted polynomial.
The marked norm counts both orders of each pair of distinct colours. -/
theorem hasDerivAt_qPermanent_one (v : Fin n → κ → ℂ) :
    HasDerivAt (qPermanent (gramMatrix v))
      (((n : ℂ) * (n - 1) * fischerNormSq (productForm v) -
        fischerNormSq (signedForm v)) / 4) 1 := by
  have he : (fischerNormSq (productForm v) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∏ t, gram (v (σ t)) (v t) := by
    rw [← fischerInner_self, productForm, fischerInner_prod_linForm]
    rfl
  rw [he, signed_inner, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  unfold qPermanent
  apply HasDerivAt.fun_sum
  intro σ _
  convert (hasDerivAt_pow (inversions σ) (1 : ℂ)).mul_const
    (∏ t, gram (v (σ t)) (v t)) using 1
  all_goals try rfl
  simp only [one_pow, mul_one]
  ring

end TruthMines.Results.BapatQPermanent
