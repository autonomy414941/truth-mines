module

public import TruthMines.Results.BapatQPermanent.Comparison

/-!
# Controlling a diagonal perturbation

Multiplication by a linear form and its adjoint give a local bound when a
row acquires a private coordinate. Iterating it costs one factor per row.
The signed norm can only increase because the old marks are an orthogonal
projection of the new marks.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.BapatQPermanent

open MvPolynomial
open TruthMines.Results.CholletBipartiteCorrelations

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem norm_nonneg (f : MvPolynomial κ ℂ) : 0 ≤ fischerNormSq f := by
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem adjoint_X (k : κ) (f g : MvPolynomial κ ℂ) :
    fischerInner (X k * f) g = fischerInner f (pderiv k g) := by
  rw [f.as_sum, g.as_sum, Finset.mul_sum, map_sum, fischerInner_sum_left,
    fischerInner_sum_left]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [fischerInner_sum_right, fischerInner_sum_right]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [X, monomial_mul_monomial, one_mul, pderiv_monomial, fischerInner_monomial,
    fischerInner_monomial, add_comm (Finsupp.single k 1)]
  by_cases he : μ + Finsupp.single k 1 = ν
  · subst ν
    simp [multiFact_add_single]
    ring
  · rw [ite_eq_right he]
    by_cases hk : ν k = 0
    · simp [hk]
    have hk' : Finsupp.single k 1 ≤ ν := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk)
    rw [ite_eq_right (show μ ≠ ν - Finsupp.single k 1 by
      intro hh
      exact he (hh ▸ tsub_add_cancel_of_le hk'))]

private theorem adjoint_star (f g : MvPolynomial κ ℂ) :
    star (fischerInner f g) = fischerInner g f := by
  rw [fischerInner_eq_sum_of_subset (S := f.support ∪ g.support) Finset.subset_union_left,
    fischerInner_eq_sum_of_subset Finset.subset_union_right, star_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp [mul_comm]

def contract (v : κ → ℂ) (f : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ k, C (star (v k)) * pderiv k f

private theorem adjoint_linForm (v : κ → ℂ) (f g : MvPolynomial κ ℂ) :
    fischerInner (linForm v * f) g = fischerInner f (contract v g) := by
  rw [linForm, Finset.sum_mul, contract, fischerInner_sum_left, fischerInner_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, fischerInner_C_mul_left, adjoint_X, fischerInner_C_mul_right]

private theorem derivative_linForm (v : κ → ℂ) (k : κ) : pderiv k (linForm v) = C (v k) := by
  rw [linForm, map_sum, Finset.sum_eq_single k]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro j _ hj
    rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
  · simp

private theorem contract_mul (v : κ → ℂ) (f : MvPolynomial κ ℂ) :
    contract v (linForm v * f) = C (gram v v) * f + linForm v * contract v f := by
  simp only [contract, gram, pderiv_mul, derivative_linForm, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem norm_linForm_mul (v : κ → ℂ) (f : MvPolynomial κ ℂ) :
    fischerNormSq (linForm v * f) = (gram v v).re * fischerNormSq f +
      fischerNormSq (contract v f) := by
  have h := adjoint_linForm v f (linForm v * f)
  rw [contract_mul, fischerInner_add_right, fischerInner_C_mul_right, fischerInner_self,
    ← adjoint_star (linForm v * _) f, adjoint_linForm v (contract v f) f, fischerInner_self,
    fischerInner_self] at h
  simpa using congrArg Complex.re h

variable {n : ℕ}

private def liftRows (v : Fin n → κ → ℂ) (s : Finset (Fin n)) (i : Fin n) :
    κ ⊕ Fin n → ℂ
  | .inl k => v i k
  | .inr j => if i ∈ s ∧ j = i then 1 else 0

omit [DecidableEq κ] in
private theorem lifted_gram (v : Fin n → κ → ℂ) (s t : Finset (Fin n)) (i j : Fin n) :
    gram (liftRows v s i) (liftRows v t j) = gram (v i) (v j) +
      if i ∈ s ∧ j ∈ t ∧ i = j then 1 else 0 := by
  unfold gram
  rw [Fintype.sum_sum_type]
  congr 1
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [liftRows, h, ite_and]
    split_ifs <;> rfl
  · intro k _ hk
    simp [liftRows, hk]
  · simp

private theorem other_rows (v : Fin n → κ → ℂ) (s : Finset (Fin n)) (i : Fin n) :
    pderiv (Sum.inr i) (∏ j ∈ Finset.univ.erase i, linForm (liftRows v s j)) = 0 := by
  generalize he : Finset.univ.erase i = t
  have hi : i ∉ t := by simp [← he]
  clear he
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    simp only [Finset.mem_insert, not_or] at hi
    rw [Finset.prod_insert hj, pderiv_mul, derivative_linForm, ih hi.2]
    simp [liftRows, hi.1]

private theorem cost_step (v : Fin n → κ → ℂ) (s : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ s) :
    fischerNormSq (productForm (liftRows v (insert i s))) =
      fischerNormSq (productForm (liftRows v s)) +
      fischerNormSq (∏ j ∈ Finset.univ.erase i, linForm (liftRows v s j)) := by
  let f := ∏ j ∈ Finset.univ.erase i, linForm (liftRows v s j)
  have hf : ∏ j ∈ Finset.univ.erase i, linForm (liftRows v (insert i s) j) = f := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have h := (Finset.mem_erase.mp hj).1
    congr 1
    funext k
    cases k <;> simp [liftRows, h]
  have hd : contract (liftRows v (insert i s) i) f = contract (liftRows v s i) f := by
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k with
    | inl k => rfl
    | inr j =>
      by_cases h : i = j
      · subst j
        simp [f, other_rows]
      · simp [liftRows, Ne.symm h]
  unfold productForm
  rw [← Finset.mul_prod_erase Finset.univ (fun j => linForm (liftRows v (insert i s) j))
    (Finset.mem_univ i), hf, ← Finset.mul_prod_erase Finset.univ
    (fun j => linForm (liftRows v s j)) (Finset.mem_univ i)]
  rw [norm_linForm_mul, norm_linForm_mul, hd, lifted_gram, lifted_gram]
  change _ = _ * fischerNormSq f + fischerNormSq (contract _ f) + fischerNormSq f
  simp [hi]
  ring

private theorem cost_bound (v : Fin n → κ → ℂ) (s : Finset (Fin n))
    (hd : ∀ i, 0 < (gram (v i) (v i)).re) :
    fischerNormSq (productForm (liftRows v ∅)) ≤ fischerNormSq (productForm (liftRows v s)) ∧
    fischerNormSq (productForm (liftRows v s)) ≤
      (∏ i ∈ s, (1 + 1 / (gram (v i) (v i)).re)) * fischerNormSq (productForm (liftRows v ∅)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let f := ∏ j ∈ Finset.univ.erase i, linForm (liftRows v s j)
    have hx : (gram (v i) (v i)).re * fischerNormSq f ≤
        fischerNormSq (productForm (liftRows v s)) := by
      unfold productForm
      rw [← Finset.mul_prod_erase Finset.univ (fun j => linForm (liftRows v s j))
        (Finset.mem_univ i), norm_linForm_mul, lifted_gram]
      simp only [hi, false_and, ite_false, add_zero]
      exact le_add_of_nonneg_right (norm_nonneg _)
    rw [cost_step v s i hi, Finset.prod_insert hi, mul_assoc]
    refine ⟨ih.1.trans (le_add_of_nonneg_right (norm_nonneg _)), ?_⟩
    have hd' := hd i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.2
      (show 0 ≤ 1 + 1 / (gram (v i) (v i)).re by positivity))
    rw [add_mul, one_mul, one_div, ← div_eq_inv_mul, add_le_add_iff_left, le_div_iff₀ hd', mul_comm]
    exact hx

omit [DecidableEq κ] in
private theorem empty_gram (v : Fin n → κ → ℂ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, gram (v i) (v j) = (B i j : ℂ))
    (i j) : gram (liftRows v ∅ i) (liftRows v ∅ j) = (B i j : ℂ) := by
  simp [lifted_gram, hg]

omit [DecidableEq κ] in
private theorem full_gram (v : Fin n → κ → ℂ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, gram (v i) (v j) = (B i j : ℂ))
    (i j) : gram (liftRows v Finset.univ i) (liftRows v Finset.univ j) =
      ((B + 1) i j : ℂ) := by
  simp [lifted_gram, hg, Matrix.one_apply, apply_ite]

/-- The permanent of a real Gram matrix increases by a controlled multiplicative
factor on adding the identity. -/
theorem diagonal_bound (v : Fin n → κ → ℂ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, gram (v i) (v j) = (B i j : ℂ)) (hd : ∀ i, 0 < B i i) :
    realQPermanent B 1 ≤ realQPermanent (B + 1) 1 ∧
      realQPermanent (B + 1) 1 ≤ (∏ i, (1 + 1 / B i i)) * realQPermanent B 1 := by
  rw [realQPermanent_one_gram _ (empty_gram v hg), realQPermanent_one_gram _ (full_gram v hg)]
  simpa only [hg, Complex.ofReal_re] using cost_bound v Finset.univ (by simpa only [hg,
    Complex.ofReal_re] using hd)

theorem norm_projection {f g : MvPolynomial κ ℂ}
    (h : fischerInner f g = fischerInner f f) : fischerNormSq f ≤ fischerNormSq g := by
  have e : fischerInner g f = fischerInner f f := by
    rw [← adjoint_star, h, adjoint_star]
  have hs := fischerInner_self (g + C (-1) * f)
  simp only [fischerInner_add_left, fischerInner_add_right, fischerInner_C_mul_left,
    fischerInner_C_mul_right, e, h, fischerInner_self f, fischerInner_self g, star_neg, star_one] at hs
  have hr := congrArg Complex.re hs
  simp at hr
  linarith [norm_nonneg (g + -f)]

/-- The signed mass increases on adding the identity. -/
theorem signedSum_mono (v : Fin n → κ → ℂ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, gram (v i) (v j) = (B i j : ℂ)) :
    signedSum B ≤ signedSum (B + 1) := by
  rw [signedSum_gram _ (empty_gram v hg), signedSum_gram _ (full_gram v hg)]
  apply norm_projection
  simp only [signed_inner_cross, lifted_gram, Finset.notMem_empty, false_and, ite_false]

end TruthMines.Results.BapatQPermanent
