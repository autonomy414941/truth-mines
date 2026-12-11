import TruthMines.BapatQPermanent.Realification

/-!
# Binary projection of the marked form

The signed sum on a two-letter alphabet factors as the product of a
determinant in the two marked copies and a binary form of degree n - 2.
-/

noncomputable section

namespace TruthMines.BapatQPermanent

open MvPolynomial
open TruthMines.CholletBipartiteCorrelations

variable {n : ℕ}

abbrev Letters := (Bool × Bool) × Bool

def line (v : Bool → ℂ) (r : Bool × Bool) : MvPolynomial Letters ℂ :=
  C (v false) * X (r, false) + C (v true) * X (r, true)

private def rest (v : Fin n → Bool → ℂ) (i j : Fin n) :=
  ∏ k ∈ (Finset.univ.erase i).erase j, line (v k) (false, false)

def wedgeForm (v : Fin n → Bool → ℂ) : MvPolynomial Letters ℂ :=
  ∑ i, ∑ j, C (orientation i j * v i false * v j true) * rest v i j

private def alternating : MvPolynomial Letters ℂ :=
  X ((true, false), false) * X ((false, true), true) -
    X ((true, false), true) * X ((false, true), false)

private theorem line_marked (v : Fin n → Bool → ℂ) (i j k : Fin n) :
    linForm (marked v i j k) = line (v k) (tag i j k) := by
  rw [linForm, Fintype.sum_prod_type, Finset.sum_eq_single (tag i j k)]
  · simp [line, marked, add_comm]
  · intro a _ ha
    simp [marked, ha]
  · simp

private theorem marked_prod (v : Fin n → Bool → ℂ) (i j : Fin n) (h : i ≠ j) :
    ∏ t, linForm (marked v i j t) =
      line (v i) (true, false) * (line (v j) (false, true) * rest v i j) := by
  simp_rw [line_marked]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ j⟩)]
  have e : tag i j i = (true, false) := by simp [tag, h]
  have f : tag i j j = (false, true) := by simp [tag, h.symm]
  rw [e, f]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨hj, hi⟩ := Finset.mem_erase.mp hk
  simp [tag, hj, (Finset.mem_erase.mp hi).1]

private theorem factor_marks (v : Fin n → Bool → ℂ) :
    signedForm v = alternating * wedgeForm v := by
  unfold signedForm wedgeForm
  simp_rw [Finset.mul_sum]
  have htwo : (2 : MvPolynomial Letters ℂ) ≠ 0 := by
    simpa only [map_ofNat] using
      (show (C (2 : ℂ) : MvPolynomial Letters ℂ) ≠ 0 by simp)
  apply mul_left_cancel₀ htwo
  rw [two_mul, two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [orientation]
  have he : rest v j i = rest v i j := by rw [rest, rest, Finset.erase_right_comm]
  rw [marked_prod v i j h, marked_prod v j i (Ne.symm h), he, orient_symm j i]
  simp only [alternating, line, map_neg, map_mul]
  ring

private theorem wedge_deriv (v : Fin n → Bool → ℂ) (k : Letters) (hk : k.1 ≠ (false, false)) :
    pderiv k (wedgeForm v) = 0 := by
  have e (s : Finset (Fin n)) : pderiv k (∏ i ∈ s, line (v i) (false, false)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have e₁ : ((false, false), false) ≠ k := fun he => hk (congrArg Prod.fst he.symm)
      have e₂ : ((false, false), true) ≠ k := fun he => hk (congrArg Prod.fst he.symm)
      rw [Finset.prod_insert hi, pderiv_mul, ih]
      simp only [line, map_add, pderiv_C_mul, pderiv_X_of_ne e₁, pderiv_X_of_ne e₂,
        mul_zero, add_zero, zero_mul]
  simp [wedgeForm, rest, e]

private theorem mark_deriv (v : Fin n → Bool → ℂ) (i j k l : Letters)
    (hi : i.1 ≠ (false, false)) (hj : j.1 ≠ (false, false))
    (hij : j ≠ i) (hik : k ≠ i) (hil : l ≠ i) :
    pderiv j (pderiv i ((X i * X j - X k * X l) * wedgeForm v)) = wedgeForm v := by
  simp only [pderiv_mul, map_sub, pderiv_X_of_ne hij, pderiv_X_of_ne hik, pderiv_X_of_ne hil,
    pderiv_X_self, wedge_deriv v i hi, wedge_deriv v j hj, one_mul, zero_mul, mul_zero, add_zero,
    sub_zero]

theorem binary_mass (v : Fin n → Bool → ℂ) :
    fischerNormSq (signedForm v) = 2 * fischerNormSq (wedgeForm v) := by
  let i : Letters := ((true, false), false)
  let j : Letters := ((false, true), true)
  let k : Letters := ((true, false), true)
  let l : Letters := ((false, true), false)
  let f := wedgeForm v
  let g := alternating * f
  have d : pderiv j (pderiv i g) = f :=
    mark_deriv v i j k l (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : pderiv l (pderiv k g) = C (-1) * f := by
    have h := mark_deriv v k l i j (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← neg_sub, neg_mul, map_neg, map_neg] at h
    rw [map_neg, map_one, neg_one_mul]
    simpa only [g, alternating, f, i, j, k, l, neg_neg] using congrArg Neg.neg h
  have hg : g = X i * (X j * f) + C (-1) * (X k * (X l * f)) := by
    change (X i * X j - X k * X l) * f = _
    rw [map_neg, map_one]
    ring
  apply Complex.ofReal_injective
  rw [factor_marks, ← fischerInner_self]
  change fischerInner g g = ↑(2 * fischerNormSq f)
  conv_lhs => lhs; rw [hg]
  rw [fischerInner_add_left, fischerInner_C_mul_left, adjoint_X, adjoint_X, adjoint_X,
    adjoint_X, d, e, fischerInner_C_mul_right, fischerInner_self]
  simp [two_mul]

end TruthMines.BapatQPermanent
