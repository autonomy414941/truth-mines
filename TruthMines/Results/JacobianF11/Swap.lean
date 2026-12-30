module

public import TruthMines.Results.JacobianF11.Shear


/-!
# Swapping the coordinates of polynomial Laurent elements

The projection to ordinary polynomials is used only with an independently
proved nonnegative support bound when transporting products or brackets.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {P Q : LaurentPolyY K} {r s d : ℤ}

/-- Swap the variables after projecting to the polynomial part. -/
def flip (P : LaurentPolyY K) : LaurentPolyY K := ofPoly (swapPoly (toPoly P))

theorem flip_poly (P : LaurentPolyY K) : IsPolynomialSupport (flip P) :=
  isPolynomialSupport_ofPoly _

theorem coeff_flip (P : LaurentPolyY K) (i j : ℕ) :
    (flip P).coeff ((i : ℤ), j) = P.coeff ((j : ℤ), i) := by
  rw [flip, coeff_ofPoly_nat, coeffXY_swapPoly, coeffXY_toPoly]

theorem mem_flip {q : ℤ × ℕ} (h : q ∈ (flip P).coeff.support) :
    ∃ i j : ℕ, q = ((i : ℤ), j) ∧ ((j : ℤ), i) ∈ P.coeff.support := by
  obtain ⟨i,j⟩ := q
  have hi : 0 ≤ i := flip_poly P _ h
  lift i to ℕ using hi
  rw [Finsupp.mem_support_iff, coeff_flip, ← Finsupp.mem_support_iff] at h
  exact ⟨i, j, rfl, h⟩

theorem Bound.flip_bound (h : Bound r s d P) : Bound s r d (flip P) := by
  intro p hp
  obtain ⟨i,j,rfl,hq⟩ := mem_flip hp
  have := h _ hq
  simpa only [weight, add_comm] using this

theorem Corner.flip_corner {i j : ℕ} (h : Corner r s i j P) : Corner s r j i (flip P) := by
  constructor
  · unfold Tip
    rw [coeff_flip]; exact h.tip
  intro p hp he
  obtain ⟨k,l,rfl,hq⟩ := mem_flip hp
  have h' : ((l : ℤ), k) ≠ ((i : ℤ), j) := by
    simp only [ne_eq, Prod.mk.injEq, Int.natCast_inj] at he ⊢
    exact fun h' => he h'.symm
  simpa only [weight, add_comm] using h.strict _ hq h'

theorem flip_part (r s d : ℤ) (P : LaurentPolyY K) :
    homogPart s r d (flip P) = flip (homogPart r s d P) := by
  apply ext_coeff
  intro i j
  rw [coeff_homogPart]
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi
    rw [coeff_flip, coeff_flip, coeff_homogPart]
    have e : weight s r ((i : ℤ),j) = weight r s ((j : ℤ),i) := add_comm _ _
    by_cases h : weight s r ((i : ℤ),j) = d
    · rw [ite_eq_left h, ite_eq_left (e.symm.trans h)]
    rw [ite_eq_right h, ite_eq_right (show weight r s ((j : ℤ),i) ≠ d from e ▸ h)]
  have hz (Q : LaurentPolyY K) : (flip Q).coeff (i,j) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    exact fun h => hi (flip_poly Q _ h)
  rw [hz, hz, ite_self]

theorem flip_bracket (hp : IsPolynomialSupport P) (hq : IsPolynomialSupport Q) :
    laurentBracket (flip P) (flip Q) = -flip (laurentBracket P Q) := by
  unfold flip
  rw [← ofPoly_jacobianBracket, jacobianBracket_swapPoly, map_neg]
  congr 3
  have h := ofPoly_jacobianBracket (toPoly P) (toPoly Q)
  rw [ofPoly_toPoly_of_isPolynomialSupport hp, ofPoly_toPoly_of_isPolynomialSupport hq] at h
  rw [← h, toPoly_ofPoly]

theorem flip_ofPoly (f : MvPolynomial (Fin 2) K) :
    flip (ofPoly f) = ofPoly (swapPoly f) := by rw [flip, toPoly_ofPoly]

theorem shear_poly (hp : IsPolynomialSupport P) {k : ℤ} (hk : k ≤ 0) (a : K) :
    IsPolynomialSupport (shearAut k a P) := by
  intro p h
  obtain ⟨q,hq,hj,hi⟩ := shear_support _ _ h
  rw [hi]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hk (by omega)).trans (hp _ hq))

theorem weighted_pow (h : IsWeightedHomog r s d P) (k : ℕ) :
    IsWeightedHomog r s (k * d) (P ^ k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero]
    simpa only [weight, Nat.cast_zero, mul_zero, add_zero, one_eq_monom] using
      isWeightedHomog_monom r s 0 0 (1 : K)
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact isWeightedHomog_mul ih h

theorem weighted_Y (r s : ℤ) : IsWeightedHomog r s s (Y : LaurentPolyY K) := by
  simpa only [weight, Y, Nat.cast_one, mul_zero, zero_add, mul_one] using
    isWeightedHomog_monom r s 0 1 (1 : K)

theorem weighted_X (r s : ℤ) : IsWeightedHomog r s r (X : LaurentPolyY K) := by
  simpa only [weight, X, Nat.cast_zero, mul_one, add_zero, mul_zero] using
    isWeightedHomog_monom r s 1 0 (1 : K)

theorem monom_x (c : K) : monom 1 0 c = C c * X := by
  rw [C_eq_monom, X, monom_mul_monom, zero_add, mul_one]

theorem monom_x_sq (c : K) : monom 2 0 c = C c * X ^ 2 := by
  rw [C_eq_monom, X_pow_eq_monom, monom_mul_monom, zero_add, mul_one]
  rfl

end
end TruthMines.JacobianF11
