module

public import TruthMines.Results.JacobianF11.Inversion


/-!
# Coefficient extraction for a quadratic first component

Taking the first-coordinate layer of a bracket with a homogeneous polynomial
needs only a single layer of the other argument. This avoids any expansion
depending on the second degree.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {i j k : ℤ} {P Q : LaurentPolyY K} {A B D E L M : K}

/-- Row in the first variable, as a polynomial in the second. -/
def row (P : LaurentPolyY K) (i : ℤ) := face 1 0 i P

theorem row_coeff (P : LaurentPolyY K) (i : ℤ) (l : ℕ) :
    (row P i).coeff l = P.coeff (i,l) :=
  coeff_face (by decide : (1 : ℤ) ≠ 0) (by simp : 1 * i + 0 * (l : ℤ) = i) P

theorem row_add (P Q : LaurentPolyY K) (k : ℤ) :
    row (P + Q) k = row P k + row Q k := face_add _ _ _ _ _

theorem row_zero (h : ∀ l, P.coeff (i,l) = 0) : row P i = 0 := by
  ext l
  rw [row_coeff, h, Polynomial.coeff_zero]

theorem row_below (hp : IsPolynomialSupport P) (hi : i < 0) : row P i = 0 :=
  row_zero fun _ => Finsupp.notMem_support_iff.mp (fun h => hi.not_ge (hp _ h))

theorem row_above (hp : Bound 1 0 i P) (hi : i < j) : row P j = 0 :=
  hp.face_zero hi

theorem row_scale (P : LaurentPolyY K) (a : K) (i : ℤ) :
    row (C a * P) i = Polynomial.C a * row P i := by
  ext l
  rw [row_coeff, coeff_C_mul, Polynomial.coeff_C_mul, row_coeff]

private theorem rest_vanishes (h : IsWeightedHomog 1 0 i P)
    (Q : LaurentPolyY K) (hw : i + j - (1 + 0) = k) :
    row (laurentBracket P (Q - homogPart 1 0 j Q)) k = 0 := by
  apply row_zero
  intro l
  apply Finsupp.notMem_support_iff.mp
  intro hb
  obtain ⟨p,hp,q,hq,-,h₁,-⟩ := exists_pair_of_mem_support_laurentBracket hb
  have hi := h p hp
  have eq : weight 1 0 q = j := by
    have e : p.1 + q.1 - 1 = k := congrArg Prod.fst h₁
    simp only [weight, one_mul, zero_mul, add_zero] at hi ⊢
    omega
  exact Finsupp.mem_support_iff.mp hq (by rw [coeff_sub, coeff_homogPart, ite_eq_left eq, sub_self])

theorem row_bracket_piece (P Q : LaurentPolyY K) (i j k : ℤ) (hw : i + j - (1+0) = k) :
    row (laurentBracket (homogPart 1 0 i P) Q) k =
      Polynomial.C (i : K) * row P i * (row Q j).derivative -
      Polynomial.C (j : K) * (row P i).derivative * row Q j := by
  have hp := homogPart_isWeightedHomog 1 0 i P
  have hq := homogPart_isWeightedHomog 1 0 j Q
  have hv := rest_vanishes hp Q hw
  rw [laurentBracket_sub_right, row, face_sub, sub_eq_zero] at hv
  have hbr := isWeightedHomog_laurentBracket hp hq
  rw [hw] at hbr
  rw [row, hv, face, homogPart_eq_self_of_isWeightedHomog hbr]
  simpa only [Int.cast_one, map_one, one_mul, row, face] using
    dehomX_laurentBracket_of_isWeightedHomog hp hq

theorem quadratic_split (hp : IsPolynomialSupport P) (hw : Bound 1 0 2 P) :
    P = homogPart 1 0 0 P + homogPart 1 0 1 P + homogPart 1 0 2 P := by
  apply ext_coeff
  intro i j
  rw [coeff_add, coeff_add, coeff_homogPart, coeff_homogPart, coeff_homogPart]
  by_cases hi : (i,j) ∈ P.coeff.support
  · have lo : 0 ≤ i := hp _ hi
    have hu := hw _ hi
    simp only [weight, one_mul, zero_mul, add_zero] at hu ⊢
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num
  rw [Finsupp.notMem_support_iff] at hi
  simp [hi]

theorem quadratic_row (hp : IsPolynomialSupport P) (hw : Bound 1 0 2 P)
    (Q : LaurentPolyY K) (k : ℤ) :
    row (laurentBracket P Q) k =
      -(Polynomial.C ((k+1 : ℤ) : K) * (row P 0).derivative * row Q (k+1)) +
      (row P 1 * (row Q k).derivative -
        Polynomial.C (k : K) * (row P 1).derivative * row Q k) +
      (2 * row P 2 * (row Q (k-1)).derivative -
        Polynomial.C ((k-1 : ℤ) : K) * (row P 2).derivative * row Q (k-1)) := by
  conv_lhs => rw [quadratic_split hp hw]
  rw [laurentBracket_add_left, laurentBracket_add_left, row_add, row_add,
    row_bracket_piece P Q 0 (k+1) k (by omega), row_bracket_piece P Q 1 k k (by omega),
    row_bracket_piece P Q 2 (k-1) k (by omega)]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, map_zero, map_one, zero_mul, one_mul,
    zero_sub, map_ofNat]

theorem Reduced.t_degree (h : Reduced m P Q A B D E L M) : (row P 0).natDegree = m := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro l hl
    rw [row_coeff]
    apply Finsupp.notMem_support_iff.mp
    intro hh
    have := h.tri _ hh
    simp only [weight, mul_zero, zero_add] at this
    omega
  rw [row_coeff]
  exact h.tip

theorem Reduced.p_degree (h : Reduced m P Q A B D E L M) (hm : Even m) :
    2 * (row P 1).natDegree ≤ m := by
  obtain ⟨u, hu⟩ := hm
  have hp : (row P 1).natDegree ≤ u := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro l hl
    rw [row_coeff]
    apply Finsupp.notMem_support_iff.mp
    intro hh
    have := h.tri _ hh
    simp only [weight, mul_one] at this
    omega
  omega

theorem Reduced.leading (h : Reduced m P Q A B D E L M) :
    row P 2 = Polynomial.C (P.coeff (2,1)) * Polynomial.X := by
  ext l
  rw [row_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  split
  · next he => subst l; rw [mul_one]
  · rename_i he
    rw [mul_zero]
    by_cases hz : l = 0
    · subst l; exact h.missing
    apply Finsupp.notMem_support_iff.mp
    intro hh
    have := h.tri _ hh
    simp only [weight] at this
    omega

end
end TruthMines.JacobianF11
