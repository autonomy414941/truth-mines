module

public import TruthMines.Results.JacobianF11.Swap
public import TruthMines.Results.JacobianF11.Statement
public import TruthMines.Results.JacobianF11.Pole


/-!
# From the original polynomial support to the first chart

Substitute x = v³z and y = v⁻¹. The weight (7,-2) becomes (2,1) in
(v,z), while the right column gives the second-degree bound and
rules out a pole on the top row.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {f g : MvPolynomial (Fin 2) K} {m n : ℕ} {a b t : K}

/-- The first transformation, into Laurent coordinates (v,z). -/
def enter (f : MvPolynomial (Fin 2) K) : LaurentPolyY K :=
  invPowAut 3 (ofPoly (swapPoly f))

/-- Homogeneous starting form in (v,z). -/
def form (t : K) : LaurentPolyY K := Y * (Y ^ 2 - C t * X) ^ 3

theorem form_homog (t : K) : IsWeightedHomog 2 1 7 (form t) := by
  have hy := weighted_Y (K := K) 2 1
  have hx := weighted_X (K := K) 2 1
  exact isWeightedHomog_mul hy (weighted_pow
    (isWeightedHomog_sub (weighted_pow hy 2) (isWeightedHomog_C_mul t hx)) 3)

theorem dehom_form (t : K) : dehomX (form t) = initial t := by
  simp only [form, map_mul, map_pow, map_sub, dehomX_Y, dehomX_X, dehomX_C, mul_one, initial]

theorem enter_edge (t : K) : enter (edge t) = form t := by
  have hy : monom 3 1 (1 : K) = X ^ 3 * Y := by
    rw [X_pow_eq_monom, Y, monom_mul_monom, mul_one]; rfl
  simp only [enter, edge, map_mul, map_pow, map_sub, swapPoly_X_zero, swapPoly_X_one,
    swapPoly_C, ofPoly_X_zero, ofPoly_X_one, ofPoly_C, invPowAut_X, invPowAut_Y, invPowAut_C, hy]
  have hm : X * ((X ^ 3 * Y) ^ 2 * XInv ^ 7 - C t) = Y ^ 2 - C t * X := by
    have hu : ((X : LaurentPolyY K) * XInv) ^ 7 = 1 := by rw [X_mul_XInv, one_pow]
    linear_combination Y ^ 2 * hu
  rw [form, ← hm, mul_pow X]
  ring

theorem enter_power (m : ℕ) (t a : K) :
    enter (MvPolynomial.C a * edge t ^ m) = C a * form t ^ m := by
  rw [← enter_edge, enter, enter, map_mul, map_pow, swapPoly_C, map_mul, map_pow,
    ofPoly_C, map_mul, map_pow, invPowAut_C]

theorem enter_coeff (f : MvPolynomial (Fin 2) K) (i : ℤ) (j : ℕ) :
    (enter f).coeff (i,j) =
      if 0 ≤ 3 * (j : ℤ) - i then coeffXY f j (3 * (j : ℤ) - i).toNat else 0 := by
  rw [enter, coeff_invPowAut]
  split
  · rename_i h
    rw [← coeffXY_swapPoly, ← coeff_ofPoly_nat, Int.toNat_of_nonneg h]
  exact coeff_ofPoly_neg _ (by omega) _

theorem Profile.bounds (h : Profile f m t a) :
    Bound 2 1 (m * 7) (enter f) ∧ Bound 0 1 (m * 7) (enter f) ∧
      (∀ i, (i, m*7) ∈ (enter f).coeff.support → 0 ≤ i) := by
  have hall (i : ℤ) (j : ℕ) (hp : (i,j) ∈ (enter f).coeff.support) :
      2 * i + j ≤ (m : ℤ) * 7 ∧ (j : ℤ) ≤ m * 7 ∧ (j = m*7 → 0 ≤ i) := by
    rw [Finsupp.mem_support_iff, enter_coeff] at hp
    split at hp
    · unfold coeffXY at hp
      have hh := h.1 _ (MvPolynomial.mem_support_iff.mpr hp)
      rw [xyExp_zero, xyExp_one] at hh
      omega
    exact (hp rfl).elim
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ hp
    simpa only [weight, one_mul] using (hall i j hp).1
  · rintro ⟨i,j⟩ hp
    simpa only [weight, zero_mul, one_mul, zero_add] using (hall i j hp).2.1
  exact fun i hp => (hall i _ hp).2.2 rfl

theorem Profile.part (h : Profile f m t a) :
    homogPart 2 1 (m * 7) (enter f) = C a * form t ^ m := by
  have hh := isWeightedHomog_C_mul a (weighted_pow (form_homog t) m)
  rw [← homogPart_eq_self_of_isWeightedHomog hh, ← enter_power]
  apply ext_coeff
  intro i j
  rw [coeff_homogPart, coeff_homogPart, enter_coeff, enter_coeff]
  by_cases hw : weight 2 1 (i,j) = m * 7
  · simp only [hw, ↓reduceIte]
    split
    · apply h.2
      rw [xyExp_zero, xyExp_one]
      simp only [weight] at hw
      omega
    rfl
  rw [ite_eq_right hw, ite_eq_right hw]

theorem Profile.face_eq (h : Profile f m t a) :
    face 2 1 (m * 7) (enter f) = Polynomial.C a * initial t ^ m := by
  rw [face, h.part, map_mul, map_pow, dehom_form, dehomX_C]

theorem enter_jacobian (h : IsPlanarKellerPair f g) :
    ∃ c : K, c ≠ 0 ∧ laurentBracket (enter f) (enter g) = monom 1 0 c := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c, c.ne_zero, ?_⟩
  rw [enter, enter, laurentBracket_invPowAut, ← ofPoly_jacobianBracket,
    jacobianBracket_swapPoly, hc, swapPoly_C, map_neg, ofPoly_C, map_neg, invPowAut_C,
    neg_mul_neg, C_eq_monom, monom_mul_monom]
  simp


end
end TruthMines.JacobianF11
