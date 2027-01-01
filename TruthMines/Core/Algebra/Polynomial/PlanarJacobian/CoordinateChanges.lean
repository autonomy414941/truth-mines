/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.LaurentWeightedAlgebra
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Planar polynomial and polynomial-Laurent coordinate changes

The native variable exchange, Laurent shear and inversion-shear, with their
coefficient, involution/composition, weight and Jacobian chain rules.
The ordinary polynomial exchange uses Mathlib's general renaming API;
the actual Laurent maps use the mixed-exponent monoid algebra and its
previously established Jacobian calculus.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.PlanarJacobian

open scoped Classical
open LaurentPolyY

section VariableSwap

variable {K : Type*} [CommRing K]

/-- Coordinate-exchange `K`-algebra endomorphism `φ₁(x, y) = (y, x)` on `MvPolynomial (Fin 2) K`. -/
noncomputable def swapPoly : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom

@[simp]
theorem swapPoly_C (r : K) : swapPoly (MvPolynomial.C r) = MvPolynomial.C r := by
  unfold swapPoly
  simp

@[simp]
theorem swapPoly_X_zero :
    swapPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = MvPolynomial.X 1 := by
  unfold swapPoly
  simp

@[simp]
theorem swapPoly_X_one :
    swapPoly (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = MvPolynomial.X 0 := by
  unfold swapPoly
  simp

theorem swapPoly_involutive (P : MvPolynomial (Fin 2) K) :
    swapPoly (swapPoly P) = P := by
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) = P
  rw [MvPolynomial.rename_rename]
  have h : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘
      (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) = id := by
    funext k
    exact Equiv.swap_apply_self _ _ _
  rw [h, MvPolynomial.rename_id_apply]

theorem xyExp_swap_mapDomain (i j : ℕ) :
    (xyExp i j).mapDomain (Equiv.swap (0 : Fin 2) 1) = xyExp j i := by
  apply Finsupp.ext
  intro k
  fin_cases k
  · change (xyExp i j).mapDomain (Equiv.swap (0 : Fin 2) 1) 0 = xyExp j i 0
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  · change (xyExp i j).mapDomain (Equiv.swap (0 : Fin 2) 1) 1 = xyExp j i 1
    rw [Finsupp.mapDomain_equiv_apply]
    simp

theorem coeffXY_swapPoly (P : MvPolynomial (Fin 2) K) (i j : ℕ) :
    coeffXY (swapPoly P) i j = coeffXY P j i := by
  unfold coeffXY swapPoly
  change (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P).coeff (xyExp i j) =
    P.coeff (xyExp j i)
  rw [← xyExp_swap_mapDomain j i]
  exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective P _

theorem pderiv_zero_swapPoly (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv (0 : Fin 2) (swapPoly P) =
      swapPoly (MvPolynomial.pderiv (1 : Fin 2) P) := by
  change MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) =
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.pderiv (1 : Fin 2) P)
  simpa only [Equiv.swap_apply_right] using
    MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective (1 : Fin 2) P

theorem pderiv_one_swapPoly (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv (1 : Fin 2) (swapPoly P) =
      swapPoly (MvPolynomial.pderiv (0 : Fin 2) P) := by
  change MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) =
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.pderiv (0 : Fin 2) P)
  simpa only [Equiv.swap_apply_left] using
    MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective (0 : Fin 2) P

/-- `[φ₁(P), φ₁(Q)] = -φ₁([P, Q])` under `φ₁(x, y) = (y, x)`. -/
theorem jacobianBracket_swapPoly (P Q : MvPolynomial (Fin 2) K) :
    jacobianBracket (swapPoly P) (swapPoly Q) = -swapPoly (jacobianBracket P Q) := by
  unfold jacobianBracket
  rw [pderiv_zero_swapPoly, pderiv_one_swapPoly, pderiv_zero_swapPoly, pderiv_one_swapPoly,
    map_sub, map_mul, map_mul]
  ring

end VariableSwap

section LaurentShear

variable {K : Type*} [Field K]

@[simp]
theorem shearAut_monom (k : ℤ) (α : K) (i : ℤ) (j : ℕ) (r : K) :
    shearAut k α (monom i j r) = monom i 0 r * (Y + monom (-k) 0 α) ^ j := by
  unfold shearAut
  rw [show monom i j r = AddMonoidAlgebra.single (i, j) r from rfl,
    AddMonoidAlgebra.liftNCRingHom_single]
  change C r * (monom i 0 1 * (Y + monom (-k) 0 α) ^ j) =
    monom i 0 r * (Y + monom (-k) 0 α) ^ j
  rw [← mul_assoc, C_eq_monom, monom_mul_monom, zero_add, zero_add, mul_one]

@[simp]
theorem shearAut_C (k : ℤ) (α r : K) : shearAut k α (C r) = C r := by
  rw [C_eq_monom, shearAut_monom, pow_zero, mul_one]

@[simp]
theorem shearAut_X (k : ℤ) (α : K) : shearAut k α X = X := by
  unfold X
  rw [shearAut_monom, pow_zero, mul_one]

@[simp]
theorem shearAut_Y (k : ℤ) (α : K) : shearAut k α Y = Y + monom (-k) 0 α := by
  conv_lhs => unfold Y
  rw [shearAut_monom, pow_one, ← one_eq_monom, one_mul]

/-- Group law `φ_{k, β} ∘ φ_{k, α} = φ_{k, α + β}` on `LaurentPolyY K`. -/
theorem shearAut_comp_apply (k : ℤ) (α β : K) (P : LaurentPolyY K) :
    shearAut k β (shearAut k α P) = shearAut k (α + β) P := by
  conv_lhs => rw [eq_sum_support P]
  conv_rhs => rw [eq_sum_support P]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [shearAut_monom, shearAut_monom, map_mul, map_pow, shearAut_monom, pow_zero, mul_one,
    map_add, shearAut_Y, shearAut_monom, pow_zero, mul_one]
  have hadd : Y + monom (-k) 0 β + monom (-k) 0 α = Y + monom (-k) 0 (α + β) := by
    rw [add_assoc, ← monom_add, add_comm β α]
  rw [hadd]

@[simp]
theorem shearAut_zero_apply (k : ℤ) (P : LaurentPolyY K) : shearAut k 0 P = P := by
  conv_lhs => rw [eq_sum_support P]
  conv_rhs => rw [eq_sum_support P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [shearAut_monom, monom_zero, add_zero]
  have hYpow : (Y : LaurentPolyY K) ^ p.2 = monom 0 p.2 1 := Y_pow_eq_monom p.2
  rw [hYpow, monom_mul_monom, add_zero, zero_add, mul_one]

@[simp]
theorem shearAut_neg_cancel (k : ℤ) (α : K) (P : LaurentPolyY K) :
    shearAut k (-α) (shearAut k α P) = P := by
  rw [shearAut_comp_apply, add_neg_cancel, shearAut_zero_apply]

theorem shearAut_bijective (k : ℤ) (α : K) :
    Function.Bijective (shearAut k α : LaurentPolyY K → LaurentPolyY K) := by
  refine ⟨fun P Q h => ?_, fun P => ⟨shearAut k (-α) P, by rw [shearAut_comp_apply, neg_add_cancel, shearAut_zero_apply]⟩⟩
  have h1 := congrArg (shearAut k (-α)) h
  rwa [shearAut_neg_cancel, shearAut_neg_cancel] at h1

/-- **Exact Jacobian preservation under `shearAut`**:
`[φ_{k, α}(P), φ_{k, α}(Q)] = φ_{k, α}([P, Q])` in `LaurentPolyY K`. -/
theorem laurentBracket_shearAut (k : ℤ) (α : K) (P Q : LaurentPolyY K) :
    laurentBracket (shearAut k α P) (shearAut k α Q) = shearAut k α (laurentBracket P Q) := by
  rw [laurentBracket_comp_ringHom (shearAut k α) (shearAut_C k α) P Q]
  rw [shearAut_X, shearAut_Y, laurentBracket_add_right]
  have hXY : laurentBracket (X : LaurentPolyY K) Y = 1 := laurentBracket_X_Y
  have hXmon : laurentBracket (X : LaurentPolyY K) (monom (-k) 0 α) = 0 := by
    unfold X
    rw [laurentBracket_monom]
    simp
  rw [hXY, hXmon, add_zero, mul_one]

theorem laurentBracket_shearAut_eq_C (k : ℤ) (α c : K) {P Q : LaurentPolyY K}
    (hPQ : laurentBracket P Q = C c) :
    laurentBracket (shearAut k α P) (shearAut k α Q) = C c := by
  rw [laurentBracket_shearAut, hPQ, shearAut_C]

/-! ### `(-1, k)`-weight preservation -/

private theorem isWeightedHomog_shearAut_monom (k : ℤ) (α : K) (i : ℤ) (j : ℕ) (r : K) :
    IsWeightedHomog (-1) k (weight (-1) k (i, j)) (shearAut k α (monom i j r)) := by
  rw [shearAut_monom]
  have hbase : IsWeightedHomog (-1) k (-i) (monom i 0 r) := by
    simpa [weight] using isWeightedHomog_monom (-1) k i 0 r
  have hstep : IsWeightedHomog (-1) k k (Y + monom (-k) 0 α) := by
    refine isWeightedHomog_add ?_ ?_
    · unfold Y
      simpa [weight] using isWeightedHomog_monom (K := K) (-1) k 0 1 1
    · simpa [weight] using isWeightedHomog_monom (-1) k (-k) 0 α
  have hpow : ∀ n : ℕ, IsWeightedHomog (-1) k (k * (n : ℤ)) ((Y + monom (-k) 0 α) ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_eq_monom]
      simpa [weight] using isWeightedHomog_monom (K := K) (-1) k 0 0 1
    | succ n ih =>
      rw [pow_succ]
      have hm := isWeightedHomog_mul ih hstep
      have hw : k * (n : ℤ) + k = k * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [hw] at hm
  have htot := isWeightedHomog_mul hbase (hpow j)
  have hw : -i + k * (j : ℤ) = weight (-1) k (i, j) := by unfold weight; ring
  rwa [hw] at htot

theorem homogPart_shearAut (k d : ℤ) (α : K) (P : LaurentPolyY K) :
    homogPart (-1) k d (shearAut k α P) = shearAut k α (homogPart (-1) k d P) := by
  conv_lhs => rw [eq_sum_support P]
  rw [map_sum, homogPart_sum]
  have hRHS_eq : homogPart (-1) k d P =
      ∑ p ∈ P.coeff.support,
        if weight (-1) k p = d then monom p.1 p.2 (P.coeff p) else 0 := by
    simp only [homogPart, Finset.sum_filter]
  rw [hRHS_eq, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hhom := isWeightedHomog_shearAut_monom k α p.1 p.2 (P.coeff p)
  by_cases hw : weight (-1) k p = d
  · simp only [hw, ↓reduceIte]
    rw [hw] at hhom
    exact homogPart_eq_self_of_isWeightedHomog hhom
  · simp only [hw, ↓reduceIte, map_zero]
    apply ext_coeff; intro i j
    rw [coeff_homogPart, coeff_zero]
    split_ifs with hwij
    · by_contra hne
      exact hw ((hhom (i, j) (Finsupp.mem_support_iff.mpr hne)).symm.trans hwij)
    · rfl

theorem vWeight_shearAut (k : ℤ) (α : K) (P : LaurentPolyY K) :
    vWeight (-1) k (shearAut k α P) = vWeight (-1) k P := by
  have hle : ∀ (β : K) (Q : LaurentPolyY K), Q ≠ 0 →
      vWeight (-1) k Q ≤ vWeight (-1) k (shearAut k β Q) := by
    intro β Q hQ
    have hL_ne : leadForm (-1) k Q ≠ 0 := leadForm_ne_zero (-1) k hQ
    have hshL_ne : shearAut k β (leadForm (-1) k Q) ≠ 0 := fun h0 =>
      hL_ne ((shearAut_bijective k β).1 (by rw [h0, map_zero]))
    have hpart_ne : homogPart (-1) k (vWeight (-1) k Q) (shearAut k β Q) ≠ 0 := by
      rw [homogPart_shearAut]; exact hshL_ne
    have hsupp_ne : (homogPart (-1) k (vWeight (-1) k Q) (shearAut k β Q)).coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hpart_ne (AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp hemp))
    obtain ⟨p, hp⟩ := hsupp_ne
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeff_homogPart] at hpc
    by_cases hw : weight (-1) k p = vWeight (-1) k Q
    · simp only [hw, ↓reduceIte] at hpc
      rw [← hw]
      exact weight_le_vWeight (Finsupp.mem_support_iff.mpr hpc)
    · simp only [hw, ↓reduceIte] at hpc
      exact absurd rfl hpc
  by_cases hP : P = 0
  · subst hP; rw [map_zero]
  · have hshP : shearAut k α P ≠ 0 := fun h0 =>
      hP ((shearAut_bijective k α).1 (by rw [h0, map_zero]))
    refine le_antisymm ?_ (hle α P hP)
    have hrev := hle (-α) (shearAut k α P) hshP
    rwa [shearAut_neg_cancel] at hrev

theorem leadForm_shearAut (k : ℤ) (α : K) (P : LaurentPolyY K) :
    leadForm (-1) k (shearAut k α P) = shearAut k α (leadForm (-1) k P) := by
  unfold leadForm
  rw [vWeight_shearAut, homogPart_shearAut]

end LaurentShear

section InversionShear

variable {K : Type*} [Field K]

@[simp]
theorem invPowAut_monom (c : ℤ) (i : ℤ) (j : ℕ) (r : K) :
    invPowAut c (monom i j r) = monom (c * (j : ℤ) - i) j r := by
  unfold invPowAut
  rw [show monom i j r = AddMonoidAlgebra.single (i, j) r from rfl,
    AddMonoidAlgebra.liftNCRingHom_single]
  change C r * monom (c * (j : ℤ) - i) j 1 = monom (c * (j : ℤ) - i) j r
  rw [C_eq_monom, monom_mul_monom, zero_add, zero_add, mul_one]

@[simp]
theorem invPowAut_C (c : ℤ) (r : K) : invPowAut c (C r) = C r := by
  rw [C_eq_monom, invPowAut_monom]
  have h0 : c * ((0 : ℕ) : ℤ) - 0 = 0 := by ring
  rw [h0]

@[simp]
theorem invPowAut_X (c : ℤ) : invPowAut c (X : LaurentPolyY K) = XInv := by
  unfold X XInv
  rw [invPowAut_monom]
  have h : c * ((0 : ℕ) : ℤ) - 1 = -1 := by ring
  rw [h]

@[simp]
theorem invPowAut_Y (c : ℤ) : invPowAut c (Y : LaurentPolyY K) = monom c 1 1 := by
  unfold Y
  rw [invPowAut_monom]
  have h : c * ((1 : ℕ) : ℤ) - 0 = c := by ring
  rw [h]

theorem coeff_invPowAut (c : ℤ) (P : LaurentPolyY K) (i : ℤ) (j : ℕ) :
    (invPowAut c P).coeff (i, j) = P.coeff (c * (j : ℤ) - i, j) := by
  conv_lhs => rw [eq_sum_support P]
  rw [map_sum, coeff_sum]
  by_cases hmem : (c * (j : ℤ) - i, j) ∈ P.coeff.support
  · rw [Finset.sum_eq_single (c * (j : ℤ) - i, j)]
    · rw [invPowAut_monom]
      have hi : c * (j : ℤ) - (c * (j : ℤ) - i) = i := by ring
      rw [hi, coeff_monom_same]
    · intro p _ hne
      rw [invPowAut_monom, coeff_monom]
      have hne' : (c * (p.2 : ℤ) - p.1, p.2) ≠ (i, j) := by
        intro heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        apply hne
        ext
        · dsimp; subst h2; linarith
        · exact h2
      simp only [hne', ↓reduceIte]
    · intro hn; exact absurd hmem hn
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro p hp
      rw [invPowAut_monom, coeff_monom]
      have hne' : (c * (p.2 : ℤ) - p.1, p.2) ≠ (i, j) := by
        intro heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        have hpeq : p = (c * (j : ℤ) - i, j) :=
          Prod.ext (by subst h2; linarith) h2
        exact hmem (hpeq ▸ hp)
      simp only [hne', ↓reduceIte]

@[simp]
theorem invPowAut_involutive (c : ℤ) (P : LaurentPolyY K) :
    invPowAut c (invPowAut c P) = P := by
  apply ext_coeff; intro i j
  rw [coeff_invPowAut, coeff_invPowAut]
  have hi : c * (j : ℤ) - (c * (j : ℤ) - i) = i := by ring
  rw [hi]

/-- **Exact polynomial-level Jacobian chain rule for `Φ_c(x, y) = (x^{-1}, x^c y)`**
on the polynomial-Laurent algebra:
`[Φ_c(P₁), Φ_c(Q₁)] = -x^{c - 2} · Φ_c([P₁, Q₁])`. -/
theorem laurentBracket_invPowAut (c : ℤ) (P₁ Q₁ : LaurentPolyY K) :
    laurentBracket (invPowAut c P₁) (invPowAut c Q₁) =
      -monom (c - 2) 0 1 * invPowAut c (laurentBracket P₁ Q₁) := by
  rw [laurentBracket_comp_ringHom (invPowAut c) (invPowAut_C c) P₁ Q₁]
  rw [invPowAut_X, invPowAut_Y]
  have hbr_coords : laurentBracket (XInv : LaurentPolyY K) (monom c 1 1) = -monom (c - 2) 0 1 := by
    unfold XInv
    rw [laurentBracket_monom]
    simp only [Nat.one_ne_zero, and_false, ↓reduceIte]
    have hi : (-1 : ℤ) + c - 1 = c - 2 := by ring
    rw [hi]
    apply ext_coeff; intro i j
    rw [coeff_neg, coeff_monom, coeff_monom]
    split_ifs <;> norm_num
  rw [hbr_coords]
  ring

end InversionShear

end TruthMines.Core.Algebra.PlanarJacobian
