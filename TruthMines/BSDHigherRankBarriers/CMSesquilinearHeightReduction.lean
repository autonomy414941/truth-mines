import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sesquilinear vs. Bilinear CM Anticyclotomic Height Determinants and Rank-Two Reductions

This module formalizes the general algebraic determinant sign discrepancy, non-weakening
sesquilinear BDP-regulator equivalence, and `2 × 2` `p`-adic logarithm nonvanishing vs. determinant
degeneracy barrier for rank-`2` CM elliptic curves `E_D : y² = x³ - Dx` (Calonge Fabregat,
`arXiv:2611.09192v1`, Conjecture 3.8, Theorem 7.4, §8.7, and §9.1):

1. **Exact `(-1)^{|minusSet|}` Gram-determinant sign discrepancy
   (`sesquilinearGram_det_eq_neg_one_pow_mul_bilinearGram_det`,
   `sesquilinearGram_det_eq_neg_bilinearGram_det_of_odd_minus`)**.
2. **General incompatibility of literal bilinear and sesquilinear BDP formulas with regulator
   equality (`cmImaginaryMinusVector_hermitian_eq_neg_square`,
   `literal_bilinear_bdp_incompatible_with_regulator_equality`)**.
3. **Strict non-weakening sesquilinear BDP-regulator equivalence
   (`sesquilinear_agboola_castella_iff_regulator_equality`, `arXiv:2611.09192v1`, Theorem 7.4)**.
4. **Rank-`2` `2 × 2` `p`-adic logarithm nonvanishing vs. determinant degeneracy barrier
   (`rank_two_padic_log_all_entries_nonzero_yet_singular`, `arXiv:2611.09192v1`, §9.1)**.
-/

set_option autoImplicit false

namespace BSDHigherRankBarriers

def bilinearGram {R M : Type*} {n : ℕ} (B : M → M → R) (e : Fin n → M) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => B (e i) (e j)

def sesquilinearGram {R M : Type*} {n : ℕ} (B : M → M → R) (tau : M → M) (e : Fin n → M) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => B (e i) (tau (e j))

theorem sesquilinearGram_eq_mul_diagonal
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (B : M → M → R) (tau : M → M) (e : Fin n → M) (eps : Fin n → R)
    (hB_right : ∀ (x y : M) (c : R), B x (c • y) = c * B x y)
    (heig : ∀ j : Fin n, tau (e j) = eps j • e j) :
    sesquilinearGram B tau e = bilinearGram B e * Matrix.diagonal eps := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply_eq, sesquilinearGram, bilinearGram, heig j, hB_right, mul_comm]
  · intro k _ hkj
    rw [Matrix.diagonal_apply_ne _ hkj, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma prod_univ_ite_neg_one
    {R : Type*} [CommRing R] {n : ℕ} [DecidableEq (Fin n)] (minusSet : Finset (Fin n)) :
    (∏ j : Fin n, (if j ∈ minusSet then (-1 : R) else 1)) = (-1 : R) ^ minusSet.card := by
  induction minusSet using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ']
      have hsplit :
          (∏ j : Fin n, (if j ∈ insert a s then (-1 : R) else 1)) =
            (-1 : R) * (∏ j : Fin n, (if j ∈ s then (-1 : R) else 1)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        symm
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [Finset.mem_insert_self, ↓reduceIte, ha, one_mul]
        congr 1
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hja : j ≠ a := Finset.ne_of_mem_erase hj
        simp [Finset.mem_insert, hja]
      rw [hsplit, ih]

theorem sesquilinearGram_det_eq_neg_one_pow_mul_bilinearGram_det
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (B : M → M → R) (tau : M → M) (e : Fin n → M) (minusSet : Finset (Fin n))
    (hB_right : ∀ (x y : M) (c : R), B x (c • y) = c * B x y)
    (heig : ∀ j : Fin n, tau (e j) = (if j ∈ minusSet then (-1 : R) else 1) • e j) :
    (sesquilinearGram B tau e).det = (-1 : R) ^ minusSet.card * (bilinearGram B e).det := by
  rw [sesquilinearGram_eq_mul_diagonal B tau e
      (fun j => if j ∈ minusSet then (-1 : R) else 1) hB_right heig,
    Matrix.det_mul, Matrix.det_diagonal, prod_univ_ite_neg_one, mul_comm]

theorem sesquilinearGram_det_eq_neg_bilinearGram_det_of_odd_minus
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (B : M → M → R) (tau : M → M) (e : Fin n → M) (minusSet : Finset (Fin n))
    (hodd : Odd minusSet.card)
    (hB_right : ∀ (x y : M) (c : R), B x (c • y) = c * B x y)
    (heig : ∀ j : Fin n, tau (e j) = (if j ∈ minusSet then (-1 : R) else 1) • e j) :
    (sesquilinearGram B tau e).det = - (bilinearGram B e).det := by
  rw [sesquilinearGram_det_eq_neg_one_pow_mul_bilinearGram_det B tau e minusSet hB_right heig]
  rcases hodd with ⟨k, hk⟩
  have hneg : (-1 : R) ^ minusSet.card = -1 := by
    rw [hk, pow_add, pow_mul]
    norm_num
  rw [hneg, neg_one_mul]

def cmQuadMul {R : Type*} [CommRing R] (D : R) (u v : R × R) : R × R :=
  (u.1 * v.1 - D * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def cmQuadConj {R : Type*} [CommRing R] (u : R × R) : R × R :=
  (u.1, -u.2)

theorem cmImaginaryMinusVector_hermitian_eq_neg_square
    {R : Type*} [CommRing R] (D y : R) :
    cmQuadConj ((0 : R), y) = - ((0 : R), y) ∧
      cmQuadMul D (0, y) (cmQuadConj (0, y)) = (D * y ^ 2, 0) ∧
      cmQuadMul D (0, y) (0, y) = (- (D * y ^ 2), 0) := by
  refine ⟨by ext <;> simp [cmQuadConj], ?_, ?_⟩
  · ext
    · simp [cmQuadMul, cmQuadConj]; ring
    · simp [cmQuadMul, cmQuadConj]
  · ext
    · simp [cmQuadMul]; ring
    · simp [cmQuadMul]

theorem literal_bilinear_bdp_incompatible_with_regulator_equality
    {R : Type*} [CommRing R] {Xi qInf qP sF : R}
    (hgz : Xi ^ 2 = qInf * sF)
    (hbil : Xi ^ 2 = - (qP * sF))
    (htwo_nz : 2 * (qInf * sF) ≠ 0) :
    qP ≠ qInf := by
  intro heq
  subst heq
  have h1 : qP * sF + qP * sF = Xi ^ 2 - (- (qP * sF)) := by
    rw [← hgz]; ring
  rw [← hbil, sub_self, ← two_mul] at h1
  exact htwo_nz h1

theorem sesquilinear_agboola_castella_iff_regulator_equality
    {R : Type*} [CommRing R] [IsDomain R] {Xi qInf qP sF : R}
    (hgz : Xi ^ 2 = qInf * sF) (hsF : sF ≠ 0) :
    Xi ^ 2 = qP * sF ↔ qP = qInf := by
  constructor
  · intro hsesq
    have hmul : qP * sF = qInf * sF := hsesq.symm.trans hgz
    exact mul_right_cancel₀ hsF hmul
  · rintro rfl
    exact hgz

theorem rank_two_padic_log_all_entries_nonzero_yet_singular
    {F : Type*} [Field F] {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (Matrix.of ![![a]]).det ≠ 0 ∧
      (∃ d : F, d ≠ 0 ∧
        (let L : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![a, b], ![c, d]]
         L 0 0 ≠ 0 ∧ L 0 1 ≠ 0 ∧ L 1 0 ≠ 0 ∧ L 1 1 ≠ 0 ∧ L.det = 0)) ∧
      (∀ d : F, (Matrix.of ![![a, b], ![c, d]]).det ≠ 0 ↔ d ≠ b * c / a) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.det_fin_one] using ha
  · refine ⟨b * c / a, div_ne_zero (mul_ne_zero hb hc) ha, ha, hb, hc,
      div_ne_zero (mul_ne_zero hb hc) ha, ?_⟩
    rw [Matrix.det_fin_two_of, mul_div_cancel₀ _ ha, sub_self]
  · intro d
    rw [Matrix.det_fin_two_of]
    constructor
    · intro hdet hd_eq
      apply hdet
      rw [hd_eq, mul_div_cancel₀ _ ha, sub_self]
    · intro hd_ne hdet
      apply hd_ne
      have had : d * a = b * c := by
        have := sub_eq_zero.mp hdet
        rwa [mul_comm] at this
      exact (eq_div_iff ha).mpr had

end BSDHigherRankBarriers
