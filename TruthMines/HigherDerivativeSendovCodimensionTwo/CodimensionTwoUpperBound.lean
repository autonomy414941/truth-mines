import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Convex
import TruthMines.HigherDerivativeSendovAsymptotics.HigherDerivativeRadius

/-!
# Universal Codimension-2 Higher-Derivative Sendov Bound and Odd-Degree Resolution

In §3.2.4 (*"Deviation of `A(p)` from `A(p^{(n-2)})`"*, p. 299) of his 2002 survey
(Blagovest Sendov, *"Generalization of a Conjecture in the Geometry of Polynomials"*,
*Serdica Math. J.* **28** (2002), 283–304; restated in Rumen Uluchev, *Constructive Theory of
Functions, Varna 2002* (2003), p. 441, eqs. (1)–(2)), Sendov conjectured exact formulas for the
codimension-two extremal deviations `ρ_{n, n-2}` for all `n ≥ 5`, alongside Conjecture 4 (p. 287,
collapsed-derivative extremals).

This module establishes:

1. **Universal Minimal-Radius Theorem and Equality Rigidity (`codimTwo_enclosing_radius_ge`,
   `codimTwo_enclosing_radius_eq_rigidity`)**:
   Generalizing Ismoilov–Li–Rakhimov–Tan Theorem 1.4 (`arXiv:2611.23039`) to arbitrary degree
   `n ≥ 3`, if `1 ≤ ‖lam‖` and `w : Fin (n - 1) → ℂ` satisfies
   `∑ w_j = (n / 2)(1 + lam)` and `(∑ w_j)^2 - ∑ w_j^2 = n (n - 1) lam`, then any closed disk
   `D(c_w, R)` containing `{0} ∪ range w` satisfies `R ≥ (n + 1) / (2 (n - 1))`, with equality
   forcing `‖c_w‖ = R`, `lam = 1`, `c_w = R`, and `(p_t - w_j)^2 = -n / (n - 1)^2` for all `j`.
2. **Universal Codimension-2 Upper Bound (`codimTwo_minHigherDerivDist_le`,
   `sendovNormalizedRadius_codimTwo_le`)**:
   For all `n ≥ 3`, `ρ_{n, n - 2} ≤ 2 (n - 1) / (n + 1)`.
3. **Resolution of Sendov's Odd-Degree Codimension-2 Conjecture and Extremal Classification
   (`sendovNormalizedRadius_odd_codimTwo_eq`, `odd_codimTwo_extremal_iff`,
   `odd_codimTwo_conjecture_four`)**:
   For every odd degree `n = 2 m + 1` (`m ≥ 1`, proving Sendov's `n ≥ 5` conjecture for `m ≥ 2` and
   recovering the classical cubic value `ρ_{3, 1} = 1` at `m = 1`),
   `sendovNormalizedRadius (2 * m + 1) (2 * m - 1) = 2 * m / (m + 1)`,
   and a degree-`(2 m + 1)` unit-disk polynomial `p` with root `a` attains `2 m / (m + 1)` if and
   only if `‖a‖ = 1` and
   `p = C p.leadingCoeff * (X - C a) * (X ^ 2 + C ((2 * m / (m + 1)) * a) * X + C (a ^ 2)) ^ m`
   (whose `(2 m - 1)`-st derivative collapses to a double root at `-((m - 1) / (m + 1)) a`,
   confirming the odd codimension-two specialization of Sendov's Conjecture 4).
-/

set_option autoImplicit false

noncomputable section

namespace TruthMines.HigherDerivativeSendovCodimensionTwo

open scoped Polynomial ComplexConjugate
open Polynomial
open TruthMines.HigherDerivativeSendovAsymptotics

/-! ## Top three coefficients of monic linear-factor products and quadratic `(n - 2)`-nd derivative -/

/-- Coefficient `k` of the `r`-th formal derivative `higherDeriv r P`. -/
theorem coeff_higherDeriv (r : ℕ) (P : ℂ[X]) (k : ℕ) :
    (higherDeriv r P).coeff k =
      (((k + r).factorial : ℂ) / (k.factorial : ℂ)) * P.coeff (k + r) := by
  induction r generalizing k with
  | zero =>
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [div_self hk]
  | succ r ih =>
    rw [higherDeriv_succ, coeff_derivative, ih (k + 1)]
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hidx : k + 1 + r = k + (r + 1) := by omega
    rw [hidx, hfac]
    field_simp [hk_ne]

private lemma coeff_mul_X_sub_C_succ (P : ℂ[X]) (c : ℂ) (k : ℕ) :
    (P * (X - C c)).coeff (k + 1) = P.coeff k - c * P.coeff (k + 1) := by
  rw [mul_sub, coeff_sub, coeff_mul_X, mul_comm P (C c), coeff_C_mul]

private lemma coeff_mul_X_sub_C_zero (P : ℂ[X]) (c : ℂ) :
    (P * (X - C c)).coeff 0 = -c * P.coeff 0 := by
  rw [mul_sub, coeff_sub, mul_comm P X, coeff_X_mul_zero, mul_comm P (C c), coeff_C_mul]
  ring

/-- Top three coefficients `(coeff n, coeff (n - 1), 2 * coeff (n - 2))` of a monic linear-factor
product `∏ i : Fin n, (X - C (r i))` in terms of the first two power sums. -/
theorem top_coeffs_prod_X_sub_C :
    ∀ (n : ℕ) (r : Fin n → ℂ),
      (∏ i : Fin n, (X - C (r i))).coeff n = 1 ∧
      (1 ≤ n → (∏ i : Fin n, (X - C (r i))).coeff (n - 1) = -∑ i : Fin n, r i) ∧
      (2 ≤ n →
        2 * (∏ i : Fin n, (X - C (r i))).coeff (n - 2) =
          (∑ i : Fin n, r i) ^ 2 - ∑ i : Fin n, (r i) ^ 2)
  | 0, _ => ⟨by simp, fun h => by omega, fun h => by omega⟩
  | n + 1, r => by
      obtain ⟨ih0, ih1, ih2⟩ := top_coeffs_prod_X_sub_C n (fun i => r i.castSucc)
      set P : ℂ[X] := ∏ i : Fin n, (X - C (r i.castSucc))
      have hP_deg : P.natDegree = n := by
        dsimp [P]
        rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
        simp
      have hP_above : P.coeff (n + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [hP_deg]; omega)
      have hprod_split :
          (∏ i : Fin (n + 1), (X - C (r i))) = P * (X - C (r (Fin.last n))) :=
        Fin.prod_univ_castSucc (fun i => X - C (r i))
      refine ⟨?_, ?_, ?_⟩
      · rw [hprod_split, coeff_mul_X_sub_C_succ, ih0, hP_above, mul_zero, sub_zero]
      · intro _
        rw [hprod_split, Nat.add_sub_cancel, Fin.sum_univ_castSucc]
        cases n with
        | zero =>
          rw [coeff_mul_X_sub_C_zero, ih0]
          simp
        | succ m =>
          have h1 := ih1 (by omega)
          rw [Nat.add_sub_cancel] at h1
          rw [coeff_mul_X_sub_C_succ, h1, ih0]
          ring
      · intro _hn2
        rw [hprod_split]
        cases n with
        | zero => omega
        | succ m =>
          rw [show m + 1 + 1 - 2 = m by omega,
            Fin.sum_univ_castSucc (fun i : Fin (m + 2) => r i),
            Fin.sum_univ_castSucc (fun i : Fin (m + 2) => (r i) ^ 2)]
          cases m with
          | zero =>
            rw [coeff_mul_X_sub_C_zero]
            have hc0 : P.coeff 0 = -r ⟨0, by omega⟩ := by simpa using ih1 (by omega)
            rw [hc0]
            simp
            ring
          | succ k =>
            have h1 := ih1 (by omega)
            have h2 := ih2 (by omega)
            rw [show k + 1 + 1 - 1 = k + 1 by omega] at h1
            rw [show k + 1 + 1 - 2 = k by omega] at h2
            rw [coeff_mul_X_sub_C_succ, h1]
            linear_combination h2

private lemma top_coeffs_mul_pow_step {P : ℂ[X]} {d : ℕ} (hd1 : 1 ≤ d) {S₁ S₂ : ℂ}
    (hdeg : P.natDegree = d) (h0 : P.coeff d = 1) (h1 : P.coeff (d - 1) = -S₁)
    (h2 : 2 ≤ d → 2 * P.coeff (d - 2) = S₁ ^ 2 - S₂) (h1_base : d = 1 → S₁ ^ 2 = S₂)
    (c : ℂ) :
    ∀ k : ℕ,
      let Q : ℂ[X] := P * (X - C c) ^ k
      let D : ℕ := d + k
      let T₁ : ℂ := S₁ + (k : ℂ) * c
      let T₂ : ℂ := S₂ + (k : ℂ) * c ^ 2
      Q.natDegree = D ∧ Q.coeff D = 1 ∧ Q.coeff (D - 1) = -T₁ ∧
        (2 ≤ D → 2 * Q.coeff (D - 2) = T₁ ^ 2 - T₂) ∧ (D = 1 → T₁ ^ 2 = T₂)
  | 0 => by
      dsimp only
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hdeg, h0, h1, h2, h1_base⟩
  | k + 1 => by
      obtain ⟨ih_deg, ih0, ih1, ih2, ih_base⟩ :=
        top_coeffs_mul_pow_step hd1 hdeg h0 h1 h2 h1_base c k
      set Q : ℂ[X] := P * (X - C c) ^ k
      set D : ℕ := d + k
      have hD1 : 1 ≤ D := by omega
      set T₁ : ℂ := S₁ + (k : ℂ) * c
      set T₂ : ℂ := S₂ + (k : ℂ) * c ^ 2
      have hQ_ne : Q ≠ 0 := by
        intro hQ0
        have := congrArg (fun R : ℂ[X] => R.coeff D) hQ0
        simp [ih0] at this
      have hQ_above : Q.coeff (D + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [ih_deg]; omega)
      have hmul : P * (X - C c) ^ (k + 1) = Q * (X - C c) := by
        dsimp [Q]
        rw [pow_succ, mul_assoc]
      have hD_succ : d + (k + 1) = D + 1 := by omega
      have hT₁_succ : S₁ + ((k + 1 : ℕ) : ℂ) * c = T₁ + c := by
        dsimp [T₁]; push_cast; ring
      have hT₂_succ : S₂ + ((k + 1 : ℕ) : ℂ) * c ^ 2 = T₂ + c ^ 2 := by
        dsimp [T₂]; push_cast; ring
      dsimp only
      rw [hmul, hD_succ, hT₁_succ, hT₂_succ]
      refine ⟨?_, ?_, ?_, ?_, fun h => by omega⟩
      · rw [natDegree_mul hQ_ne (X_sub_C_ne_zero c), ih_deg, natDegree_X_sub_C]
      · rw [coeff_mul_X_sub_C_succ, ih0, hQ_above, mul_zero, sub_zero]
      · rw [Nat.add_sub_cancel, show D = (D - 1) + 1 by omega, coeff_mul_X_sub_C_succ,
          show (D - 1) + 1 = D by omega, ih1, ih0]
        ring
      · intro _
        rw [show D + 1 - 2 = D - 1 by omega]
        by_cases hD_eq1 : D = 1
        · have hbase := ih_base hD_eq1
          rw [hD_eq1] at ih1 ⊢
          simp only [Nat.sub_self] at ih1 ⊢
          rw [coeff_mul_X_sub_C_zero, ih1, ← hbase]
          ring
        · have hD2 : 2 ≤ D := by omega
          rw [show D - 1 = (D - 2) + 1 by omega, coeff_mul_X_sub_C_succ,
            show (D - 2) + 1 = D - 1 by omega, ih1]
          linear_combination ih2 hD2

/-- Top three coefficients `(coeff N, coeff (N - 1), 2 * coeff (N - 2))` of a three-point monic
product `(X - C z₀) * (X - C z₁)^m₁ * (X - C z₂)^m₂` of degree `N = 1 + m₁ + m₂ ≥ 2`. -/
theorem top_coeffs_three_point_mul (z₀ z₁ z₂ : ℂ) (m₁ m₂ : ℕ) (hN2 : 2 ≤ 1 + m₁ + m₂) :
    let p : ℂ[X] := (X - C z₀) * (X - C z₁) ^ m₁ * (X - C z₂) ^ m₂
    let N : ℕ := 1 + m₁ + m₂
    let S₁ : ℂ := z₀ + (m₁ : ℂ) * z₁ + (m₂ : ℂ) * z₂
    let S₂ : ℂ := z₀ ^ 2 + (m₁ : ℂ) * z₁ ^ 2 + (m₂ : ℂ) * z₂ ^ 2
    p.coeff N = 1 ∧ p.coeff (N - 1) = -S₁ ∧ 2 * p.coeff (N - 2) = S₁ ^ 2 - S₂ := by
  have h0_deg : (X - C z₀).natDegree = 1 := natDegree_X_sub_C z₀
  have h0_c1 : (X - C z₀).coeff 1 = 1 := by
    rw [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero]
  have h0_c0 : (X - C z₀).coeff (1 - 1) = -z₀ := by
    simp
  obtain ⟨h1_deg, h1_c0, h1_c1, h1_c2, h1_base⟩ :=
    top_coeffs_mul_pow_step le_rfl h0_deg h0_c1 h0_c0 (fun h => by omega) (fun _ => rfl) z₁ m₁
  obtain ⟨_, h2_c0, h2_c1, h2_c2, _⟩ :=
    top_coeffs_mul_pow_step (by omega : 1 ≤ 1 + m₁) h1_deg h1_c0 h1_c1 h1_c2 h1_base z₂ m₂
  exact ⟨h2_c0, h2_c1, h2_c2 hN2⟩

/-- Explicit quadratic expansion of `higherDeriv (n - 2) F` when `2 ≤ n` and `F.natDegree ≤ n`. -/
theorem higherDeriv_sub_two_eq_quadratic {n : ℕ} (hn2 : 2 ≤ n) {F : ℂ[X]}
    (hF_deg : F.natDegree ≤ n) :
    higherDeriv (n - 2) F =
      C (((n.factorial : ℂ) / 2) * F.coeff n) * X ^ 2 +
        C (((n - 1).factorial : ℂ) * F.coeff (n - 1)) * X +
        C (((n - 2).factorial : ℂ) * F.coeff (n - 2)) := by
  ext k
  rw [coeff_higherDeriv (n - 2) F k]
  rcases k with _ | _ | _ | k
  · simp
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [show 1 + (n - 2) = n - 1 by omega]
    norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [show 2 + (n - 2) = n by omega]
    norm_num [Nat.factorial]
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have hgt : n < k + 3 + (n - 2) := by omega
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF_deg hgt)]
    norm_num

/-- Coefficient-matching factorization of a quadratic polynomial `C a₂ * X^2 + C a₁ * X + C a₀`
as `C c * ((X - C r₁) * (X - C r₂))`. -/
theorem quadratic_eq_C_mul_X_sub_C_mul_X_sub_C {a₂ a₁ a₀ c r₁ r₂ : ℂ}
    (h2 : a₂ = c) (h1 : a₁ = -c * (r₁ + r₂)) (h0 : a₀ = c * (r₁ * r₂)) :
    C a₂ * X ^ 2 + C a₁ * X + C a₀ = C c * ((X - C r₁) * (X - C r₂)) := by
  rw [h2, h1, h0]
  simp only [map_mul, map_add, map_neg]
  ring

/-! ## Exact polynomial SOS inequalities for the universal minimal-enclosing-radius theorem -/

private lemma norm_one_add_sq_eq (lam : ℂ) :
    ‖(1 : ℂ) + lam‖ ^ 2 = 1 + ‖lam‖ ^ 2 + 2 * lam.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq lam,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  ring

private lemma norm_linear_combo_sq (a b : ℝ) (lam : ℂ) :
    ‖(a : ℂ) * lam - (b : ℂ)‖ ^ 2 = a ^ 2 * ‖lam‖ ^ 2 + b ^ 2 - 2 * a * b * lam.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq lam,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_im, Complex.mul_im, add_zero]
  ring

private lemma codimTwo_small_u_strict {n : ℕ} (hn3 : 3 ≤ n) {lam : ℂ} (hlam : 1 ≤ ‖lam‖)
    (hu_lt : ‖(1 : ℂ) + lam‖ < ((n : ℝ) + 1) / (n : ℝ)) :
    ((n : ℝ) + 1) ^ 2 <
      (n : ℝ) *
        (‖(((n : ℝ) - 2 : ℝ) : ℂ) * lam - (n : ℂ)‖ *
          ‖(n : ℂ) * lam - (((n : ℝ) - 2 : ℝ) : ℂ)‖) := by
  have hnr3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu_sq_lt : ‖(1 : ℂ) + lam‖ ^ 2 < (((n : ℝ) + 1) / (n : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hu_lt (norm_nonneg _) (by decide : 2 ≠ 0)
  have hfrac_le : (((n : ℝ) + 1) / (n : ℝ)) ^ 2 < 2 := by
    rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    nlinarith
  have hr2 : 1 ≤ ‖lam‖ ^ 2 := by nlinarith
  have hre_neg : lam.re < 0 := by
    have h1 := norm_one_add_sq_eq lam
    linarith
  have hf1_sq : (n : ℝ) ^ 2 < ‖(((n : ℝ) - 2 : ℝ) : ℂ) * lam - (n : ℂ)‖ ^ 2 := by
    have h := norm_linear_combo_sq ((n : ℝ) - 2) (n : ℝ) lam
    rw [Complex.ofReal_natCast] at h
    rw [h]
    nlinarith
  have hf2_sq : (n : ℝ) ^ 2 < ‖(n : ℂ) * lam - (((n : ℝ) - 2 : ℝ) : ℂ)‖ ^ 2 := by
    have h := norm_linear_combo_sq (n : ℝ) ((n : ℝ) - 2) lam
    rw [Complex.ofReal_natCast] at h
    rw [h]
    nlinarith
  have hf1 : (n : ℝ) < ‖(((n : ℝ) - 2 : ℝ) : ℂ) * lam - (n : ℂ)‖ := by
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  have hf2 : (n : ℝ) < ‖(n : ℂ) * lam - (((n : ℝ) - 2 : ℝ) : ℂ)‖ := by
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  have hprod_gt :
      (n : ℝ) ^ 2 <
        ‖(((n : ℝ) - 2 : ℝ) : ℂ) * lam - (n : ℂ)‖ *
          ‖(n : ℂ) * lam - (((n : ℝ) - 2 : ℝ) : ℂ)‖ := by
    rw [sq]
    exact mul_lt_mul'' hf1 hf2 hnr_pos.le hnr_pos.le
  have hcube : ((n : ℝ) + 1) ^ 2 < (n : ℝ) ^ 3 := by
    set k : ℝ := (n : ℝ) - 3
    have hk0 : 0 ≤ k := by dsimp [k]; linarith
    have hid : (n : ℝ) ^ 3 - ((n : ℝ) + 1) ^ 2 = k ^ 3 + 8 * k ^ 2 + 19 * k + 11 := by
      dsimp [k]
      ring
    nlinarith [pow_nonneg hk0 3, sq_nonneg k]
  nlinarith

private lemma codimTwo_sos_branch_le_two {nr u r P : ℝ} (hnr3 : 3 ≤ nr) (hu_pos : 0 < u)
    (hu2 : u ≤ 2) (hr1 : 1 ≤ r) (hP_nn : 0 ≤ P)
    (hP_sq :
      P ^ 2 =
        ((nr - 2) ^ 2 * r ^ 2 + nr ^ 2 - nr * (nr - 2) * (u ^ 2 - 1 - r ^ 2)) *
          (nr ^ 2 * r ^ 2 + (nr - 2) ^ 2 - nr * (nr - 2) * (u ^ 2 - 1 - r ^ 2))) :
    2 * (nr + 1) * u - nr * u ^ 2 ≤ P ∧
      (P = 2 * (nr + 1) * u - nr * u ^ 2 → r ^ 2 = 1 ∧ u = 2) := by
  set RHS : ℝ := 2 * (nr + 1) * u - nr * u ^ 2
  set d : ℝ := r ^ 2 - 1
  have hd_nn : 0 ≤ d := by dsimp [d]; nlinarith
  have hdiff_id :
      P ^ 2 - RHS ^ 2 =
        4 * nr * (nr - 2) * (nr - 1) ^ 2 * d ^ 2 +
          4 * (nr - 1) ^ 2 * (4 * (nr - 1) ^ 2 - nr * (nr - 2) * u ^ 2) * d +
          (2 - u) * (nr * (nr - 3) * u + 2 * (nr - 1) ^ 2) *
            ((nr - 1) ^ 2 * (4 - u ^ 2) + (nr - 1) * u * (2 - u) + 4 * u) := by
    rw [hP_sq]
    dsimp [RHS, d]
    ring
  have h4u2 : 0 ≤ 4 - u ^ 2 := by nlinarith
  have hcoef_d1 : 0 < 4 * (nr - 1) ^ 2 - nr * (nr - 2) * u ^ 2 := by
    have hu2_le4 : u ^ 2 ≤ 4 := by nlinarith
    have hmul_le : nr * (nr - 2) * u ^ 2 ≤ nr * (nr - 2) * 4 :=
      mul_le_mul_of_nonneg_left hu2_le4 (by nlinarith)
    nlinarith
  have hfac2_pos : 0 < nr * (nr - 3) * u + 2 * (nr - 1) ^ 2 := by
    have : 0 ≤ nr * (nr - 3) * u := mul_nonneg (by nlinarith) hu_pos.le
    nlinarith
  have hfac3_pos : 0 < (nr - 1) ^ 2 * (4 - u ^ 2) + (nr - 1) * u * (2 - u) + 4 * u := by
    have t1 : 0 ≤ (nr - 1) ^ 2 * (4 - u ^ 2) := mul_nonneg (sq_nonneg _) h4u2
    have t2 : 0 ≤ (nr - 1) * u * (2 - u) :=
      mul_nonneg (mul_nonneg (by linarith) hu_pos.le) (by linarith)
    linarith
  have hterm1 : 0 ≤ 4 * nr * (nr - 2) * (nr - 1) ^ 2 * d ^ 2 := by
    have : 0 < 4 * nr * (nr - 2) * (nr - 1) ^ 2 := by nlinarith
    exact mul_nonneg this.le (sq_nonneg d)
  have hterm2 : 0 ≤ 4 * (nr - 1) ^ 2 * (4 * (nr - 1) ^ 2 - nr * (nr - 2) * u ^ 2) * d :=
    mul_nonneg (mul_nonneg (by positivity) hcoef_d1.le) hd_nn
  have hterm3 :
      0 ≤ (2 - u) * (nr * (nr - 3) * u + 2 * (nr - 1) ^ 2) *
          ((nr - 1) ^ 2 * (4 - u ^ 2) + (nr - 1) * u * (2 - u) + 4 * u) :=
    mul_nonneg (mul_nonneg (by linarith) hfac2_pos.le) hfac3_pos.le
  have hdiff_nn : 0 ≤ P ^ 2 - RHS ^ 2 := by linarith
  have hle : RHS ≤ P := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hP_nn (by decide : 2 ≠ 0)
    linarith
  refine ⟨hle, fun heq => ?_⟩
  have hdiff_zero : P ^ 2 - RHS ^ 2 = 0 := by rw [heq]; ring
  have hd_zero : d = 0 := by
    by_contra hd_ne
    have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd_ne)
    have ht2_pos :
        0 < 4 * (nr - 1) ^ 2 * (4 * (nr - 1) ^ 2 - nr * (nr - 2) * u ^ 2) * d :=
      mul_pos (mul_pos (by nlinarith) hcoef_d1) hd_pos
    linarith
  have hu_eq2 : u = 2 := by
    by_contra hu_ne2
    have h2u_pos : 0 < 2 - u := by
      have : u < 2 := lt_of_le_of_ne hu2 hu_ne2
      linarith
    have ht3_pos :
        0 < (2 - u) * (nr * (nr - 3) * u + 2 * (nr - 1) ^ 2) *
            ((nr - 1) ^ 2 * (4 - u ^ 2) + (nr - 1) * u * (2 - u) + 4 * u) :=
      mul_pos (mul_pos h2u_pos hfac2_pos) hfac3_pos
    linarith
  exact ⟨by dsimp [d] at hd_zero; linarith, hu_eq2⟩

private lemma codimTwo_sos_branch_gt_two {nr u r P : ℝ} (hnr3 : 3 ≤ nr) (hu2 : 2 < u)
    (hhigh : u ≤ 2 * (nr + 1) / nr) (hu_le_r1 : u ≤ r + 1) (hP_nn : 0 ≤ P)
    (hP_sq :
      P ^ 2 =
        ((nr - 2) ^ 2 * r ^ 2 + nr ^ 2 - nr * (nr - 2) * (u ^ 2 - 1 - r ^ 2)) *
          (nr ^ 2 * r ^ 2 + (nr - 2) ^ 2 - nr * (nr - 2) * (u ^ 2 - 1 - r ^ 2))) :
    2 * (nr + 1) * u - nr * u ^ 2 < P := by
  have hnr_pos : 0 < nr := by linarith
  set RHS : ℝ := 2 * (nr + 1) * u - nr * u ^ 2
  set h : ℝ := u - 2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_le : h ≤ 2 / nr := by
    have : u ≤ 2 + 2 / nr := by
      have hrew : 2 * (nr + 1) / nr = 2 + 2 / nr := by
        field_simp [hnr_pos.ne']
      linarith
    dsimp [h]
    linarith
  have hr_ge : 1 + h ≤ r := by dsimp [h]; linarith
  set e : ℝ := r ^ 2 - (1 + h) ^ 2
  have he_nn : 0 ≤ e := by dsimp [e]; nlinarith
  set k : ℝ := nr - 3
  have hk_nn : 0 ≤ k := by dsimp [k]; linarith
  have hdiff_B :
      P ^ 2 - RHS ^ 2 =
        4 * (k + 1) * (k + 2) ^ 2 * (k + 3) * e ^ 2 +
          4 * (k + 2) ^ 2 * (h ^ 2 * (k + 1) * (k + 3) + 4) * e +
          h * (2 * k + 8 - h * k * (k + 3)) *
            (8 - 2 * h * k - h ^ 2 * (k + 2) * (k + 3)) := by
    rw [hP_sq]
    have hu_h : u = 2 + h := by dsimp [h]; ring
    have hr2_e : r ^ 2 = (1 + h) ^ 2 + e := by dsimp [e]; ring
    have hnr_k : nr = k + 3 := by dsimp [k]; ring
    dsimp [RHS]
    rw [hu_h, hr2_e, hnr_k]
    ring
  have hkh_le : h * (k + 3) ≤ 2 := by
    have h1 : h * nr ≤ 2 := (le_div_iff₀ hnr_pos).mp hh_le
    have hnr_k : nr = k + 3 := by dsimp [k]; ring
    rwa [hnr_k] at h1
  have hf1_pos : 0 < 2 * k + 8 - h * k * (k + 3) := by
    have hmul := mul_le_mul_of_nonneg_left hkh_le hk_nn
    linarith
  have hf2_pos : 0 < 8 - 2 * h * k - h ^ 2 * (k + 2) * (k + 3) := by
    have hh_lt1 : h < 1 := by
      have : 2 / nr < 1 := (div_lt_one hnr_pos).mpr (by linarith)
      linarith
    have h1 : 2 * h * k * (k + 3) ≤ 4 * k := by nlinarith
    have h2 : h ^ 2 * (k + 2) * (k + 3) * (k + 3) ≤ 4 * (k + 2) := by
      have hsq : (h * (k + 3)) ^ 2 ≤ 4 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hsq (by linarith : 0 ≤ k + 2)
      linarith
    have hprod_lt :
        (2 * h * k + h ^ 2 * (k + 2) * (k + 3)) * (k + 3) < 8 * (k + 3) := by
      nlinarith
    have hlt8 : 2 * h * k + h ^ 2 * (k + 2) * (k + 3) < 8 :=
      lt_of_mul_lt_mul_right hprod_lt (by linarith : 0 ≤ k + 3)
    linarith
  have ht1_nn : 0 ≤ 4 * (k + 1) * (k + 2) ^ 2 * (k + 3) * e ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg e)
  have ht2_nn : 0 ≤ 4 * (k + 2) ^ 2 * (h ^ 2 * (k + 1) * (k + 3) + 4) * e :=
    mul_nonneg (by positivity) he_nn
  have ht3_pos :
      0 < h * (2 * k + 8 - h * k * (k + 3)) *
          (8 - 2 * h * k - h ^ 2 * (k + 2) * (k + 3)) :=
    mul_pos (mul_pos hh_pos hf1_pos) hf2_pos
  have hdiff_pos : 0 < P ^ 2 - RHS ^ 2 := by linarith
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ hP_nn hle 2
  linarith

private lemma codimTwo_large_u_sos {n : ℕ} (hn3 : 3 ≤ n) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    let u : ℝ := ‖(1 : ℂ) + lam‖
    let P : ℝ :=
      ‖(((n : ℝ) - 2 : ℝ) : ℂ) * lam - (n : ℂ)‖ *
        ‖(n : ℂ) * lam - (((n : ℝ) - 2 : ℝ) : ℂ)‖
    2 * ((n : ℝ) + 1) * u - (n : ℝ) * u ^ 2 ≤ P ∧
      (P = 2 * ((n : ℝ) + 1) * u - (n : ℝ) * u ^ 2 → lam = 1) := by
  intro u P
  have hnr3_0 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  set nr : ℝ := (n : ℝ)
  have hnr3 : 3 ≤ nr := hnr3_0
  have hnr_pos : 0 < nr := by linarith
  have hP_nn : 0 ≤ P := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  set r : ℝ := ‖lam‖
  have hr1 : 1 ≤ r := hlam
  have hu_nn : 0 ≤ u := norm_nonneg _
  have hu_le_r1 : u ≤ r + 1 := by
    calc
      u = ‖(1 : ℂ) + lam‖ := rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖lam‖ := norm_add_le 1 lam
      _ = r + 1 := by simp [r, add_comm]
  by_cases hhigh : 2 * (nr + 1) / nr < u
  · have hrhs_neg : 2 * (nr + 1) * u - nr * u ^ 2 < 0 := by
      have h1 : 2 * (nr + 1) < u * nr := (div_lt_iff₀ hnr_pos).mp hhigh
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hhigh.le
      nlinarith
    exact ⟨hrhs_neg.le.trans hP_nn, fun heq => False.elim (by linarith)⟩
  · push Not at hhigh
    by_cases hu0 : u = 0
    · refine ⟨by rw [hu0]; simp [hP_nn], fun heq => ?_⟩
      have hlam_m1 : lam = -1 := by
        have h0 : (1 : ℂ) + lam = 0 := norm_eq_zero.mp hu0
        linear_combination h0
      have hP_pos : 0 < P := by
        dsimp [P]
        rw [hlam_m1]
        have hsub1 : (((nr - 2 : ℝ) : ℂ) * (-1) - (n : ℂ)) = ((-2 * (nr - 1) : ℝ) : ℂ) := by
          dsimp [nr]; push_cast; ring
        have hsub2 : ((n : ℂ) * (-1) - ((nr - 2 : ℝ) : ℂ)) = ((-2 * (nr - 1) : ℝ) : ℂ) := by
          dsimp [nr]; push_cast; ring
        rw [hsub1, hsub2, Complex.norm_real, Real.norm_eq_abs]
        have hne : -2 * (nr - 1) ≠ 0 := by linarith
        exact mul_pos (abs_pos.mpr hne) (abs_pos.mpr hne)
      rw [hu0] at heq
      linarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have h2re : 2 * lam.re = u ^ 2 - 1 - r ^ 2 := by
        have h := norm_one_add_sq_eq lam
        change u ^ 2 = 1 + r ^ 2 + 2 * lam.re at h
        linarith
      have hP_sq :
          P ^ 2 =
            ((nr - 2) ^ 2 * r ^ 2 + nr ^ 2 - nr * (nr - 2) * (u ^ 2 - 1 - r ^ 2)) *
              (nr ^ 2 * r ^ 2 + (nr - 2) ^ 2 - nr * (nr - 2) * (u ^ 2 - 1 - r ^ 2)) := by
        dsimp [P]
        rw [mul_pow]
        have h1 := norm_linear_combo_sq (nr - 2) nr lam
        have h2 := norm_linear_combo_sq nr (nr - 2) lam
        have hnc : (nr : ℂ) = (n : ℂ) := Complex.ofReal_natCast n
        rw [hnc] at h1 h2
        have he1 : 2 * (nr - 2) * nr * lam.re = nr * (nr - 2) * (2 * lam.re) := by ring
        have he2 : 2 * nr * (nr - 2) * lam.re = nr * (nr - 2) * (2 * lam.re) := by ring
        rw [h1, h2, he1, he2, h2re]
      by_cases hu2 : u ≤ 2
      · obtain ⟨hle, hrig⟩ := codimTwo_sos_branch_le_two hnr3 hu_pos hu2 hr1 hP_nn hP_sq
        refine ⟨hle, fun heq => ?_⟩
        obtain ⟨hr2_eq1, hu_eq2⟩ := hrig heq
        have hre_eq1 : lam.re = 1 := by rw [hu_eq2, hr2_eq1] at h2re; linarith
        have him_sq : lam.re ^ 2 + lam.im ^ 2 = r ^ 2 := by
          dsimp [r]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        have him_eq0 : lam.im = 0 := by
          rw [hre_eq1, hr2_eq1] at him_sq
          nlinarith [sq_nonneg lam.im]
        apply Complex.ext
        · simp [hre_eq1]
        · simp [him_eq0]
      · push Not at hu2
        have hlt := codimTwo_sos_branch_gt_two hnr3 hu2 hhigh hu_le_r1 hP_nn hP_sq
        exact ⟨hlt.le, fun heq => False.elim (by linarith)⟩

/-! ## Universal minimal-enclosing-radius theorem (`n ≥ 3`) and equality rigidity -/

private lemma parallel_axis_sum_norm_sq {N : ℕ} (_hN : 1 ≤ N) (t : Fin N → ℂ)
    (hsum0 : ∑ j : Fin N, t j = 0) (c : ℂ) :
    ∑ j : Fin N, ‖t j - c‖ ^ 2 = (∑ j : Fin N, ‖t j‖ ^ 2) + (N : ℝ) * ‖c‖ ^ 2 := by
  have hpt : ∀ j : Fin N,
      ‖t j - c‖ ^ 2 = ‖t j‖ ^ 2 + ‖c‖ ^ 2 - 2 * (c.re * (t j).re + c.im * (t j).im) := by
    intro j
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq (t j),
      ← Complex.normSq_eq_norm_sq c]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  calc
    ∑ j : Fin N, ‖t j - c‖ ^ 2 =
        ∑ j : Fin N, (‖t j‖ ^ 2 + ‖c‖ ^ 2 - 2 * (c.re * (t j).re + c.im * (t j).im)) :=
      Finset.sum_congr rfl (fun j _ => hpt j)
    _ = (∑ j : Fin N, ‖t j‖ ^ 2) + (N : ℝ) * ‖c‖ ^ 2 -
          2 * (c.re * (∑ j : Fin N, (t j).re) + c.im * (∑ j : Fin N, (t j).im)) := by
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    _ = (∑ j : Fin N, ‖t j‖ ^ 2) + (N : ℝ) * ‖c‖ ^ 2 := by
      have hre0 : ∑ j : Fin N, (t j).re = 0 := by
        rw [← Complex.re_sum, hsum0, Complex.zero_re]
      have him0 : ∑ j : Fin N, (t j).im = 0 := by
        rw [← Complex.im_sum, hsum0, Complex.zero_im]
      rw [hre0, him0]
      ring

private lemma centered_second_moment_identity {n : ℕ} (hn3 : 3 ≤ n) (lam : ℂ)
    (w : Fin (n - 1) → ℂ)
    (hS₁ : ∑ j : Fin (n - 1), w j = ((n : ℂ) / 2) * (1 + lam))
    (hS₂ : (∑ j : Fin (n - 1), w j) ^ 2 - ∑ j : Fin (n - 1), (w j) ^ 2 =
      (n : ℂ) * ((n - 1 : ℕ) : ℂ) * lam) :
    let p_t : ℂ := ((n : ℂ) / (2 * ((n - 1 : ℕ) : ℂ))) * (1 + lam)
    (∑ j : Fin (n - 1), (p_t - w j) = 0) ∧
      (∑ j : Fin (n - 1), (p_t - w j) ^ 2 =
        ((n : ℂ) * ((((n : ℝ) - 2 : ℝ) : ℂ) * lam - (n : ℂ)) *
          ((n : ℂ) * lam - (((n : ℝ) - 2 : ℝ) : ℂ))) / (4 * ((n - 1 : ℕ) : ℂ))) := by
  intro p_t
  have hN_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_cast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hS₁]
    dsimp [p_t]
    field_simp [hN_ne]
    ring
  · have hsq_exp :
        ∑ j : Fin (n - 1), (p_t - w j) ^ 2 =
          ((n - 1 : ℕ) : ℂ) * p_t ^ 2 - 2 * p_t * (∑ j : Fin (n - 1), w j) +
            ∑ j : Fin (n - 1), (w j) ^ 2 := by
      have hpt : ∀ j : Fin (n - 1), (p_t - w j) ^ 2 = p_t ^ 2 - 2 * p_t * w j + (w j) ^ 2 :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hw2 :
        ∑ j : Fin (n - 1), (w j) ^ 2 =
          (((n : ℂ) / 2) * (1 + lam)) ^ 2 - (n : ℂ) * ((n - 1 : ℕ) : ℂ) * lam := by
      rw [hS₁] at hS₂
      linear_combination -hS₂
    rw [hsq_exp, hS₁, hw2]
    dsimp [p_t]
    push_cast
    field_simp [hN_ne]
    rw [hN_cast]
    ring

/-- **Generalized Theorem 1.4 (`n ≥ 3`)**: if `1 ≤ ‖lam‖` and `w : Fin (n - 1) → ℂ` satisfies
`∑ w_j = (n / 2)(1 + lam)` and `(∑ w_j)^2 - ∑ w_j^2 = n (n - 1) lam`, then any closed disk
`D(c_w, R)` containing `0` and all `w_j` has radius `R ≥ (n + 1) / (2 (n - 1))`. -/
theorem codimTwo_enclosing_radius_ge {n : ℕ} (hn3 : 3 ≤ n) {lam c_w : ℂ} {R : ℝ}
    (hlam : 1 ≤ ‖lam‖) (w : Fin (n - 1) → ℂ)
    (hS₁ : ∑ j : Fin (n - 1), w j = ((n : ℂ) / 2) * (1 + lam))
    (hS₂ : (∑ j : Fin (n - 1), w j) ^ 2 - ∑ j : Fin (n - 1), (w j) ^ 2 =
      (n : ℂ) * ((n - 1 : ℕ) : ℂ) * lam)
    (h0_ball : ‖c_w‖ ≤ R) (hw_ball : ∀ j : Fin (n - 1), ‖w j - c_w‖ ≤ R) :
    ((n : ℝ) + 1) / (2 * ((n : ℝ) - 1)) ≤ R := by
  have _hR_nn : 0 ≤ R := le_trans (norm_nonneg c_w) h0_ball
  obtain ⟨ht_sum0, ht_sq⟩ := centered_second_moment_identity hn3 lam w hS₁ hS₂
  let N : ℕ := n - 1
  have hN_pos : 1 ≤ N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_eq : (N : ℝ) = (n : ℝ) - 1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set p_t : ℂ := ((n : ℂ) / (2 * (N : ℂ))) * (1 + lam)
  set c_t : ℂ := p_t - c_w
  let t : Fin N → ℂ := fun j => p_t - w j
  change ∑ j : Fin N, t j = 0 at ht_sum0
  -- Parallel-axis bound: N * R^2 ≥ |S_2| + N * ‖c_t‖^2
  have hsum_le : ∑ j : Fin N, ‖t j - c_t‖ ^ 2 ≤ (N : ℝ) * R ^ 2 := by
    calc
      ∑ j : Fin N, ‖t j - c_t‖ ^ 2 ≤ ∑ _j : Fin N, R ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hrew : t j - c_t = c_w - w j := by dsimp [t, c_t]; ring
        rw [hrew, norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) (hw_ball j) 2
      _ = (N : ℝ) * R ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [parallel_axis_sum_norm_sq hN_pos t ht_sum0 c_t] at hsum_le
  have hnorm_sum_sq :
      ‖∑ j : Fin N, (t j) ^ 2‖ ≤ ∑ j : Fin N, ‖t j‖ ^ 2 := by
    calc
      ‖∑ j : Fin N, (t j) ^ 2‖ ≤ ∑ j : Fin N, ‖(t j) ^ 2‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, ‖t j‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        exact norm_pow (t j) 2
  set P : ℝ :=
    ‖(((n : ℝ) - 2 : ℝ) : ℂ) * lam - (n : ℂ)‖ *
      ‖(n : ℂ) * lam - (((n : ℝ) - 2 : ℝ) : ℂ)‖
  have hS₂_norm :
      ‖∑ j : Fin N, (t j) ^ 2‖ = ((n : ℝ) * P) / (4 * (N : ℝ)) := by
    change ‖∑ j : Fin (n - 1), (p_t - w j) ^ 2‖ = _
    rw [ht_sq, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
      norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    dsimp [P, N]
    ring
  set A : ℝ := ((n : ℝ) * P) / (4 * (N : ℝ) ^ 2)
  have hR2_ge : A + ‖c_t‖ ^ 2 ≤ R ^ 2 := by
    have h1 : ((n : ℝ) * P) / (4 * (N : ℝ)) + (N : ℝ) * ‖c_t‖ ^ 2 ≤ R ^ 2 * (N : ℝ) := by
      linarith
    have hdiv :
        (((n : ℝ) * P) / (4 * (N : ℝ)) + (N : ℝ) * ‖c_t‖ ^ 2) / (N : ℝ) ≤ R ^ 2 :=
      (div_le_iff₀ hN_real_pos).mpr h1
    have hrew :
        (((n : ℝ) * P) / (4 * (N : ℝ)) + (N : ℝ) * ‖c_t‖ ^ 2) / (N : ℝ) =
          A + ‖c_t‖ ^ 2 := by
      dsimp [A]
      field_simp [hN_real_pos.ne']
    rwa [hrew] at hdiv
  set R₀ : ℝ := ((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))
  have hR₀_eq : R₀ = ((n : ℝ) + 1) / (2 * (N : ℝ)) := by dsimp [R₀]; rw [← hN_eq]
  set u : ℝ := ‖(1 : ℂ) + lam‖
  have hpt_norm : ‖p_t‖ = ((n : ℝ) * u) / (2 * (N : ℝ)) := by
    dsimp [p_t, u]
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, Complex.norm_ofNat,
      Complex.norm_natCast]
    ring
  by_contra hlt
  push Not at hlt
  by_cases hu_small : u < ((n : ℝ) + 1) / (n : ℝ)
  · have hstrict := codimTwo_small_u_strict hn3 hlam hu_small
    change ((n : ℝ) + 1) ^ 2 < (n : ℝ) * P at hstrict
    have hA_gt : R₀ ^ 2 < A := by
      rw [hR₀_eq]
      dsimp [A]
      rw [div_pow, mul_pow]
      have hden_pos : (0 : ℝ) < 4 * (N : ℝ) ^ 2 := by positivity
      have hrew : (2 : ℝ) ^ 2 * (N : ℝ) ^ 2 = 4 * (N : ℝ) ^ 2 := by ring
      rw [hrew]
      exact (div_lt_div_iff_of_pos_right hden_pos).mpr hstrict
    nlinarith [sq_nonneg ‖c_t‖]
  · push Not at hu_small
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpt_ge_R₀ : R₀ ≤ ‖p_t‖ := by
      rw [hR₀_eq, hpt_norm]
      have h1 : (n : ℝ) + 1 ≤ (n : ℝ) * u := (div_le_iff₀' hnr_pos).mp hu_small
      exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mpr h1
    have hpt_gt_R : R < ‖p_t‖ := lt_of_lt_of_le hlt hpt_ge_R₀
    have hct_ge : ‖p_t‖ - R ≤ ‖c_t‖ := by
      have htri : ‖p_t‖ ≤ ‖p_t - c_t‖ + ‖c_t‖ := by
        calc
          ‖p_t‖ = ‖(p_t - c_t) + c_t‖ := by congr 1; ring
          _ ≤ ‖p_t - c_t‖ + ‖c_t‖ := norm_add_le _ _
      have hsub_cw : p_t - c_t = c_w := by dsimp [c_t]; ring
      rw [hsub_cw] at htri
      linarith
    have hct_sq : (‖p_t‖ - R) ^ 2 ≤ ‖c_t‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hct_ge 2
    have h2ptR : ‖p_t‖ ^ 2 + A ≤ 2 * ‖p_t‖ * R := by nlinarith
    have h2ptR_lt : 2 * ‖p_t‖ * R < 2 * ‖p_t‖ * R₀ :=
      mul_lt_mul_of_pos_left hlt (by linarith)
    obtain ⟨hsos, _⟩ := codimTwo_large_u_sos hn3 hlam
    change 2 * ((n : ℝ) + 1) * u - (n : ℝ) * u ^ 2 ≤ P at hsos
    have hcomb : 2 * ‖p_t‖ * R₀ ≤ ‖p_t‖ ^ 2 + A := by
      rw [hR₀_eq, hpt_norm]
      dsimp [A]
      have hden_pos : (0 : ℝ) < 4 * (N : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsos hnr_pos.le
      have hrew1 :
          2 * (((n : ℝ) * u) / (2 * (N : ℝ))) * (((n : ℝ) + 1) / (2 * (N : ℝ))) =
            ((n : ℝ) * (2 * ((n : ℝ) + 1) * u)) / (4 * (N : ℝ) ^ 2) := by
        field_simp [hN_real_pos.ne']
        ring
      have hrew2 :
          (((n : ℝ) * u) / (2 * (N : ℝ))) ^ 2 + ((n : ℝ) * P) / (4 * (N : ℝ) ^ 2) =
            ((n : ℝ) * ((n : ℝ) * u ^ 2 + P)) / (4 * (N : ℝ) ^ 2) := by
        field_simp [hN_real_pos.ne']
        ring
      rw [hrew1, hrew2]
      exact (div_le_div_iff_of_pos_right hden_pos).mpr (by linarith)
    linarith

private lemma codimTwo_rigidity_pointwise_coords {n : ℕ} (hn3 : 3 ≤ n) {c_w : ℂ}
    (w : Fin (n - 1) → ℂ)
    (ht_sq1 : ∑ j : Fin (n - 1), (((n : ℂ) / ((n - 1 : ℕ) : ℂ)) - w j) ^ 2 =
      -(((n : ℝ) / (((n - 1 : ℕ) : ℝ)) : ℝ) : ℂ))
    (hcw_val : c_w = ((((n : ℝ) + 1) / (2 * ((n : ℝ) - 1)) : ℝ) : ℂ))
    (hw_ball : ∀ j : Fin (n - 1), ‖w j - c_w‖ ≤ ((n : ℝ) + 1) / (2 * ((n : ℝ) - 1)))
    (hsum_eq :
      ∑ j : Fin (n - 1), ‖(((n : ℂ) / ((n - 1 : ℕ) : ℂ)) - w j) - (1 / 2 : ℂ)‖ ^ 2 =
        ((n - 1 : ℕ) : ℝ) * (((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))) ^ 2)
    (hnorm_eq :
      ∑ j : Fin (n - 1), ‖((n : ℂ) / ((n - 1 : ℕ) : ℂ)) - w j‖ ^ 2 =
        (n : ℝ) / ((n - 1 : ℕ) : ℝ)) :
    ∀ j : Fin (n - 1),
      (((n : ℂ) / ((n - 1 : ℕ) : ℂ)) - w j).re = 0 ∧
        (((n : ℂ) / ((n - 1 : ℕ) : ℂ)) - w j).im ^ 2 = (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
  let N : ℕ := n - 1
  let R₀ : ℝ := ((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))
  let p_t0 : ℂ := (n : ℂ) / ((n - 1 : ℕ) : ℂ)
  let t : Fin N → ℂ := fun j => p_t0 - w j
  have hN_eq : (N : ℝ) = (n : ℝ) - 1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hct_eq : p_t0 - c_w = (1 / 2 : ℂ) := by
    dsimp [p_t0, R₀] at hcw_val ⊢
    rw [hcw_val]
    have h1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hnc1 : (n : ℂ) - 1 ≠ 0 := by exact_mod_cast hnm1_ne
    rw [h1]
    push_cast
    field_simp [hnc1]
    ring
  have htj_ball : ∀ i : Fin N, ‖t i - (1 / 2 : ℂ)‖ ^ 2 ≤ R₀ ^ 2 := by
    intro i
    have hrew : t i - (1 / 2 : ℂ) = c_w - w i := by
      dsimp [t]
      rw [← hct_eq]
      ring
    rw [hrew, norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw_ball i) 2
  have hre_sum_sq : ∑ i : Fin N, (-(t i ^ 2).re) = ∑ i : Fin N, ‖t i‖ ^ 2 := by
    have hre := congrArg Complex.re ht_sq1
    rw [Complex.re_sum] at hre
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    change ∑ j : Fin N, ((t j) ^ 2).re = -((n : ℝ) / (N : ℝ)) at hre
    change ∑ j : Fin N, ‖t j‖ ^ 2 = (n : ℝ) / (N : ℝ) at hnorm_eq
    rw [Finset.sum_neg_distrib, hre, hnorm_eq, neg_neg]
  have hre_le_norm : ∀ i : Fin N, -(t i ^ 2).re ≤ ‖t i‖ ^ 2 := by
    intro i
    have hexp : (t i ^ 2).re = (t i).re ^ 2 - (t i).im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have hns : ‖t i‖ ^ 2 = (t i).re ^ 2 + (t i).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq_nn : 0 ≤ (t i).re ^ 2 := sq_nonneg (t i).re
    linarith
  intro j
  have htj_eq_R₀ : ‖t j - (1 / 2 : ℂ)‖ ^ 2 = R₀ ^ 2 := by
    by_contra hne
    have hlt : ‖t j - (1 / 2 : ℂ)‖ ^ 2 < R₀ ^ 2 := lt_of_le_of_ne (htj_ball j) hne
    have hsum_lt : ∑ i : Fin N, ‖t i - (1 / 2 : ℂ)‖ ^ 2 < ∑ _i : Fin N, R₀ ^ 2 :=
      Finset.sum_lt_sum (fun i _ => htj_ball i) ⟨j, Finset.mem_univ j, hlt⟩
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_lt
    change ∑ i : Fin N, ‖t i - (1 / 2 : ℂ)‖ ^ 2 = (N : ℝ) * R₀ ^ 2 at hsum_eq
    linarith
  have htj_re_sq_eq : -(t j ^ 2).re = ‖t j‖ ^ 2 := by
    by_contra hne
    have hlt : -(t j ^ 2).re < ‖t j‖ ^ 2 := lt_of_le_of_ne (hre_le_norm j) hne
    have hsum_lt : ∑ i : Fin N, (-(t i ^ 2).re) < ∑ i : Fin N, ‖t i‖ ^ 2 :=
      Finset.sum_lt_sum (fun i _ => hre_le_norm i) ⟨j, Finset.mem_univ j, hlt⟩
    linarith
  have htj_re0 : (t j).re = 0 := by
    have hexp : (t j ^ 2).re = (t j).re ^ 2 - (t j).im ^ 2 := by rw [sq, Complex.mul_re]; ring
    have hns : ‖t j‖ ^ 2 = (t j).re ^ 2 + (t j).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h0 : (t j).re ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp h0
  have htj_im_sq : (t j).im ^ 2 = (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
    have hexp : ‖t j - (1 / 2 : ℂ)‖ ^ 2 = ((t j).re - 1 / 2) ^ 2 + (t j).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      norm_num
      ring
    rw [htj_eq_R₀, htj_re0] at hexp
    dsimp [R₀] at hexp
    have hcalc : (((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))) ^ 2 - (0 - 1 / 2) ^ 2 =
        (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
      field_simp [hnm1_ne]
      ring
    linarith
  exact ⟨htj_re0, htj_im_sq⟩

/-- **Equality Rigidity in Generalized Theorem 1.4 (`n ≥ 3`)**:
when `R = (n + 1) / (2 (n - 1))`, we necessarily have `‖c_w‖ = R`, `lam = 1`, `c_w = (R : ℂ)`, and
for every `j : Fin (n - 1)`, `((n : ℂ) / (n - 1 : ℂ) - w j).re = 0` and
`((n : ℂ) / (n - 1 : ℂ) - w j).im ^ 2 = (n : ℝ) / ((n : ℝ) - 1) ^ 2`. -/
theorem codimTwo_enclosing_radius_eq_rigidity {n : ℕ} (hn3 : 3 ≤ n) {lam c_w : ℂ}
    (hlam : 1 ≤ ‖lam‖) (w : Fin (n - 1) → ℂ)
    (hS₁ : ∑ j : Fin (n - 1), w j = ((n : ℂ) / 2) * (1 + lam))
    (hS₂ : (∑ j : Fin (n - 1), w j) ^ 2 - ∑ j : Fin (n - 1), (w j) ^ 2 =
      (n : ℂ) * ((n - 1 : ℕ) : ℂ) * lam)
    (h0_ball : ‖c_w‖ ≤ ((n : ℝ) + 1) / (2 * ((n : ℝ) - 1)))
    (hw_ball : ∀ j : Fin (n - 1), ‖w j - c_w‖ ≤ ((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))) :
    let R₀ : ℝ := ((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))
    let p_t0 : ℂ := (n : ℂ) / ((n - 1 : ℕ) : ℂ)
    ‖c_w‖ = R₀ ∧ lam = 1 ∧ c_w = (R₀ : ℂ) ∧
      ∀ j : Fin (n - 1),
        (p_t0 - w j).re = 0 ∧ (p_t0 - w j).im ^ 2 = (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
  intro R₀ p_t0
  obtain ⟨ht_sum0, ht_sq⟩ := centered_second_moment_identity hn3 lam w hS₁ hS₂
  let N : ℕ := n - 1
  have hN_pos : 1 ≤ N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_eq : (N : ℝ) = (n : ℝ) - 1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by rw [← hN_eq]; exact hN_real_pos.ne'
  have hR₀_eq : R₀ = ((n : ℝ) + 1) / (2 * (N : ℝ)) := by dsimp [R₀]; rw [← hN_eq]
  have hR₀_pos : 0 < R₀ := by rw [hR₀_eq]; positivity
  set p_t : ℂ := ((n : ℂ) / (2 * (N : ℂ))) * (1 + lam)
  set c_t : ℂ := p_t - c_w
  let t : Fin N → ℂ := fun j => p_t - w j
  change ∑ j : Fin N, t j = 0 at ht_sum0
  have hsum_le : ∑ j : Fin N, ‖t j - c_t‖ ^ 2 ≤ (N : ℝ) * R₀ ^ 2 := by
    calc
      ∑ j : Fin N, ‖t j - c_t‖ ^ 2 ≤ ∑ _j : Fin N, R₀ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hrew : t j - c_t = c_w - w j := by dsimp [t, c_t]; ring
        rw [hrew, norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) (hw_ball j) 2
      _ = (N : ℝ) * R₀ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hpar := parallel_axis_sum_norm_sq hN_pos t ht_sum0 c_t
  set P : ℝ :=
    ‖(((n : ℝ) - 2 : ℝ) : ℂ) * lam - (n : ℂ)‖ *
      ‖(n : ℂ) * lam - (((n : ℝ) - 2 : ℝ) : ℂ)‖
  have hS₂_norm :
      ‖∑ j : Fin N, (t j) ^ 2‖ = ((n : ℝ) * P) / (4 * (N : ℝ)) := by
    change ‖∑ j : Fin (n - 1), (p_t - w j) ^ 2‖ = _
    rw [ht_sq, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
      norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    dsimp [P, N]
    ring
  have hnorm_sum_sq :
      ‖∑ j : Fin N, (t j) ^ 2‖ ≤ ∑ j : Fin N, ‖t j‖ ^ 2 := by
    calc
      ‖∑ j : Fin N, (t j) ^ 2‖ ≤ ∑ j : Fin N, ‖(t j) ^ 2‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, ‖t j‖ ^ 2 :=
        Finset.sum_congr rfl (fun j _ => norm_pow (t j) 2)
  set A : ℝ := ((n : ℝ) * P) / (4 * (N : ℝ) ^ 2)
  have hR2_ge : A + ‖c_t‖ ^ 2 ≤ R₀ ^ 2 := by
    have h1 : ((n : ℝ) * P) / (4 * (N : ℝ)) + (N : ℝ) * ‖c_t‖ ^ 2 ≤ R₀ ^ 2 * (N : ℝ) := by
      linarith
    have hdiv :
        (((n : ℝ) * P) / (4 * (N : ℝ)) + (N : ℝ) * ‖c_t‖ ^ 2) / (N : ℝ) ≤ R₀ ^ 2 :=
      (div_le_iff₀ hN_real_pos).mpr h1
    have hrew :
        (((n : ℝ) * P) / (4 * (N : ℝ)) + (N : ℝ) * ‖c_t‖ ^ 2) / (N : ℝ) =
          A + ‖c_t‖ ^ 2 := by
      dsimp [A]
      field_simp [hN_real_pos.ne']
    rwa [hrew] at hdiv
  set u : ℝ := ‖(1 : ℂ) + lam‖
  have hpt_norm : ‖p_t‖ = ((n : ℝ) * u) / (2 * (N : ℝ)) := by
    dsimp [p_t, u]
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, Complex.norm_ofNat,
      Complex.norm_natCast]
    ring
  have hu_ge : ((n : ℝ) + 1) / (n : ℝ) ≤ u := by
    by_contra hu_small
    push Not at hu_small
    have hstrict := codimTwo_small_u_strict hn3 hlam hu_small
    change ((n : ℝ) + 1) ^ 2 < (n : ℝ) * P at hstrict
    have hA_gt : R₀ ^ 2 < A := by
      rw [hR₀_eq]
      dsimp [A]
      rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 * (N : ℝ) ^ 2 = 4 * (N : ℝ) ^ 2 by ring]
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr hstrict
    nlinarith [sq_nonneg ‖c_t‖]
  have hpt_ge_R₀ : R₀ ≤ ‖p_t‖ := by
    rw [hR₀_eq, hpt_norm]
    have h1 : (n : ℝ) + 1 ≤ (n : ℝ) * u := (div_le_iff₀' hnr_pos).mp hu_ge
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr h1
  have htri_cw : ‖p_t‖ ≤ ‖c_w‖ + ‖c_t‖ := by
    calc
      ‖p_t‖ = ‖c_w + c_t‖ := by dsimp [c_t]; congr 1; ring
      _ ≤ ‖c_w‖ + ‖c_t‖ := norm_add_le _ _
  have hct_ge_cw : ‖p_t‖ - ‖c_w‖ ≤ ‖c_t‖ := by linarith
  have hpt_sub_cw_nn : 0 ≤ ‖p_t‖ - ‖c_w‖ := by linarith
  obtain ⟨hsos, hsos_eq⟩ := codimTwo_large_u_sos hn3 hlam
  change 2 * ((n : ℝ) + 1) * u - (n : ℝ) * u ^ 2 ≤ P at hsos
  have hcomb : 2 * ‖p_t‖ * R₀ ≤ ‖p_t‖ ^ 2 + A := by
    rw [hR₀_eq, hpt_norm]
    dsimp [A]
    have hden_pos : (0 : ℝ) < 4 * (N : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsos hnr_pos.le
    have hrew1 :
        2 * (((n : ℝ) * u) / (2 * (N : ℝ))) * (((n : ℝ) + 1) / (2 * (N : ℝ))) =
          ((n : ℝ) * (2 * ((n : ℝ) + 1) * u)) / (4 * (N : ℝ) ^ 2) := by
      field_simp [hN_real_pos.ne']
      ring
    have hrew2 :
        (((n : ℝ) * u) / (2 * (N : ℝ))) ^ 2 + ((n : ℝ) * P) / (4 * (N : ℝ) ^ 2) =
          ((n : ℝ) * ((n : ℝ) * u ^ 2 + P)) / (4 * (N : ℝ) ^ 2) := by
      field_simp [hN_real_pos.ne']
      ring
    rw [hrew1, hrew2]
    exact (div_le_div_iff_of_pos_right hden_pos).mpr (by linarith)
  -- First force ‖c_w‖ = R₀
  have hpt_pos : 0 < ‖p_t‖ := lt_of_lt_of_le hR₀_pos hpt_ge_R₀
  have hcw_eq : ‖c_w‖ = R₀ := by
    by_contra hne
    have hcw_lt : ‖c_w‖ < R₀ := lt_of_le_of_ne h0_ball hne
    have hsq_strict : (‖p_t‖ - R₀) ^ 2 < (‖p_t‖ - ‖c_w‖) ^ 2 := by
      nlinarith
    have hct_sq_gt : (‖p_t‖ - R₀) ^ 2 < ‖c_t‖ ^ 2 :=
      lt_of_lt_of_le hsq_strict (pow_le_pow_left₀ hpt_sub_cw_nn hct_ge_cw 2)
    nlinarith
  -- Next force P = 2 * (n + 1) * u - n * u^2, hence lam = 1
  have hct_sq_ge : (‖p_t‖ - R₀) ^ 2 ≤ ‖c_t‖ ^ 2 := by
    rw [← hcw_eq]
    exact pow_le_pow_left₀ hpt_sub_cw_nn hct_ge_cw 2
  have hcomb_eq : 2 * ‖p_t‖ * R₀ = ‖p_t‖ ^ 2 + A := by nlinarith
  have hP_eq : P = 2 * ((n : ℝ) + 1) * u - (n : ℝ) * u ^ 2 := by
    rw [hR₀_eq, hpt_norm] at hcomb_eq
    dsimp [A] at hcomb_eq
    have hN2_ne : 4 * (N : ℝ) ^ 2 ≠ 0 := by positivity
    have h1 :
        (n : ℝ) * (2 * ((n : ℝ) + 1) * u) = (n : ℝ) * ((n : ℝ) * u ^ 2 + P) := by
      have hrew1 :
          2 * (((n : ℝ) * u) / (2 * (N : ℝ))) * (((n : ℝ) + 1) / (2 * (N : ℝ))) =
            ((n : ℝ) * (2 * ((n : ℝ) + 1) * u)) / (4 * (N : ℝ) ^ 2) := by
        field_simp [hN_real_pos.ne']
        ring
      have hrew2 :
          (((n : ℝ) * u) / (2 * (N : ℝ))) ^ 2 + ((n : ℝ) * P) / (4 * (N : ℝ) ^ 2) =
            ((n : ℝ) * ((n : ℝ) * u ^ 2 + P)) / (4 * (N : ℝ) ^ 2) := by
        field_simp [hN_real_pos.ne']
        ring
      rw [hrew1, hrew2, div_eq_div_iff hN2_ne hN2_ne] at hcomb_eq
      exact mul_right_cancel₀ hN2_ne hcomb_eq
    have h2 : 2 * ((n : ℝ) + 1) * u = (n : ℝ) * u ^ 2 + P :=
      mul_left_cancel₀ hnr_pos.ne' h1
    linarith
  have hlam1 : lam = 1 := hsos_eq hP_eq
  -- Now substitute lam = 1: p_t = n / N > 0, A = n / N^2, R₀ = (n + 1) / (2 N), ‖c_t‖ = 1 / 2
  have hpt_eq0 : p_t = p_t0 := by
    dsimp [p_t, p_t0, N]
    rw [hlam1]
    have hNc : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNc]
    ring
  have hpt_real : p_t = (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    rw [hpt_eq0]
    dsimp [p_t0, N]
    push_cast
    rfl
  have hA_val : A = (n : ℝ) / (N : ℝ) ^ 2 := by
    dsimp [A, P]
    rw [hlam1]
    have h1 : (((n : ℝ) - 2 : ℝ) : ℂ) * 1 - (n : ℂ) = (-2 : ℂ) := by push_cast; ring
    have h2 : (n : ℂ) * 1 - (((n : ℝ) - 2 : ℝ) : ℂ) = (2 : ℂ) := by push_cast; ring
    rw [h1, h2]
    norm_num
    field_simp [hN_real_pos.ne']
  have hR₀2_sub_A : R₀ ^ 2 - A = (1 / 2 : ℝ) ^ 2 := by
    rw [hR₀_eq, hA_val, hN_eq]
    field_simp [hnm1_ne]
    ring
  have hpt_norm_val : ‖p_t‖ = (n : ℝ) / (N : ℝ) := by
    rw [hpt_real, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpt_sub_R₀ : ‖p_t‖ - R₀ = 1 / 2 := by
    rw [hpt_norm_val, hR₀_eq, hN_eq]
    field_simp [hnm1_ne]
    ring
  have hct_norm_half : ‖c_t‖ = 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ ‖c_t‖ ^ 2 := by linarith [hct_sq_ge, hpt_sub_R₀]
    have h2 : ‖c_t‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [hR2_ge, hR₀2_sub_A]
    have h3 : ‖c_t‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := le_antisymm h2 h1
    exact (sq_eq_sq₀ (norm_nonneg c_t) (by norm_num)).mp h3
  -- Collinearity c_w + c_t = p_t = n / N > 0 with ‖c_w‖ = R₀ and ‖c_t‖ = 1/2 and R₀ + 1/2 = n / N forces c_w = R₀!
  have hcw_val : c_w = (R₀ : ℂ) := by
    have hsum_c : c_w + c_t = (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      have : c_w + c_t = p_t := by dsimp [c_t]; ring
      rw [this, hpt_real]
    have hre_sum : c_w.re + c_t.re = (n : ℝ) / (N : ℝ) := by
      simpa using congrArg Complex.re hsum_c
    have hcw_re_le : c_w.re ≤ R₀ := (Complex.re_le_norm c_w).trans_eq hcw_eq
    have hct_re_le : c_t.re ≤ 1 / 2 := (Complex.re_le_norm c_t).trans_eq hct_norm_half
    have hR₀_add_half : R₀ + 1 / 2 = (n : ℝ) / (N : ℝ) := by linarith [hpt_sub_R₀, hpt_norm_val]
    have hcw_re : c_w.re = R₀ := by linarith
    have hcw_sq : c_w.re ^ 2 + c_w.im ^ 2 = R₀ ^ 2 := by
      rw [← hcw_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hcw_im : c_w.im = 0 := by
      rw [hcw_re] at hcw_sq
      have h0 : c_w.im ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp h0
    apply Complex.ext
    · exact hcw_re.trans (Complex.ofReal_re R₀).symm
    · exact hcw_im.trans (Complex.ofReal_im R₀).symm
  have hct_val : c_t = (1 / 2 : ℂ) := by
    dsimp [c_t]
    rw [hpt_real, hcw_val]
    have hsub : (n : ℝ) / (N : ℝ) - R₀ = 1 / 2 := by linarith [hpt_sub_R₀, hpt_norm_val]
    rw [← Complex.ofReal_sub, hsub]
    push_cast
    rfl
  have hS₂_val : ‖∑ j : Fin N, (t j) ^ 2‖ = (n : ℝ) / (N : ℝ) := by
    rw [hS₂_norm]
    have hP4 : P = 4 := by
      dsimp [P]
      rw [hlam1]
      have ha1 : (((n : ℝ) - 2 : ℝ) : ℂ) * 1 - (n : ℂ) = (-2 : ℂ) := by push_cast; ring
      have ha2 : (n : ℂ) * 1 - (((n : ℝ) - 2 : ℝ) : ℂ) = (2 : ℂ) := by push_cast; ring
      rw [ha1, ha2]
      norm_num
    rw [hP4]
    field_simp [hN_real_pos.ne']
  have hpar_rhs : (n : ℝ) / (N : ℝ) + (N : ℝ) * ‖c_t‖ ^ 2 = (N : ℝ) * R₀ ^ 2 := by
    rw [hct_norm_half, hR₀_eq, hN_eq]
    field_simp [hnm1_ne]
    ring
  have hsum_eq :
      ∑ j : Fin (n - 1), ‖(p_t0 - w j) - (1 / 2 : ℂ)‖ ^ 2 = (N : ℝ) * R₀ ^ 2 := by
    have h1 : ∑ j : Fin N, ‖t j - c_t‖ ^ 2 = (N : ℝ) * R₀ ^ 2 := by linarith
    dsimp [t] at h1
    rwa [hpt_eq0, hct_val] at h1
  have hnorm_eq : ∑ j : Fin (n - 1), ‖p_t0 - w j‖ ^ 2 = (n : ℝ) / (N : ℝ) := by
    have h1 : ∑ j : Fin N, ‖t j‖ ^ 2 = (n : ℝ) / (N : ℝ) := by linarith
    dsimp [t] at h1
    rwa [hpt_eq0] at h1
  have ht_sq1 : ∑ j : Fin (n - 1), (p_t0 - w j) ^ 2 = -(((n : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    rw [← hpt_eq0]
    rw [ht_sq, hlam1]
    dsimp [N]
    have hNc : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hNc]
    ring
  exact ⟨hcw_eq, hlam1, hcw_val,
    codimTwo_rigidity_pointwise_coords hn3 w ht_sq1 hcw_val hw_ball hsum_eq hnorm_eq⟩

/-! ## Universal codimension-2 upper bound and odd-degree classification -/

/-- Auxiliary reduction from any degree-`n` polynomial `p` (`n ≥ 3`) and root `a` with
`minHigherDerivDist (n - 2) p a > 0` to the centered configuration `(lam, w)` of Theorem 1.4. -/
private lemma codimTwo_rescale_to_monic {n : ℕ} (hn3 : 3 ≤ n) {p : ℂ[X]} {a ζ₁ : ℂ}
    (hp : IsUnitDiskPoly n p) (ha : p.IsRoot a)
    (hζ₁_root : (higherDeriv (n - 2) p).IsRoot ζ₁)
    (hζ₁_min : ‖a - ζ₁‖ = minHigherDerivDist (n - 2) p a)
    (hdist_pos : 0 < ‖a - ζ₁‖) :
    ∃ (lam : ℂ) (w : Fin (n - 1) → ℂ),
      1 ≤ ‖lam‖ ∧
      p = C p.leadingCoeff * ((X - C a) * ∏ j : Fin (n - 1), (X - C (a + (ζ₁ - a) * w j))) ∧
      (higherDeriv (n - 2) p).IsRoot (a + (ζ₁ - a) * lam) ∧
      (∑ j : Fin (n - 1), w j = ((n : ℂ) / 2) * (1 + lam)) ∧
      ((∑ j : Fin (n - 1), w j) ^ 2 - ∑ j : Fin (n - 1), (w j) ^ 2 =
        (n : ℂ) * ((n - 1 : ℕ) : ℂ) * lam) ∧
      ‖-a / (ζ₁ - a)‖ = ‖a‖ / ‖a - ζ₁‖ ∧
      (∀ j : Fin (n - 1), ‖w j - (-a / (ζ₁ - a))‖ ≤ 1 / ‖a - ζ₁‖) := by
  set u : ℂ := ζ₁ - a
  have hu_norm : ‖u‖ = ‖a - ζ₁‖ := norm_sub_rev ζ₁ a
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.1
  -- Factor p = (X - C a) * q
  obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr ha
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hp.1)
  have hq_deg : q.natDegree = n - 1 := by
    have hd := hp.2.1
    rw [hpq, natDegree_mul (X_sub_C_ne_zero a) hq_ne, natDegree_X_sub_C] at hd
    omega
  have hq_lc : q.leadingCoeff = p.leadingCoeff := by
    have hl := leadingCoeff_mul (X - C a) q
    rw [← hpq, (monic_X_sub_C a).leadingCoeff, one_mul] at hl
    exact hl.symm
  obtain ⟨z, hq_fac⟩ := exists_fin_roots_of_natDegree (n - 1) hq_ne hq_deg
  let w : Fin (n - 1) → ℂ := fun j => (z j - a) / u
  have hz_eq : ∀ j : Fin (n - 1), z j = a + u * w j := by
    intro j
    dsimp [w]
    field_simp [hu_ne]
    ring
  have hp_fac :
      p = C p.leadingCoeff * ((X - C a) * ∏ j : Fin (n - 1), (X - C (a + u * w j))) := by
    conv_lhs => rw [hpq, hq_fac, hq_lc]
    have hprod_congr :
        (∏ j : Fin (n - 1), (X - C (z j))) = ∏ j : Fin (n - 1), (X - C (a + u * w j)) :=
      Finset.prod_congr rfl (fun j _ => by rw [hz_eq j])
    rw [hprod_congr]
    ring
  -- Build F(X) = X * ∏ j : Fin (n - 1), (X - C (w j))
  set F : ℂ[X] := X * ∏ j : Fin (n - 1), (X - C (w j))
  have hF_mon : F.Monic :=
    monic_X.mul (monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _))
  have hF_deg : F.natDegree = n := by
    dsimp [F]
    rw [natDegree_mul X_ne_zero
      (monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)).ne_zero,
      natDegree_X, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp
    omega
  -- Relate p.comp (C u * X + C a) to F
  have hp_comp :
      p.comp (C u * X + C a) = C (p.leadingCoeff * u ^ n) * F := by
    conv_lhs => rw [hp_fac]
    rw [mul_comp, C_comp, mul_comp, sub_comp, X_comp, C_comp, prod_comp]
    have hlin0 : C u * X + C a - C a = C u * X := by ring
    have hprod_u :
        (∏ j : Fin (n - 1), (X - C (a + u * w j)).comp (C u * X + C a)) =
          C (u ^ (n - 1)) * ∏ j : Fin (n - 1), (X - C (w j)) := by
      have hterm : ∀ j : Fin (n - 1),
          (X - C (a + u * w j)).comp (C u * X + C a) = C u * (X - C (w j)) := by
        intro j
        rw [sub_comp, X_comp, C_comp, map_add, map_mul]
        ring
      rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin, ← C_pow]
    rw [hlin0, hprod_u]
    dsimp [F]
    have hpow : u * u ^ (n - 1) = u ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ, mul_comm]
    calc
      C p.leadingCoeff * (C u * X * (C (u ^ (n - 1)) * ∏ j : Fin (n - 1), (X - C (w j))))
          = (C p.leadingCoeff * (C u * C (u ^ (n - 1)))) *
              (X * ∏ j : Fin (n - 1), (X - C (w j))) := by ring
      _ = C (p.leadingCoeff * u ^ n) * (X * ∏ j : Fin (n - 1), (X - C (w j))) := by
          rw [← C_mul, ← C_mul, hpow]
  -- Relate higherDeriv (n - 2) F to higherDeriv (n - 2) p
  have hF_deriv_root_iff :
      ∀ ξ : ℂ, (higherDeriv (n - 2) F).IsRoot ξ ↔ (higherDeriv (n - 2) p).IsRoot (a + u * ξ) := by
    intro ξ
    have hcomp := higherDeriv_comp_C_mul_X_add_C (n - 2) u a p
    rw [hp_comp, higherDeriv_C_mul] at hcomp
    have hev := congrArg (fun Q : ℂ[X] => Q.eval ξ) hcomp
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X] at hev
    have hc1 : p.leadingCoeff * u ^ n ≠ 0 := mul_ne_zero hlc_ne (pow_ne_zero n hu_ne)
    have hc2 : u ^ (n - 2) ≠ 0 := pow_ne_zero (n - 2) hu_ne
    rw [IsRoot.def, IsRoot.def, show a + u * ξ = u * ξ + a by ring]
    constructor
    · intro h0
      rw [h0, mul_zero] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left hc2
    · intro h0
      rw [h0, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left hc1
  have hF_root1 : (higherDeriv (n - 2) F).IsRoot 1 := by
    rw [hF_deriv_root_iff]
    have : a + u * 1 = ζ₁ := by dsimp [u]; ring
    rwa [this]
  -- Top three coefficients of F from top_coeffs_prod_X_sub_C on P_w := ∏ j, (X - C (w j))
  set P_w : ℂ[X] := ∏ j : Fin (n - 1), (X - C (w j))
  obtain ⟨hPw0, hPw1, hPw2⟩ := top_coeffs_prod_X_sub_C (n - 1) w
  have hFc_n : F.coeff n = 1 := by rw [← hF_deg]; exact hF_mon.leadingCoeff
  have hFc_nm1 : F.coeff (n - 1) = -∑ j : Fin (n - 1), w j := by
    dsimp [F]
    conv_lhs => rw [mul_comm X P_w, show n - 1 = (n - 2) + 1 by omega, coeff_mul_X]
    simpa [show n - 1 - 1 = n - 2 by omega] using hPw1 (by omega)
  have hFc_nm2 :
      2 * F.coeff (n - 2) =
        (∑ j : Fin (n - 1), w j) ^ 2 - ∑ j : Fin (n - 1), (w j) ^ 2 := by
    dsimp [F]
    conv_lhs => rw [mul_comm X P_w, show n - 2 = (n - 3) + 1 by omega, coeff_mul_X]
    simpa [show n - 1 - 2 = n - 3 by omega] using hPw2 (by omega)
  -- Express higherDeriv (n - 2) F as (n! / 2) * (X - 1) * (X - C lam)
  have hquad := higherDeriv_sub_two_eq_quadratic (by omega : 2 ≤ n) (le_of_eq hF_deg)
  rw [hFc_n, mul_one] at hquad
  set S₁ : ℂ := ∑ j : Fin (n - 1), w j
  set E₂ : ℂ := F.coeff (n - 2)
  -- Define lam from S₁ = (n / 2) * (1 + lam), i.e., lam = (2 / n) * S₁ - 1
  have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  set lam : ℂ := (2 / (n : ℂ)) * S₁ - 1
  have hS₁_eq : S₁ = ((n : ℂ) / 2) * (1 + lam) := by
    dsimp [lam]
    field_simp [hnc_ne]
    ring
  have hfac_n : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  have hfac_nm1 :
      ((n - 1).factorial : ℂ) = ((n - 1 : ℕ) : ℂ) * ((n - 2).factorial : ℂ) := by
    have hsub : n - 1 - 1 = n - 2 := by omega
    have h1 := Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)
    rw [hsub] at h1
    exact_mod_cast h1.symm
  have hnm2f_ne : ((n - 2).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  -- Use hF_root1 : (higherDeriv (n - 2) F).eval 1 = 0 to solve for E₂!
  have hE₂_eq : 2 * E₂ = (n : ℂ) * ((n - 1 : ℕ) : ℂ) * lam := by
    have hev1 : (higherDeriv (n - 2) F).eval 1 = 0 := hF_root1.eq_zero
    rw [hquad, hFc_nm1] at hev1
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at hev1
    change ((n.factorial : ℂ) / 2) + ((n - 1).factorial : ℂ) * (-S₁) +
        ((n - 2).factorial : ℂ) * E₂ = 0 at hev1
    rw [hfac_n, hfac_nm1, hS₁_eq] at hev1
    apply mul_left_cancel₀ hnm2f_ne
    linear_combination 2 * hev1
  have hF_deriv_fac :
      higherDeriv (n - 2) F =
        C ((n.factorial : ℂ) / 2) * ((X - 1) * (X - C lam)) := by
    rw [hquad, hFc_nm1, show (X - 1 : ℂ[X]) = X - C 1 by simp]
    have hE₂_val : E₂ = ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * lam) / 2 := by
      linear_combination (1 / 2 : ℂ) * hE₂_eq
    apply quadratic_eq_C_mul_X_sub_C_mul_X_sub_C rfl
    · rw [hfac_n, hS₁_eq]; ring
    · rw [hfac_n, hfac_nm1, hE₂_val]; ring
  have hF_root_lam : (higherDeriv (n - 2) F).IsRoot lam := by
    rw [hF_deriv_fac, IsRoot.def]
    simp
  have hp_root_lam : (higherDeriv (n - 2) p).IsRoot (a + u * lam) :=
    (hF_deriv_root_iff lam).mp hF_root_lam
  have hlam_ge1 : 1 ≤ ‖lam‖ := by
    have hmin := minHigherDerivDist_le_of_isRoot (a := a) hp_root_lam
    rw [← hζ₁_min] at hmin
    have hdiff : a - (a + u * lam) = -u * lam := by ring
    rw [hdiff, norm_mul, norm_neg, hu_norm] at hmin
    exact le_of_mul_le_mul_left (by simpa using hmin) hdist_pos
  have hS₂_eq :
      (∑ j : Fin (n - 1), w j) ^ 2 - ∑ j : Fin (n - 1), (w j) ^ 2 =
        (n : ℂ) * ((n - 1 : ℕ) : ℂ) * lam := by
    rw [← hFc_nm2]
    exact hE₂_eq
  refine ⟨lam, w, hlam_ge1, hp_fac, hp_root_lam, hS₁_eq, hS₂_eq, ?_, ?_⟩
  · rw [norm_div, norm_neg, hu_norm]
  · intro j
    have hsub : w j - (-a / u) = z j / u := by
      dsimp [w]
      field_simp [hu_ne]
      ring
    have hz_root : p.IsRoot (z j) := by
      rw [hpq, IsRoot.def, eval_mul]
      have hqz : q.IsRoot (z j) := by
        conv_lhs => rw [hq_fac]
        rw [isRoot_C_mul_prod_X_sub_C_iff (hq_lc ▸ hlc_ne)]
        exact ⟨j, rfl⟩
      rw [hqz.eq_zero, mul_zero]
    rw [hsub, norm_div, hu_norm]
    exact div_le_div_of_nonneg_right (hp.2.2 (z j) hz_root) hdist_pos.le

/-- **Pointwise Codimension-2 Upper Bound (`n ≥ 3`)**: for every degree-`n` unit-disk polynomial `p`
and every root `a` of `p`, `minHigherDerivDist (n - 2) p a ≤ 2 * (n - 1) / (n + 1)`. -/
theorem codimTwo_minHigherDerivDist_le {n : ℕ} (hn3 : 3 ≤ n) {p : ℂ[X]} {a : ℂ}
    (hp : IsUnitDiskPoly n p) (ha : p.IsRoot a) :
    minHigherDerivDist (n - 2) p a ≤ 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
  have hs_lt : n - 2 < p.natDegree := by rw [hp.2.1]; omega
  obtain ⟨ζ₁, hζ₁_root, hζ₁_min⟩ := exists_isRoot_dist_eq_minHigherDerivDist a hs_lt
  rw [← hζ₁_min]
  have hnr3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  by_cases h0 : ‖a - ζ₁‖ = 0
  · rw [h0]
    exact div_nonneg (by linarith) (by linarith)
  · have hpos : 0 < ‖a - ζ₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨lam, w, hlam, _, _, hS₁, hS₂, hcw_norm, hw_ball⟩ :=
      codimTwo_rescale_to_monic hn3 hp ha hζ₁_root hζ₁_min hpos
    have ha_le1 : ‖a‖ ≤ 1 := hp.2.2 a ha
    have h0_ball : ‖-a / (ζ₁ - a)‖ ≤ 1 / ‖a - ζ₁‖ := by
      rw [hcw_norm]
      exact div_le_div_of_nonneg_right ha_le1 hpos.le
    have hR_ge :=
      codimTwo_enclosing_radius_ge hn3 hlam w hS₁ hS₂ h0_ball hw_ball
    have hR₀_pos : (0 : ℝ) < ((n : ℝ) + 1) / (2 * ((n : ℝ) - 1)) := by
      apply div_pos <;> linarith
    have hmul := (le_div_iff₀ hpos).mp hR_ge
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 : (((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))) * ‖a - ζ₁‖ * (2 * ((n : ℝ) - 1)) ≤
        1 * (2 * ((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hmul (by linarith)
    have hrew :
        (((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))) * ‖a - ζ₁‖ * (2 * ((n : ℝ) - 1)) =
          ‖a - ζ₁‖ * ((n : ℝ) + 1) := by
      have hne : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hne]
    linarith

/-- **Universal Codimension-2 Extremal Radius Upper Bound (`n ≥ 3`)**:
`sendovNormalizedRadius n (n - 2) ≤ 2 * (n - 1) / (n + 1)`. -/
theorem sendovNormalizedRadius_codimTwo_le {n : ℕ} (hn3 : 3 ≤ n) :
    sendovNormalizedRadius n (n - 2) ≤ 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
  rw [sendovNormalizedRadius_eq_higherDerivSendovRadius (by omega) (by omega)]
  have hne : ({d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
      IsUnitDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist (n - 2) p a}).Nonempty :=
    ⟨minHigherDerivDist (n - 2) (X ^ n - 1) 1, X ^ n - 1, 1,
      (isSendovMinimalDiskPoly_X_pow_sub_one (by omega)).1, by simp [IsRoot.def], rfl⟩
  apply csSup_le hne
  rintro _ ⟨p, a, hp, ha, rfl⟩
  exact codimTwo_minHigherDerivDist_le hn3 hp ha

/-- Sendov's odd-degree extremal polynomial
`p_{2m+1, a}(X) = (X - C a) * (X^2 + C ((2m / (m + 1)) a) X + C (a^2))^m` (`m ≥ 1`, `‖a‖ = 1`). -/
def sendovOddExtremalPoly (m : ℕ) (a : ℂ) : ℂ[X] :=
  (X - C a) * (X ^ 2 + C ((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) * X + C (a ^ 2)) ^ m

/-- Factorization and collapsed `(2m - 1)`-st derivative of `sendovOddExtremalPoly m a`. -/
theorem sendovOddExtremalPoly_properties {m : ℕ} (hm1 : 1 ≤ m) {a : ℂ} (ha_norm : ‖a‖ = 1) :
    IsUnitDiskPoly (2 * m + 1) (sendovOddExtremalPoly m a) ∧
      (sendovOddExtremalPoly m a).IsRoot a ∧
      higherDeriv (2 * m - 1) (sendovOddExtremalPoly m a) =
        C (((2 * m + 1).factorial : ℂ) / 2) *
          (X + C (((((m : ℝ) - 1) / ((m : ℝ) + 1) : ℝ) : ℂ) * a)) ^ 2 ∧
      minHigherDerivDist (2 * m - 1) (sendovOddExtremalPoly m a) a =
        (2 * (m : ℝ)) / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set s_rad : ℝ := Real.sqrt (2 * (m : ℝ) + 1)
  have hs_sq : s_rad ^ 2 = 2 * (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
  let ω_p : ℂ :=
    (((-(m : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (((s_rad / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) * a
  let ω_m : ℂ :=
    (((-(m : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) - (((s_rad / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) * a
  have hquad_fac :
      X ^ 2 + C ((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) * X + C (a ^ 2) =
        (X - C ω_p) * (X - C ω_m) := by
    have hsum : ω_p + ω_m = -((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) := by
      dsimp [ω_p, ω_m]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hm_pos.ne']
      ring
    have hprod : ω_p * ω_m = a ^ 2 := by
      dsimp [ω_p, ω_m]
      have hm_c_ne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hss : (s_rad : ℂ) ^ 2 = 2 * (m : ℂ) + 1 := by exact_mod_cast hs_sq
      have hconj : ∀ x y : ℂ, (x + y * Complex.I) * a * ((x - y * Complex.I) * a) =
          (x ^ 2 - y ^ 2 * Complex.I ^ 2) * a ^ 2 := fun _ _ => by ring
      rw [hconj, Complex.I_sq]
      push_cast
      field_simp [hm_c_ne]
      ring_nf
      rw [hss]
      ring
    calc
      X ^ 2 + C ((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) * X + C (a ^ 2)
          = X ^ 2 - C (ω_p + ω_m) * X + C (ω_p * ω_m) := by rw [hsum, hprod]; simp
      _ = (X - C ω_p) * (X - C ω_m) := by simp only [map_add, map_mul]; ring
  have hωp_norm : ‖ω_p‖ = 1 := by
    dsimp [ω_p]
    rw [norm_mul, ha_norm, mul_one]
    set z_p : ℂ :=
      ((-(m : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (((s_rad / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
    have hre : z_p.re = -(m : ℝ) / ((m : ℝ) + 1) := by
      dsimp [z_p]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : z_p.im = s_rad / ((m : ℝ) + 1) := by
      dsimp [z_p]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hsq : ‖z_p‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      field_simp [hm_pos.ne']
      nlinarith [hs_sq]
    have hnn : 0 ≤ ‖z_p‖ := norm_nonneg z_p
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
  have hωm_norm : ‖ω_m‖ = 1 := by
    dsimp [ω_m]
    rw [norm_mul, ha_norm, mul_one]
    set z_m : ℂ :=
      ((-(m : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) - (((s_rad / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
    have hre : z_m.re = -(m : ℝ) / ((m : ℝ) + 1) := by
      dsimp [z_m]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : z_m.im = -(s_rad / ((m : ℝ) + 1)) := by
      dsimp [z_m]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hsq : ‖z_m‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      field_simp [hm_pos.ne']
      nlinarith [hs_sq]
    have hnn : 0 ≤ ‖z_m‖ := norm_nonneg z_m
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
  set p : ℂ[X] := sendovOddExtremalPoly m a
  have hp_split : p = (X - C a) * (X - C ω_p) ^ m * (X - C ω_m) ^ m := by
    dsimp [p, sendovOddExtremalPoly]
    rw [hquad_fac, mul_pow, mul_assoc]
  have hp_mon : p.Monic := by
    rw [hp_split]
    exact ((monic_X_sub_C a).mul ((monic_X_sub_C ω_p).pow m)).mul ((monic_X_sub_C ω_m).pow m)
  have hp_deg : p.natDegree = 2 * m + 1 := by
    rw [hp_split,
      natDegree_mul
        (((monic_X_sub_C a).mul ((monic_X_sub_C ω_p).pow m)).ne_zero)
        ((monic_X_sub_C ω_m).pow m).ne_zero,
      natDegree_mul (X_sub_C_ne_zero a) ((monic_X_sub_C ω_p).pow m).ne_zero,
      natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hp_unit : IsUnitDiskPoly (2 * m + 1) p := by
    refine ⟨hp_mon.ne_zero, hp_deg, ?_⟩
    intro z hz
    rw [hp_split, IsRoot.def, eval_mul, eval_mul, eval_pow, eval_pow, mul_eq_zero, mul_eq_zero]
      at hz
    rcases hz with (hza | hzp) | hzm
    · have h0 : z - a = 0 := by simpa using hza
      rw [sub_eq_zero.mp h0, ha_norm]
    · have h0 : z - ω_p = 0 := by by_contra hne; exact pow_ne_zero m hne (by simpa using hzp)
      rw [sub_eq_zero.mp h0, hωp_norm]
    · have h0 : z - ω_m = 0 := by by_contra hne; exact pow_ne_zero m hne (by simpa using hzm)
      rw [sub_eq_zero.mp h0, hωm_norm]
  have ha_root : p.IsRoot a := by
    rw [hp_split, IsRoot.def]
    simp
  -- Compute top three coefficients of p directly via top_coeffs_three_point_mul
  have hsum_pm : ω_p + ω_m = -((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) := by
    dsimp [ω_p, ω_m]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hm_pos.ne']
    ring
  have hprod_pm : ω_p * ω_m = a ^ 2 := by
    dsimp [ω_p, ω_m]
    have hm_c_ne' : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hss : (s_rad : ℂ) ^ 2 = 2 * (m : ℂ) + 1 := by exact_mod_cast hs_sq
    have hconj : ∀ x y : ℂ, (x + y * Complex.I) * a * ((x - y * Complex.I) * a) =
        (x ^ 2 - y ^ 2 * Complex.I ^ 2) * a ^ 2 := fun _ _ => by ring
    rw [hconj, Complex.I_sq]
    push_cast
    field_simp [hm_c_ne']
    ring_nf
    rw [hss]
    ring
  obtain ⟨hPc_top, hPc_m1, hPc_m2⟩ :=
    top_coeffs_three_point_mul a ω_p ω_m m m (by omega)
  have hdeg_eq : 1 + m + m = 2 * m + 1 := by omega
  rw [← hp_split, hdeg_eq] at hPc_top hPc_m1 hPc_m2
  set ζ₀ : ℂ := -(((((m : ℝ) - 1) / ((m : ℝ) + 1) : ℝ) : ℂ) * a)
  have hm_c_ne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hsum1_val : a + (m : ℂ) * ω_p + (m : ℂ) * ω_m = ((2 * m + 1 : ℕ) : ℂ) * ζ₀ := by
    rw [show a + (m : ℂ) * ω_p + (m : ℂ) * ω_m = a + (m : ℂ) * (ω_p + ω_m) by ring, hsum_pm]
    dsimp [ζ₀]
    push_cast
    field_simp [hm_c_ne]
    ring
  have hsum2_val :
      a ^ 2 + (m : ℂ) * ω_p ^ 2 + (m : ℂ) * ω_m ^ 2 = ((2 * m + 1 : ℕ) : ℂ) * ζ₀ ^ 2 := by
    rw [show a ^ 2 + (m : ℂ) * ω_p ^ 2 + (m : ℂ) * ω_m ^ 2 =
        a ^ 2 + (m : ℂ) * ((ω_p + ω_m) ^ 2 - 2 * (ω_p * ω_m)) by ring, hsum_pm, hprod_pm]
    dsimp [ζ₀]
    push_cast
    field_simp [hm_c_ne]
    ring
  have hderiv_eq :
      higherDeriv (2 * m - 1) p =
        C (((2 * m + 1).factorial : ℂ) / 2) *
          (X + C (((((m : ℝ) - 1) / ((m : ℝ) + 1) : ℝ) : ℂ) * a)) ^ 2 := by
    have hsub : 2 * m + 1 - 2 = 2 * m - 1 := by omega
    have hq := higherDeriv_sub_two_eq_quadratic (n := 2 * m + 1) (by omega) (le_of_eq hp_deg)
    rw [hsub] at hq
    rw [hq, hPc_top, mul_one, hPc_m1, hsum1_val]
    have hc2_val : p.coeff (2 * m - 1) =
        (((2 * m + 1 : ℕ) : ℂ) * ((2 * m : ℕ) : ℂ) / 2) * ζ₀ ^ 2 := by
      rw [hsub, hsum1_val, hsum2_val] at hPc_m2
      have : 2 * p.coeff (2 * m - 1) =
          ((2 * m + 1 : ℕ) : ℂ) * (((2 * m + 1 : ℕ) : ℂ) - 1) * ζ₀ ^ 2 := by
        linear_combination hPc_m2
      have hcast2m : ((2 * m + 1 : ℕ) : ℂ) - 1 = ((2 * m : ℕ) : ℂ) := by push_cast; ring
      rw [hcast2m] at this
      linear_combination (1 / 2 : ℂ) * this
    rw [show 2 * m + 1 - 1 = 2 * m by omega, hc2_val]
    have hf1 : ((2 * m + 1).factorial : ℂ) = ((2 * m + 1 : ℕ) : ℂ) * ((2 * m).factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ (2 * m)
    have hf2 : ((2 * m).factorial : ℂ) = ((2 * m : ℕ) : ℂ) * ((2 * m - 1).factorial : ℂ) := by
      have h := Nat.mul_factorial_pred (by omega : 2 * m ≠ 0)
      exact_mod_cast h.symm
    have hζ₀_def : -ζ₀ = ((((m : ℝ) - 1) / ((m : ℝ) + 1) : ℝ) : ℂ) * a := by
      dsimp [ζ₀]; ring
    have hsq_lin : (X + C (-ζ₀)) ^ 2 = (X - C ζ₀) * (X - C ζ₀) := by
      simp only [map_neg]; ring
    rw [← hζ₀_def, hsq_lin]
    apply quadratic_eq_C_mul_X_sub_C_mul_X_sub_C rfl
    · rw [hf1]; ring
    · rw [hf1, hf2]; ring
  refine ⟨hp_unit, ha_root, hderiv_eq, ?_⟩
  -- Unique root of higherDeriv (2 * m - 1) p is ζ₀, and ‖a - ζ₀‖ = 2 m / (m + 1)
  have hfac_ne : (((2 * m + 1).factorial : ℂ) / 2) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) two_ne_zero
  have hroot_iff : ∀ ζ : ℂ, (higherDeriv (2 * m - 1) p).IsRoot ζ ↔ ζ = ζ₀ := by
    intro ζ
    rw [hderiv_eq, IsRoot.def, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_C,
      mul_eq_zero, or_iff_right hfac_ne, sq_eq_zero_iff]
    constructor
    · intro h
      dsimp [ζ₀]
      linear_combination h
    · rintro rfl
      dsimp [ζ₀]
      ring
  have hdist_val : ‖a - ζ₀‖ = (2 * (m : ℝ)) / ((m : ℝ) + 1) := by
    have hsub : a - ζ₀ = ((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) := by
      dsimp [ζ₀]
      push_cast
      field_simp [hm_c_ne]
      ring
    rw [hsub, norm_mul, ha_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hset :
      {d : ℝ | ∃ ζ : ℂ, (higherDeriv (2 * m - 1) p).IsRoot ζ ∧ d = ‖a - ζ‖} =
        {(2 * (m : ℝ)) / ((m : ℝ) + 1)} := by
    ext d
    simp only [Set.mem_singleton_iff]
    change (∃ ζ : ℂ, (higherDeriv (2 * m - 1) p).IsRoot ζ ∧ d = ‖a - ζ‖) ↔ _
    simp only [hroot_iff]
    exact ⟨fun ⟨_, h1, h2⟩ => h2.trans (by rw [h1, hdist_val]),
      fun hd => ⟨ζ₀, rfl, hd.trans hdist_val.symm⟩⟩
  unfold minHigherDerivDist
  rw [hset, csInf_singleton]

/-- **Resolution of Sendov's 2002 Odd-Degree Codimension-2 Conjecture**:
for every `m ≥ 1` (`n = 2 m + 1 ≥ 3`),
`sendovNormalizedRadius (2 * m + 1) (2 * m - 1) = 2 * m / (m + 1)`. -/
theorem sendovNormalizedRadius_odd_codimTwo_eq {m : ℕ} (hm1 : 1 ≤ m) :
    sendovNormalizedRadius (2 * m + 1) (2 * m - 1) = (2 * (m : ℝ)) / ((m : ℝ) + 1) := by
  apply le_antisymm
  · have hub := sendovNormalizedRadius_codimTwo_le (n := 2 * m + 1) (by omega)
    rw [show 2 * m + 1 - 2 = 2 * m - 1 by omega] at hub
    have hrew :
        2 * (((2 * m + 1 : ℕ) : ℝ) - 1) / (((2 * m + 1 : ℕ) : ℝ) + 1) =
          (2 * (m : ℝ)) / ((m : ℝ) + 1) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      push_cast
      field_simp [hm_pos.ne']
      ring
    rwa [hrew] at hub
  · rw [sendovNormalizedRadius_eq_higherDerivSendovRadius (by omega) (by omega)]
    obtain ⟨hp_u, ha_r, _, hdist⟩ :=
      sendovOddExtremalPoly_properties hm1 (a := 1) (by simp)
    apply le_csSup (bddAbove_higherDerivSendovSet (2 * m + 1) (2 * m - 1) (by omega))
    exact ⟨sendovOddExtremalPoly m 1, 1, hp_u, ha_r, hdist.symm⟩

/-- **Classification of Odd-Degree Codimension-2 Extremal Polynomials (and Conjecture 4)**:
for `m ≥ 1`, a degree-`(2 m + 1)` unit-disk polynomial `p` and root `a` of `p` satisfy
`minHigherDerivDist (2 * m - 1) p a = 2 * m / (m + 1)` if and only if `‖a‖ = 1` and
`p = C p.leadingCoeff * sendovOddExtremalPoly m a` (in particular, `p^{(2m - 1)}` collapses to a
double root at `-((m - 1) / (m + 1)) a`). -/
theorem odd_codimTwo_extremal_iff {m : ℕ} (hm1 : 1 ≤ m) {p : ℂ[X]} {a : ℂ}
    (hp : IsUnitDiskPoly (2 * m + 1) p) (ha : p.IsRoot a) :
    minHigherDerivDist (2 * m - 1) p a = (2 * (m : ℝ)) / ((m : ℝ) + 1) ↔
      ‖a‖ = 1 ∧ p = C p.leadingCoeff * sendovOddExtremalPoly m a := by
  constructor
  · intro heq
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdist_pos_val : (0 : ℝ) < (2 * (m : ℝ)) / ((m : ℝ) + 1) := by
      apply div_pos _ hm_pos
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hs_lt : 2 * m - 1 < p.natDegree := by rw [hp.2.1]; omega
    obtain ⟨ζ₁, hζ₁_root, hζ₁_min⟩ := exists_isRoot_dist_eq_minHigherDerivDist a hs_lt
    have hζ₁_val : ‖a - ζ₁‖ = (2 * (m : ℝ)) / ((m : ℝ) + 1) := hζ₁_min.trans heq
    have hpos : 0 < ‖a - ζ₁‖ := by linarith
    have hsub2 : 2 * m + 1 - 2 = 2 * m - 1 := by omega
    have _hsub1 : 2 * m + 1 - 1 = 2 * m := by omega
    obtain ⟨lam, w, hlam, hp_fac, _, hS₁, hS₂, hcw_norm, hw_ball⟩ :=
      codimTwo_rescale_to_monic (n := 2 * m + 1) (by omega) hp ha
        (by rwa [hsub2]) (by rwa [hsub2]) hpos
    set R₀ : ℝ := (((2 * m + 1 : ℕ) : ℝ) + 1) / (2 * (((2 * m + 1 : ℕ) : ℝ) - 1))
    have hR₀_inv : 1 / ‖a - ζ₁‖ = R₀ := by
      rw [hζ₁_val]
      dsimp [R₀]
      have hm_ne : (m : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      push_cast
      field_simp [hm_pos.ne', hm_ne]
      ring
    have ha_le1 : ‖a‖ ≤ 1 := hp.2.2 a ha
    have h0_ball : ‖-a / (ζ₁ - a)‖ ≤ R₀ := by
      rw [hcw_norm, ← hR₀_inv]
      exact div_le_div_of_nonneg_right ha_le1 hpos.le
    have hw_ball' : ∀ j : Fin (2 * m + 1 - 1), ‖w j - (-a / (ζ₁ - a))‖ ≤ R₀ := by
      intro j
      rw [← hR₀_inv]
      exact hw_ball j
    obtain ⟨hcw_eq_R₀, _, hcw_val, ht_props⟩ :=
      codimTwo_enclosing_radius_eq_rigidity (n := 2 * m + 1) (by omega) hlam w hS₁ hS₂
        h0_ball hw_ball'
    have hR₀_pos : 0 < R₀ := by rw [← hR₀_inv]; positivity
    change ‖-a / (ζ₁ - a)‖ = R₀ at hcw_eq_R₀
    change -a / (ζ₁ - a) = (R₀ : ℂ) at hcw_val
    have ha_norm1 : ‖a‖ = 1 := by
      rw [hcw_norm, div_eq_iff hpos.ne', ← hR₀_inv] at hcw_eq_R₀
      have : ‖a‖ = (1 / ‖a - ζ₁‖) * ‖a - ζ₁‖ := hcw_eq_R₀
      rw [one_div, inv_mul_cancel₀ hpos.ne'] at this
      exact this
    -- From -a / (ζ₁ - a) = R₀, solve ζ₁ - a = -(1 / R₀) * a = -(2m / (m + 1)) * a
    have hu_ne : ζ₁ - a ≠ 0 :=
      sub_ne_zero.mpr (fun h => by rw [h, sub_self, norm_zero] at hpos; linarith)
    have hζ₁_sub_a : ζ₁ - a = -((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) := by
      have h1 : -a = (R₀ : ℂ) * (ζ₁ - a) := (div_eq_iff hu_ne).mp hcw_val
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hR₀_val : R₀ = ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
        dsimp [R₀]
        push_cast
        field_simp [hm_ne]
        ring
      have hR₀c_ne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀_pos.ne'
      have hmc_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmc1_ne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast hm_pos.ne'
      apply mul_left_cancel₀ hR₀c_ne
      rw [← h1, hR₀_val]
      push_cast
      field_simp [hmc1_ne, hmc_ne]
    -- Characterize the 2m offsets t_j = p_t0 - w_j: each t_j = ± i * s_rad / (2m), and ∑ t_j = 0!
    set p_t0 : ℂ := ((2 * m + 1 : ℕ) : ℂ) / ((2 * m + 1 - 1 : ℕ) : ℂ)
    set s_rad : ℝ := Real.sqrt (2 * (m : ℝ) + 1)
    set η : ℝ := s_rad / (2 * (m : ℝ))
    have hη_pos : 0 < η := by
      dsimp [η, s_rad]
      apply div_pos (Real.sqrt_pos.mpr (by positivity))
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hη_sq : η ^ 2 = ((2 * m + 1 : ℕ) : ℝ) / (((2 * m + 1 : ℕ) : ℝ) - 1) ^ 2 := by
      dsimp [η, s_rad]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have ht_pm : ∀ j : Fin (2 * m + 1 - 1),
        (p_t0 - w j).im = η ∨ (p_t0 - w j).im = -η := by
      intro j
      have him2 := (ht_props j).2
      rw [← hη_sq] at him2
      exact sq_eq_sq_iff_eq_or_eq_neg.mp him2
    -- Sum of t_j = p_t0 - w_j is 0!
    have ht_sum_im0 : ∑ j : Fin (2 * m + 1 - 1), (p_t0 - w j).im = 0 := by
      have hlam1_S₁ :
          ∑ j : Fin (2 * m + 1 - 1), (p_t0 - w j) = 0 := by
        -- From hcw_val and codimTwo_enclosing_radius_eq_rigidity, lam = 1
        have hlam1 := (codimTwo_enclosing_radius_eq_rigidity (n := 2 * m + 1) (by omega)
          hlam w hS₁ hS₂ h0_ball hw_ball').2.1
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hS₁, hlam1]
        dsimp [p_t0]
        have h2mc : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmc_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at h2mc ⊢
        field_simp [hmc_ne]
        ring
      rw [← Complex.im_sum, hlam1_S₁, Complex.zero_im]
    -- Count how many j have im = +η vs -η: c_plus + c_minus = 2m and (c_plus - c_minus) * η = 0 => c_plus = c_minus = m!
    let S_plus : Finset (Fin (2 * m + 1 - 1)) :=
      Finset.univ.filter (fun j => (p_t0 - w j).im = η)
    let S_minus : Finset (Fin (2 * m + 1 - 1)) :=
      Finset.univ.filter (fun j => (p_t0 - w j).im = -η)
    have hdisj_pm : Disjoint S_plus S_minus := by
      rw [Finset.disjoint_left]
      intro j hp_m hm_m
      simp only [S_plus, S_minus, Finset.mem_filter] at hp_m hm_m
      linarith
    have hunion_pm : S_plus ∪ S_minus = Finset.univ := by
      ext j
      simp only [Finset.mem_union, S_plus, S_minus, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ht_pm j
    have hcard_sum : S_plus.card + S_minus.card = 2 * m := by
      have h1 : (S_plus ∪ S_minus).card = 2 * m + 1 - 1 := by rw [hunion_pm, Finset.card_fin]
      rw [Finset.card_union_of_disjoint hdisj_pm] at h1
      omega
    have hcard_eq : S_plus.card = m ∧ S_minus.card = m := by
      rw [← hunion_pm, Finset.sum_union hdisj_pm] at ht_sum_im0
      have hsp : ∑ j ∈ S_plus, (p_t0 - w j).im = (S_plus.card : ℝ) * η := by
        have hc : ∑ j ∈ S_plus, (p_t0 - w j).im = ∑ _j ∈ S_plus, η :=
          Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hsm : ∑ j ∈ S_minus, (p_t0 - w j).im = -(S_minus.card : ℝ) * η := by
        have hc : ∑ j ∈ S_minus, (p_t0 - w j).im = ∑ _j ∈ S_minus, (-η) :=
          Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        rw [hc, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsp, hsm] at ht_sum_im0
      have hdiff0 : ((S_plus.card : ℝ) - (S_minus.card : ℝ)) * η = 0 := by linarith
      have hcards_real : (S_plus.card : ℝ) = (S_minus.card : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right hη_pos.ne')
      have hcards_nat : S_plus.card = S_minus.card := Nat.cast_injective hcards_real
      omega
    -- Reconstruct ∏ j, (X - C (a + (ζ₁ - a) * w j)) = (X^2 + (2m/(m+1)) a X + a^2)^m
    let ω_p : ℂ :=
      (((-(m : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) +
        (((s_rad / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) * a
    let ω_m : ℂ :=
      (((-(m : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) -
        (((s_rad / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) * a
    have hmc_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmc1_ne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hz_plus : ∀ j ∈ S_plus, a + (ζ₁ - a) * w j = ω_p := by
      intro j hj
      have hre0 := (ht_props j).1
      have him_eq := (Finset.mem_filter.mp hj).2
      have htj : p_t0 - w j = (η : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre0, him_eq]
      have hwj : w j = p_t0 - (η : ℂ) * Complex.I := by linear_combination -htj
      rw [hwj, hζ₁_sub_a]
      dsimp [p_t0, η, ω_p]
      push_cast
      field_simp [hmc1_ne, hmc_ne]
      ring
    have hz_minus : ∀ j ∈ S_minus, a + (ζ₁ - a) * w j = ω_m := by
      intro j hj
      have hre0 := (ht_props j).1
      have him_eq := (Finset.mem_filter.mp hj).2
      have htj : p_t0 - w j = -(η : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre0, him_eq]
      have hwj : w j = p_t0 + (η : ℂ) * Complex.I := by linear_combination -htj
      rw [hwj, hζ₁_sub_a]
      dsimp [p_t0, η, ω_m]
      push_cast
      field_simp [hmc1_ne, hmc_ne]
      ring
    have hprod_eq :
        (∏ j : Fin (2 * m + 1 - 1), (X - C (a + (ζ₁ - a) * w j))) =
          ((X - C ω_p) * (X - C ω_m)) ^ m := by
      calc
        ∏ j : Fin (2 * m + 1 - 1), (X - C (a + (ζ₁ - a) * w j))
            = ∏ j ∈ S_plus ∪ S_minus, (X - C (a + (ζ₁ - a) * w j)) := by rw [hunion_pm]
        _ = (∏ j ∈ S_plus, (X - C (a + (ζ₁ - a) * w j))) *
              (∏ j ∈ S_minus, (X - C (a + (ζ₁ - a) * w j))) :=
            Finset.prod_union hdisj_pm
        _ = (∏ _j ∈ S_plus, (X - C ω_p)) * (∏ _j ∈ S_minus, (X - C ω_m)) := by
            congr 1
            · exact Finset.prod_congr rfl (fun j hj => by rw [hz_plus j hj])
            · exact Finset.prod_congr rfl (fun j hj => by rw [hz_minus j hj])
        _ = (X - C ω_p) ^ m * (X - C ω_m) ^ m := by
            rw [Finset.prod_const, Finset.prod_const, hcard_eq.1, hcard_eq.2]
        _ = ((X - C ω_p) * (X - C ω_m)) ^ m := (mul_pow _ _ _).symm
    have hquad_eq :
        (X - C ω_p) * (X - C ω_m) =
          X ^ 2 + C ((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) * X + C (a ^ 2) := by
      have hs_sq : s_rad ^ 2 = 2 * (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hsum : ω_p + ω_m = -((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) := by
        dsimp [ω_p, ω_m]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hm_pos.ne']
        ring
      have hprod : ω_p * ω_m = a ^ 2 := by
        dsimp [ω_p, ω_m]
        have hss : (s_rad : ℂ) ^ 2 = 2 * (m : ℂ) + 1 := by exact_mod_cast hs_sq
        have hconj : ∀ x y : ℂ, (x + y * Complex.I) * a * ((x - y * Complex.I) * a) =
            (x ^ 2 - y ^ 2 * Complex.I ^ 2) * a ^ 2 := fun _ _ => by ring
        rw [hconj, Complex.I_sq]
        push_cast
        field_simp [hmc1_ne]
        ring_nf
        rw [hss]
        ring
      calc
        (X - C ω_p) * (X - C ω_m) = X ^ 2 - C (ω_p + ω_m) * X + C (ω_p * ω_m) := by
          simp only [map_add, map_mul]; ring
        _ = _ := by rw [hsum, hprod]; simp
    refine ⟨ha_norm1, ?_⟩
    conv_lhs => rw [hp_fac]
    rw [hprod_eq, hquad_eq]
    rfl
  · rintro ⟨ha_norm1, hp_eq⟩
    obtain ⟨_, _, _, hdist0⟩ := sendovOddExtremalPoly_properties hm1 ha_norm1
    have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.1
    have hset_eq :
        {d : ℝ | ∃ ζ : ℂ, (higherDeriv (2 * m - 1) p).IsRoot ζ ∧ d = ‖a - ζ‖} =
          {d : ℝ | ∃ ζ : ℂ,
            (higherDeriv (2 * m - 1) (sendovOddExtremalPoly m a)).IsRoot ζ ∧ d = ‖a - ζ‖} := by
      ext d
      have hr_iff : ∀ ζ : ℂ,
          (higherDeriv (2 * m - 1) p).IsRoot ζ ↔
            (higherDeriv (2 * m - 1) (sendovOddExtremalPoly m a)).IsRoot ζ := by
        intro ζ
        conv_lhs => rw [hp_eq]
        rw [higherDeriv_C_mul, IsRoot.def, eval_mul, eval_C, mul_eq_zero, or_iff_right hlc_ne,
          IsRoot.def]
      change (∃ ζ : ℂ, (higherDeriv (2 * m - 1) p).IsRoot ζ ∧ d = ‖a - ζ‖) ↔
        (∃ ζ : ℂ, (higherDeriv (2 * m - 1) (sendovOddExtremalPoly m a)).IsRoot ζ ∧ d = ‖a - ζ‖)
      exact exists_congr (fun ζ => and_congr_left (fun _ => hr_iff ζ))
    unfold minHigherDerivDist at hdist0 ⊢
    rwa [hset_eq]

/-- **Sendov's Conjecture 4 for All Odd Codimension-2 Pairs `(n, s) = (2 m + 1, 2 m - 1)`**:
any degree-`(2 m + 1)` unit-disk (in particular, minimal-disk) polynomial `p` and root `a` of `p`
attaining `minHigherDerivDist (2 * m - 1) p a = sendovNormalizedRadius (2 * m + 1) (2 * m - 1)`
has `(2 m - 1)`-st derivative collapsed to a single double root
`C c * (X - C ζ₀) ^ ((2 * m + 1) - (2 * m - 1))` (`c ≠ 0`), confirming the `(2 m + 1, 2 m - 1)`
specialization of `SendovConjectureFourExtremalCollapsedDerivative`. -/
theorem odd_codimTwo_conjecture_four {m : ℕ} (hm1 : 1 ≤ m) {p : ℂ[X]} {a : ℂ}
    (hp : IsUnitDiskPoly (2 * m + 1) p) (ha : p.IsRoot a)
    (hext : minHigherDerivDist (2 * m - 1) p a =
      sendovNormalizedRadius (2 * m + 1) (2 * m - 1)) :
    ∃ c ζ₀ : ℂ, c ≠ 0 ∧
      higherDeriv (2 * m - 1) p = C c * (X - C ζ₀) ^ ((2 * m + 1) - (2 * m - 1)) := by
  rw [sendovNormalizedRadius_odd_codimTwo_eq hm1] at hext
  obtain ⟨ha_norm, hp_eq⟩ := (odd_codimTwo_extremal_iff hm1 hp ha).mp hext
  obtain ⟨_, _, hderiv, _⟩ := sendovOddExtremalPoly_properties hm1 ha_norm
  refine ⟨p.leadingCoeff * (((2 * m + 1).factorial : ℂ) / 2),
    -(((((m : ℝ) - 1) / ((m : ℝ) + 1) : ℝ) : ℂ) * a), ?_, ?_⟩
  · refine mul_ne_zero (leadingCoeff_ne_zero.mpr hp.1) ?_
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by norm_num)
  · rw [show (2 * m + 1) - (2 * m - 1) = 2 by omega]
    conv_lhs => rw [hp_eq]
    rw [higherDeriv_C_mul, hderiv]
    simp only [map_mul, map_neg, sub_neg_eq_add]
    ring

end TruthMines.HigherDerivativeSendovCodimensionTwo
