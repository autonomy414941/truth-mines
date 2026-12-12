import Mathlib.Algebra.Polynomial.BigOperators
import TruthMines.LehmerMahlerCongruenceBounds.MahlerMeasureAndResultantDivisibility

/-!
# Constructive Alternating Two-Class Mahler Measure Bounds and Single-Lift Torus Barriers

This module establishes two major advances over Piyush Kumar Jha and R. Thangadurai,
*On Lehmer's Problem* (`arXiv:2610.33631v1`, October 24, 2026):

1. **Constructive Bilu-free infinite two-class families and sharpening of `c_{5, 4, 2}`**:
   Jha and Thangadurai (`Theorem 1.3` and `Theorem 7.1`) prove `inf_{P ∈ 𝒫_{m, a, b}} M(P) > 1`
   qualitatively via Bilu's equidistribution theorem and compute a single explicit constant in
   the two-class setting: `c_{5, 4, 2} ≥ (976 / 975)^(1/3) ≈ 1.0003417635...`.
   We prove the general even-degree alternating congruence
   `(1 - X^2) P(X) ≡ (1 + A X + E X^2) - X^d (E + A X + X^2) (mod m)` for all even `d ≥ 2`
   whenever `a ≡ A (mod m)` and `b ≡ 1 + E (mod m)`, and combine cyclotomic cofactor collapse
   with Bernoulli-weighted unit-circle AM-GM inequalities to prove constructive, completely
   Bilu-free lower bounds for four infinite two-class families across all `m ≥ 4`:
   * `(a, b) = (m - 1, 2)`: `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 3)`;
   * `(a, b) = (1, 2)`: `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 3)`;
   * `(a, b) = (0, 2)`: `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 2)`;
   * `(a, b) = (m - 1, 1)`: `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 2)`.
   At `(m, a, b) = (5, 4, 2)`, this gives `(3 / 2)^d ≤ M(P)^(d + 3)` for every even `d ≥ 2`,
   yielding `M(P)^3 ≥ 9 / 4` (`M(P) ≥ (3 / 2)^(2 / 3) ≈ 1.31037070...`, a `> 908×` improvement
   in the gap above `1` over `(976 / 975)^(1/3)`) for all `d ≥ 6`, `M(P)^7 ≥ 81 / 16`
   (`M(P) ≥ (3 / 2)^(4 / 7) ≈ 1.26072735...`) for all `d ≥ 4`, and `M(P)^5 ≥ 9 / 4`
   (`M(P) ≥ (3 / 2)^(2 / 5) ≈ 1.17607902...`) unconditionally for all even `d ≥ 2`.

2. **Exact independent-phase / triangle-bound single-lift barriers**:
   * **Coprime linear-lift independent sign-torus barrier (`3 ≤ m ≤ 6`)**: for every
     `m ∈ {3, 4, 5, 6}` and every integer `k` coprime to `m`, any single linear auxiliary lift
     `(u + u_lin z) + w (v + v_lin z)` congruent modulo `m` to `k ((1 + 2 z) - w (2 + z))` has
     maximum at least `m` already on the independent four-point sign torus `z, w ∈ {1, -1}`, ruling
     out a nontrivial (`> 1`) Mahler measure bound from the independent-phase `𝕋²` supremum method
     on a single linear lift for `m ≤ 6` (this does not exclude evaluating a single lift along the
     coupled curve `w = z^d` at a fixed degree, e.g., `d = 2` at `(m, r) = (6, 3)`).
   * **Unmultiplied quadratic-lift independent-phase / triangle-bound barrier for `(5, 4, 2)`**: for
     any `k` with `5 ∤ k`, any unmultiplied quadratic pair `(U, V)` congruent modulo `5` to
     `(k (1 - X + X^2), k (1 - X + X^2))` satisfies
     `max (max (|U(1)| + |V(1)|) (|U(-1)| + |V(-1)|)) (|u_one| + |v_one|) ≥ 5` (so
     `max_{z ∈ {1, -1, i}} (‖U(z)‖ + ‖V(z)‖) ≥ 5`), ruling out a nontrivial (`> 1`) bound from the
     independent-phase `𝕋²` supremum or triangle bound `‖U(z)‖ + ‖V(z)‖` on a single unmultiplied
     quadratic lift at `(5, 4, 2)` (again without excluding fixed-degree coupled evaluation at
     `w = z^d`, such as `d = 2` where `(1 - z + z^2)(1 - z^2)` has unit-circle supremum `≤ 4 < 5`).
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Polynomial

namespace TruthMines.LehmerMahlerCongruenceBounds

/-! ## Elementary polynomial divisibility and power monotonicity helpers -/

private lemma coeff_sum_C_mul_X_pow (s : Finset ℕ) (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ s, C (f i) * X ^ i).coeff n = if n ∈ s then f n else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, coeff_add, coeff_C_mul, coeff_X_pow, ih]
    by_cases hna : n = a
    · subst hna; simp [ha]
    · simp [hna]

private lemma exists_C_mul_of_forall_dvd_coeff (m : ℤ) (R : ℤ[X])
    (h : ∀ i : ℕ, m ∣ R.coeff i) : ∃ Q : ℤ[X], R = C m * Q := by
  refine ⟨∑ i ∈ R.support, C (R.coeff i / m) * X ^ i, ?_⟩
  ext n
  rw [coeff_C_mul, coeff_sum_C_mul_X_pow]
  by_cases hn : n ∈ R.support
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hn hnot]
    exact (Int.mul_ediv_cancel' (h n)).symm
  · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hn, mul_zero]
    by_contra hne
    exact hn (Polynomial.mem_support_iff.mpr hne)

private lemma le_of_pow_le_pow_pos {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (hb : 0 ≤ b)
    (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  have hba : b < a := lt_of_not_ge hlt
  have hpow : b ^ n < a ^ n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    clear hn h
    induction k with
    | zero => simpa using hba
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc
        b ^ (k + 1) * b ≤ b ^ (k + 1) * a :=
          mul_le_mul_of_nonneg_left hba.le (pow_nonneg hb _)
        _ < a ^ (k + 1) * a :=
          mul_lt_mul_of_pos_right ih (hb.trans_lt hba)
  linarith

/-! ## Even-degree alternating two-class congruence decomposition -/

/-- For every even-degree polynomial `P ∈ InAlternatingResidueClass m a b P` and integers `A, E`
satisfying `a ≡ A (mod m)` and `b ≡ 1 + E (mod m)`, multiplying `P` by `1 - X^2` collapses all
interior coefficients modulo `m` to the six-term polynomial
`(1 + A X + E X^2) - X^d (E + A X + X^2)`. -/
theorem alternating_residue_class_mod_decomp {m a b A E : ℤ} {P : ℤ[X]}
    (hP : InAlternatingResidueClass m a b P) (heven : Even P.natDegree)
    (ha : m ∣ (a - A)) (hb : m ∣ (b - 1 - E)) :
    ∃ Q : ℤ[X],
      ((1 + C A * X + C E * X ^ 2) -
          X ^ P.natDegree * (C E + C A * X + X ^ 2)) =
        C m * Q + P * (1 - X ^ 2) := by
  rcases hP with ⟨hcand, hodd, hev⟩
  set d : ℕ := P.natDegree
  have hd2 : 2 ≤ d := hcand.twoLeDeg
  have hPd : P.coeff d = 1 := by
    rw [Polynomial.coeff_natDegree, hcand.monic.leadingCoeff]
  have hP0 : P.coeff 0 = 1 := hcand.coeff_zero_eq_one
  set L : ℤ[X] := (1 + C A * X + C E * X ^ 2) - X ^ d * (C E + C A * X + X ^ 2)
  have hL_form : L = C 1 * X ^ 0 + C A * X ^ 1 + C E * X ^ 2 -
      C E * X ^ d - C A * X ^ (d + 1) - C 1 * X ^ (d + 2) := by
    dsimp [L]
    rw [pow_zero, pow_one, pow_succ X d, pow_succ X (d + 1)]
    simp only [map_one]
    ring
  have hL_coeff : ∀ n : ℕ, L.coeff n =
      (if n = 0 then (1 : ℤ) else 0) + (if n = 1 then A else 0) +
      (if n = 2 then E else 0) - (if n = d then E else 0) -
      (if n = d + 1 then A else 0) - (if n = d + 2 then 1 else 0) := by
    intro n
    rw [hL_form]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hS_form : P * (1 - X ^ 2) = P - P * X * X := by ring
  have hS_coeff_add_two : ∀ k : ℕ,
      (P * (1 - X ^ 2)).coeff (k + 2) = P.coeff (k + 2) - P.coeff k := by
    intro k
    have h2 : (P * X * X).coeff (k + 2) = P.coeff k := by
      change (P * X * X).coeff ((k + 1) + 1) = P.coeff k
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X]
    rw [hS_form, coeff_sub, h2]
  obtain ⟨Q, hQ⟩ := exists_C_mul_of_forall_dvd_coeff m (L - P * (1 - X ^ 2)) (by
    intro i
    rw [coeff_sub]
    by_cases hi0 : i = 0
    · subst hi0
      have hL0 : L.coeff 0 = 1 := by rw [hL_coeff]; omega
      have hS0 : (P * (1 - X ^ 2)).coeff 0 = 1 := by
        rw [hS_form, coeff_sub, Polynomial.coeff_mul_X_zero, hP0, sub_zero]
      rw [hL0, hS0, sub_self]
      exact dvd_zero m
    · by_cases hi1 : i = 1
      · subst hi1
        have hL1 : L.coeff 1 = A := by rw [hL_coeff]; omega
        have hS1 : (P * (1 - X ^ 2)).coeff 1 = P.coeff 1 := by
          rw [hS_form, coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero, sub_zero]
        rw [hL1, hS1]
        have hP1 : m ∣ (P.coeff 1 - a) := hodd 1 le_rfl (by omega) ⟨0, rfl⟩
        have hdiff : A - P.coeff 1 = -((P.coeff 1 - a) + (a - A)) := by ring
        rw [hdiff]
        exact dvd_neg.mpr (dvd_add hP1 ha)
      · obtain ⟨k, hik⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
        rw [hik, hS_coeff_add_two k]
        by_cases hk0 : k = 0
        · rw [hk0]
          change m ∣ L.coeff 2 - (P.coeff 2 - P.coeff 0)
          by_cases hd_eq : d = 2
          · have hL2 : L.coeff 2 = 0 := by rw [hL_coeff]; omega
            have hP2 : P.coeff 2 = 1 := by rw [← hd_eq]; exact hPd
            rw [hL2, hP2, hP0]
            simp
          · have hdgt2 : 2 < d := by omega
            have hL2 : L.coeff 2 = E := by rw [hL_coeff]; omega
            rw [hL2, hP0]
            have hP2 : m ∣ (P.coeff 2 - b) := hev 2 (by omega) hdgt2 ⟨1, rfl⟩
            have hdiff : E - (P.coeff 2 - 1) = -((P.coeff 2 - b) + (b - 1 - E)) := by ring
            rw [hdiff]
            exact dvd_neg.mpr (dvd_add hP2 hb)
        · have hk1 : 1 ≤ k := by omega
          by_cases hlt : k + 2 < d
          · have hLk : L.coeff (k + 2) = 0 := by rw [hL_coeff]; omega
            rw [hLk, zero_sub]
            rcases Nat.even_or_odd k with hkev | hkod
            · have hk2ev : Even (k + 2) := by
                rcases hkev with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
              have h1 := hev (k + 2) (by omega) hlt hk2ev
              have h2 := hev k hk1 (by omega) hkev
              have hdiff : -(P.coeff (k + 2) - P.coeff k) =
                  (P.coeff k - b) - (P.coeff (k + 2) - b) := by ring
              rw [hdiff]
              exact dvd_sub h2 h1
            · have hk2od : Odd (k + 2) := by
                rcases hkod with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
              have h1 := hodd (k + 2) (by omega) hlt hk2od
              have h2 := hodd k hk1 (by omega) hkod
              have hdiff : -(P.coeff (k + 2) - P.coeff k) =
                  (P.coeff k - a) - (P.coeff (k + 2) - a) := by ring
              rw [hdiff]
              exact dvd_sub h2 h1
          · by_cases heqd : k + 2 = d
            · have hLk : L.coeff (k + 2) = -E := by rw [hL_coeff]; omega
              rw [hLk, heqd, hPd]
              have hkev : Even k := by
                rcases heven with ⟨t, ht⟩
                exact ⟨t - 1, by omega⟩
              have hPk : m ∣ (P.coeff k - b) := hev k hk1 (by omega) hkev
              have hdiff : -E - (1 - P.coeff k) = (P.coeff k - b) + (b - 1 - E) := by ring
              rw [hdiff]
              exact dvd_add hPk hb
            · by_cases heqd1 : k + 2 = d + 1
              · have hLk : L.coeff (k + 2) = -A := by rw [hL_coeff]; omega
                have hPgt : P.coeff (k + 2) = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                rw [hLk, hPgt, zero_sub]
                have hkod : Odd k := by
                  rcases heven with ⟨t, ht⟩
                  exact ⟨t - 1, by omega⟩
                have hPk : m ∣ (P.coeff k - a) := hodd k hk1 (by omega) hkod
                have hdiff : -A - -P.coeff k = (P.coeff k - a) + (a - A) := by ring
                rw [hdiff]
                exact dvd_add hPk ha
              · by_cases heqd2 : k + 2 = d + 2
                · have hk_eq : k = d := by omega
                  have hLk : L.coeff (k + 2) = -1 := by rw [hL_coeff]; omega
                  have hPgt : P.coeff (k + 2) = 0 :=
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                  rw [hLk, hPgt, hk_eq, hPd]
                  simp
                · have hLk : L.coeff (k + 2) = 0 := by rw [hL_coeff]; omega
                  have hPgt1 : P.coeff (k + 2) = 0 :=
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                  have hPgt2 : P.coeff k = 0 :=
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                  rw [hLk, hPgt1, hPgt2]
                  simp)
  refine ⟨Q, ?_⟩
  rw [← hQ]
  ring

/-! ## Bernoulli-weighted cyclotomic cofactor machine for two-class collapses -/

private lemma unit_circle_parallelogram_sq {w : ℂ} (hw : ‖w‖ = 1) :
    ‖1 + w‖ ^ 2 + ‖1 - w‖ ^ 2 = 4 := by
  have hwsq : Complex.normSq w = 1 := by
    rw [← Complex.sq_norm, hw, one_pow]
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply] at hwsq ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  calc
    (1 + w.re) * (1 + w.re) + (0 + w.im) * (0 + w.im) +
        ((1 - w.re) * (1 - w.re) + (0 - w.im) * (0 - w.im))
      = 2 + 2 * (w.re * w.re + w.im * w.im) := by ring
    _ = 4 := by rw [hwsq]; norm_num

private lemma bernoulli_weighted_amgm (m : ℕ) (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((m : ℝ) + 1) ^ (m + 1) * (t ^ m * (1 - t)) ≤ (m : ℝ) ^ m := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [zero_pow (by omega : m ≠ 0), zero_mul, mul_zero]
    positivity
  · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    set x : ℝ := (m : ℝ) / (((m : ℝ) + 1) * t) - 1
    have h1x : 1 + x = (m : ℝ) / (((m : ℝ) + 1) * t) := by dsimp [x]; ring
    have hx1pos : 0 < 1 + x := by rw [h1x]; positivity
    have hbern : 1 + ((m + 1 : ℕ) : ℝ) * x ≤ (1 + x) ^ (m + 1) :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) (m + 1)
    have hlhs : 1 + ((m + 1 : ℕ) : ℝ) * x = (m : ℝ) * (1 - t) / t := by
      push_cast
      dsimp [x]
      have hne1 : (m : ℝ) + 1 ≠ 0 := ne_of_gt hm1pos
      have hnet : t ≠ 0 := ne_of_gt htpos
      field_simp
      ring
    rw [hlhs, h1x, div_pow, mul_pow] at hbern
    have hdenom : 0 < ((m : ℝ) + 1) ^ (m + 1) * t ^ (m + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbern hdenom.le
    have hne1 : ((m : ℝ) + 1) ^ (m + 1) ≠ 0 := ne_of_gt (by positivity)
    have hnet : t ≠ 0 := ne_of_gt htpos
    have hnetp : t ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hnet
    have hl : ((m : ℝ) * (1 - t) / t) * (((m : ℝ) + 1) ^ (m + 1) * t ^ (m + 1)) =
        (m : ℝ) * (((m : ℝ) + 1) ^ (m + 1) * (t ^ m * (1 - t))) := by
      rw [pow_succ t m]
      field_simp
    have hr : ((m : ℝ) ^ (m + 1) / (((m : ℝ) + 1) ^ (m + 1) * t ^ (m + 1))) *
        (((m : ℝ) + 1) ^ (m + 1) * t ^ (m + 1)) =
        (m : ℝ) * (m : ℝ) ^ m := by
      field_simp
      rw [pow_succ (m : ℝ) m]
      ring
    rw [hl, hr] at hmul
    exact le_of_mul_le_mul_left hmul hmpos

private lemma unit_circle_weighted_factor_bound (m : ℕ) (hm : 1 ≤ m) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖1 + w‖ ^ (2 * m) * ‖1 - w‖ ^ 2 ≤
      (4 : ℝ) ^ (m + 1) * (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1) := by
  have hpar := unit_circle_parallelogram_sq hw
  set t : ℝ := ‖1 + w‖ ^ 2 / 4
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have h1mt : 1 - t = ‖1 - w‖ ^ 2 / 4 := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by
    have : 0 ≤ 1 - t := by rw [h1mt]; positivity
    linarith
  have hrew : ‖1 + w‖ ^ (2 * m) * ‖1 - w‖ ^ 2 = (4 : ℝ) ^ (m + 1) * (t ^ m * (1 - t)) := by
    have hplus : ‖1 + w‖ ^ 2 = 4 * t := by dsimp [t]; ring
    have hminus : ‖1 - w‖ ^ 2 = 4 * (1 - t) := by linarith
    rw [pow_mul ‖1 + w‖ 2 m, hplus, hminus, mul_pow, pow_succ (4 : ℝ) m]
    ring
  rw [hrew]
  have ham := bernoulli_weighted_amgm m hm ht0 ht1
  have hpos : 0 < ((m : ℝ) + 1) ^ (m + 1) := by positivity
  rw [le_div_iff₀ hpos]
  calc
    (4 : ℝ) ^ (m + 1) * (t ^ m * (1 - t)) * ((m : ℝ) + 1) ^ (m + 1)
        = (4 : ℝ) ^ (m + 1) * (((m : ℝ) + 1) ^ (m + 1) * (t ^ m * (1 - t))) := by ring
    _ ≤ (4 : ℝ) ^ (m + 1) * (m : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left ham (by positivity)

private lemma mod_mul_pow_decomp {P H M Q : ℤ[X]} {m : ℤ} {h : ℕ}
    (hm : m ≠ 0) (hH : H.natDegree ≤ h) (hM : M.natDegree + P.natDegree ≤ h)
    (hmod : H = C m * Q + P * M) :
    ∀ n : ℕ, 1 ≤ n → ∃ Qn Mn : ℤ[X],
      Qn.natDegree ≤ n * h ∧
      Mn.natDegree + P.natDegree ≤ n * h ∧
      H ^ n = C (m ^ n) * Qn + P * Mn := by
  have hQdeg : Q.natDegree ≤ h := by
    have hPM : (P * M).natDegree ≤ h := natDegree_mul_le.trans (by omega)
    have hCmQ_eq : C m * Q = H - P * M := by rw [hmod]; ring
    have hCmQ : (C m * Q).natDegree ≤ h := by
      rw [hCmQ_eq]
      exact (natDegree_sub_le H (P * M)).trans (max_le hH hPM)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hCmQ ⊢
    intro i hi
    have hci := hCmQ i hi
    rw [coeff_C_mul] at hci
    rcases mul_eq_zero.mp hci with hm0 | hQi
    · exact absurd hm0 hm
    · exact hQi
  intro n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction t with
  | zero =>
    refine ⟨Q, M, by simpa using hQdeg, by simpa using hM, ?_⟩
    simpa using hmod
  | succ t ih =>
    rcases ih with ⟨Qt, Mt, hQt, hMt, hHt⟩
    have hQt_norm : Qt.natDegree ≤ (t + 1) * h := hQt
    have hMt_norm : Mt.natDegree + P.natDegree ≤ (t + 1) * h := hMt
    have hstep : (t + 1 + 1) * h = (t + 1) * h + h := by ring
    refine ⟨Qt * Q, Mt * H + M * (C (m ^ (t + 1)) * Qt), ?_, ?_, ?_⟩
    · calc
        (Qt * Q).natDegree ≤ Qt.natDegree + Q.natDegree := natDegree_mul_le
        _ ≤ (t + 1) * h + h := Nat.add_le_add hQt_norm hQdeg
        _ = (t + 1 + 1) * h := hstep.symm
    · have h1 : (Mt * H).natDegree + P.natDegree ≤ (t + 1) * h + h := by
        calc
          (Mt * H).natDegree + P.natDegree
              ≤ (Mt.natDegree + H.natDegree) + P.natDegree :=
                Nat.add_le_add_right natDegree_mul_le _
          _ = (Mt.natDegree + P.natDegree) + H.natDegree := by ring
          _ ≤ (t + 1) * h + h := Nat.add_le_add hMt_norm hH
      have h2 : (M * (C (m ^ (t + 1)) * Qt)).natDegree + P.natDegree ≤ (t + 1) * h + h := by
        have hc : (C (m ^ (t + 1)) * Qt).natDegree ≤ Qt.natDegree := natDegree_C_mul_le _ _
        calc
          (M * (C (m ^ (t + 1)) * Qt)).natDegree + P.natDegree
              ≤ (M.natDegree + (C (m ^ (t + 1)) * Qt).natDegree) + P.natDegree :=
                Nat.add_le_add_right natDegree_mul_le _
          _ ≤ (M.natDegree + Qt.natDegree) + P.natDegree :=
                Nat.add_le_add_right (Nat.add_le_add_left hc _) _
          _ = Qt.natDegree + (M.natDegree + P.natDegree) := by ring
          _ ≤ (t + 1) * h + h := Nat.add_le_add hQt_norm hM
      calc
        (Mt * H + M * (C (m ^ (t + 1)) * Qt)).natDegree + P.natDegree
            ≤ max (Mt * H).natDegree (M * (C (m ^ (t + 1)) * Qt)).natDegree + P.natDegree :=
              Nat.add_le_add_right (natDegree_add_le _ _) _
        _ ≤ (t + 1) * h + h := by
              rcases le_total (Mt * H).natDegree (M * (C (m ^ (t + 1)) * Qt)).natDegree with hle | hle
              · rwa [max_eq_right hle]
              · rwa [max_eq_left hle]
        _ = (t + 1 + 1) * h := hstep.symm
    · rw [pow_succ H (t + 1), hHt, pow_succ m (t + 1), hmod]
      simp only [map_mul]
      ring

private lemma binomial_sign_natDegree_le (s : ℤ) (k : ℕ) :
    (1 + C s * X ^ k : ℤ[X]).natDegree ≤ k ∧ (1 - C s * X ^ k : ℤ[X]).natDegree ≤ k := by
  have h1 : (1 : ℤ[X]).natDegree ≤ k := by simp
  have h2 : (C s * X ^ k : ℤ[X]).natDegree ≤ k :=
    (natDegree_C_mul_le s (X ^ k)).trans (by simp)
  exact ⟨(natDegree_add_le _ _).trans (max_le h1 h2),
    (natDegree_sub_le _ _).trans (max_le h1 h2)⟩

private theorem two_factor_weighted_mahler_pow_bound {P M Q : ℤ[X]} {m k r : ℕ} {u v : ℤ}
    (hP : IsLehmerCandidate P) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (hM : M.natDegree + P.natDegree ≤ k + r)
    (hmod : (1 + C u * X ^ k) * (1 + C v * X ^ r) = C (m : ℤ) * Q + P * M) :
    (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (k + r) := by
  set H : ℤ[X] := (1 + C u * X ^ k) * (1 + C v * X ^ r)
  set K : ℤ[X] := (1 - C u * X ^ k) * (1 - C v * X ^ r)
  set h : ℕ := k + r
  have hHdeg : H.natDegree ≤ h :=
    natDegree_mul_le.trans (Nat.add_le_add (binomial_sign_natDegree_le u k).1
      (binomial_sign_natDegree_le v r).1)
  have hKdeg : K.natDegree ≤ h :=
    natDegree_mul_le.trans (Nat.add_le_add (binomial_sign_natDegree_le u k).2
      (binomial_sign_natDegree_le v r).2)
  have hK2deg : (K ^ 2).natDegree ≤ 2 * h := by
    rw [sq]; exact natDegree_mul_le.trans (by omega)
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  obtain ⟨Qn, Mn, hQn, hMn, hHpow⟩ :=
    mod_mul_pow_decomp hmZ hHdeg hM hmod (2 * m) (by omega)
  set F : ℤ[X] := H ^ (2 * m) * K ^ 2
  have hFdeg : F.natDegree ≤ (2 * m + 2) * h := by
    have hH2m : (H ^ (2 * m)).natDegree ≤ 2 * m * h := by
      have := Polynomial.natDegree_pow_le (p := H) (n := 2 * m)
      nlinarith
    refine natDegree_mul_le.trans ?_
    nlinarith
  have hFmod : F = C (((m : ℤ) ^ (2 * m))) * (Qn * K ^ 2) + P * (Mn * K ^ 2) := by
    dsimp [F]
    rw [hHpow]
    ring
  have hFMdeg : (Mn * K ^ 2).natDegree + P.natDegree ≤ (2 * m + 2) * h := by
    have := natDegree_mul_le (p := Mn) (q := K ^ 2)
    nlinarith
  have hdvd := pow_dvd_resultant_of_mod_mul P F (Mn * K ^ 2) (Qn * K ^ 2)
    ((m : ℤ) ^ (2 * m)) ((2 * m + 2) * h) hFMdeg hFmod
  have huC2 : ((u : ℂ) ^ 2) = 1 := by exact_mod_cast hu
  have hvC2 : ((v : ℂ) ^ 2) = 1 := by exact_mod_cast hv
  have hu_norm : ‖(u : ℂ)‖ = 1 := by
    have : ‖(u : ℂ)‖ ^ 2 = 1 := by rw [← norm_pow, huC2, norm_one]
    nlinarith [norm_nonneg (u : ℂ)]
  have hv_norm : ‖(v : ℂ)‖ = 1 := by
    have : ‖(v : ℂ)‖ ^ 2 = 1 := by rw [← norm_pow, hvC2, norm_one]
    nlinarith [norm_nonneg (v : ℂ)]
  have hevalF : ∀ z : ℂ, (F.map (Int.castRingHom ℂ)).eval z =
      ((1 + (u : ℂ) * z ^ k) * (1 + (v : ℂ) * z ^ r)) ^ (2 * m) *
        ((1 - (u : ℂ) * z ^ k) * (1 - (v : ℂ) * z ^ r)) ^ 2 := by
    intro z
    simp [F, H, K]
  have hne : P.resultant F P.natDegree ((2 * m + 2) * h) ≠ 0 := by
    refine resultant_ne_zero_of_cyclotomic_roots hP hFdeg ?_
    intro z hz
    rw [hevalF z] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · have h1base : (1 + (u : ℂ) * z ^ k) * (1 + (v : ℂ) * z ^ r) = 0 := by
        by_contra hne0
        exact pow_ne_zero (2 * m) hne0 h1
      rcases mul_eq_zero.mp h1base with ha | hb
      · refine ⟨2 * k, by omega, ?_⟩
        have hzk : (u : ℂ) * z ^ k = -1 := eq_neg_of_add_eq_zero_right ha
        calc
          z ^ (2 * k) = 1 * (z ^ k) ^ 2 := by rw [pow_mul', one_mul]
          _ = ((u : ℂ) * z ^ k) ^ 2 := by rw [mul_pow, huC2]
          _ = 1 := by rw [hzk]; norm_num
      · refine ⟨2 * r, by omega, ?_⟩
        have hzr : (v : ℂ) * z ^ r = -1 := eq_neg_of_add_eq_zero_right hb
        calc
          z ^ (2 * r) = 1 * (z ^ r) ^ 2 := by rw [pow_mul', one_mul]
          _ = ((v : ℂ) * z ^ r) ^ 2 := by rw [mul_pow, hvC2]
          _ = 1 := by rw [hzr]; norm_num
    · have h2base : (1 - (u : ℂ) * z ^ k) * (1 - (v : ℂ) * z ^ r) = 0 := by
        by_contra hne0
        exact pow_ne_zero 2 hne0 h2
      rcases mul_eq_zero.mp h2base with ha | hb
      · refine ⟨2 * k, by omega, ?_⟩
        have hzk : (u : ℂ) * z ^ k = 1 := (sub_eq_zero.mp ha).symm
        calc
          z ^ (2 * k) = 1 * (z ^ k) ^ 2 := by rw [pow_mul', one_mul]
          _ = ((u : ℂ) * z ^ k) ^ 2 := by rw [mul_pow, huC2]
          _ = 1 := by rw [hzk]; norm_num
      · refine ⟨2 * r, by omega, ?_⟩
        have hzr : (v : ℂ) * z ^ r = 1 := (sub_eq_zero.mp hb).symm
        calc
          z ^ (2 * r) = 1 * (z ^ r) ^ 2 := by rw [pow_mul', one_mul]
          _ = ((v : ℂ) * z ^ r) ^ 2 := by rw [mul_pow, hvC2]
          _ = 1 := by rw [hzr]; norm_num
  have hm2m_pos : (0 : ℤ) < (m : ℤ) ^ (2 * m) := pow_pos (by exact_mod_cast (by omega : 0 < m)) _
  have hlow := pow_le_abs_resultant_of_dvd hm2m_pos hdvd hne
  set B : ℝ := ((4 : ℝ) ^ (m + 1) * (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1)) ^ 2
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hupp := abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P F ((2 * m + 2) * h)
    hP.monic hFdeg hBnonneg (by
      intro z hz
      rw [hevalF z, norm_mul, norm_pow, norm_pow, norm_mul, norm_mul]
      set w₁ : ℂ := (u : ℂ) * z ^ k
      set w₂ : ℂ := (v : ℂ) * z ^ r
      have hw1 : ‖w₁‖ = 1 := by dsimp [w₁]; rw [norm_mul, norm_pow, hu_norm, hz, one_pow, mul_one]
      have hw2 : ‖w₂‖ = 1 := by dsimp [w₂]; rw [norm_mul, norm_pow, hv_norm, hz, one_pow, mul_one]
      have hb1 := unit_circle_weighted_factor_bound m hm hw1
      have hb2 := unit_circle_weighted_factor_bound m hm hw2
      have hrearr : (‖1 + w₁‖ * ‖1 + w₂‖) ^ (2 * m) * (‖1 - w₁‖ * ‖1 - w₂‖) ^ 2 =
          (‖1 + w₁‖ ^ (2 * m) * ‖1 - w₁‖ ^ 2) * (‖1 + w₂‖ ^ (2 * m) * ‖1 - w₂‖ ^ 2) := by
        rw [mul_pow, mul_pow]
        ring
      rw [hrearr]
      set C_bnd : ℝ := (4 : ℝ) ^ (m + 1) * (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1)
      have hC_nonneg : 0 ≤ C_bnd := by dsimp [C_bnd]; positivity
      have hb1' : ‖1 + w₁‖ ^ (2 * m) * ‖1 - w₁‖ ^ 2 ≤ C_bnd := hb1
      have hb2' : ‖1 + w₂‖ ^ (2 * m) * ‖1 - w₂‖ ^ 2 ≤ C_bnd := hb2
      have hB_eq : B = C_bnd * C_bnd := by dsimp [B, C_bnd]; ring
      rw [hB_eq]
      exact mul_le_mul hb1' hb2' (by positivity) hC_nonneg)
  have hcomb : (((m : ℤ) ^ (2 * m) : ℤ) : ℝ) ^ P.natDegree ≤
      B ^ P.natDegree * (intMahlerMeasure P) ^ ((2 * m + 2) * h) := hlow.trans hupp
  set d : ℕ := P.natDegree
  have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1posR : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hcast : (((m : ℤ) ^ (2 * m) : ℤ) : ℝ) ^ d = ((m : ℝ) ^ m) ^ (2 * d) := by
    push_cast
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hcast] at hcomb
  have hBpow : B ^ d = ((4 : ℝ) ^ d) ^ (2 * m + 2) * ((m : ℝ) ^ m) ^ (2 * d) /
      (((m : ℝ) + 1) ^ d) ^ (2 * m + 2) := by
    dsimp [B]
    rw [← pow_mul, div_pow, mul_pow]
    congr 1
    · congr 1
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    · rw [← pow_mul, ← pow_mul]
      congr 1
      ring
  rw [hBpow] at hcomb
  have hden_pos : 0 < (((m : ℝ) + 1) ^ d) ^ (2 * m + 2) := by positivity
  have hmul1 := mul_le_mul_of_nonneg_right hcomb hden_pos.le
  have hrhs_simp :
      (((4 : ℝ) ^ d) ^ (2 * m + 2) * ((m : ℝ) ^ m) ^ (2 * d) /
          (((m : ℝ) + 1) ^ d) ^ (2 * m + 2) * (intMahlerMeasure P) ^ ((2 * m + 2) * h)) *
          (((m : ℝ) + 1) ^ d) ^ (2 * m + 2) =
        ((m : ℝ) ^ m) ^ (2 * d) *
          (((4 : ℝ) ^ d) ^ (2 * m + 2) * ((intMahlerMeasure P) ^ h) ^ (2 * m + 2)) := by
    have hne_den : (((m : ℝ) + 1) ^ d) ^ (2 * m + 2) ≠ 0 := ne_of_gt hden_pos
    rw [pow_mul' (intMahlerMeasure P) (2 * m + 2) h]
    field_simp
  rw [hrhs_simp] at hmul1
  have hm2d_pos : 0 < ((m : ℝ) ^ m) ^ (2 * d) := by positivity
  have hcancel := le_of_mul_le_mul_left hmul1 hm2d_pos
  have h4pos : 0 < ((4 : ℝ) ^ d) ^ (2 * m + 2) := by positivity
  have hdiv : ((((m : ℝ) + 1) / 4) ^ d) ^ (2 * m + 2) ≤
      ((intMahlerMeasure P) ^ h) ^ (2 * m + 2) := by
    rw [div_pow, div_pow, div_le_iff₀ h4pos]
    simpa [mul_comm] using hcancel
  exact le_of_pow_le_pow_pos (by omega : 1 ≤ 2 * m + 2)
    (pow_nonneg hP.intMahlerMeasure_pos.le h) hdiv

/-! ## Constructive Bilu-free infinite two-class families and sharpening of `c_{5, 4, 2}` -/

/-- **Constructive Two-Class Family `(m - 1, 2)` (`m ≥ 1`)**:
Multiplying `(1 - X^2) P(X) ≡ (1 - X + X^2)(1 - X^d) (mod m)` by `1 + X` yields
`(1 + X^3)(1 - X^d)`, giving `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 3)` for all even `d ≥ 2`. -/
theorem alternating_class_minus_one_two_weighted_pow_bound {m : ℕ} {P : ℤ[X]}
    (hm : 1 ≤ m) (hP : InAlternatingResidueClass (m : ℤ) ((m : ℤ) - 1) 2 P)
    (heven : Even P.natDegree) :
    (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 3) := by
  have ha : (m : ℤ) ∣ (((m : ℤ) - 1) - (-1)) := ⟨1, by ring⟩
  have hb : (m : ℤ) ∣ ((2 : ℤ) - 1 - 1) := ⟨0, by ring⟩
  obtain ⟨Q, hQ⟩ := alternating_residue_class_mod_decomp hP heven ha hb
  have hmul : (1 + C (1 : ℤ) * X ^ 3) * (1 + C (-1 : ℤ) * X ^ P.natDegree) =
      C (m : ℤ) * ((1 + X) * Q) + P * ((1 + X) * (1 - X ^ 2)) := by
    have h1 := congrArg (fun F : ℤ[X] ↦ (1 + X) * F) hQ
    calc
      (1 + C (1 : ℤ) * X ^ 3) * (1 + C (-1 : ℤ) * X ^ P.natDegree)
          = (1 + X) * ((1 + C (-1 : ℤ) * X + C (1 : ℤ) * X ^ 2) -
              X ^ P.natDegree * (C (1 : ℤ) + C (-1 : ℤ) * X + X ^ 2)) := by
            simp only [map_one, map_neg]
            ring
      _ = (1 + X) * (C (m : ℤ) * Q + P * (1 - X ^ 2)) := h1
      _ = C (m : ℤ) * ((1 + X) * Q) + P * ((1 + X) * (1 - X ^ 2)) := by ring
  have hMdeg : ((1 + X) * (1 - X ^ 2) : ℤ[X]).natDegree + P.natDegree ≤ 3 + P.natDegree := by
    have h1 : (1 + X : ℤ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have h2 : (1 - X ^ 2 : ℤ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h12 := natDegree_mul_le (p := (1 + X : ℤ[X])) (q := (1 - X ^ 2 : ℤ[X]))
    omega
  simpa [Nat.add_comm 3 P.natDegree] using
    two_factor_weighted_mahler_pow_bound hP.1 hm (by omega : 1 ≤ 3)
      (by have := hP.1.twoLeDeg; omega : 1 ≤ P.natDegree)
      (by norm_num : (1 : ℤ) ^ 2 = 1) (by norm_num : (-1 : ℤ) ^ 2 = 1) hMdeg hmul

/-- **Constructive Two-Class Family `(1, 2)` (`m ≥ 1`)**:
Multiplying `(1 - X^2) P(X) ≡ (1 + X + X^2)(1 - X^d) (mod m)` by `1 - X` yields
`(1 - X^3)(1 - X^d)`, giving `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 3)` for all even `d ≥ 2`. -/
theorem alternating_class_one_two_weighted_pow_bound {m : ℕ} {P : ℤ[X]}
    (hm : 1 ≤ m) (hP : InAlternatingResidueClass (m : ℤ) 1 2 P)
    (heven : Even P.natDegree) :
    (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 3) := by
  have ha : (m : ℤ) ∣ ((1 : ℤ) - 1) := ⟨0, by ring⟩
  have hb : (m : ℤ) ∣ ((2 : ℤ) - 1 - 1) := ⟨0, by ring⟩
  obtain ⟨Q, hQ⟩ := alternating_residue_class_mod_decomp hP heven ha hb
  have hmul : (1 + C (-1 : ℤ) * X ^ 3) * (1 + C (-1 : ℤ) * X ^ P.natDegree) =
      C (m : ℤ) * ((1 - X) * Q) + P * ((1 - X) * (1 - X ^ 2)) := by
    have h1 := congrArg (fun F : ℤ[X] ↦ (1 - X) * F) hQ
    calc
      (1 + C (-1 : ℤ) * X ^ 3) * (1 + C (-1 : ℤ) * X ^ P.natDegree)
          = (1 - X) * ((1 + C (1 : ℤ) * X + C (1 : ℤ) * X ^ 2) -
              X ^ P.natDegree * (C (1 : ℤ) + C (1 : ℤ) * X + X ^ 2)) := by
            simp only [map_one, map_neg]
            ring
      _ = (1 - X) * (C (m : ℤ) * Q + P * (1 - X ^ 2)) := h1
      _ = C (m : ℤ) * ((1 - X) * Q) + P * ((1 - X) * (1 - X ^ 2)) := by ring
  have hMdeg : ((1 - X) * (1 - X ^ 2) : ℤ[X]).natDegree + P.natDegree ≤ 3 + P.natDegree := by
    have h1 : (1 - X : ℤ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h2 : (1 - X ^ 2 : ℤ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h12 := natDegree_mul_le (p := (1 - X : ℤ[X])) (q := (1 - X ^ 2 : ℤ[X]))
    omega
  simpa [Nat.add_comm 3 P.natDegree] using
    two_factor_weighted_mahler_pow_bound hP.1 hm (by omega : 1 ≤ 3)
      (by have := hP.1.twoLeDeg; omega : 1 ≤ P.natDegree)
      (by norm_num : (-1 : ℤ) ^ 2 = 1) (by norm_num : (-1 : ℤ) ^ 2 = 1) hMdeg hmul

/-- **Constructive Two-Class Family `(0, 2)` (`m ≥ 1`)**:
`(1 - X^2) P(X) ≡ (1 + X^2)(1 - X^d) (mod m)`, giving `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 2)`. -/
theorem alternating_class_zero_two_weighted_pow_bound {m : ℕ} {P : ℤ[X]}
    (hm : 1 ≤ m) (hP : InAlternatingResidueClass (m : ℤ) 0 2 P)
    (heven : Even P.natDegree) :
    (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 2) := by
  have ha : (m : ℤ) ∣ ((0 : ℤ) - 0) := ⟨0, by ring⟩
  have hb : (m : ℤ) ∣ ((2 : ℤ) - 1 - 1) := ⟨0, by ring⟩
  obtain ⟨Q, hQ⟩ := alternating_residue_class_mod_decomp hP heven ha hb
  have hmul : (1 + C (1 : ℤ) * X ^ 2) * (1 + C (-1 : ℤ) * X ^ P.natDegree) =
      C (m : ℤ) * Q + P * (1 - X ^ 2) := by
    calc
      (1 + C (1 : ℤ) * X ^ 2) * (1 + C (-1 : ℤ) * X ^ P.natDegree)
          = (1 + C (0 : ℤ) * X + C (1 : ℤ) * X ^ 2) -
              X ^ P.natDegree * (C (1 : ℤ) + C (0 : ℤ) * X + X ^ 2) := by
            simp only [map_zero, map_one, map_neg]
            ring
      _ = C (m : ℤ) * Q + P * (1 - X ^ 2) := hQ
  have hMdeg : (1 - X ^ 2 : ℤ[X]).natDegree + P.natDegree ≤ 2 + P.natDegree := by
    have h2 : (1 - X ^ 2 : ℤ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    omega
  simpa [Nat.add_comm 2 P.natDegree] using
    two_factor_weighted_mahler_pow_bound hP.1 hm (by omega : 1 ≤ 2)
      (by have := hP.1.twoLeDeg; omega : 1 ≤ P.natDegree)
      (by norm_num : (1 : ℤ) ^ 2 = 1) (by norm_num : (-1 : ℤ) ^ 2 = 1) hMdeg hmul

/-- **Constructive Two-Class Family `(m - 1, 1)` (`m ≥ 1`)**:
`(1 - X^2) P(X) ≡ (1 - X)(1 + X^(d + 1)) (mod m)`, giving
`(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 2)` for all even `d ≥ 2`. -/
theorem alternating_class_minus_one_one_weighted_pow_bound {m : ℕ} {P : ℤ[X]}
    (hm : 1 ≤ m) (hP : InAlternatingResidueClass (m : ℤ) ((m : ℤ) - 1) 1 P)
    (heven : Even P.natDegree) :
    (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 2) := by
  have ha : (m : ℤ) ∣ (((m : ℤ) - 1) - (-1)) := ⟨1, by ring⟩
  have hb : (m : ℤ) ∣ ((1 : ℤ) - 1 - 0) := ⟨0, by ring⟩
  obtain ⟨Q, hQ⟩ := alternating_residue_class_mod_decomp hP heven ha hb
  have hmul : (1 + C (-1 : ℤ) * X ^ 1) * (1 + C (1 : ℤ) * X ^ (P.natDegree + 1)) =
      C (m : ℤ) * Q + P * (1 - X ^ 2) := by
    calc
      (1 + C (-1 : ℤ) * X ^ 1) * (1 + C (1 : ℤ) * X ^ (P.natDegree + 1))
          = (1 + C (-1 : ℤ) * X + C (0 : ℤ) * X ^ 2) -
              X ^ P.natDegree * (C (0 : ℤ) + C (-1 : ℤ) * X + X ^ 2) := by
            rw [pow_succ X P.natDegree]
            simp only [map_zero, map_one, map_neg, pow_one]
            ring
      _ = C (m : ℤ) * Q + P * (1 - X ^ 2) := hQ
  have hMdeg : (1 - X ^ 2 : ℤ[X]).natDegree + P.natDegree ≤ 1 + (P.natDegree + 1) := by
    have h2 : (1 - X ^ 2 : ℤ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    omega
  have hres := two_factor_weighted_mahler_pow_bound hP.1 hm (by omega : 1 ≤ 1)
    (by omega : 1 ≤ P.natDegree + 1)
    (by norm_num : (-1 : ℤ) ^ 2 = 1) (by norm_num : (1 : ℤ) ^ 2 = 1) hMdeg hmul
  have hadd : 1 + (P.natDegree + 1) = P.natDegree + 2 := by omega
  rwa [hadd] at hres

/-- **Massive Sharpening of Jha–Thangadurai's Flagship Two-Class Constant `c_{5, 4, 2}`**
(`arXiv:2610.33631v1`, `Theorem 1.3` and `Theorem 7.1`):
For every even-degree `P ∈ 𝒫_{5, 4, 2}`,
* `(3 / 2)^d ≤ M(P)^(d + 3)`;
* unconditionally for all even `d ≥ 2`, `9 / 4 ≤ M(P)^5` (`M(P) ≥ (3 / 2)^(2 / 5) ≈ 1.176079`);
* for all even `d ≥ 4`, `81 / 16 ≤ M(P)^7` (`M(P) ≥ (3 / 2)^(4 / 7) ≈ 1.260727`);
* for all even `d ≥ 6`, `9 / 4 ≤ M(P)^3` (`M(P) ≥ (3 / 2)^(2 / 3) ≈ 1.310371`, strictly beating
  Jha–Thangadurai's `(976 / 975)^(1/3)` since `976 / 975 < 9 / 4`). -/
theorem alternating_mod_five_four_two_flagship_bounds {P : ℤ[X]}
    (hP : InAlternatingResidueClass 5 4 2 P) (heven : Even P.natDegree) :
    ((3 : ℝ) / 2) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 3) ∧
      (9 : ℝ) / 4 ≤ (intMahlerMeasure P) ^ 5 ∧
      (4 ≤ P.natDegree → (81 : ℝ) / 16 ≤ (intMahlerMeasure P) ^ 7) ∧
      (6 ≤ P.natDegree → (9 : ℝ) / 4 ≤ (intMahlerMeasure P) ^ 3 ∧ (976 : ℝ) / 975 < 9 / 4) := by
  have hbase : (((5 : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 3) :=
    alternating_class_minus_one_two_weighted_pow_bound (m := 5) (by omega)
      (by simpa using hP) heven
  have h32 : ((5 : ℝ) + 1) / 4 = (3 : ℝ) / 2 := by norm_num
  rw [h32] at hbase
  set d : ℕ := P.natDegree
  have hd2 : 2 ≤ d := hP.1.twoLeDeg
  have hM1 : 1 ≤ intMahlerMeasure P := hP.1.one_lt_intMahlerMeasure.le
  have hM0 : 0 ≤ intMahlerMeasure P := hP.1.intMahlerMeasure_pos.le
  refine ⟨hbase, ?_, ?_, ?_⟩
  · have hpow2 : (((3 : ℝ) / 2) ^ d) ^ 2 ≤ ((intMahlerMeasure P) ^ (d + 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    have hl : (((3 : ℝ) / 2) ^ d) ^ 2 = ((9 : ℝ) / 4) ^ d := by
      rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
    have hr : ((intMahlerMeasure P) ^ (d + 3)) ^ 2 ≤ ((intMahlerMeasure P) ^ 5) ^ d := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hM1 (by omega : (d + 3) * 2 ≤ 5 * d)
    rw [hl] at hpow2
    exact le_of_pow_le_pow_pos (by omega : 1 ≤ d) (pow_nonneg hM0 5) (hpow2.trans hr)
  · intro hd4
    have hpow4 : (((3 : ℝ) / 2) ^ d) ^ 4 ≤ ((intMahlerMeasure P) ^ (d + 3)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hbase 4
    have hl : (((3 : ℝ) / 2) ^ d) ^ 4 = ((81 : ℝ) / 16) ^ d := by
      rw [← pow_mul, mul_comm d 4, pow_mul]; norm_num
    have hr : ((intMahlerMeasure P) ^ (d + 3)) ^ 4 ≤ ((intMahlerMeasure P) ^ 7) ^ d := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hM1 (by omega : (d + 3) * 4 ≤ 7 * d)
    rw [hl] at hpow4
    exact le_of_pow_le_pow_pos (by omega : 1 ≤ d) (pow_nonneg hM0 7) (hpow4.trans hr)
  · intro hd6
    refine ⟨?_, by norm_num⟩
    have hpow2 : (((3 : ℝ) / 2) ^ d) ^ 2 ≤ ((intMahlerMeasure P) ^ (d + 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    have hl : (((3 : ℝ) / 2) ^ d) ^ 2 = ((9 : ℝ) / 4) ^ d := by
      rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
    have hr : ((intMahlerMeasure P) ^ (d + 3)) ^ 2 ≤ ((intMahlerMeasure P) ^ 3) ^ d := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hM1 (by omega : (d + 3) * 2 ≤ 3 * d)
    rw [hl] at hpow2
    exact le_of_pow_le_pow_pos (by omega : 1 ≤ d) (pow_nonneg hM0 3) (hpow2.trans hr)

/-! ## Independent-phase and triangle-bound single-lift barriers -/

/-- **Coprime Single Linear-Lift Independent Sign-Torus Barrier (`3 ≤ m ≤ 6`)**:
For every modulus `m ∈ {3, 4, 5, 6}` and every integer `k` coprime to `m`, any integer linear
auxiliary lift `(u + u_lin z) + w (v + v_lin z)` congruent modulo `m` to
`k ((1 + 2 z) - w (2 + z))` has maximum at least `m` already on the independent four-point sign
torus `z, w ∈ {1, -1}` (`max (|u + u_lin| + |v + v_lin|) (|u - u_lin| + |v - v_lin|) ≥ m`). Hence
the independent-phase `𝕋²` supremum method on a single linear lift cannot yield a nontrivial (`> 1`)
Mahler measure bound for `m ≤ 6` (without ruling out fixed-degree coupled evaluation along
`w = z^d`). -/
theorem single_linear_lift_torus_barrier_le_six {m k u u_lin v v_lin : ℤ}
    (hm_low : 3 ≤ m) (hm_high : m ≤ 6) (hcop : IsCoprime k m)
    (hu : m ∣ (u - k)) (hulin : m ∣ (u_lin - 2 * k))
    (hv : m ∣ (v + 2 * k)) (hvlin : m ∣ (v_lin + k)) :
    m ≤ max (|u + u_lin| + |v + v_lin|) (|u - u_lin| + |v - v_lin|) := by
  by_contra hlt
  have hplus : |u + u_lin| + |v + v_lin| < m :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hlt)
  have hminus : |u - u_lin| + |v - v_lin| < m :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hlt)
  clear hlt
  have ha1 := le_abs_self (u + u_lin)
  have ha2 := neg_le_abs (u + u_lin)
  have hb1 := le_abs_self (v + v_lin)
  have hb2 := neg_le_abs (v + v_lin)
  have hc1 := le_abs_self (u - u_lin)
  have hc2 := neg_le_abs (u - u_lin)
  have hd1 := le_abs_self (v - v_lin)
  have hd2 := neg_le_abs (v - v_lin)
  have hnk : ¬ (m ∣ k) := by
    intro hdvd
    rcases hcop with ⟨a, b, hab⟩
    rcases hdvd with ⟨q, rfl⟩
    have hm1 : m ∣ (1 : ℤ) := ⟨a * q + b, by linarith⟩
    have : m ≤ 1 := Int.le_of_dvd zero_lt_one hm1
    omega
  have hnk2 : m = 4 ∨ m = 6 → ¬ (2 ∣ k) := by
    intro hmev hdvd2
    rcases hcop with ⟨a, b, hab⟩
    rcases hdvd2 with ⟨q, rfl⟩
    rcases hmev with rfl | rfl
    · have h2 : (2 : ℤ) ∣ 1 := ⟨a * q + 2 * b, by linarith⟩
      have := Int.le_of_dvd zero_lt_one h2
      omega
    · have h2 : (2 : ℤ) ∣ 1 := ⟨a * q + 3 * b, by linarith⟩
      have := Int.le_of_dvd zero_lt_one h2
      omega
  have hnk3 : m = 6 → ¬ (3 ∣ k) := by
    intro hm6 hdvd3
    subst hm6
    rcases hcop with ⟨a, b, hab⟩
    rcases hdvd3 with ⟨q, rfl⟩
    have h3 : (3 : ℤ) ∣ 1 := ⟨a * q + 2 * b, by linarith⟩
    have := Int.le_of_dvd zero_lt_one h3
    omega
  rcases hu with ⟨qu, hqu⟩
  rcases hulin with ⟨qul, hqul⟩
  rcases hv with ⟨qv, hqv⟩
  rcases hvlin with ⟨qvl, hqvl⟩
  have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · have hrem : k % 3 ≠ 0 := fun h ↦ hnk (Int.dvd_of_emod_eq_zero h)
    set qk : ℤ := k / 3
    set r : ℤ := k % 3
    have hk_eq : k = 3 * qk + r := by dsimp [qk, r]; omega
    have hr_cases : r = 1 ∨ r = 2 := by omega
    set qu' : ℤ := qu + qk
    set qul' : ℤ := qul + 2 * qk
    set qv' : ℤ := qv - 2 * qk
    set qvl' : ℤ := qvl - qk
    have hu' : u = 3 * qu' + r := by dsimp [qu']; linarith
    have hul' : u_lin = 3 * qul' + 2 * r := by dsimp [qul']; linarith
    have hv' : v = 3 * qv' - 2 * r := by dsimp [qv']; linarith
    have hvl' : v_lin = 3 * qvl' - r := by dsimp [qvl']; linarith
    rcases hr_cases with hr1 | hr2 <;> omega
  · have hrem2 : k % 2 ≠ 0 := fun h ↦ (hnk2 (Or.inl rfl)) (Int.dvd_of_emod_eq_zero h)
    set qk : ℤ := k / 4
    set r : ℤ := k % 4
    have hk_eq : k = 4 * qk + r := by dsimp [qk, r]; omega
    have hr_cases : r = 1 ∨ r = 3 := by omega
    set qu' : ℤ := qu + qk
    set qul' : ℤ := qul + 2 * qk
    set qv' : ℤ := qv - 2 * qk
    set qvl' : ℤ := qvl - qk
    have hu' : u = 4 * qu' + r := by dsimp [qu']; linarith
    have hul' : u_lin = 4 * qul' + 2 * r := by dsimp [qul']; linarith
    have hv' : v = 4 * qv' - 2 * r := by dsimp [qv']; linarith
    have hvl' : v_lin = 4 * qvl' - r := by dsimp [qvl']; linarith
    rcases hr_cases with hr1 | hr3 <;> omega
  · have hrem5 : k % 5 ≠ 0 := fun h ↦ hnk (Int.dvd_of_emod_eq_zero h)
    set qk : ℤ := k / 5
    set r : ℤ := k % 5
    have hk_eq : k = 5 * qk + r := by dsimp [qk, r]; omega
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    set qu' : ℤ := qu + qk
    set qul' : ℤ := qul + 2 * qk
    set qv' : ℤ := qv - 2 * qk
    set qvl' : ℤ := qvl - qk
    have hu' : u = 5 * qu' + r := by dsimp [qu']; linarith
    have hul' : u_lin = 5 * qul' + 2 * r := by dsimp [qul']; linarith
    have hv' : v = 5 * qv' - 2 * r := by dsimp [qv']; linarith
    have hvl' : v_lin = 5 * qvl' - r := by dsimp [qvl']; linarith
    rcases hr_cases with hr1 | hr2 | hr3 | hr4 <;> omega
  · have hrem2 : k % 2 ≠ 0 := fun h ↦ (hnk2 (Or.inr rfl)) (Int.dvd_of_emod_eq_zero h)
    have hrem3 : k % 3 ≠ 0 := fun h ↦ (hnk3 rfl) (Int.dvd_of_emod_eq_zero h)
    set qk : ℤ := k / 6
    set r : ℤ := k % 6
    have hk_eq : k = 6 * qk + r := by dsimp [qk, r]; omega
    have hr_cases : r = 1 ∨ r = 5 := by omega
    set qu' : ℤ := qu + qk
    set qul' : ℤ := qul + 2 * qk
    set qv' : ℤ := qv - 2 * qk
    set qvl' : ℤ := qvl - qk
    have hu' : u = 6 * qu' + r := by dsimp [qu']; linarith
    have hul' : u_lin = 6 * qul' + 2 * r := by dsimp [qul']; linarith
    have hv' : v = 6 * qv' - 2 * r := by dsimp [qv']; linarith
    have hvl' : v_lin = 6 * qvl' - r := by dsimp [qvl']; linarith
    rcases hr_cases with hr1 | hr5 <;> omega

/-- **Unmultiplied Quadratic-Lift Independent-Phase / Triangle-Bound Barrier for `(5, 4, 2)`**:
For any integer `k` with `5 ∤ k`, any single unmultiplied quadratic pair `(U, V)`
(`U(X) = u_zero + u_one X + u_two X^2`, `V(X) = v_zero + v_one X + v_two X^2`) congruent modulo
`5` to `(k (1 - X + X^2), k (1 - X + X^2))` satisfies
`5 ≤ max (max (|U(1)| + |V(1)|) (|U(-1)| + |V(-1)|)) (|u_one| + |v_one|)`. Thus the
independent-phase `𝕋²` supremum or triangle bound `‖U(z)‖ + ‖V(z)‖` on a single unmultiplied
quadratic lift cannot yield a nontrivial (`> 1`) Mahler measure bound on `𝒫_{5, 4, 2}` (this does
not rule out fixed-degree coupled evaluation along `w = z^d`, e.g., `d = 2` where
`(1 - z + z^2)(1 - z^2)` has unit-circle supremum `≤ 4 < 5`). -/
theorem unmultiplied_quadratic_lift_mod_five_barrier
    {k u_zero u_one u_two v_zero v_one v_two : ℤ}
    (hk : ¬ ((5 : ℤ) ∣ k))
    (hu_zero : (5 : ℤ) ∣ (u_zero - k))
    (hu_one : (5 : ℤ) ∣ (u_one + k))
    (hu_two : (5 : ℤ) ∣ (u_two - k))
    (hv_zero : (5 : ℤ) ∣ (v_zero - k))
    (hv_one : (5 : ℤ) ∣ (v_one + k))
    (hv_two : (5 : ℤ) ∣ (v_two - k)) :
    (5 : ℤ) ≤
      max
        (max (|u_zero + u_one + u_two| + |v_zero + v_one + v_two|)
             (|u_zero - u_one + u_two| + |v_zero - v_one + v_two|))
        (|u_one| + |v_one|) := by
  by_contra hlt
  have h12 : max (|u_zero + u_one + u_two| + |v_zero + v_one + v_two|)
      (|u_zero - u_one + u_two| + |v_zero - v_one + v_two|) < 5 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hlt)
  have h1 : |(u_zero + u_two) + u_one| + |(v_zero + v_two) + v_one| < 5 := by
    have := lt_of_le_of_lt (le_max_left _ _) h12
    simpa [add_assoc, add_left_comm, add_comm] using this
  have h2 : |(u_zero + u_two) - u_one| + |(v_zero + v_two) - v_one| < 5 := by
    have := lt_of_le_of_lt (le_max_right _ _) h12
    have hr1 : u_zero - u_one + u_two = (u_zero + u_two) - u_one := by ring
    have hr2 : v_zero - v_one + v_two = (v_zero + v_two) - v_one := by ring
    rwa [hr1, hr2] at this
  have h3 : |u_one| + |v_one| < 5 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hlt)
  clear hlt h12
  set u_sum : ℤ := u_zero + u_two
  set v_sum : ℤ := v_zero + v_two
  have ha1 := le_abs_self (u_sum + u_one)
  have ha2 := neg_le_abs (u_sum + u_one)
  have hb1 := le_abs_self (v_sum + v_one)
  have hb2 := neg_le_abs (v_sum + v_one)
  have hc1 := le_abs_self (u_sum - u_one)
  have hc2 := neg_le_abs (u_sum - u_one)
  have hd1 := le_abs_self (v_sum - v_one)
  have hd2 := neg_le_abs (v_sum - v_one)
  have he1 := le_abs_self u_one
  have he2 := neg_le_abs u_one
  have hf1 := le_abs_self v_one
  have hf2 := neg_le_abs v_one
  have hrem : k % 5 ≠ 0 := fun h ↦ hk (Int.dvd_of_emod_eq_zero h)
  rcases hu_zero with ⟨a_zero, ha_zero⟩
  rcases hu_one with ⟨a_one, ha_one⟩
  rcases hu_two with ⟨a_two, ha_two⟩
  rcases hv_zero with ⟨b_zero, hb_zero⟩
  rcases hv_one with ⟨b_one, hb_one⟩
  rcases hv_two with ⟨b_two, hb_two⟩
  set qk : ℤ := k / 5
  set r : ℤ := k % 5
  have hk_eq : k = 5 * qk + r := by dsimp [qk, r]; omega
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  set su : ℤ := a_zero + a_two + 2 * qk
  set au : ℤ := a_one - qk
  set sv : ℤ := b_zero + b_two + 2 * qk
  set av : ℤ := b_one - qk
  have hus : u_sum = 5 * su + 2 * r := by dsimp [u_sum, su]; linarith
  have huo : u_one = 5 * au - r := by dsimp [au]; linarith
  have hvs : v_sum = 5 * sv + 2 * r := by dsimp [v_sum, sv]; linarith
  have hvo : v_one = 5 * av - r := by dsimp [av]; linarith
  rcases hr_cases with hr1 | hr2 | hr3 | hr4 <;> omega

end TruthMines.LehmerMahlerCongruenceBounds
