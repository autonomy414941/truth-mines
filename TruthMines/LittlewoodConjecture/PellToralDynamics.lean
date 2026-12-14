import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import TruthMines.LittlewoodConjecture.HomogeneousReductions

/-!
# Quadratic Badly-Approximable Bounds, Pell Unit Towers, and Hyperbolic Toral Orbit Reductions

This module develops the quadratic-irrational and hyperbolic toral-dynamics machinery for
Littlewood's 1930 Conjecture (`LittlewoodStatement` and concrete distinct quadratic pairs such as
`LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`):

1. **Liouville–Legendre Badly-Approximable Theorem for Non-Square Roots**
   (`isBadlyApproxReal_sqrt`, `isBadlyApproxReal_sqrt2`, `isBadlyApproxReal_sqrt3`,
   `littlewoodPair_sqrt2_sqrt3_iff_sl3_positive_cone`): proves that for every `d : ℕ` with
   `¬ IsSquare d`, `Real.sqrt d ∈ Bad(ℝ)` with explicit uniform constant `1 / (2 √d + 1)`,
   certifying non-vacuity of `IsBadlyApproxReal` and linking `(√2, √3)` directly to the positive
   diagonal `SL₃(ℝ) / SL₃(ℤ)` cone criterion.
2. **Pell Unit Towers and Chebyshev Denominator Recurrences**
   (`pell_norm_pow`, `pellDen_chebyshev`, `pellDen_mul_nearestIntDist_sqrt_le`): for any integer
   Pell unit `(u, v)` with `(u² - d v²)² = 1` (`d ≥ 2`, `u, v ≥ 1`), establishes the exact norm
   identity `P_k² - d Q_k² = (u² - d v²)^k`, the second-order recurrence
   `Q_{k+2} = 2 u Q_{k+1} - (u² - d v²) Q_k`, linear lower growth `k ≤ Q_k`, and the uniform
   approximation bound `Q_k · ‖Q_k √d‖ ≤ 1 / (√d + 1)`.
3. **Hyperbolic Toral Endomorphism & Rational/Periodic Orbit-Closure Theorem**
   (`pellToralMap_iter`, `littlewoodPair_sqrt_of_pellToral_rational_closure`,
   `littlewoodPair_sqrt2_sqrt3_of_catMap_rational_closure`): shows that `(Q_k β, Q_{k+1} β)` is
   the forward orbit of `(0, v β)` under the invertible hyperbolic companion map
   `A_{u,ε}(x, y) = (y, 2 u y - ε x)` (`det = ε = ±1`). When `β ∉ ℚ`, invertibility of `A_{u,ε}`
   over `ℤ` prevents any finite iterate from hitting `ℚ² / ℤ²`, so the presence of **even a single
   rational (`A_{u,ε}`-periodic) point** `(q₁, q₂) ∈ ℚ²` in the `𝕋²`-closure of the forward orbit
   forces infinitely many returns and proves `LittlewoodPair (Real.sqrt d) β` unconditionally
   (in particular for `(√2, √3)` under the cat map `(x, y) ↦ (y, 2 y + x)`).
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Non-square roots lie in `Bad(ℝ)` -/

theorem nat_sq_ne_mul_sq_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) :
    ∀ {q : ℕ} (p : ℕ), 1 ≤ q → p ^ 2 ≠ d * q ^ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hq1 heq
    by_cases hq_eq1 : q = 1
    · subst hq_eq1
      apply hd
      refine ⟨p, ?_⟩
      linarith [show p ^ 2 = p * p by ring]
    · obtain ⟨r, hr_prime, hr_dvd_q⟩ := Nat.exists_prime_and_dvd hq_eq1
      rcases hr_dvd_q with ⟨q', rfl⟩
      have hr_dvd_p2 : r ∣ p ^ 2 := by
        rw [heq]
        exact ⟨d * r * q' ^ 2, by ring⟩
      obtain ⟨p', rfl⟩ := hr_prime.dvd_of_dvd_pow hr_dvd_p2
      have hr_pos : 0 < r := hr_prime.pos
      have heq' : p' ^ 2 = d * q' ^ 2 := by
        have hmul : r ^ 2 * p' ^ 2 = r ^ 2 * (d * q' ^ 2) := by
          calc r ^ 2 * p' ^ 2 = (r * p') ^ 2 := by ring
            _ = d * (r * q') ^ 2 := heq
            _ = r ^ 2 * (d * q' ^ 2) := by ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hr_pos 2) hmul
      have hq'_pos : 1 ≤ q' := by
        by_contra h0
        have hq'0 : q' = 0 := by omega
        rw [hq'0, mul_zero] at hq1
        omega
      have hq'_lt : q' < r * q' := by
        have hr2 : 2 ≤ r := hr_prime.two_le
        nlinarith
      exact ih q' hq'_lt p' hq'_pos heq'

theorem int_sq_sub_mul_sq_ne_zero {d : ℕ} (hd : ¬ IsSquare d) (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2 ≠ 0 := by
  intro hsub
  have hnat_int : ((p.natAbs ^ 2 : ℕ) : ℤ) = ((d * q ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs]
    linarith
  exact nat_sq_ne_mul_sq_of_not_isSquare hd p.natAbs hq (Int.ofNat.inj hnat_int)

/-- **Liouville–Legendre Badly-Approximable Bound for Quadratic Surds**:
For every non-square natural number `d`, `√d ∈ Bad(ℝ)` with explicit constant
`1 / (2 √d + 1)`. -/
theorem isBadlyApproxReal_sqrt {d : ℕ} (hd : ¬ IsSquare d) :
    (∀ q : ℕ, 1 ≤ q →
      1 / (2 * Real.sqrt (d : ℝ) + 1) ≤
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ))) ∧
    IsBadlyApproxReal (Real.sqrt (d : ℝ)) := by
  have hdenom_pos : 0 < 2 * Real.sqrt (d : ℝ) + 1 := by
    have := Real.sqrt_nonneg (d : ℝ)
    linarith
  have hmain : ∀ q : ℕ, 1 ≤ q →
      1 / (2 * Real.sqrt (d : ℝ) + 1) ≤
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) := by
    intro q hq1
    let p : ℤ := round ((q : ℝ) * Real.sqrt (d : ℝ))
    have hnz : p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2 ≠ 0 := int_sq_sub_mul_sq_ne_zero hd p hq1
    have hone_int : (1 : ℤ) ≤ |p ^ 2 - (d : ℤ) * (q : ℤ) ^ 2| := Int.one_le_abs hnz
    have hone_real : (1 : ℝ) ≤ |(p : ℝ) ^ 2 - (d : ℝ) * (q : ℝ) ^ 2| := by
      exact_mod_cast hone_int
    have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hfac :
        (p : ℝ) ^ 2 - (d : ℝ) * (q : ℝ) ^ 2 =
          ((p : ℝ) - (q : ℝ) * Real.sqrt (d : ℝ)) *
            ((p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ)) := by
      nth_rw 1 [← hsq]; ring
    have habs_fac :
        |(p : ℝ) ^ 2 - (d : ℝ) * (q : ℝ) ^ 2| =
          nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) *
            |(p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ)| := by
      rw [hfac, abs_mul, abs_sub_comm]
      rfl
    have hsum_bound :
        |(p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ)| ≤
          (2 * Real.sqrt (d : ℝ) + 1) * (q : ℝ) := by
      have hsplit :
          (p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ) =
            ((p : ℝ) - (q : ℝ) * Real.sqrt (d : ℝ)) + 2 * (q : ℝ) * Real.sqrt (d : ℝ) := by
        ring
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hdist_half : nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) ≤ 1 / 2 :=
        nearestIntDist_le_half _
      have h2q_nonneg : 0 ≤ 2 * (q : ℝ) * Real.sqrt (d : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q)) (Real.sqrt_nonneg _)
      calc |(p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ)|
          ≤ |(p : ℝ) - (q : ℝ) * Real.sqrt (d : ℝ)| + |2 * (q : ℝ) * Real.sqrt (d : ℝ)| := by
            rw [hsplit]; exact abs_add_le _ _
        _ = nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) + 2 * (q : ℝ) * Real.sqrt (d : ℝ) := by
            rw [abs_sub_comm, abs_of_nonneg h2q_nonneg]; rfl
        _ ≤ 1 + 2 * (q : ℝ) * Real.sqrt (d : ℝ) := by linarith
        _ ≤ (q : ℝ) + 2 * (q : ℝ) * Real.sqrt (d : ℝ) := by linarith
        _ = (2 * Real.sqrt (d : ℝ) + 1) * (q : ℝ) := by ring
    have hmul_ge1 :
        (1 : ℝ) ≤ (2 * Real.sqrt (d : ℝ) + 1) *
          ((q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ))) := by
      calc (1 : ℝ) ≤ |(p : ℝ) ^ 2 - (d : ℝ) * (q : ℝ) ^ 2| := hone_real
        _ = nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) *
              |(p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ)| := habs_fac
        _ ≤ nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) *
              ((2 * Real.sqrt (d : ℝ) + 1) * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_bound (nearestIntDist_nonneg _)
        _ = (2 * Real.sqrt (d : ℝ) + 1) *
              ((q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ))) := by ring
    rwa [div_le_iff₀ hdenom_pos, mul_comm]
  exact ⟨hmain, ⟨1 / (2 * Real.sqrt (d : ℝ) + 1), div_pos one_pos hdenom_pos, hmain⟩⟩

theorem not_isSquare_two : ¬ IsSquare (2 : ℕ) := by
  rintro ⟨r, hr⟩
  have hle : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

theorem not_isSquare_three : ¬ IsSquare (3 : ℕ) := by
  rintro ⟨r, hr⟩
  have hle : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

theorem isBadlyApproxReal_sqrt2 : IsBadlyApproxReal (Real.sqrt 2) := by
  simpa using (isBadlyApproxReal_sqrt not_isSquare_two).2

theorem isBadlyApproxReal_sqrt3 : IsBadlyApproxReal (Real.sqrt 3) := by
  simpa using (isBadlyApproxReal_sqrt not_isSquare_three).2

theorem irrational_of_isBadlyApproxReal {x : ℝ} (hx : IsBadlyApproxReal x) :
    ∀ r : ℚ, (r : ℝ) ≠ x := by
  intro r hr
  have hq1 : 1 ≤ r.den := Nat.one_le_iff_ne_zero.mpr r.den_nz
  have hne := isBadlyApproxReal_nearestIntDist_ne_zero hx hq1
  apply hne
  rw [← hr, Rat.cast_def]
  have hden_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  rw [mul_div_cancel₀ _ hden_ne]
  exact nearestIntDist_intCast r.num

/-- Exact `SL₃(ℝ) / SL₃(ℤ)` positive diagonal cone equivalence for `(√2, √3)`. -/
theorem littlewoodPair_sqrt2_sqrt3_iff_sl3_positive_cone :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) ↔
      HasSL3PositiveConeShortVectors (Real.sqrt 2) (Real.sqrt 3) :=
  littlewoodPair_iff_sl3_positive_cone isBadlyApproxReal_sqrt2 isBadlyApproxReal_sqrt3

/-! ## Section 2: Pell Unit Towers and Chebyshev Denominator Recurrences -/

/-- Simultaneous Pell pair `(P_k, Q_k)` generated by `P_k + Q_k √d = (u + v √d)^k`. -/
def pellPair (d u v : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
    (u * (pellPair d u v k).1 + d * v * (pellPair d u v k).2,
     v * (pellPair d u v k).1 + u * (pellPair d u v k).2)

def pellNum (d u v : ℤ) (k : ℕ) : ℤ := (pellPair d u v k).1

def pellDen (d u v : ℤ) (k : ℕ) : ℤ := (pellPair d u v k).2

@[simp] theorem pellNum_zero (d u v : ℤ) : pellNum d u v 0 = 1 := rfl
@[simp] theorem pellDen_zero (d u v : ℤ) : pellDen d u v 0 = 0 := rfl

theorem pellNum_succ (d u v : ℤ) (k : ℕ) :
    pellNum d u v (k + 1) = u * pellNum d u v k + d * v * pellDen d u v k := rfl

theorem pellDen_succ (d u v : ℤ) (k : ℕ) :
    pellDen d u v (k + 1) = v * pellNum d u v k + u * pellDen d u v k := rfl

@[simp] theorem pellDen_one (d u v : ℤ) : pellDen d u v 1 = v := by
  simp [pellDen_succ]

theorem pell_norm_pow (d u v : ℤ) :
    ∀ k : ℕ, (pellNum d u v k) ^ 2 - d * (pellDen d u v k) ^ 2 = (u ^ 2 - d * v ^ 2) ^ k
  | 0 => by simp
  | k + 1 => by
    calc (pellNum d u v (k + 1)) ^ 2 - d * (pellDen d u v (k + 1)) ^ 2
        = (u ^ 2 - d * v ^ 2) * ((pellNum d u v k) ^ 2 - d * (pellDen d u v k) ^ 2) := by
          rw [pellNum_succ, pellDen_succ]; ring
      _ = (u ^ 2 - d * v ^ 2) ^ (k + 1) := by
          rw [pell_norm_pow d u v k]; ring

theorem pellDen_chebyshev (d u v : ℤ) (k : ℕ) :
    pellDen d u v (k + 2) =
      2 * u * pellDen d u v (k + 1) - (u ^ 2 - d * v ^ 2) * pellDen d u v k := by
  simp only [pellDen_succ, pellNum_succ]
  ring

theorem pellNum_pos_and_pellDen_ge {d u v : ℤ} (hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ∀ k : ℕ, 1 ≤ pellNum d u v k ∧ (k : ℤ) ≤ pellDen d u v k
  | 0 => ⟨by simp, by simp⟩
  | k + 1 => by
    rcases pellNum_pos_and_pellDen_ge hd hu hv k with ⟨hP, hQ⟩
    have hQ0 : 0 ≤ pellDen d u v k := le_trans (Nat.cast_nonneg k) hQ
    constructor
    · rw [pellNum_succ]
      have h1 : 1 ≤ u * pellNum d u v k := by nlinarith
      have h2 : 0 ≤ d * v * pellDen d u v k := mul_nonneg (mul_nonneg (by omega) (by omega)) hQ0
      omega
    · rw [pellDen_succ]
      have h1 : 1 ≤ v * pellNum d u v k := by nlinarith
      have h2 : (k : ℤ) ≤ u * pellDen d u v k := by nlinarith
      push_cast
      omega

theorem pellDen_le_pellNum {d : ℕ} (hd : 2 ≤ d) {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : (u ^ 2 - (d : ℤ) * v ^ 2) ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    pellDen (d : ℤ) u v k ≤ pellNum (d : ℤ) u v k := by
  rcases pellNum_pos_and_pellDen_ge (by omega : 1 ≤ (d : ℤ)) hu hv k with ⟨hP_pos, hQ_ge⟩
  have hQ_pos : 1 ≤ pellDen (d : ℤ) u v k := le_trans (by exact_mod_cast hk) hQ_ge
  have hnorm_sq : ((pellNum (d : ℤ) u v k) ^ 2 - (d : ℤ) * (pellDen (d : ℤ) u v k) ^ 2) ^ 2 = 1 := by
    rw [pell_norm_pow, ← pow_mul, mul_comm k 2, pow_mul, hunit, one_pow]
  have hge_neg1 : -1 ≤ (pellNum (d : ℤ) u v k) ^ 2 - (d : ℤ) * (pellDen (d : ℤ) u v k) ^ 2 := by
    nlinarith
  have hd2 : 2 * (pellDen (d : ℤ) u v k) ^ 2 ≤ (d : ℤ) * (pellDen (d : ℤ) u v k) ^ 2 := by
    have hd_z : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    exact mul_le_mul_of_nonneg_right hd_z (sq_nonneg _)
  have hP2_ge_Q2 : (pellDen (d : ℤ) u v k) ^ 2 ≤ (pellNum (d : ℤ) u v k) ^ 2 := by
    nlinarith
  nlinarith

/-- Uniform Diophantine approximation bound along Pell denominators:
for every `k ≥ 1`, `Q_k · ‖Q_k √d‖ ≤ 1 / (√d + 1)`. -/
theorem pellDen_mul_nearestIntDist_sqrt_le {d : ℕ} (hd : 2 ≤ d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : (u ^ 2 - (d : ℤ) * v ^ 2) ^ 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    let Q := (pellDen (d : ℤ) u v k).toNat
    1 ≤ Q ∧ k ≤ Q ∧
      (Q : ℝ) * nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ)) ≤
        1 / (Real.sqrt (d : ℝ) + 1) := by
  rcases pellNum_pos_and_pellDen_ge (by omega : 1 ≤ (d : ℤ)) hu hv k with ⟨hP_pos, hQ_ge⟩
  have hQ_int_pos : 1 ≤ pellDen (d : ℤ) u v k := le_trans (by exact_mod_cast hk) hQ_ge
  let Q : ℕ := (pellDen (d : ℤ) u v k).toNat
  have hQ_eq : (Q : ℤ) = pellDen (d : ℤ) u v k := Int.toNat_of_nonneg (by omega)
  have hQ1 : 1 ≤ Q := by omega
  have hkQ : k ≤ Q := by omega
  refine ⟨hQ1, hkQ, ?_⟩
  let P : ℤ := pellNum (d : ℤ) u v k
  have hQP_int : (Q : ℤ) ≤ P := by
    rw [hQ_eq]
    exact pellDen_le_pellNum hd hu hv hunit hk
  have hQP_real : (Q : ℝ) ≤ (P : ℝ) := by exact_mod_cast hQP_int
  have hQ_real_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hsd_nonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hsum_ge : (Real.sqrt (d : ℝ) + 1) * (Q : ℝ) ≤ (Q : ℝ) * Real.sqrt (d : ℝ) + (P : ℝ) := by
    linarith
  have hsum_pos : 0 < (Q : ℝ) * Real.sqrt (d : ℝ) + (P : ℝ) := by
    have : 0 < (Real.sqrt (d : ℝ) + 1) * (Q : ℝ) := mul_pos (by linarith) hQ_real_pos
    linarith
  have hnorm_abs : |(P : ℝ) ^ 2 - (d : ℝ) * (Q : ℝ) ^ 2| = 1 := by
    have hnorm_sq : (P ^ 2 - (d : ℤ) * (Q : ℤ) ^ 2) ^ 2 = 1 := by
      dsimp [P]
      rw [hQ_eq, pell_norm_pow, ← pow_mul, mul_comm k 2, pow_mul, hunit, one_pow]
    have hnorm_sq_real : ((P : ℝ) ^ 2 - (d : ℝ) * (Q : ℝ) ^ 2) ^ 2 = 1 := by
      exact_mod_cast hnorm_sq
    have habs_sq : |(P : ℝ) ^ 2 - (d : ℝ) * (Q : ℝ) ^ 2| ^ 2 = 1 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg ((P : ℝ) ^ 2 - (d : ℝ) * (Q : ℝ) ^ 2)]
  have hsq_d : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hprod_eq :
      |(Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ)| *
        ((Q : ℝ) * Real.sqrt (d : ℝ) + (P : ℝ)) = 1 := by
    have hfac :
        (d : ℝ) * (Q : ℝ) ^ 2 - (P : ℝ) ^ 2 =
          ((Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ)) *
            ((Q : ℝ) * Real.sqrt (d : ℝ) + (P : ℝ)) := by
      nth_rw 1 [← hsq_d]; ring
    calc |(Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ)| * ((Q : ℝ) * Real.sqrt (d : ℝ) + (P : ℝ))
        = |(Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ)| *
            |(Q : ℝ) * Real.sqrt (d : ℝ) + (P : ℝ)| := by
            rw [abs_of_pos hsum_pos]
      _ = |(d : ℝ) * (Q : ℝ) ^ 2 - (P : ℝ) ^ 2| := by rw [hfac, abs_mul]
      _ = |(P : ℝ) ^ 2 - (d : ℝ) * (Q : ℝ) ^ 2| := abs_sub_comm _ _
      _ = 1 := hnorm_abs
  have hdist_le :
      nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ)) ≤
        1 / ((Real.sqrt (d : ℝ) + 1) * (Q : ℝ)) := by
    calc nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ))
        ≤ |(Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ)| := nearestIntDist_le_abs_sub_int _ P
      _ = 1 / ((Q : ℝ) * Real.sqrt (d : ℝ) + (P : ℝ)) := by
          rw [eq_div_iff hsum_pos.ne']
          exact hprod_eq
      _ ≤ 1 / ((Real.sqrt (d : ℝ) + 1) * (Q : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos (by linarith) hQ_real_pos) hsum_ge
  calc (Q : ℝ) * nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ))
      ≤ (Q : ℝ) * (1 / ((Real.sqrt (d : ℝ) + 1) * (Q : ℝ))) :=
        mul_le_mul_of_nonneg_left hdist_le hQ_real_pos.le
    _ = 1 / (Real.sqrt (d : ℝ) + 1) := by
        have h1 : (Real.sqrt (d : ℝ) + 1) ≠ 0 := by linarith
        field_simp [h1, hQ_real_pos.ne']

/-! ## Section 3: Hyperbolic Toral Companion Map and Rational/Periodic Closure Reduction -/

/-- Hyperbolic `GL₂(ℤ)` companion endomorphism `(x, y) ↦ (y, 2 u y - ε x)` governing
consecutive Pell multiples `(Q_k β, Q_{k+1} β)`. -/
def pellToralMap (u ε : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, (2 * (u : ℝ)) * p.2 - (ε : ℝ) * p.1)

/-- Explicit integer inverse `(x, y) ↦ (ε (2 u x - y), x)` when `ε² = 1`. -/
def pellToralInv (u ε : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((ε : ℝ) * ((2 * (u : ℝ)) * p.1 - p.2), p.1)

theorem pellToralInv_comp {u ε : ℤ} (hε : ε ^ 2 = 1) (p : ℝ × ℝ) :
    pellToralInv u ε (pellToralMap u ε p) = p := by
  have hε_real : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε
  ext
  · dsimp [pellToralInv, pellToralMap]
    calc (ε : ℝ) * (2 * (u : ℝ) * p.2 - (2 * (u : ℝ) * p.2 - (ε : ℝ) * p.1))
        = (ε : ℝ) ^ 2 * p.1 := by ring
      _ = p.1 := by rw [hε_real, one_mul]
  · rfl

theorem pellToralInv_iter_comp {u ε : ℤ} (hε : ε ^ 2 = 1) :
    ∀ (k : ℕ) (p : ℝ × ℝ),
      (pellToralInv u ε)^[k] ((pellToralMap u ε)^[k] p) = p
  | 0, p => rfl
  | k + 1, p => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      pellToralInv_comp hε, pellToralInv_iter_comp hε k p]

private lemma pellToralInv_iter_preserves_rat (u ε : ℤ) :
    ∀ (k : ℕ) {p : ℝ × ℝ},
      (∃ r₁ r₂ : ℚ, p = ((r₁ : ℝ), (r₂ : ℝ))) →
        ∃ r₁' r₂' : ℚ, (pellToralInv u ε)^[k] p = ((r₁' : ℝ), (r₂' : ℝ))
  | 0, _, h => h
  | k + 1, _, ⟨r₁, r₂, rfl⟩ => by
    rw [Function.iterate_succ_apply]
    apply pellToralInv_iter_preserves_rat u ε k
    refine ⟨(ε : ℚ) * (2 * (u : ℚ) * r₁ - r₂), r₁, ?_⟩
    dsimp [pellToralInv]
    push_cast
    rfl

theorem pellToralMap_iter (d u v : ℤ) (β : ℝ) :
    ∀ k : ℕ,
      (pellToralMap u (u ^ 2 - d * v ^ 2))^[k] (0, (v : ℝ) * β) =
        ((pellDen d u v k : ℝ) * β, (pellDen d u v (k + 1) : ℝ) * β)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', pellToralMap_iter d u v β k]
    ext
    · rfl
    · dsimp [pellToralMap]
      rw [pellDen_chebyshev d u v k]
      push_cast
      ring

theorem nearestIntDist_eq_zero_iff (z : ℝ) :
    nearestIntDist z = 0 ↔ ∃ m : ℤ, z = (m : ℝ) := by
  constructor
  · intro h
    refine ⟨round z, ?_⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  · rintro ⟨m, rfl⟩
    exact nearestIntDist_intCast m

/-- Because `A_{u,ε} ∈ GL₂(ℤ)` is invertible over `ℤ`, no finite iterate of `(0, v β)` (`v ≠ 0`,
`β ∉ ℚ`) ever hits a rational point `(q₁, q₂) ∈ ℚ²` modulo `ℤ²`. -/
theorem pellToralMap_iter_dist_rat_pos {d u v : ℤ}
    (hunit : (u ^ 2 - d * v ^ 2) ^ 2 = 1) (hv : v ≠ 0)
    {β : ℝ} (hβ_irr : ∀ r : ℚ, (r : ℝ) ≠ β)
    (q₁ q₂ : ℚ) (k : ℕ) :
    0 < max
      (nearestIntDist (((pellToralMap u (u ^ 2 - d * v ^ 2))^[k] (0, (v : ℝ) * β)).1 - (q₁ : ℝ)))
      (nearestIntDist (((pellToralMap u (u ^ 2 - d * v ^ 2))^[k] (0, (v : ℝ) * β)).2 - (q₂ : ℝ))) := by
  by_contra hnot
  have hle : max
      (nearestIntDist (((pellToralMap u (u ^ 2 - d * v ^ 2))^[k] (0, (v : ℝ) * β)).1 - (q₁ : ℝ)))
      (nearestIntDist (((pellToralMap u (u ^ 2 - d * v ^ 2))^[k] (0, (v : ℝ) * β)).2 - (q₂ : ℝ))) ≤ 0 :=
    le_of_not_gt hnot
  have hd₁ : nearestIntDist
      (((pellToralMap u (u ^ 2 - d * v ^ 2))^[k] (0, (v : ℝ) * β)).1 - (q₁ : ℝ)) = 0 :=
    le_antisymm (le_trans (le_max_left _ _) hle) (nearestIntDist_nonneg _)
  have hd₂ : nearestIntDist
      (((pellToralMap u (u ^ 2 - d * v ^ 2))^[k] (0, (v : ℝ) * β)).2 - (q₂ : ℝ)) = 0 :=
    le_antisymm (le_trans (le_max_right _ _) hle) (nearestIntDist_nonneg _)
  rcases (nearestIntDist_eq_zero_iff _).mp hd₁ with ⟨m₁, hm₁⟩
  rcases (nearestIntDist_eq_zero_iff _).mp hd₂ with ⟨m₂, hm₂⟩
  have hpt_rat :
      ∃ r₁ r₂ : ℚ,
        (pellToralMap u (u ^ 2 - d * v ^ 2))^[k] (0, (v : ℝ) * β) = ((r₁ : ℝ), (r₂ : ℝ)) := by
    refine ⟨q₁ + (m₁ : ℚ), q₂ + (m₂ : ℚ), ?_⟩
    ext
    · push_cast; linarith
    · push_cast; linarith
  rcases pellToralInv_iter_preserves_rat u (u ^ 2 - d * v ^ 2) k hpt_rat with ⟨r₁', r₂', hinv⟩
  rw [pellToralInv_iter_comp hunit k] at hinv
  have hvβ : (v : ℝ) * β = (r₂' : ℝ) := (Prod.mk.inj hinv).2
  have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  apply hβ_irr (r₂' / (v : ℚ))
  push_cast
  rw [div_eq_iff hv_ne]
  linarith

/-- **Hyperbolic Toral Rational / Periodic Orbit-Closure Theorem for `(√d, β)`**:
Let `d ≥ 2` admit an integer Pell unit `(u, v)` (`u, v ≥ 1`, `(u² - d v²)² = 1`), and let
`β ∈ ℝ \ ℚ` be any irrational real number. If the `𝕋²`-closure of the forward hyperbolic toral
orbit `{(pellToralMap u (u² - d v²))^[k] (0, v β) : k ∈ ℕ}` contains **even a single rational
point** `(q₁, q₂) ∈ ℚ²`, then `LittlewoodPair (Real.sqrt d) β` holds unconditionally. -/
theorem littlewoodPair_sqrt_of_pellToral_rational_closure
    {d : ℕ} (hd : 2 ≤ d) {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : (u ^ 2 - (d : ℤ) * v ^ 2) ^ 2 = 1)
    {β : ℝ} (hβ_irr : ∀ r : ℚ, (r : ℝ) ≠ β)
    {q₁ q₂ : ℚ}
    (hclos : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
      nearestIntDist
        (((pellToralMap u (u ^ 2 - (d : ℤ) * v ^ 2))^[k] (0, (v : ℝ) * β)).1 - (q₁ : ℝ)) < δ ∧
      nearestIntDist
        (((pellToralMap u (u ^ 2 - (d : ℤ) * v ^ 2))^[k] (0, (v : ℝ) * β)).2 - (q₂ : ℝ)) < δ) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  intro ε hε N
  let m : ℕ := q₁.den
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr q₁.den_nz
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsd_pos : 0 < Real.sqrt (d : ℝ) + 1 := by
    have := Real.sqrt_nonneg (d : ℝ); linarith
  let K : ℕ := max N 1
  have hK_pos : 1 ≤ K := le_max_right N 1
  let S : Finset ℕ := Finset.Ico 0 K
  have hS_ne : S.Nonempty := Finset.nonempty_Ico.mpr (by omega)
  let g : ℕ → ℝ := fun k =>
    max
      (nearestIntDist
        (((pellToralMap u (u ^ 2 - (d : ℤ) * v ^ 2))^[k] (0, (v : ℝ) * β)).1 - (q₁ : ℝ)))
      (nearestIntDist
        (((pellToralMap u (u ^ 2 - (d : ℤ) * v ^ 2))^[k] (0, (v : ℝ) * β)).2 - (q₂ : ℝ)))
  have hmin_pos : 0 < S.inf' hS_ne g := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact pellToralMap_iter_dist_rat_pos hunit (by omega) hβ_irr q₁ q₂ k
  let C_scale : ℝ := (m : ℝ) ^ 3 / (Real.sqrt (d : ℝ) + 1)
  have hC_pos : 0 < C_scale := div_pos (pow_pos hm_pos 3) hsd_pos
  let δ : ℝ := min (ε / C_scale) (S.inf' hS_ne g)
  have hδ_pos : 0 < δ := lt_min (div_pos hε hC_pos) hmin_pos
  rcases hclos δ hδ_pos with ⟨k, hlt₁, hlt₂⟩
  have hk_ge_K : K ≤ k := by
    by_contra hltK
    have hmem : k ∈ S := Finset.mem_Ico.mpr ⟨Nat.zero_le k, Nat.lt_of_not_le hltK⟩
    have hle_g : S.inf' hS_ne g ≤ g k := Finset.inf'_le g hmem
    have hgk_lt : g k < δ := max_lt hlt₁ hlt₂
    have hδ_le : δ ≤ S.inf' hS_ne g := min_le_right _ _
    linarith
  have hk1 : 1 ≤ k := le_trans hK_pos hk_ge_K
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk_ge_K
  rcases pellDen_mul_nearestIntDist_sqrt_le hd hu hv hunit hk1 with ⟨hQk1, hk_le_Qk, hQk_sqrt⟩
  let Qk : ℕ := (pellDen (d : ℤ) u v k).toNat
  let q : ℕ := m * Qk
  have hq1 : 1 ≤ q := Nat.mul_pos hm1 hQk1
  have hqN : N ≤ q := le_trans hkN (le_trans hk_le_Qk (Nat.le_mul_of_pos_left Qk hm1))
  refine ⟨q, hqN, hq1, ?_⟩
  -- Bound `(q : ℝ) * ‖q √d‖`
  have hq_sqrt :
      (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) ≤
        (m : ℝ) ^ 2 / (Real.sqrt (d : ℝ) + 1) := by
    have hmul_x : (q : ℝ) * Real.sqrt (d : ℝ) = (m : ℝ) * ((Qk : ℝ) * Real.sqrt (d : ℝ)) := by
      dsimp [q]; push_cast; ring
    have hd_mul :
        nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) ≤
          (m : ℝ) * nearestIntDist ((Qk : ℝ) * Real.sqrt (d : ℝ)) := by
      rw [hmul_x]
      exact nearestIntDist_nat_mul_le m _
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ))
        ≤ (q : ℝ) * ((m : ℝ) * nearestIntDist ((Qk : ℝ) * Real.sqrt (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hd_mul (Nat.cast_nonneg q)
      _ = (m : ℝ) ^ 2 * ((Qk : ℝ) * nearestIntDist ((Qk : ℝ) * Real.sqrt (d : ℝ))) := by
          dsimp [q]; push_cast; ring
      _ ≤ (m : ℝ) ^ 2 * (1 / (Real.sqrt (d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hQk_sqrt (sq_nonneg _)
      _ = (m : ℝ) ^ 2 / (Real.sqrt (d : ℝ) + 1) := by ring
  -- Bound `‖q β‖` using `q₁ = q₁.num / m` and `(pellToralMap ...)^[k].1 = Q_k β`
  have hQk_eq : (Qk : ℝ) = (pellDen (d : ℤ) u v k : ℝ) := by
    rcases pellNum_pos_and_pellDen_ge (by omega : 1 ≤ (d : ℤ)) hu hv k with ⟨_, hQ_ge⟩
    have hQ_nonneg : 0 ≤ pellDen (d : ℤ) u v k := le_trans (Nat.cast_nonneg k) hQ_ge
    have hto : ((pellDen (d : ℤ) u v k).toNat : ℤ) = pellDen (d : ℤ) u v k :=
      Int.toNat_of_nonneg hQ_nonneg
    dsimp [Qk]
    exact_mod_cast hto
  have hiter_fst :
      ((pellToralMap u (u ^ 2 - (d : ℤ) * v ^ 2))^[k] (0, (v : ℝ) * β)).1 = (Qk : ℝ) * β := by
    rw [pellToralMap_iter (d : ℤ) u v β k, hQk_eq]
  rw [hiter_fst] at hlt₁
  have hq_beta : nearestIntDist ((q : ℝ) * β) < (m : ℝ) * δ := by
    have hm_q₁ : (m : ℝ) * (q₁ : ℝ) = (q₁.num : ℝ) := by
      dsimp [m]
      rw [Rat.cast_def]
      exact mul_div_cancel₀ _ hm_pos.ne'
    have hlin :
        (q : ℝ) * β = (m : ℝ) * ((Qk : ℝ) * β - (q₁ : ℝ)) + (q₁.num : ℝ) := by
      dsimp [q]
      push_cast
      calc (m : ℝ) * (Qk : ℝ) * β
          = (m : ℝ) * ((Qk : ℝ) * β - (q₁ : ℝ)) + (m : ℝ) * (q₁ : ℝ) := by ring
        _ = (m : ℝ) * ((Qk : ℝ) * β - (q₁ : ℝ)) + (q₁.num : ℝ) := by rw [hm_q₁]
    rw [hlin, nearestIntDist_add_int]
    calc nearestIntDist ((m : ℝ) * ((Qk : ℝ) * β - (q₁ : ℝ)))
        ≤ (m : ℝ) * nearestIntDist ((Qk : ℝ) * β - (q₁ : ℝ)) := nearestIntDist_nat_mul_le m _
      _ < (m : ℝ) * δ := mul_lt_mul_of_pos_left hlt₁ hm_pos
  -- Multiply both bounds
  have hδ_le_eps : δ ≤ ε / C_scale := min_le_left _ _
  calc (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) * nearestIntDist ((q : ℝ) * β)
      ≤ ((m : ℝ) ^ 2 / (Real.sqrt (d : ℝ) + 1)) * nearestIntDist ((q : ℝ) * β) :=
        mul_le_mul_of_nonneg_right hq_sqrt (nearestIntDist_nonneg _)
    _ < ((m : ℝ) ^ 2 / (Real.sqrt (d : ℝ) + 1)) * ((m : ℝ) * δ) :=
        mul_lt_mul_of_pos_left hq_beta (div_pos (sq_nonneg (m : ℝ) |>.lt_of_ne' (pow_ne_zero 2 hm_pos.ne')) hsd_pos)
    _ = C_scale * δ := by dsimp [C_scale]; ring
    _ ≤ C_scale * (ε / C_scale) := mul_le_mul_of_nonneg_left hδ_le_eps hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- **Hyperbolic Cat-Map Rational Closure Criterion for `(√2, √3)`**:
If the `𝕋²`-closure of the forward orbit of `(0, √3)` under `(x, y) ↦ (y, 2 y + x)` contains
**any** rational point `(q₁, q₂) ∈ ℚ²`, then `LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)` holds
unconditionally. -/
theorem littlewoodPair_sqrt2_sqrt3_of_catMap_rational_closure
    {q₁ q₂ : ℚ}
    (hclos : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
      nearestIntDist (((pellToralMap 1 (-1))^[k] (0, Real.sqrt 3)).1 - (q₁ : ℝ)) < δ ∧
      nearestIntDist (((pellToralMap 1 (-1))^[k] (0, Real.sqrt 3)).2 - (q₂ : ℝ)) < δ) :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  have hunit : ((1 : ℤ) ^ 2 - ((2 : ℕ) : ℤ) * (1 : ℤ) ^ 2) ^ 2 = 1 := by norm_num
  have heps : (1 : ℤ) ^ 2 - ((2 : ℕ) : ℤ) * (1 : ℤ) ^ 2 = -1 := by norm_num
  have hclos' : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
      nearestIntDist
        (((pellToralMap 1 ((1 : ℤ) ^ 2 - ((2 : ℕ) : ℤ) * (1 : ℤ) ^ 2))^[k]
          (0, ((1 : ℤ) : ℝ) * Real.sqrt 3)).1 - (q₁ : ℝ)) < δ ∧
      nearestIntDist
        (((pellToralMap 1 ((1 : ℤ) ^ 2 - ((2 : ℕ) : ℤ) * (1 : ℤ) ^ 2))^[k]
          (0, ((1 : ℤ) : ℝ) * Real.sqrt 3)).2 - (q₂ : ℝ)) < δ := by
    simpa [heps] using hclos
  simpa using littlewoodPair_sqrt_of_pellToral_rational_closure h2 le_rfl le_rfl hunit
    (irrational_of_isBadlyApproxReal isBadlyApproxReal_sqrt3) hclos'

end TruthMines.LittlewoodConjecture
