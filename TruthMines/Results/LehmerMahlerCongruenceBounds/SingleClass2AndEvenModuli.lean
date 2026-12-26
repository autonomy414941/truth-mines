module

public import TruthMines.Results.LehmerMahlerCongruenceBounds.WeightedCyclotomicCofactors

/-!
# Single-Residue Class `r = 2`: `(m + 1) / 4` Weighted Upgrade and Even-Modulus `(m / 2)^(4 / 9)` Multi-Modulus Bounds

This module applies the weighted cyclotomic cofactor machinery and multi-modulus difference-of-squares
cancellation to strictly improve the single-residue class `r = 2` bounds in Theorem 1.2 and
Corollaries 4.1–4.2 of Piyush Kumar Jha and R. Thangadurai, *On Lehmer's Problem*
(`arXiv:2610.33631v1`, October 2026):

* `single_class_2_weighted_mahler_bound`: proves both the degree-dependent inequality
  `(((m + 1) / 4) : ℝ)^d ≤ M(P)^(d + 1)` and the uniform bound `M(P) ≥ ((m + 1) / 4)^(4 / 5)` for
  **every `m ≥ 4`**, derived for even `d ≥ 4` from `d / (d + 1) ≥ 4 / 5` and for `d = 2` via
  separate quadratic candidate elimination (`M(P) ≥ |a_1| - 1`), improving Jha–Thangadurai's
  `(m / 4)^(2 / 3)` (`m ≥ 5`).
* `single_class_2_even_modulus_mahler_bound`: pairs `1 + X^d` modulo `2` with `(1 + X)(1 - X^d)`
  modulo `m = 2q` (`q ≥ 2`) to collapse their product to `(1 + X)(1 - X^(2d))`, proving the
  degree-dependent bound `(q : ℝ)^d ≤ M(P)^(2d + 1)` (giving exponent `d / (2d + 1) ≥ 4 / 9` for
  even `d ≥ 4`) together with a separate `d = 2` quadratic argument to establish the uniform bound
  `M(P) ≥ q^(4 / 9)` — improving `c_{2, 4}` from `1.02482758...` to `2^(4/9) ≈ 1.36079000...` and
  `c_{2, 6}` from `(3/2)^(2/3) ≈ 1.310371` to `3^(4/9) ≈ 1.629448`.
* `single_class_2_mod_3_quadratic_floor`: proves that every quadratic in `𝒫_{3, 2}` has
  `intMahlerMeasure P ≥ 3`, eliminating the `d = 2` bottleneck at `(r, m) = (2, 3)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.LehmerMahlerCongruenceBounds

open Polynomial

lemma telescoping_general_ring_id (r : ℤ) (U G M S : ℤ[X])
    (hG : (1 - X : ℤ[X]) * G = X - U) :
    (1 + C (r - 1) * X) - U * (C (r - 1) + X) =
      M * -(S * (1 - X)) + (U + C r * G + 1 + M * S) * (1 - X) := by
  have hr : (C (r - 1) : ℤ[X]) = C r - 1 := by rw [map_sub, map_one]
  rw [hr]
  calc
    (1 + (C r - 1) * X) - U * (C r - 1 + X)
        = (U + 1) * (1 - X) + C r * (X - U) := by ring
    _ = (U + 1) * (1 - X) + C r * ((1 - X) * G) := by rw [hG]
    _ = M * -(S * (1 - X)) + (U + C r * G + 1 + M * S) * (1 - X) := by ring

/-- General single-class telescoping congruence: for any `P ∈ 𝒫_{m, r}`,
`(1 + (r - 1) X) - X^d ((r - 1) + X) ≡ (1 - X) P(X) (mod m)`. -/
theorem single_class_general_telescoping_mod {P : ℤ[X]} {m r : ℤ}
    (hP : InSingleResidueClass m r P) :
    ∃ Q : ℤ[X], (1 + C (r - 1) * X) - X ^ P.natDegree * (C (r - 1) + X) =
      C m * Q + P * (1 - X) := by
  obtain ⟨S, hS⟩ := single_residue_class_poly_decomp hP
  have hd1 : 1 ≤ P.natDegree := by have := hP.1.twoLeDeg; omega
  have hgeom := one_sub_X_mul_interiorGeomSum hd1
  have hid := telescoping_general_ring_id r (X ^ P.natDegree) (interiorGeomSum P.natDegree) (C m) S hgeom
  rw [← hS] at hid
  exact ⟨-(S * (1 - X)), hid⟩

/-- Telescoping congruence `(1 + X)(1 - X^d) ≡ (1 - X) P(X) (mod m)` for `P ∈ 𝒫_{m, 2}`,
proved in three lines from `single_class_general_telescoping_mod`. -/
lemma single_class_2_telescoping_mod {P : ℤ[X]} {m : ℤ}
    (hP : InSingleResidueClass m 2 P) :
    ∃ Q : ℤ[X], (1 + X) * (1 - X ^ P.natDegree) = C m * Q + P * (1 - X) := by
  obtain ⟨Q, hQ⟩ := single_class_general_telescoping_mod hP
  refine ⟨Q, ?_⟩
  have hlhs : (1 + X) * (1 - X ^ P.natDegree) =
      (1 + C ((2 : ℤ) - 1) * X) - X ^ P.natDegree * (C ((2 : ℤ) - 1) + X) := by
    have h21 : ((2 : ℤ) - 1) = 1 := by norm_num
    rw [h21, map_one]
    ring
  rw [hlhs, hQ]

/-- **Weighted Cyclotomic Upgrade for Single-Residue Class `r = 2` (`m ≥ 4`)**:
Every `P ∈ 𝒫_{m, 2}` (`m ≥ 4`) satisfies `((m + 1) / 4)^d ≤ M(P)^(d + 1)` and
`M(P) ≥ ((m + 1) / 4)^(4 / 5)`, strictly improving Jha–Thangadurai's `(m / 4)^(d / (d + 1))`
and `(m / 4)^(2 / 3)` (`arXiv:2610.33631v1`, Theorem 1.2 & Corollary 4.2). -/
theorem single_class_2_weighted_mahler_bound {P : ℤ[X]} {m : ℕ}
    (hm : 4 ≤ m) (hP : InSingleResidueClass (m : ℤ) 2 P) :
    (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 1) ∧
      (((m : ℝ) + 1) / 4) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P := by
  obtain ⟨Q, hQ⟩ := single_class_2_telescoping_mod hP
  have h1mX : (1 - X : ℤ[X]).natDegree ≤ 1 := by
    simpa using cyclotomic_binomial_sub_natDegree_le 1 1
  have hpow : (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 1) := by
    have hmod : (1 + C 1 * X ^ 1) * (1 - C 1 * X ^ P.natDegree) =
        C (m : ℤ) * Q + P * (1 - X) := by
      simpa using hQ
    exact weighted_cyclotomic_cofactor_pow_bound hP.1 (by omega) le_rfl
      (by have := hP.1.twoLeDeg; omega) (by norm_num) (by norm_num) (by omega) hmod
  refine ⟨hpow, ?_⟩
  have hbase_ge1 : (1 : ℝ) ≤ ((m : ℝ) + 1) / 4 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
  · obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
    rcases hP.2 1 le_rfl (by omega) with ⟨k, hk⟩
    have hkne0 : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hk
      have : P.coeff 1 = 2 := by omega
      rw [this] at habs3
      norm_num at habs3
    rcases eq_or_lt_of_le hm with rfl | hm5
    · have hkne_neg1 : k ≠ -1 := by
        intro hk_neg1
        rw [hk_neg1] at hk
        have : P.coeff 1 = -2 := by omega
        rw [this] at habs3
        norm_num at habs3
      have habs6 : (6 : ℤ) ≤ |P.coeff 1| := by
        have : P.coeff 1 = 2 + 4 * k := by push_cast at hk; omega
        rw [this]
        rcases lt_trichotomy k 0 with hklt | rfl | hkgt
        · have : k ≤ -2 := by omega
          rw [abs_of_nonpos (by omega)]; omega
        · exact (hkne0 rfl).elim
        · have : 1 ≤ k := by omega
          rw [abs_of_nonneg (by omega)]; omega
      have hM5 : (5 : ℝ) ≤ intMahlerMeasure P := by
        have : (6 : ℝ) ≤ (|P.coeff 1| : ℝ) := by exact_mod_cast habs6
        linarith
      have hpow_le : (((4 : ℝ) + 1) / 4) ^ ((4 : ℝ) / 5) ≤ ((4 : ℝ) + 1) / 4 :=
        Real.rpow_le_self_of_one_le hbase_ge1 (by norm_num)
      linarith
    · have habs_ge : (m : ℤ) - 2 ≤ |P.coeff 1| := by
        have : P.coeff 1 = 2 + (m : ℤ) * k := by omega
        rw [this]
        rcases le_or_gt 0 k with hkpos | hkneg
        · have h1 : (m : ℤ) ≤ (m : ℤ) * k :=
            le_mul_of_one_le_right (by positivity : (0 : ℤ) ≤ (m : ℤ)) (by omega)
          rw [abs_of_nonneg (by omega)]; omega
        · have h1 : (m : ℤ) * k ≤ -(m : ℤ) := by
            have : 1 ≤ -k := by omega
            have := le_mul_of_one_le_right (by positivity : (0 : ℤ) ≤ (m : ℤ)) this
            linarith
          rw [abs_of_nonpos (by omega)]; omega
      have habsR : (m : ℝ) - 2 ≤ (|P.coeff 1| : ℝ) := by exact_mod_cast habs_ge
      have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      have hpow_le : (((m : ℝ) + 1) / 4) ^ ((4 : ℝ) / 5) ≤ ((m : ℝ) + 1) / 4 :=
        Real.rpow_le_self_of_one_le hbase_ge1 (by norm_num)
      linarith
  · have hd4 : 4 ≤ P.natDegree := by
      rcases hP.1.evenDeg with ⟨t, ht⟩
      omega
    have hrpow_d : (((m : ℝ) + 1) / 4) ^ ((P.natDegree : ℝ) / ((P.natDegree + 1 : ℕ) : ℝ)) ≤
        intMahlerMeasure P :=
      rpow_le_of_pow_le_pow hbase_ge1 hP.1.intMahlerMeasure_pos (by omega) hpow
    have hexp : (4 : ℝ) / 5 ≤ (P.natDegree : ℝ) / ((P.natDegree + 1 : ℕ) : ℝ) := by
      have hd4R : (4 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hd4
      rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp).trans hrpow_d

/-- **Even-Modulus Multi-Modulus Difference-of-Squares Theorem for `r = 2` (`m = 2q ≥ 4`)**:
Every `P ∈ 𝒫_{2q, 2}` (`q ≥ 2`) satisfies `q^d ≤ M(P)^(2d + 1)` and `M(P) ≥ q^(4/9)`.
At `m = 4` (`q = 2`), this yields `c_{2, 4} ≥ 2^(4/9) ≈ 1.36079000...` (improving Jha–Thangadurai's
`1.02482758...`); at `m = 6` (`q = 3`), `c_{2, 6} ≥ 3^(4/9) ≈ 1.629448...` (improving
`(3/2)^(2/3) ≈ 1.310371`). -/
theorem single_class_2_even_modulus_mahler_bound {P : ℤ[X]} {q : ℕ}
    (hq : 2 ≤ q) (hP : InSingleResidueClass ((2 * q : ℕ) : ℤ) 2 P) :
    (q : ℝ) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 1) ∧
      (q : ℝ) ^ ((4 : ℝ) / 9) ≤ intMahlerMeasure P := by
  set d : ℕ := P.natDegree
  have hd2 : 2 ≤ d := hP.1.twoLeDeg
  -- First resultant modulo 2: 1 + X^d = C 2 * Q₂ + P * 1 directly from single_residue_class_poly_decomp!
  obtain ⟨S, hS⟩ := single_residue_class_poly_decomp hP
  have hmod2 : (1 + X ^ d : ℤ[X]) = C 2 * (-interiorGeomSum d - C (q : ℤ) * S) + P * 1 := by
    have hm2 : (C ((2 * q : ℕ) : ℤ) : ℤ[X]) = C 2 * C (q : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, map_mul]
    have hid := (show ∀ (U G Ctwo Cq S : ℤ[X]),
        1 + U = Ctwo * (-G - Cq * S) + (U + Ctwo * G + 1 + (Ctwo * Cq) * S) * 1 by
      intro U G Ctwo Cq S; ring) (X ^ d) (interiorGeomSum d) (C 2) (C (q : ℤ)) S
    rw [← hm2] at hid
    change 1 + X ^ P.natDegree =
      C 2 * (-interiorGeomSum P.natDegree - C (q : ℤ) * S) +
        (X ^ P.natDegree + C 2 * interiorGeomSum P.natDegree + 1 + C ((2 * q : ℕ) : ℤ) * S) * 1 at hid
    rw [← hS] at hid
    exact hid
  have hdeg_K2 : (1 + X ^ d : ℤ[X]).natDegree ≤ d :=
    (natDegree_add_le _ _).trans (by simp)
  have hdeg1_add : (1 : ℤ[X]).natDegree + P.natDegree ≤ d := by
    rw [natDegree_one, zero_add]
  have hres2_dvd : (2 : ℤ) ^ d ∣ P.resultant (1 + X ^ d) d d :=
    pow_dvd_resultant_of_mod_mul P (1 + X ^ d) 1 (-interiorGeomSum d - C (q : ℤ) * S) 2 d
      hdeg1_add hmod2
  have hres2_ne : P.resultant (1 + X ^ d) d d ≠ 0 := by
    refine resultant_ne_zero_of_cyclotomic_roots hP.1 hdeg_K2 ?_
    intro z hz
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      eval_add, eval_one, eval_pow, eval_X] at hz
    refine ⟨2 * d, by omega, ?_⟩
    have hzd : z ^ d = -1 := by
      calc
        z ^ d = (1 + z ^ d) - 1 := by ring
        _ = -1 := by rw [hz]; ring
    rw [mul_comm, pow_mul, hzd]
    norm_num
  have hres2_ge : (2 : ℝ) ^ d ≤ |(P.resultant (1 + X ^ d) d d : ℝ)| :=
    pow_le_abs_resultant_of_dvd (by norm_num) hres2_dvd hres2_ne
  -- Second resultant modulo 2q: (1 + X)(1 - X^d) ≡ (1 - X) P(X) (mod 2q)
  obtain ⟨Qm, hQm⟩ := single_class_2_telescoping_mod hP
  have hdeg_Km : ((1 + X) * (1 - X ^ d) : ℤ[X]).natDegree ≤ d + 1 := by
    refine natDegree_mul_le.trans ?_
    have h1 : (1 + X : ℤ[X]).natDegree ≤ 1 := by
      simp
    have h2 : (1 - X ^ d : ℤ[X]).natDegree ≤ d := by
      simpa using cyclotomic_binomial_sub_natDegree_le 1 d
    omega
  have h1mX : (1 - X : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
    have hle1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
      simpa using cyclotomic_binomial_sub_natDegree_le 1 1
    omega
  have hresm_dvd : ((2 * q : ℕ) : ℤ) ^ d ∣ P.resultant ((1 + X) * (1 - X ^ d)) d (d + 1) :=
    pow_dvd_resultant_of_mod_mul P ((1 + X) * (1 - X ^ d)) (1 - X) Qm ((2 * q : ℕ) : ℤ)
      (d + 1) h1mX hQm
  have hresm_ne : P.resultant ((1 + X) * (1 - X ^ d)) d (d + 1) ≠ 0 := by
    have heq : ((1 + X) * (1 - X ^ d) : ℤ[X]) = (1 + C 1 * X ^ 1) * (1 - C 1 * X ^ d) := by
      simp
    rw [heq]
    exact resultant_ne_zero_of_cyclotomic_roots hP.1 (heq ▸ hdeg_Km)
      (roots_of_cyclotomic_binomial_pair (by norm_num) (by norm_num) le_rfl (by omega))
  have hresm_ge : ((2 * q : ℕ) : ℝ) ^ d ≤
      |(P.resultant ((1 + X) * (1 - X ^ d)) d (d + 1) : ℝ)| :=
    pow_le_abs_resultant_of_dvd (by exact_mod_cast (show 0 < 2 * q by omega)) hresm_dvd hresm_ne
  -- Difference-of-squares collapse on the unit circle: |(1 + z^d)(1 + z)(1 - z^d)| = |(1 + z)(1 - z^(2d))| ≤ 4
  have hprod_sup : ∀ z : ℂ, ‖z‖ = 1 →
      ‖((1 + X ^ d : ℤ[X]).map (Int.castRingHom ℂ)).eval z *
        (((1 + X) * (1 - X ^ d) : ℤ[X]).map (Int.castRingHom ℂ)).eval z‖ ≤ 4 := by
    intro z hz
    have hcollapse :
        ((1 + X ^ d : ℤ[X]).map (Int.castRingHom ℂ)).eval z *
          (((1 + X) * (1 - X ^ d) : ℤ[X]).map (Int.castRingHom ℂ)).eval z =
        (1 + z) * (1 - z ^ (2 * d)) := by
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_add, eval_sub, eval_one, eval_pow,
        eval_X]
      rw [mul_comm 2 d, pow_mul]
      ring
    rw [hcollapse, norm_mul]
    have h1 : ‖1 + z‖ ≤ 2 := by
      calc
        ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = 2 := by rw [norm_one, hz]; norm_num
    have h2 : ‖1 - z ^ (2 * d)‖ ≤ 2 := by
      calc
        ‖1 - z ^ (2 * d)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (2 * d)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_pow, hz, one_pow]; norm_num
    nlinarith [norm_nonneg (1 + z), norm_nonneg (1 - z ^ (2 * d))]
  have hmul_bound :=
    abs_mul_resultant_le_sup_pow_mul_intMahlerMeasure_pow P (1 + X ^ d)
      ((1 + X) * (1 - X ^ d)) d (d + 1) hP.1.monic hdeg_K2 hdeg_Km (by norm_num) hprod_sup
  have hlower : (4 * (q : ℝ)) ^ d ≤
      |(P.resultant (1 + X ^ d) d d : ℝ)| *
        |(P.resultant ((1 + X) * (1 - X ^ d)) d (d + 1) : ℝ)| := by
    calc
      (4 * (q : ℝ)) ^ d = (2 : ℝ) ^ d * ((2 * q : ℕ) : ℝ) ^ d := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_pow]
        ring
      _ ≤ |(P.resultant (1 + X ^ d) d d : ℝ)| *
            |(P.resultant ((1 + X) * (1 - X ^ d)) d (d + 1) : ℝ)| :=
        mul_le_mul hres2_ge hresm_ge (by positivity) (abs_nonneg _)
  have hcomb : (4 : ℝ) ^ d * (q : ℝ) ^ d ≤
      (4 : ℝ) ^ d * (intMahlerMeasure P) ^ (2 * d + 1) := by
    have hd_add : d + (d + 1) = 2 * d + 1 := by omega
    rw [← mul_pow]
    exact hlower.trans (hd_add ▸ hmul_bound)
  have hq_pow : (q : ℝ) ^ d ≤ (intMahlerMeasure P) ^ (2 * d + 1) :=
    le_of_mul_le_mul_left hcomb (by positivity)
  refine ⟨hq_pow, ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := by omega
    exact_mod_cast this
  rcases eq_or_lt_of_le hd2 with hdeg2 | hdeg_gt2
  · obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
    rcases hP.2 1 le_rfl (by omega) with ⟨k, hk⟩
    have hkne0 : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hk
      have : P.coeff 1 = 2 := by omega
      rw [this] at habs3
      norm_num at habs3
    have hM_ge_q : (q : ℝ) ≤ intMahlerMeasure P := by
      rcases eq_or_lt_of_le hq with rfl | hq3
      · have hkne_neg1 : k ≠ -1 := by
          intro hk1
          rw [hk1] at hk
          have : P.coeff 1 = -2 := by omega
          rw [this] at habs3
          norm_num at habs3
        have habs6 : (6 : ℤ) ≤ |P.coeff 1| := by
          have : P.coeff 1 = 2 + 4 * k := by push_cast at hk; omega
          rw [this]
          rcases lt_trichotomy k 0 with hklt | rfl | hkgt
          · have : k ≤ -2 := by omega
            rw [abs_of_nonpos (by omega)]; omega
          · exact (hkne0 rfl).elim
          · have : 1 ≤ k := by omega
            rw [abs_of_nonneg (by omega)]; omega
        have h6 : (6 : ℝ) ≤ (|P.coeff 1| : ℝ) := by exact_mod_cast habs6
        have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2eq]
        linarith
      · have habs_2q : (2 * (q : ℤ) - 2 : ℤ) ≤ |P.coeff 1| := by
          have hcoeff : P.coeff 1 = 2 + 2 * (q : ℤ) * k := by push_cast at hk; linarith
          rw [hcoeff]
          rcases lt_trichotomy k 0 with hklt | rfl | hkgt
          · have hle : 2 * (q : ℤ) * k ≤ -(2 * (q : ℤ)) := by
              have : 1 ≤ -k := by omega
              have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ 2 * (q : ℤ)) this
              linarith
            rw [abs_of_nonpos (by omega)]; omega
          · exact (hkne0 rfl).elim
          · have hge : 2 * (q : ℤ) ≤ 2 * (q : ℤ) * k :=
              le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ 2 * (q : ℤ)) (by omega)
            rw [abs_of_nonneg (by omega)]; omega
        have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        have habsR : 2 * (q : ℝ) - 2 ≤ (|P.coeff 1| : ℝ) := by exact_mod_cast habs_2q
        linarith
    exact (Real.rpow_le_self_of_one_le hq1 (by norm_num)).trans hM_ge_q
  · have hd4 : 4 ≤ d := by
      rcases hP.1.evenDeg with ⟨t, ht⟩
      omega
    have hrpow_d : (q : ℝ) ^ ((d : ℝ) / ((2 * d + 1 : ℕ) : ℝ)) ≤ intMahlerMeasure P :=
      rpow_le_of_pow_le_pow hq1 hP.1.intMahlerMeasure_pos (by omega) hq_pow
    have hexp : (4 : ℝ) / 9 ≤ (d : ℝ) / ((2 * d + 1 : ℕ) : ℝ) := by
      have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hq1 hexp).trans hrpow_d

/-- At `(r, m) = (2, 3)`, every quadratic Lehmer candidate has `|a₁| ≥ 4` and `M(P) ≥ 3`,
eliminating the `d = 2` bottleneck so any degree-dependent bound `B^(d / (3d + 3))` (`1 ≤ B ≤ 3`)
upgrades its uniform floor from `B^(2/9)` (`d ≥ 2`) to `B^(4/15)` (`d ≥ 4`). -/
theorem single_class_2_mod_3_quadratic_floor {P : ℤ[X]}
    (hP : InSingleResidueClass 3 2 P) (hdeg : P.natDegree = 1 + 1) :
    (3 : ℝ) ≤ intMahlerMeasure P := by
  obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg
  rcases hP.2 1 le_rfl (by omega) with ⟨k, hk⟩
  have habs4 : (4 : ℤ) ≤ |P.coeff 1| := by
    have hcoeff : P.coeff 1 = 2 + 3 * k := by omega
    have hkne0 : k ≠ 0 := by
      intro hk0; rw [hk0] at hcoeff; rw [hcoeff] at habs3; norm_num at habs3
    have hkne_neg1 : k ≠ -1 := by
      intro hk1; rw [hk1] at hcoeff; rw [hcoeff] at habs3; norm_num at habs3
    rw [hcoeff]
    rcases lt_trichotomy k 0 with hklt | rfl | hkgt
    · have : k ≤ -2 := by omega
      rw [abs_of_nonpos (by omega)]; omega
    · exact (hkne0 rfl).elim
    · have : 1 ≤ k := by omega
      rw [abs_of_nonneg (by omega)]; omega
  have : (4 : ℝ) ≤ (|P.coeff 1| : ℝ) := by exact_mod_cast habs4
  linarith

end TruthMines.Results.LehmerMahlerCongruenceBounds
