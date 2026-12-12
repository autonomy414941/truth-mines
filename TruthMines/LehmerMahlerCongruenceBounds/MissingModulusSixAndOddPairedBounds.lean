import TruthMines.LehmerMahlerCongruenceBounds.TorusPhaseFactorizationAndPairedSuprema

/-!
# Odd-Modulus Paired-Lift Disjunctions (`(7, 3)`, `(7, 6)`, `(9, 8)` Improvements) and Mod-`3`/Mod-`6` Phase Cancellation

This module combines the two-variable torus SOS upper bounds of
`TorusPhaseFactorizationAndPairedSuprema` with `ℚ[X]` linear-quotient resultant nonvanishing and
rational sign-change root bounds to prove:

1. **`single_class_five_mod_six_mahler_bound`** (*alternative paired-resultant derivation at `(r, m) = (5, 6)`*):
   gives an elementary multi-modulus phase-cancellation derivation of `2^d ≤ M(P)^(2d + 2)` and
   `M(P) ≥ 2^(2/5) ≈ 1.319508` between `(1 + X)(1 - X^d)` modulo `3` and
   `(1 - 2X) + X^d (2 - X)` modulo `6`. Note that because every `P ∈ 𝒫_{6, 5}` has all odd
   coefficients, Borwein–Dobrowolski–Mossinghoff (*Ann. of Math.* **166** (2007), 347–366; restated
   as Jha–Thangadurai Theorem 2.4) already establishes the stronger bound
   `M(P) ≥ 5^(d / (4(d + 1)))` (`≥ 5^(1/5) ≈ 1.37973` for `d ≥ 4`, and `M(P) ≥ 4` at `d = 2`), so
   `(5, 6)` is included only as an independent elementary resultant derivation of a weaker constant.
2. **`single_class_three_odd_modulus_paired_bound` & `single_class_minus_one_odd_modulus_paired_bound`**:
   establishes the disjunctive paired-lift bounds for odd `m = 2s + 1 ≥ 7` (`s ≥ 3`): with
   `B := (m^2 / (12(s - 1)))^(2 / 5)`, every `P ∈ 𝒫_{m, 3}` satisfies `M(P) ≥ 2` or
   `(m^2 / (12(s - 1)))^d ≤ M(P)^(2d + 2)` (hence uniform cap `M(P) ≥ min(2, B)`), and every
   `P ∈ 𝒫_{m, m - 1}` satisfies `M(P) ≥ 17 / 10` or `(m^2 / (12(s - 1)))^d ≤ M(P)^(2d + 2)`
   (hence uniform cap `M(P) ≥ min(17 / 10, B)`). The `2` / `17 / 10` caps are essential
   (e.g., `X^2 + 3X + 1 ∈ 𝒫_{101, 3}` has `M = (3 + √5)/2 ≈ 2.618 < B ≈ 3.131`), and for `m ≥ 11`
   (e.g., `m = 13, r = 3`, where `B ≈ 1.513 < (13/6)^(2/3) ≈ 1.674`), Jha–Thangadurai's
   `Theorem 1.2` gives a stronger bound.
3. **Explicit improvements over best known bounds at `(m, r) ∈ {(7, 3), (7, 6), (9, 8)}`**
   (`single_class_three_mod_seven_mahler_bound`, `single_class_six_mod_seven_mahler_bound`,
   `single_class_eight_mod_nine_mahler_bound`; plus `single_class_three_mod_nine_mahler_bound`):
   at prime `m = 7` (`r ∈ {3, 6}`, where no divisor-modulus or all-odd-coefficient reduction applies),
   improves Jha–Thangadurai's `(7 / 6)^(2 / 3) ≈ 1.108233` to `(49 / 24)^(2 / 5) ≈ 1.330392`; and
   at `(m, r) = (9, 8)` (`8 ≡ 2 (mod 3)`, mixed coefficient parity), improves
   `(3 / 2)^(2 / 3) ≈ 1.310371` to `(9 / 4)^(2 / 5) ≈ 1.383162`. By contrast, at `(m, r) = (9, 3)`,
   `(9 / 4)^(2 / 5) ≈ 1.383162` improves only the unreduced `Theorem 1.2` display `(3 / 2)^(2 / 3)`,
   because reducing modulo `3` places `P` in `𝒫_{3, 0}` where Jha–Thangadurai Lemma 3.1 already
   gives `M(P) ≥ √10 / 2 ≈ 1.581139`.
-/

set_option autoImplicit false

namespace TruthMines.LehmerMahlerCongruenceBounds

open Polynomial

/-! ## Unified coefficient, degree, and linear-quotient `ℚ[X]` helpers for degree-`(d + 1)` lifts -/

private lemma linear_lift_deg_and_coeffs (u₀ u₁ v₀ v₁ : ℤ) {d : ℕ} (hd2 : 2 ≤ d) :
    let H : ℤ[X] := (C u₀ + C u₁ * X) + X ^ d * (C v₀ + C v₁ * X)
    H.natDegree ≤ d + 1 ∧ H.coeff 0 = u₀ ∧ H.coeff 1 = u₁ ∧ H.coeff (d + 1) = v₁ := by
  intro H
  have hdeg : H.natDegree ≤ d + 1 := by
    dsimp [H]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_C]; exact Nat.zero_le _
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_X]; omega
    · refine natDegree_mul_le.trans ?_
      have h1 : (X ^ d : ℤ[X]).natDegree ≤ d := by simp
      have h2 : (C v₀ + C v₁ * X : ℤ[X]).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_C]; exact Nat.zero_le _
        · refine (natDegree_C_mul_le _ _).trans ?_
          rw [natDegree_X]
      omega
  have hexp : H = C u₀ + C u₁ * X + C v₀ * X ^ d + C v₁ * X ^ (d + 1) := by
    dsimp [H]; rw [pow_succ]; ring
  have hc0 : H.coeff 0 = u₀ := by
    rw [hexp, coeff_add, coeff_add, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
    ring
  have hc1 : H.coeff 1 = u₁ := by
    rw [hexp, coeff_add, coeff_add, coeff_add, coeff_C_of_ne_zero one_ne_zero,
      coeff_C_mul, coeff_X_one, mul_one,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
    ring
  have hcd1 : H.coeff (d + 1) = v₁ := by
    rw [hexp, coeff_add, coeff_add, coeff_add, coeff_C_of_ne_zero (by omega),
      coeff_C_mul, coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    ring
  exact ⟨hdeg, hc0, hc1, hcd1⟩

private lemma map_rat_dvd_of_resultant_eq_zero {P H : ℤ[X]}
    (hP : IsLehmerCandidate P) (hHdeg : H.natDegree ≤ P.natDegree + 1)
    (hres0 : P.resultant H P.natDegree (P.natDegree + 1) = 0) :
    P.map (Int.castRingHom ℚ) ∣ H.map (Int.castRingHom ℚ) := by
  let φC := Int.castRingHom ℂ
  let φQ := Int.castRingHom ℚ
  have hprod : ((((P.map φC).roots).map (H.map φC).eval).prod : ℂ) = 0 := by
    rw [← complex_resultant_eq_prod_eval_of_monic P H (P.natDegree + 1) hP.monic hHdeg,
      hres0, Int.cast_zero]
  rw [Multiset.prod_eq_zero_iff] at hprod
  rcases Multiset.mem_map.mp hprod with ⟨α, hαroot, hHα⟩
  have hPα : (P.map φC).eval α = 0 := (mem_roots (hP.monic.map φC).ne_zero).mp hαroot
  have hPQ_irred : Irreducible (P.map φQ) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hP.monic).mp hP.irreducible
  by_contra hndvd
  have hcop : IsCoprime (P.map φQ) (H.map φQ) := hPQ_irred.coprime_iff_not_dvd.mpr hndvd
  rcases hcop with ⟨A, B, hAB⟩
  have hABC := congrArg (fun F : ℚ[X] ↦ (F.map (algebraMap ℚ ℂ)).eval α) hAB
  have hmapP : (P.map φQ).map (algebraMap ℚ ℂ) = P.map φC := by rw [Polynomial.map_map]; congr 1
  have hmapH : (H.map φQ).map (algebraMap ℚ ℂ) = H.map φC := by rw [Polynomial.map_map]; congr 1
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, hmapP, hmapH,
    eval_add, eval_mul, eval_one, hPα, hHα, mul_zero, add_zero] at hABC
  exact zero_ne_one hABC

private lemma eq_mul_C_mul_one_sub_X_of_resultant_eq_zero {P H : ℤ[X]} {s : ℤ}
    (hP : IsLehmerCandidate P) (hs : s ≠ 0) (hHdeg : H.natDegree ≤ P.natDegree + 1)
    (hlead : H.coeff (P.natDegree + 1) = -s) (hzero : H.coeff 0 = s)
    (hres0 : P.resultant H P.natDegree (P.natDegree + 1) = 0) :
    H = P * (C s * (1 - X)) := by
  let φQ := Int.castRingHom ℚ
  set d : ℕ := P.natDegree
  obtain ⟨L, hL⟩ := map_rat_dvd_of_resultant_eq_zero hP hHdeg hres0
  have hHQ_deg_eq : (H.map φQ).natDegree = d + 1 := by
    refine le_antisymm (natDegree_map_le.trans hHdeg) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_map, hlead]
    simp only [φQ, eq_intCast]
    exact_mod_cast (neg_ne_zero.mpr hs)
  have hL_ne : L ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hL; rw [hL, natDegree_zero] at hHQ_deg_eq; omega
  have hPQ_deg : (P.map φQ).natDegree = d := hP.monic.natDegree_map φQ
  have hL_deg : L.natDegree = 1 := by
    have hmul_deg := Polynomial.natDegree_mul (hP.monic.map φQ).ne_zero hL_ne
    rw [← hL, hHQ_deg_eq, hPQ_deg] at hmul_deg
    omega
  have hL_form : L = C (L.coeff 1) * X + C (L.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hL_deg.le
  have hL0 : L.coeff 0 = (s : ℚ) := by
    have hc0 := congrArg (fun F : ℚ[X] ↦ F.coeff 0) hL
    simp only [mul_coeff_zero, coeff_map, hzero, hP.coeff_zero_eq_one, eq_intCast,
      Int.cast_one, one_mul] at hc0
    exact hc0.symm
  have hL1 : L.coeff 1 = -(s : ℚ) := by
    have hcd1 : (H.map φQ).leadingCoeff = (P.map φQ).leadingCoeff * L.leadingCoeff := by
      rw [hL, Polynomial.leadingCoeff_mul]
    rw [← Polynomial.coeff_natDegree, hHQ_deg_eq, coeff_map, hlead,
      (hP.monic.map φQ).leadingCoeff, one_mul, ← Polynomial.coeff_natDegree, hL_deg] at hcd1
    simpa [φQ] using hcd1.symm
  have hL_eq : L = ((C s * (1 - X) : ℤ[X]).map φQ) := by
    rw [hL_form, hL1, hL0]
    have hrhs : ((C s * (1 - X) : ℤ[X]).map φQ) = C (s : ℚ) * (1 - X) := by
      simp [φQ]
    rw [hrhs, map_neg]
    ring
  rw [hL_eq, ← Polynomial.map_mul] at hL
  exact Polynomial.map_injective φQ φQ.injective_int hL

private lemma coeff_one_mul_C_one_sub_X {P : ℤ[X]} (hP : IsLehmerCandidate P) (s : ℤ) :
    (P * (C s * (1 - X))).coeff 1 = s * (P.coeff 1 - 1) := by
  have hrw : P * (C s * (1 - X)) = C s * P - C s * (P * X) := by ring
  rw [hrw, coeff_sub, coeff_C_mul, coeff_C_mul, Polynomial.coeff_mul_X P 0,
    hP.coeff_zero_eq_one]
  ring

/-- `Res(P, B_{d, s}) ≠ 0` for `B_{d, s}(X) = (s - X) + X^d (1 - s X)` and every `s ≥ 2`. -/
lemma resultant_second_lift_three_ne_zero {P : ℤ[X]} {s : ℕ}
    (hP : IsLehmerCandidate P) (hs : 2 ≤ s) :
    P.resultant ((C (s : ℤ) - X) + X ^ P.natDegree * (1 - C (s : ℤ) * X))
      P.natDegree (P.natDegree + 1) ≠ 0 := by
  intro hres0
  set d : ℕ := P.natDegree
  set B : ℤ[X] := (C (s : ℤ) - X) + X ^ d * (1 - C (s : ℤ) * X)
  have hB_eq : B = (C (s : ℤ) + C (-1) * X) + X ^ d * (C 1 + C (-(s : ℤ)) * X) := by
    dsimp [B]; simp [sub_eq_add_neg]
  obtain ⟨hBdeg, hB0, hBc1, hBlead⟩ :=
    hB_eq ▸ linear_lift_deg_and_coeffs (s : ℤ) (-1) 1 (-(s : ℤ)) hP.twoLeDeg
  have hfac := eq_mul_C_mul_one_sub_X_of_resultant_eq_zero hP (by omega : (s : ℤ) ≠ 0)
    hBdeg hBlead hB0 hres0
  have hc1 := congrArg (fun F : ℤ[X] ↦ F.coeff 1) hfac
  rw [hBc1, coeff_one_mul_C_one_sub_X hP (s : ℤ)] at hc1
  have hdvd : (s : ℤ) ∣ 1 := ⟨1 - P.coeff 1, by linarith⟩
  have hle : (s : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
  omega

/-- Mirror nonvanishing `Res(P, D_{d, s}) ≠ 0` for `D_{d, s}(X) = (s + X) - X^d (1 + s X)` (`s ≥ 2`). -/
lemma resultant_second_lift_minus_one_ne_zero {P : ℤ[X]} {s : ℕ}
    (hP : IsLehmerCandidate P) (hs : 2 ≤ s) :
    P.resultant ((C (s : ℤ) + X) - X ^ P.natDegree * (1 + C (s : ℤ) * X))
      P.natDegree (P.natDegree + 1) ≠ 0 := by
  intro hres0
  set d : ℕ := P.natDegree
  set D : ℤ[X] := (C (s : ℤ) + X) - X ^ d * (1 + C (s : ℤ) * X)
  have hD_eq : D = (C (s : ℤ) + C 1 * X) + X ^ d * (C (-1) + C (-(s : ℤ)) * X) := by
    dsimp [D]; simp [sub_eq_add_neg]; ring
  obtain ⟨hDdeg, hD0, hDc1, hDlead⟩ :=
    hD_eq ▸ linear_lift_deg_and_coeffs (s : ℤ) 1 (-1) (-(s : ℤ)) hP.twoLeDeg
  have hfac := eq_mul_C_mul_one_sub_X_of_resultant_eq_zero hP (by omega : (s : ℤ) ≠ 0)
    hDdeg hDlead hD0 hres0
  have hc1 := congrArg (fun F : ℤ[X] ↦ F.coeff 1) hfac
  rw [hDc1, coeff_one_mul_C_one_sub_X hP (s : ℤ)] at hc1
  have hdvd : (s : ℤ) ∣ 1 := ⟨P.coeff 1 - 1, hc1⟩
  have hle : (s : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
  omega

/-- If `Res(P, A_d) = 0` where `A_d(X) = (1 + 2X) - X^d (2 + X)`, then `P` has a real root in
`[-4, -2]` and therefore `2 ≤ intMahlerMeasure P`. -/
lemma mahlerMeasure_ge_two_of_resultant_first_lift_three_eq_zero {P : ℤ[X]}
    (hP : IsLehmerCandidate P)
    (hres0 : P.resultant ((1 + C 2 * X) - X ^ P.natDegree * (C 2 + X))
      P.natDegree (P.natDegree + 1) = 0) :
    (2 : ℝ) ≤ intMahlerMeasure P := by
  set d : ℕ := P.natDegree
  set A : ℤ[X] := (1 + C 2 * X) - X ^ d * (C 2 + X)
  have hA_eq : A = (C 1 + C 2 * X) + X ^ d * (C (-2) + C (-1) * X) := by
    dsimp [A]; simp [sub_eq_add_neg]; ring
  obtain ⟨hAdeg, hA0, _, hAlead⟩ :=
    hA_eq ▸ linear_lift_deg_and_coeffs 1 2 (-2) (-1) hP.twoLeDeg
  have hfac := eq_mul_C_mul_one_sub_X_of_resultant_eq_zero hP one_ne_zero hAdeg hAlead hA0 hres0
  simp only [map_one, one_mul] at hfac
  have hev_neg2 : (P.map (Int.castRingHom ℝ)).eval (-2) ≤ 0 := by
    have hAev := congrArg (fun F : ℤ[X] ↦ (F.map (Int.castRingHom ℝ)).eval (-2)) hfac
    dsimp [A] at hAev
    simp at hAev
    linarith
  have hev_neg4 : 0 ≤ (P.map (Int.castRingHom ℝ)).eval (-4) := by
    have hAev := congrArg (fun F : ℤ[X] ↦ (F.map (Int.castRingHom ℝ)).eval (-4)) hfac
    dsimp [A] at hAev
    simp at hAev
    have heven_pow : (-4 : ℝ) ^ d = (4 : ℝ) ^ d := hP.evenDeg.neg_pow 4
    have h4ge : (16 : ℝ) ≤ (4 : ℝ) ^ d := by
      calc
        (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
        _ ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hP.twoLeDeg
    rw [heven_pow] at hAev
    linarith
  obtain ⟨x, hxIcc, hxroot⟩ :=
    exists_real_root_Icc_of_sign_change_rev P (u := -4) (v := -2) (by norm_num) hev_neg4 hev_neg2
  have hxabs : (2 : ℝ) ≤ |x| := by
    have : x ≤ -2 := hxIcc.2
    rw [abs_of_nonpos (by linarith)]
    linarith
  exact hxabs.trans (abs_le_intMahlerMeasure_of_real_eval_eq_zero hP.monic hxroot)

/-- If `Res(P, C_d) = 0` where `C_d(X) = (1 - 2X) + X^d (2 - X)` and `4 ≤ d`, then `P` has a real
root in `[17/10, 2]` and therefore `17 / 10 ≤ intMahlerMeasure P`. -/
lemma mahlerMeasure_ge_seventeen_tenths_of_resultant_first_lift_minus_one_eq_zero {P : ℤ[X]}
    (hP : IsLehmerCandidate P) (hd4 : 4 ≤ P.natDegree)
    (hres0 : P.resultant ((1 - C 2 * X) + X ^ P.natDegree * (C 2 - X))
      P.natDegree (P.natDegree + 1) = 0) :
    (17 : ℝ) / 10 ≤ intMahlerMeasure P := by
  set d : ℕ := P.natDegree
  set Cpoly : ℤ[X] := (1 - C 2 * X) + X ^ d * (C 2 - X)
  have hC_eq : Cpoly = (C 1 + C (-2) * X) + X ^ d * (C 2 + C (-1) * X) := by
    dsimp [Cpoly]; simp [sub_eq_add_neg]
  obtain ⟨hCdeg, hC0, _, hClead⟩ :=
    hC_eq ▸ linear_lift_deg_and_coeffs 1 (-2) 2 (-1) hP.twoLeDeg
  have hfac := eq_mul_C_mul_one_sub_X_of_resultant_eq_zero hP one_ne_zero hCdeg hClead hC0 hres0
  simp only [map_one, one_mul] at hfac
  have hev_low : (P.map (Int.castRingHom ℝ)).eval ((17 : ℝ) / 10) ≤ 0 := by
    have hCev := congrArg (fun F : ℤ[X] ↦ (F.map (Int.castRingHom ℝ)).eval ((17 : ℝ) / 10)) hfac
    dsimp [Cpoly] at hCev
    simp at hCev
    have hpow4 : ((17 : ℝ) / 10) ^ 4 ≤ ((17 : ℝ) / 10) ^ d :=
      pow_le_pow_right₀ (by norm_num) hd4
    linarith [show ((17 : ℝ) / 10) ^ 4 = 83521 / 10000 by norm_num]
  have hev_high : 0 ≤ (P.map (Int.castRingHom ℝ)).eval 2 := by
    have hCev := congrArg (fun F : ℤ[X] ↦ (F.map (Int.castRingHom ℝ)).eval 2) hfac
    dsimp [Cpoly] at hCev
    simp at hCev
    linarith
  obtain ⟨x, hxIcc, hxroot⟩ :=
    exists_real_root_Icc_of_sign_change P (u := (17 : ℝ) / 10) (v := 2) (by norm_num)
      hev_low hev_high
  have hxabs : (17 : ℝ) / 10 ≤ |x| := by
    have : (17 : ℝ) / 10 ≤ x := hxIcc.1
    rw [abs_of_nonneg (by linarith)]
    exact this
  exact hxabs.trans (abs_le_intMahlerMeasure_of_real_eval_eq_zero hP.monic hxroot)

/-! ## Multi-Modulus Phase-Cancellation Derivation at `m = 6, r = 5` -/

/-- **Alternative Multi-Modulus Paired-Resultant Bound at `(r, m) = (5, 6)`**:
Every `P ∈ 𝒫_{6, 5}` satisfies `2^d ≤ M(P)^(2d + 2)` and `M(P) ≥ 2^(2/5) ≈ 1.319508` via mod-`3` /
mod-`6` phase cancellation (note that since all coefficients of `P ∈ 𝒫_{6, 5}` are odd,
Borwein–Dobrowolski–Mossinghoff 2007 already gives the stronger bound `M(P) ≥ 5^(d / (4(d + 1)))`). -/
theorem single_class_five_mod_six_mahler_bound {P : ℤ[X]}
    (hP : InSingleResidueClass 6 5 P) :
    (2 : ℝ) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
      (2 : ℝ) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P := by
  set d : ℕ := P.natDegree
  have hd2 : 2 ≤ d := hP.1.twoLeDeg
  have hpow : (2 : ℝ) ^ d ≤ (intMahlerMeasure P) ^ (2 * d + 2) := by
    rcases eq_or_lt_of_le hd2 with hdeg2 | hdeg_gt2
    · obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
      rcases hP.2 1 le_rfl (by omega) with ⟨k, hk⟩
      have habs5 : (5 : ℤ) ≤ |P.coeff 1| := by
        have hcoeff : P.coeff 1 = 5 + 6 * k := by omega
        have hkne_neg1 : k ≠ -1 := by
          intro hk1; rw [hk1] at hcoeff; rw [hcoeff] at habs3; norm_num at habs3
        rw [hcoeff]
        rcases lt_trichotomy k 0 with hklt | rfl | hkgt
        · have : k ≤ -2 := by omega
          rw [abs_of_nonpos (by omega)]; omega
        · norm_num
        · rw [abs_of_nonneg (by omega)]; omega
      have hM4 : (4 : ℝ) ≤ intMahlerMeasure P := by
        have : (5 : ℝ) ≤ (|P.coeff 1| : ℝ) := by exact_mod_cast habs5
        linarith
      rw [← hdeg2]
      calc
        (2 : ℝ) ^ 2 ≤ (4 : ℝ) ^ (2 * 2 + 2) := by norm_num
        _ ≤ (intMahlerMeasure P) ^ (2 * 2 + 2) := pow_le_pow_left₀ (by norm_num) hM4 _
    · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
      set H₃ : ℤ[X] := (1 + X) * (1 - X ^ d)
      set H₆ : ℤ[X] := (1 - C 2 * X) + X ^ d * (C 2 - X)
      by_cases hres6_zero : P.resultant H₆ d (d + 1) = 0
      · have hM17 : (17 : ℝ) / 10 ≤ intMahlerMeasure P :=
          mahlerMeasure_ge_seventeen_tenths_of_resultant_first_lift_minus_one_eq_zero hP.1 hd4
            hres6_zero
        calc
          (2 : ℝ) ^ d ≤ (((17 : ℝ) / 10) ^ 2) ^ d :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) d
          _ = ((17 : ℝ) / 10) ^ (2 * d) * 1 := by rw [← pow_mul]; ring
          _ ≤ ((17 : ℝ) / 10) ^ (2 * d) * ((17 : ℝ) / 10) ^ 2 :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = ((17 : ℝ) / 10) ^ (2 * d + 2) := by rw [← pow_add]
          _ ≤ (intMahlerMeasure P) ^ (2 * d + 2) :=
            pow_le_pow_left₀ (by norm_num) hM17 (2 * d + 2)
      · have hP_mod3 : InSingleResidueClass 3 2 P := by
          refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
          rcases hP.2 j hj1 hjd with ⟨k, hk⟩
          exact ⟨1 + 2 * k, by omega⟩
        obtain ⟨Q₃, hQ₃⟩ := single_class_two_telescoping_mod hP_mod3
        have hdeg_H3 : H₃.natDegree ≤ d + 1 := by
          dsimp [H₃]
          refine natDegree_mul_le.trans ?_
          have h1 : (1 + X : ℤ[X]).natDegree ≤ 1 := by simp
          have h2 : (1 - X ^ d : ℤ[X]).natDegree ≤ d := by
            simpa using cyclotomic_binomial_sub_natDegree_le 1 d
          omega
        have h1mX : (1 - X : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
          have hle1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
            simpa using cyclotomic_binomial_sub_natDegree_le 1 1
          omega
        have hres3_dvd : (3 : ℤ) ^ d ∣ P.resultant H₃ d (d + 1) :=
          pow_dvd_resultant_of_mod_mul P H₃ (1 - X) Q₃ 3 (d + 1) h1mX hQ₃
        have hres3_ne : P.resultant H₃ d (d + 1) ≠ 0 := by
          have heq : H₃ = (1 + C 1 * X ^ 1) * (1 - C 1 * X ^ d) := by dsimp [H₃]; simp
          rw [heq]
          exact resultant_ne_zero_of_cyclotomic_roots hP.1 (heq ▸ hdeg_H3)
            (roots_of_cyclotomic_binomial_pair (by norm_num) (by norm_num) le_rfl (by omega))
        have hres3_ge : (3 : ℝ) ^ d ≤ |(P.resultant H₃ d (d + 1) : ℝ)| :=
          pow_le_abs_resultant_of_dvd (by norm_num) hres3_dvd hres3_ne
        obtain ⟨Q₀, hQ₀⟩ := single_class_general_telescoping_mod hP
        have hH6_mod : ∃ Q₆ : ℤ[X], H₆ = C 6 * Q₆ + P * (1 - X) := by
          refine ⟨Q₀ + (X ^ d - X), ?_⟩
          have hpoly : ∀ (U Q M Ppoly Crm1 : ℤ[X]),
              Crm1 = M - C 2 →
              (1 + Crm1 * X) - U * (Crm1 + X) = M * Q + Ppoly * (1 - X) →
              (1 - C 2 * X) + U * (C 2 - X) = M * (Q + (U - X)) + Ppoly * (1 - X) := by
            intro U Q M Ppoly Crm1 hCrm1 hQeq
            calc
              (1 - C 2 * X) + U * (C 2 - X)
                  = ((1 + (M - C 2) * X) - U * ((M - C 2) + X)) + M * (U - X) := by ring
              _ = (M * Q + Ppoly * (1 - X)) + M * (U - X) := by rw [← hCrm1, hQeq]
              _ = M * (Q + (U - X)) + Ppoly * (1 - X) := by ring
          have hrm1 : (C ((5 : ℤ) - 1) : ℤ[X]) = C 6 - C 2 := by
            have hZ : ((5 : ℤ) - 1) = 6 - 2 := by norm_num
            rw [hZ, map_sub]
          exact hpoly (X ^ d) Q₀ (C 6) P (C ((5 : ℤ) - 1)) hrm1 hQ₀
        rcases hH6_mod with ⟨Q₆, hQ₆⟩
        have hH6_eq : H₆ = (C 1 + C (-2) * X) + X ^ d * (C 2 + C (-1) * X) := by
          dsimp [H₆]; simp [sub_eq_add_neg]
        have hdeg_H6 : H₆.natDegree ≤ d + 1 :=
          (hH6_eq ▸ linear_lift_deg_and_coeffs 1 (-2) 2 (-1) hd2).1
        have hres6_dvd : (6 : ℤ) ^ d ∣ P.resultant H₆ d (d + 1) :=
          pow_dvd_resultant_of_mod_mul P H₆ (1 - X) Q₆ 6 (d + 1) h1mX hQ₆
        have hres6_ge : (6 : ℝ) ^ d ≤ |(P.resultant H₆ d (d + 1) : ℝ)| :=
          pow_le_abs_resultant_of_dvd (by norm_num) hres6_dvd hres6_zero
        have hsup_prod : ∀ z : ℂ, ‖z‖ = 1 →
            ‖(H₃.map (Int.castRingHom ℂ)).eval z * (H₆.map (Int.castRingHom ℂ)).eval z‖ ≤ 9 := by
          intro z hz
          have hw : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
          have hev : (H₃.map (Int.castRingHom ℂ)).eval z * (H₆.map (Int.castRingHom ℂ)).eval z =
              ((1 + z) * (1 - z ^ d)) * ((1 - 2 * z) + z ^ d * (2 - z)) := by
            dsimp [H₃, H₆]; simp
          rw [hev]
          exact mod_three_six_phase_cancel_sup_bound hz hw
        have hmul_bound :=
          abs_mul_resultant_le_sup_pow_mul_intMahlerMeasure_pow P H₃ H₆ (d + 1) (d + 1)
            hP.1.monic hdeg_H3 hdeg_H6 (by norm_num) hsup_prod
        have h18 : (9 : ℝ) ^ d * (2 : ℝ) ^ d ≤
            (9 : ℝ) ^ d * (intMahlerMeasure P) ^ (2 * d + 2) := by
          calc
            (9 : ℝ) ^ d * (2 : ℝ) ^ d = (3 : ℝ) ^ d * (6 : ℝ) ^ d := by
              rw [← mul_pow, ← mul_pow]; norm_num
            _ ≤ |(P.resultant H₃ d (d + 1) : ℝ)| * |(P.resultant H₆ d (d + 1) : ℝ)| :=
              mul_le_mul hres3_ge hres6_ge (by positivity) (abs_nonneg _)
            _ ≤ (9 : ℝ) ^ d * (intMahlerMeasure P) ^ ((d + 1) + (d + 1)) := hmul_bound
            _ = (9 : ℝ) ^ d * (intMahlerMeasure P) ^ (2 * d + 2) := by
              congr 2; omega
        exact le_of_mul_le_mul_left h18 (by positivity)
  refine ⟨hpow, ?_⟩
  rcases eq_or_lt_of_le hd2 with hdeg2 | hdeg_gt2
  · obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
    have hM2 : (2 : ℝ) ≤ intMahlerMeasure P := by
      have : (3 : ℝ) ≤ (|P.coeff 1| : ℝ) := by exact_mod_cast habs3
      linarith
    exact (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)).trans hM2
  · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    have hrpow_d : (2 : ℝ) ^ ((d : ℝ) / ((2 * d + 2 : ℕ) : ℝ)) ≤ intMahlerMeasure P :=
      rpow_le_of_pow_le_pow (by norm_num) hP.1.intMahlerMeasure_pos (by omega) hpow
    have hexp : (2 : ℝ) / 5 ≤ (d : ℝ) / ((2 * d + 2 : ℕ) : ℝ) := by
      have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hrpow_d

/-! ## Main Theorem B: Odd-Modulus `m = 2s + 1 ≥ 7` Paired-Lift Improvements (`r = 3` and `r = m - 1`) -/

/-- **General Odd-Modulus Paired-Lift Bound for `r = 3` (`m = 2s + 1 ≥ 7`, `s ≥ 3`)**:
Every `P ∈ 𝒫_{2s + 1, 3}` satisfies either `M(P) ≥ 2` or
`(((2s + 1)^2) / (12(s - 1)))^d ≤ M(P)^(2d + 2)`. -/
theorem single_class_three_odd_modulus_paired_bound {P : ℤ[X]} {s : ℕ}
    (hs : 3 ≤ s) (hP : InSingleResidueClass ((2 * s + 1 : ℕ) : ℤ) 3 P) :
    (2 : ℝ) ≤ intMahlerMeasure P ∨
      ((((2 * (s : ℝ) + 1) ^ 2) / (12 * ((s : ℝ) - 1))) ^ P.natDegree ≤
          (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
        (((2 * (s : ℝ) + 1) ^ 2) / (12 * ((s : ℝ) - 1))) ^ ((2 : ℝ) / 5) ≤
          intMahlerMeasure P) := by
  set d : ℕ := P.natDegree
  have hd2 : 2 ≤ d := hP.1.twoLeDeg
  rcases eq_or_lt_of_le hd2 with hdeg2 | hdeg_gt2
  · left
    obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
    have : (3 : ℝ) ≤ (|P.coeff 1| : ℝ) := by exact_mod_cast habs3
    linarith
  · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    set A : ℤ[X] := (1 + C 2 * X) - X ^ d * (C 2 + X)
    set B : ℤ[X] := (C (s : ℤ) - X) + X ^ d * (1 - C (s : ℤ) * X)
    by_cases hresA0 : P.resultant A d (d + 1) = 0
    · left
      exact mahlerMeasure_ge_two_of_resultant_first_lift_three_eq_zero hP.1 hresA0
    · right
      obtain ⟨QA, hQA⟩ := single_class_general_telescoping_mod hP
      have hA_mod : A = C ((2 * s + 1 : ℕ) : ℤ) * QA + P * (1 - X) := by
        have h31 : ((3 : ℤ) - 1) = 2 := by norm_num
        dsimp [A]
        rw [← h31]
        exact hQA
      have hB_mod : ∃ QB : ℤ[X],
          B = C ((2 * s + 1 : ℕ) : ℤ) * QB + P * (C (s : ℤ) * (1 - X)) := by
        refine ⟨C (s : ℤ) * QA + (X ^ d - X), ?_⟩
        have hpoly : ∀ (U Q M Ppoly Cs Ctwo : ℤ[X]),
            M = Ctwo * Cs + 1 →
            (1 + Ctwo * X) - U * (Ctwo + X) = M * Q + Ppoly * (1 - X) →
            (Cs - X) + U * (1 - Cs * X) =
              M * (Cs * Q + (U - X)) + Ppoly * (Cs * (1 - X)) := by
          intro U Q M Ppoly Cs Ctwo hM hAeq
          calc
            (Cs - X) + U * (1 - Cs * X)
                = Cs * ((1 + Ctwo * X) - U * (Ctwo + X)) + (Ctwo * Cs + 1) * (U - X) := by
                  ring
            _ = Cs * (M * Q + Ppoly * (1 - X)) + M * (U - X) := by rw [hAeq, ← hM]
            _ = M * (Cs * Q + (U - X)) + Ppoly * (Cs * (1 - X)) := by ring
        have hM_split : (C ((2 * s + 1 : ℕ) : ℤ) : ℤ[X]) = C 2 * C (s : ℤ) + 1 := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul, map_one]
        exact hpoly (X ^ d) QA (C ((2 * s + 1 : ℕ) : ℤ)) P (C (s : ℤ)) (C 2) hM_split hA_mod
      rcases hB_mod with ⟨QB, hQB⟩
      have hA_eq : A = (C 1 + C 2 * X) + X ^ d * (C (-2) + C (-1) * X) := by
        dsimp [A]; simp [sub_eq_add_neg]; ring
      have hAdeg : A.natDegree ≤ d + 1 :=
        (hA_eq ▸ linear_lift_deg_and_coeffs 1 2 (-2) (-1) hd2).1
      have hB_eq : B = (C (s : ℤ) + C (-1) * X) + X ^ d * (C 1 + C (-(s : ℤ)) * X) := by
        dsimp [B]; simp [sub_eq_add_neg]
      have hBdeg : B.natDegree ≤ d + 1 :=
        (hB_eq ▸ linear_lift_deg_and_coeffs (s : ℤ) (-1) 1 (-(s : ℤ)) hd2).1
      have h1mX : (1 - X : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
        have hle1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
          simpa using cyclotomic_binomial_sub_natDegree_le 1 1
        omega
      have hs1mX : (C (s : ℤ) * (1 - X) : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
        have hle1 : (C (s : ℤ) * (1 - X) : ℤ[X]).natDegree ≤ 1 :=
          (natDegree_C_mul_le _ _).trans (by simpa using cyclotomic_binomial_sub_natDegree_le 1 1)
        omega
      have hresA_dvd := pow_dvd_resultant_of_mod_mul P A (1 - X) QA ((2 * s + 1 : ℕ) : ℤ)
        (d + 1) h1mX hA_mod
      have hresB_dvd := pow_dvd_resultant_of_mod_mul P B (C (s : ℤ) * (1 - X)) QB
        ((2 * s + 1 : ℕ) : ℤ) (d + 1) hs1mX hQB
      have hresB_ne := resultant_second_lift_three_ne_zero hP.1 (by omega : 2 ≤ s)
      have hm_pos : (0 : ℤ) < ((2 * s + 1 : ℕ) : ℤ) := by omega
      have hresA_ge := pow_le_abs_resultant_of_dvd hm_pos hresA_dvd hresA0
      have hresB_ge := pow_le_abs_resultant_of_dvd hm_pos hresB_dvd hresB_ne
      have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hsup_AB : ∀ z : ℂ, ‖z‖ = 1 →
          ‖(A.map (Int.castRingHom ℂ)).eval z * (B.map (Int.castRingHom ℂ)).eval z‖ ≤
            12 * ((s : ℝ) - 1) := by
        intro z hz
        have hw : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
        have hev : (A.map (Int.castRingHom ℂ)).eval z * (B.map (Int.castRingHom ℂ)).eval z =
            ((1 + 2 * z) - z ^ d * (2 + z)) *
              ((((s : ℝ) : ℂ) - z) + z ^ d * (1 - (((s : ℝ) : ℂ) * z))) := by
          dsimp [A, B]; simp
        rw [hev]
        exact paired_lift_three_torus_sup_bound hsR hz hw
      have hmul_bound :=
        abs_mul_resultant_le_sup_pow_mul_intMahlerMeasure_pow P A B (d + 1) (d + 1)
          hP.1.monic hAdeg hBdeg (by linarith) hsup_AB
      have h12_pos : 0 < (12 * ((s : ℝ) - 1)) ^ d := pow_pos (by linarith) d
      have hpow_main :
          (((2 * (s : ℝ) + 1) ^ 2) / (12 * ((s : ℝ) - 1))) ^ d ≤
            (intMahlerMeasure P) ^ (2 * d + 2) := by
        rw [div_pow, div_le_iff₀ h12_pos]
        have hlhs : ((2 * (s : ℝ) + 1) ^ 2) ^ d =
            (((2 * s + 1 : ℕ) : ℝ) ^ d) * (((2 * s + 1 : ℕ) : ℝ) ^ d) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, sq, mul_pow]
        rw [hlhs]
        calc
          (((2 * s + 1 : ℕ) : ℝ) ^ d) * (((2 * s + 1 : ℕ) : ℝ) ^ d)
              ≤ |(P.resultant A d (d + 1) : ℝ)| * |(P.resultant B d (d + 1) : ℝ)| :=
            mul_le_mul hresA_ge hresB_ge (by positivity) (abs_nonneg _)
          _ ≤ (12 * ((s : ℝ) - 1)) ^ d * (intMahlerMeasure P) ^ ((d + 1) + (d + 1)) := hmul_bound
          _ = (intMahlerMeasure P) ^ (2 * d + 2) * (12 * ((s : ℝ) - 1)) ^ d := by
            rw [mul_comm]; congr 2; omega
      refine ⟨hpow_main, ?_⟩
      have hbase_ge1 : 1 ≤ ((2 * (s : ℝ) + 1) ^ 2) / (12 * ((s : ℝ) - 1)) := by
        rw [one_le_div (by linarith)]
        nlinarith
      have hrpow_d := rpow_le_of_pow_le_pow hbase_ge1 hP.1.intMahlerMeasure_pos (by omega) hpow_main
      have hexp : (2 : ℝ) / 5 ≤ (d : ℝ) / ((2 * d + 2 : ℕ) : ℝ) := by
        have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp).trans hrpow_d

/-- Explicit unconditional `m = 7, r = 3` improvement: `(49 / 24)^d ≤ M(P)^(2d + 2)` and
`M(P) ≥ (49 / 24)^(2 / 5) ≈ 1.330392` for all `P ∈ 𝒫_{7, 3}`, strictly improving Jha–Thangadurai's
`(7 / 6)^(2 / 3) ≈ 1.108233`. -/
theorem single_class_three_mod_seven_mahler_bound {P : ℤ[X]}
    (hP : InSingleResidueClass 7 3 P) :
    ((49 : ℝ) / 24) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
      ((49 : ℝ) / 24) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P := by
  have hP7 : InSingleResidueClass ((2 * 3 + 1 : ℕ) : ℤ) 3 P := by simpa using hP
  rcases single_class_three_odd_modulus_paired_bound (by decide : 3 ≤ 3) hP7 with hM2 | hpair
  · constructor
    · calc
        ((49 : ℝ) / 24) ^ P.natDegree ≤ ((2 : ℝ) ^ 2) ^ P.natDegree :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (2 : ℝ) ^ (2 * P.natDegree) * 1 := by rw [← pow_mul]; ring
        _ ≤ (2 : ℝ) ^ (2 * P.natDegree) * (2 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (2 * P.natDegree + 2) := by rw [← pow_add]
        _ ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) :=
          pow_le_pow_left₀ (by norm_num) hM2 _
    · have hle2 : ((49 : ℝ) / 24) ^ ((2 : ℝ) / 5) ≤ 2 := by
        have hpow5 : (((49 : ℝ) / 24) ^ ((2 : ℝ) / 5)) ^ 5 ≤ (2 : ℝ) ^ 5 := by
          rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow5
      exact hle2.trans hM2
  · norm_num at hpair
    exact hpair

/-- Paired-lift specialization at `m = 9, r = 3`: `(9 / 4)^d ≤ M(P)^(2d + 2)` and
`M(P) ≥ (9 / 4)^(2 / 5) ≈ 1.383162` for all `P ∈ 𝒫_{9, 3}` (improving the unreduced `Theorem 1.2`
display `(3 / 2)^(2 / 3) ≈ 1.310371`, while reduction modulo `3` to `𝒫_{3, 0}` via Jha–Thangadurai
Lemma 3.1 already gives the stronger bound `M(P) ≥ √10 / 2 ≈ 1.581139`). -/
theorem single_class_three_mod_nine_mahler_bound {P : ℤ[X]}
    (hP : InSingleResidueClass 9 3 P) :
    ((9 : ℝ) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
      ((9 : ℝ) / 4) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P := by
  have hP9 : InSingleResidueClass ((2 * 4 + 1 : ℕ) : ℤ) 3 P := by simpa using hP
  rcases single_class_three_odd_modulus_paired_bound (by decide : 3 ≤ 4) hP9 with hM2 | hpair
  · constructor
    · calc
        ((9 : ℝ) / 4) ^ P.natDegree ≤ ((2 : ℝ) ^ 2) ^ P.natDegree :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (2 : ℝ) ^ (2 * P.natDegree) * 1 := by rw [← pow_mul]; ring
        _ ≤ (2 : ℝ) ^ (2 * P.natDegree) * (2 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (2 * P.natDegree + 2) := by rw [← pow_add]
        _ ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) :=
          pow_le_pow_left₀ (by norm_num) hM2 _
    · have hle2 : ((9 : ℝ) / 4) ^ ((2 : ℝ) / 5) ≤ 2 := by
        have hpow5 : (((9 : ℝ) / 4) ^ ((2 : ℝ) / 5)) ^ 5 ≤ (2 : ℝ) ^ 5 := by
          rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow5
      exact hle2.trans hM2
  · norm_num at hpair
    exact hpair

/-- **General Odd-Modulus Paired-Lift Bound for `r = m - 1 = 2s` (`m = 2s + 1 ≥ 7`, `s ≥ 3`)**:
Every `P ∈ 𝒫_{2s + 1, 2s}` satisfies either `M(P) ≥ 17 / 10` or
`(((2s + 1)^2) / (12(s - 1)))^d ≤ M(P)^(2d + 2)`. -/
theorem single_class_minus_one_odd_modulus_paired_bound {P : ℤ[X]} {s : ℕ}
    (hs : 3 ≤ s) (hP : InSingleResidueClass ((2 * s + 1 : ℕ) : ℤ) ((2 * s : ℕ) : ℤ) P) :
    (17 : ℝ) / 10 ≤ intMahlerMeasure P ∨
      ((((2 * (s : ℝ) + 1) ^ 2) / (12 * ((s : ℝ) - 1))) ^ P.natDegree ≤
          (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
        (((2 * (s : ℝ) + 1) ^ 2) / (12 * ((s : ℝ) - 1))) ^ ((2 : ℝ) / 5) ≤
          intMahlerMeasure P) := by
  set d : ℕ := P.natDegree
  have hd2 : 2 ≤ d := hP.1.twoLeDeg
  rcases eq_or_lt_of_le hd2 with hdeg2 | hdeg_gt2
  · left
    obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
    have : (3 : ℝ) ≤ (|P.coeff 1| : ℝ) := by exact_mod_cast habs3
    linarith
  · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    set Cpoly : ℤ[X] := (1 - C 2 * X) + X ^ d * (C 2 - X)
    set Dpoly : ℤ[X] := (C (s : ℤ) + X) - X ^ d * (1 + C (s : ℤ) * X)
    by_cases hresC0 : P.resultant Cpoly d (d + 1) = 0
    · left
      exact mahlerMeasure_ge_seventeen_tenths_of_resultant_first_lift_minus_one_eq_zero hP.1 hd4
        hresC0
    · right
      obtain ⟨Q₀, hQ₀⟩ := single_class_general_telescoping_mod hP
      have hC_mod : ∃ QC : ℤ[X], Cpoly = C ((2 * s + 1 : ℕ) : ℤ) * QC + P * (1 - X) := by
        refine ⟨Q₀ + (X ^ d - X), ?_⟩
        have hpoly : ∀ (U Q M Ppoly Crm1 : ℤ[X]),
            Crm1 = M - C 2 →
            (1 + Crm1 * X) - U * (Crm1 + X) = M * Q + Ppoly * (1 - X) →
            (1 - C 2 * X) + U * (C 2 - X) = M * (Q + (U - X)) + Ppoly * (1 - X) := by
          intro U Q M Ppoly Crm1 hCrm1 hQeq
          calc
            (1 - C 2 * X) + U * (C 2 - X)
                = ((1 + (M - C 2) * X) - U * ((M - C 2) + X)) + M * (U - X) := by ring
            _ = (M * Q + Ppoly * (1 - X)) + M * (U - X) := by rw [← hCrm1, hQeq]
            _ = M * (Q + (U - X)) + Ppoly * (1 - X) := by ring
        have hrm1 : (C (((2 * s : ℕ) : ℤ) - 1) : ℤ[X]) = C ((2 * s + 1 : ℕ) : ℤ) - C 2 := by
          have hZ : (((2 * s : ℕ) : ℤ) - 1) = ((2 * s + 1 : ℕ) : ℤ) - 2 := by omega
          rw [hZ, map_sub]
        exact hpoly (X ^ d) Q₀ (C ((2 * s + 1 : ℕ) : ℤ)) P (C (((2 * s : ℕ) : ℤ) - 1)) hrm1 hQ₀
      rcases hC_mod with ⟨QC, hQC⟩
      have hD_mod : ∃ QD : ℤ[X],
          Dpoly = C ((2 * s + 1 : ℕ) : ℤ) * QD + P * (C (s : ℤ) * (1 - X)) := by
        refine ⟨C (s : ℤ) * QC + (X - X ^ d), ?_⟩
        have hpoly : ∀ (U Q M Ppoly Cs Ctwo : ℤ[X]),
            M = Ctwo * Cs + 1 →
            (1 - Ctwo * X) + U * (Ctwo - X) = M * Q + Ppoly * (1 - X) →
            (Cs + X) - U * (1 + Cs * X) =
              M * (Cs * Q + (X - U)) + Ppoly * (Cs * (1 - X)) := by
          intro U Q M Ppoly Cs Ctwo hM hCeq
          calc
            (Cs + X) - U * (1 + Cs * X)
                = Cs * ((1 - Ctwo * X) + U * (Ctwo - X)) + (Ctwo * Cs + 1) * (X - U) := by
                  ring
            _ = Cs * (M * Q + Ppoly * (1 - X)) + M * (X - U) := by rw [hCeq, ← hM]
            _ = M * (Cs * Q + (X - U)) + Ppoly * (Cs * (1 - X)) := by ring
        have hM_split : (C ((2 * s + 1 : ℕ) : ℤ) : ℤ[X]) = C 2 * C (s : ℤ) + 1 := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul, map_one]
        exact hpoly (X ^ d) QC (C ((2 * s + 1 : ℕ) : ℤ)) P (C (s : ℤ)) (C 2) hM_split hQC
      rcases hD_mod with ⟨QD, hQD⟩
      have hC_eq : Cpoly = (C 1 + C (-2) * X) + X ^ d * (C 2 + C (-1) * X) := by
        dsimp [Cpoly]; simp [sub_eq_add_neg]
      have hCdeg : Cpoly.natDegree ≤ d + 1 :=
        (hC_eq ▸ linear_lift_deg_and_coeffs 1 (-2) 2 (-1) hd2).1
      have hD_eq : Dpoly = (C (s : ℤ) + C 1 * X) + X ^ d * (C (-1) + C (-(s : ℤ)) * X) := by
        dsimp [Dpoly]; simp [sub_eq_add_neg]; ring
      have hDdeg : Dpoly.natDegree ≤ d + 1 :=
        (hD_eq ▸ linear_lift_deg_and_coeffs (s : ℤ) 1 (-1) (-(s : ℤ)) hd2).1
      have h1mX : (1 - X : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
        have hle1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
          simpa using cyclotomic_binomial_sub_natDegree_le 1 1
        omega
      have hs1mX : (C (s : ℤ) * (1 - X) : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
        have hle1 : (C (s : ℤ) * (1 - X) : ℤ[X]).natDegree ≤ 1 :=
          (natDegree_C_mul_le _ _).trans (by simpa using cyclotomic_binomial_sub_natDegree_le 1 1)
        omega
      have hresC_dvd := pow_dvd_resultant_of_mod_mul P Cpoly (1 - X) QC ((2 * s + 1 : ℕ) : ℤ)
        (d + 1) h1mX hQC
      have hresD_dvd := pow_dvd_resultant_of_mod_mul P Dpoly (C (s : ℤ) * (1 - X)) QD
        ((2 * s + 1 : ℕ) : ℤ) (d + 1) hs1mX hQD
      have hresD_ne := resultant_second_lift_minus_one_ne_zero hP.1 (by omega : 2 ≤ s)
      have hm_pos : (0 : ℤ) < ((2 * s + 1 : ℕ) : ℤ) := by omega
      have hresC_ge := pow_le_abs_resultant_of_dvd hm_pos hresC_dvd hresC0
      have hresD_ge := pow_le_abs_resultant_of_dvd hm_pos hresD_dvd hresD_ne
      have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hsup_CD : ∀ z : ℂ, ‖z‖ = 1 →
          ‖(Cpoly.map (Int.castRingHom ℂ)).eval z * (Dpoly.map (Int.castRingHom ℂ)).eval z‖ ≤
            12 * ((s : ℝ) - 1) := by
        intro z hz
        have hw : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
        have hev : (Cpoly.map (Int.castRingHom ℂ)).eval z * (Dpoly.map (Int.castRingHom ℂ)).eval z =
            ((1 - 2 * z) + z ^ d * (2 - z)) *
              ((((s : ℝ) : ℂ) + z) - z ^ d * (1 + (((s : ℝ) : ℂ) * z))) := by
          dsimp [Cpoly, Dpoly]; simp
        rw [hev]
        exact paired_lift_minus_one_torus_sup_bound hsR hz hw
      have hmul_bound :=
        abs_mul_resultant_le_sup_pow_mul_intMahlerMeasure_pow P Cpoly Dpoly (d + 1) (d + 1)
          hP.1.monic hCdeg hDdeg (by linarith) hsup_CD
      have h12_pos : 0 < (12 * ((s : ℝ) - 1)) ^ d := pow_pos (by linarith) d
      have hpow_main :
          (((2 * (s : ℝ) + 1) ^ 2) / (12 * ((s : ℝ) - 1))) ^ d ≤
            (intMahlerMeasure P) ^ (2 * d + 2) := by
        rw [div_pow, div_le_iff₀ h12_pos]
        have hlhs : ((2 * (s : ℝ) + 1) ^ 2) ^ d =
            (((2 * s + 1 : ℕ) : ℝ) ^ d) * (((2 * s + 1 : ℕ) : ℝ) ^ d) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, sq, mul_pow]
        rw [hlhs]
        calc
          (((2 * s + 1 : ℕ) : ℝ) ^ d) * (((2 * s + 1 : ℕ) : ℝ) ^ d)
              ≤ |(P.resultant Cpoly d (d + 1) : ℝ)| * |(P.resultant Dpoly d (d + 1) : ℝ)| :=
            mul_le_mul hresC_ge hresD_ge (by positivity) (abs_nonneg _)
          _ ≤ (12 * ((s : ℝ) - 1)) ^ d * (intMahlerMeasure P) ^ ((d + 1) + (d + 1)) := hmul_bound
          _ = (intMahlerMeasure P) ^ (2 * d + 2) * (12 * ((s : ℝ) - 1)) ^ d := by
            rw [mul_comm]; congr 2; omega
      refine ⟨hpow_main, ?_⟩
      have hbase_ge1 : 1 ≤ ((2 * (s : ℝ) + 1) ^ 2) / (12 * ((s : ℝ) - 1)) := by
        rw [one_le_div (by linarith)]
        nlinarith
      have hrpow_d := rpow_le_of_pow_le_pow hbase_ge1 hP.1.intMahlerMeasure_pos (by omega) hpow_main
      have hexp : (2 : ℝ) / 5 ≤ (d : ℝ) / ((2 * d + 2 : ℕ) : ℝ) := by
        have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp).trans hrpow_d

/-- Explicit unconditional `m = 7, r = 6` (`r = m - 1`) improvement:
`(49 / 24)^d ≤ M(P)^(2d + 2)` and `M(P) ≥ (49 / 24)^(2 / 5) ≈ 1.330392` for all `P ∈ 𝒫_{7, 6}`,
strictly improving Jha–Thangadurai's `(7 / 6)^(2 / 3) ≈ 1.108233`. -/
theorem single_class_six_mod_seven_mahler_bound {P : ℤ[X]}
    (hP : InSingleResidueClass 7 6 P) :
    ((49 : ℝ) / 24) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
      ((49 : ℝ) / 24) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P := by
  have hP7 : InSingleResidueClass ((2 * 3 + 1 : ℕ) : ℤ) ((2 * 3 : ℕ) : ℤ) P := by simpa using hP
  rcases single_class_minus_one_odd_modulus_paired_bound (by decide : 3 ≤ 3) hP7 with hM17 | hpair
  · constructor
    · calc
        ((49 : ℝ) / 24) ^ P.natDegree ≤ (((17 : ℝ) / 10) ^ 2) ^ P.natDegree :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = ((17 : ℝ) / 10) ^ (2 * P.natDegree) * 1 := by rw [← pow_mul]; ring
        _ ≤ ((17 : ℝ) / 10) ^ (2 * P.natDegree) * ((17 : ℝ) / 10) ^ 2 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = ((17 : ℝ) / 10) ^ (2 * P.natDegree + 2) := by rw [← pow_add]
        _ ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) :=
          pow_le_pow_left₀ (by norm_num) hM17 _
    · have hle : ((49 : ℝ) / 24) ^ ((2 : ℝ) / 5) ≤ (17 : ℝ) / 10 := by
        have hpow5 : (((49 : ℝ) / 24) ^ ((2 : ℝ) / 5)) ^ 5 ≤ ((17 : ℝ) / 10) ^ 5 := by
          rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow5
      exact hle.trans hM17
  · norm_num at hpair
    exact hpair

/-- Explicit unconditional `m = 9, r = 8` (`r = m - 1`) improvement:
`(9 / 4)^d ≤ M(P)^(2d + 2)` and `M(P) ≥ (9 / 4)^(2 / 5) ≈ 1.383162` for all `P ∈ 𝒫_{9, 8}`,
strictly improving Jha–Thangadurai's `(3 / 2)^(2 / 3) ≈ 1.310371`. -/
theorem single_class_eight_mod_nine_mahler_bound {P : ℤ[X]}
    (hP : InSingleResidueClass 9 8 P) :
    ((9 : ℝ) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
      ((9 : ℝ) / 4) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P := by
  have hP9 : InSingleResidueClass ((2 * 4 + 1 : ℕ) : ℤ) ((2 * 4 : ℕ) : ℤ) P := by simpa using hP
  rcases single_class_minus_one_odd_modulus_paired_bound (by decide : 3 ≤ 4) hP9 with hM17 | hpair
  · constructor
    · calc
        ((9 : ℝ) / 4) ^ P.natDegree ≤ (((17 : ℝ) / 10) ^ 2) ^ P.natDegree :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = ((17 : ℝ) / 10) ^ (2 * P.natDegree) * 1 := by rw [← pow_mul]; ring
        _ ≤ ((17 : ℝ) / 10) ^ (2 * P.natDegree) * ((17 : ℝ) / 10) ^ 2 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = ((17 : ℝ) / 10) ^ (2 * P.natDegree + 2) := by rw [← pow_add]
        _ ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) :=
          pow_le_pow_left₀ (by norm_num) hM17 _
    · have hle : ((9 : ℝ) / 4) ^ ((2 : ℝ) / 5) ≤ (17 : ℝ) / 10 := by
        have hpow5 : (((9 : ℝ) / 4) ^ ((2 : ℝ) / 5)) ^ 5 ≤ ((17 : ℝ) / 10) ^ 5 := by
          rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow5
      exact hle.trans hM17
  · norm_num at hpair
    exact hpair

end TruthMines.LehmerMahlerCongruenceBounds
