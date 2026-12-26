module

public import TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds.ThueSingleClassGrowth

/-!
# Universal Odd-Boundary Doubled Lifts (`m = 2δ + 1 ≥ 7`)

Along the odd half-period boundary `m = 2δ + 1` (`δ ≥ 3`, `r ∈ {δ + 1, δ + 2}`), the distance parameter
`Δ = log(m / (2δ)) = log(1 + 1 / (2δ))` in Jha and Thangadurai's Bilu-equidistribution bound
(`arXiv:2610.33631v1`, Corollary 1.1, Eqs. (1.2)–(1.5)) shrinks as `O(1 / δ)` while
`K_δ = 36π / (δ - 1)` shrinks at the same scale: since `(δ - 1) Δ < (δ - 1) / (2δ) < 1 / 2`,
the fifth term `9 Δ² / (128 K_δ²)` is strictly below `9 / (512 (36π)²) ≈ 1.3743 × 10⁻⁶` for every
`δ ≥ 3` (keeping their Corollary 1.1 constant `< 1.00000138` for all `δ ≥ 3`, with
`c_{4, 7}, c_{5, 7} ≈ 1.0000005225` and `c_{5, 9} ≈ 1.0000006863`), while the fourth term `Δ / 40`
forces `c_{r, 2δ + 1} ≤ (1 + 1 / (2δ))^(1 / 40) → 1` as `δ → ∞`.

Because `2δ ≡ -1 (mod 2δ + 1)`, doubling the telescoping congruence reduces `2(r - 1)` to `∓1`
independently of `δ`, producing the universal degree-`(d + 1)` auxiliary polynomials
`B_{d, +}(X) = (2 - X) + X^d (1 - 2X)` (for `r = δ + 1`) and
`B_{d, -}(X) = (2 + X) - X^d (1 + 2X)` (for `r = δ + 2`) of unit-circle norm at most `6` and
unconditionally nonvanishing resultant with every `IsLehmerCandidate P`. Combining `d ≥ 4` with
the `d = 2` floor `max(2, δ - 2)` yields the **cap-free unbounded power law**
`((2δ + 1) / 6)^d ≤ M(P)^(d + 1)` and `((2δ + 1) / 6)^(4 / 5) ≤ M(P)` across **all** `δ ≥ 3` and
**all** even degrees `d ≥ 2` (`odd_boundary_pos_doubled_mahler_bound` and
`odd_boundary_neg_doubled_mahler_bound`).
-/

set_option autoImplicit false

open scoped Polynomial
open Polynomial
open TruthMines.Results.LehmerMahlerCongruenceBounds

@[expose] public section

namespace TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds

/-! ## Universal odd-boundary doubled lifts `B_{d, ±}` and cap-free `((2δ + 1) / 6)^(4 / 5)` law -/

lemma doubled_lift_pos_deg_le {d : ℕ} (hd2 : 2 ≤ d) :
    ((C (2 : ℤ) - X) + X ^ d * (1 - C (2 : ℤ) * X) : ℤ[X]).natDegree ≤ d + 1 := by
  have hexp : ((C (2 : ℤ) - X) + X ^ d * (1 - C (2 : ℤ) * X) : ℤ[X]) =
      C 2 + C (-1) * X + C 1 * X ^ d + C (-2) * X ^ (d + 1) := by
    rw [pow_succ]; simp [sub_eq_add_neg]; ring
  rw [hexp]; exact four_term_lift_natDegree_le 2 (-1) 1 (-2) (by omega)

lemma doubled_lift_neg_deg_le {d : ℕ} (hd2 : 2 ≤ d) :
    ((C (2 : ℤ) + X) - X ^ d * (1 + C (2 : ℤ) * X) : ℤ[X]).natDegree ≤ d + 1 := by
  have hexp : ((C (2 : ℤ) + X) - X ^ d * (1 + C (2 : ℤ) * X) : ℤ[X]) =
      C 2 + C 1 * X + C (-1) * X ^ d + C (-2) * X ^ (d + 1) := by
    rw [pow_succ]; simp [sub_eq_add_neg]; ring
  rw [hexp]; exact four_term_lift_natDegree_le 2 1 (-1) (-2) (by omega)

private lemma doubled_lift_pos_unitCircle_le (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(((C (2 : ℤ) - X) + X ^ d * (1 - C (2 : ℤ) * X) : ℤ[X]).map (Int.castRingHom ℂ)).eval z‖ ≤
      6 := by
  have hzd : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hev : (((C (2 : ℤ) - X) + X ^ d * (1 - C (2 : ℤ) * X) : ℤ[X]).map
      (Int.castRingHom ℂ)).eval z = (2 - z) + z ^ d * (1 - 2 * z) := by simp
  rw [hev]
  have h1 : ‖(2 : ℂ) - z‖ ≤ 3 := by
    calc
      ‖(2 : ℂ) - z‖ ≤ ‖(2 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = 3 := by rw [ hz]; norm_num
  have h2 : ‖z ^ d * (1 - 2 * z)‖ ≤ 3 := by
    rw [norm_mul, hzd, one_mul]
    calc
      ‖(1 : ℂ) - 2 * z‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) * z‖ := norm_sub_le _ _
      _ = 3 := by rw [norm_mul, hz]; norm_num
  linarith [norm_add_le ((2 : ℂ) - z) (z ^ d * (1 - 2 * z))]

private lemma doubled_lift_neg_unitCircle_le (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(((C (2 : ℤ) + X) - X ^ d * (1 + C (2 : ℤ) * X) : ℤ[X]).map (Int.castRingHom ℂ)).eval z‖ ≤
      6 := by
  have hzd : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hev : (((C (2 : ℤ) + X) - X ^ d * (1 + C (2 : ℤ) * X) : ℤ[X]).map
      (Int.castRingHom ℂ)).eval z = (2 + z) - z ^ d * (1 + 2 * z) := by simp
  rw [hev]
  have h1 : ‖(2 : ℂ) + z‖ ≤ 3 := by
    calc
      ‖(2 : ℂ) + z‖ ≤ ‖(2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 3 := by rw [hz]; norm_num
  have h2 : ‖z ^ d * (1 + 2 * z)‖ ≤ 3 := by
    rw [norm_mul, hzd, one_mul]
    calc
      ‖(1 : ℂ) + 2 * z‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) * z‖ := norm_add_le _ _
      _ = 3 := by rw [norm_mul, hz]; norm_num
  linarith [norm_sub_le ((2 : ℂ) + z) (z ^ d * (1 + 2 * z))]

private lemma odd_boundary_rpow_le_quadratic_floor {δ : ℕ} (hδ : 3 ≤ δ) :
    (((2 * (δ : ℝ) + 1) / 6) ^ ((4 : ℝ) / 5)) ≤ max (2 : ℝ) ((δ : ℝ) - 2) := by
  have hδR : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hbase_ge1 : (1 : ℝ) ≤ (2 * (δ : ℝ) + 1) / 6 := by linarith
  have hrpow_le : ((2 * (δ : ℝ) + 1) / 6) ^ ((4 : ℝ) / 5) ≤ (2 * (δ : ℝ) + 1) / 6 :=
    Real.rpow_le_self_of_one_le hbase_ge1 (by norm_num)
  by_cases hδ5 : δ ≤ 5
  · have h5R : (δ : ℝ) ≤ 5 := by exact_mod_cast hδ5
    have hle2 : (2 * (δ : ℝ) + 1) / 6 ≤ 2 := by linarith
    exact (hrpow_le.trans hle2).trans (le_max_left _ _)
  · have h6 : 6 ≤ δ := by omega
    have h6R : (6 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h6
    have hled : (2 * (δ : ℝ) + 1) / 6 ≤ (δ : ℝ) - 2 := by linarith
    exact (hrpow_le.trans hled).trans (le_max_right _ _)

/-- **Theorem 2A — Universal Odd-Boundary Doubled-Lift Power Law for `r = δ + 1` (`m = 2δ + 1 ≥ 7`)**:
For every `δ ≥ 3` and every `P ∈ 𝒫_{2δ + 1, δ + 1}` (of any even degree `d ≥ 2`),
`((2δ + 1) / 6)^d ≤ M(P)^(d + 1)` and `((2δ + 1) / 6)^(4 / 5) ≤ M(P)`. -/
theorem odd_boundary_pos_doubled_mahler_bound {δ : ℕ} {P : ℤ[X]}
    (hδ : 3 ≤ δ) (hP : InSingleResidueClass ((2 * δ + 1 : ℕ) : ℤ) ((δ : ℤ) + 1) P) :
    (((2 * (δ : ℝ) + 1) / 6) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 1)) ∧
      (((2 * (δ : ℝ) + 1) / 6) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P) := by
  set d : ℕ := P.natDegree
  set m : ℕ := 2 * δ + 1
  set Bp : ℤ[X] := (C (2 : ℤ) - X) + X ^ d * (1 - C (2 : ℤ) * X)
  obtain ⟨Q₀, hQ₀⟩ := single_class_general_telescoping_mod hP
  have hrm1 : (((δ : ℤ) + 1) - 1) = (δ : ℤ) := by ring
  rw [hrm1] at hQ₀
  have hBp_mod : ∃ QB : ℤ[X], Bp = C (m : ℤ) * QB + P * (C 2 * (1 - X)) := by
    refine ⟨C 2 * Q₀ + (X ^ d - X), ?_⟩
    have hM_eq : C (m : ℤ) = C 2 * C (δ : ℤ) + 1 := by
      dsimp [m]; simp
    calc
      Bp = C 2 * ((1 + C (δ : ℤ) * X) - X ^ d * (C (δ : ℤ) + X)) +
            (C 2 * C (δ : ℤ) + 1) * (X ^ d - X) := by dsimp [Bp]; simp only [map_ofNat]; ring
      _ = C 2 * (C (m : ℤ) * Q₀ + P * (1 - X)) + C (m : ℤ) * (X ^ d - X) := by
            rw [hQ₀, ← hM_eq]
      _ = C (m : ℤ) * (C 2 * Q₀ + (X ^ d - X)) + P * (C 2 * (1 - X)) := by ring
  rcases hBp_mod with ⟨QB, hQB⟩
  have hBp_deg : Bp.natDegree ≤ d + 1 := doubled_lift_pos_deg_le hP.1.twoLeDeg
  have h21mX : (C (2 : ℤ) * (1 - X) : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
    have hle1 : (C (2 : ℤ) * (1 - X) : ℤ[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by simpa using cyclotomic_binomial_sub_natDegree_le 1 1)
    omega
  have hres_dvd := pow_dvd_resultant_of_mod_mul P Bp (C 2 * (1 - X)) QB (m : ℤ) (d + 1) h21mX hQB
  have hres_ne : P.resultant Bp d (d + 1) ≠ 0 :=
    resultant_second_lift_3_ne_zero hP.1 (s := 2) (by decide)
  have hres_ge := pow_le_abs_resultant_of_dvd (by omega : (0 : ℤ) < (m : ℤ)) hres_dvd hres_ne
  have hres_le := abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P Bp (d + 1)
    hP.1.monic hBp_deg (by norm_num) (fun _ hz ↦ doubled_lift_pos_unitCircle_le d hz)
  have hpow : (((2 * (δ : ℝ) + 1) / 6) ^ d ≤ (intMahlerMeasure P) ^ (d + 1)) := by
    rw [div_pow, div_le_iff₀ (by positivity), mul_comm ((intMahlerMeasure P) ^ (d + 1))]
    have hm_cast : (2 * (δ : ℝ) + 1) = (m : ℝ) := by dsimp [m]; push_cast; ring
    rw [hm_cast]
    exact hres_ge.trans hres_le
  refine ⟨hpow, ?_⟩
  rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
  · have hquad := quadratic_single_class_mahlerMeasure_ge_delta (by omega : 1 ≤ m) hP hdeg2.symm
    have hdelta_eq : singleClassDelta m ((δ : ℤ) + 1) = δ := by
      have hrem : ((((δ : ℤ) + 1) - 1) % (m : ℤ)) = (δ : ℤ) := by
        have : (((δ : ℤ) + 1) - 1) = (δ : ℤ) := by ring
        rw [this, Int.emod_eq_of_lt (by omega) (by dsimp [m]; omega)]
      dsimp [singleClassDelta, singleClassCenteredShift, centeredResidue]
      rw [hrem]
      split_ifs with h2
      · exact Int.natAbs_natCast δ
      · exfalso; dsimp [m] at h2; omega
    rw [hdelta_eq] at hquad
    exact (odd_boundary_rpow_le_quadratic_floor hδ).trans hquad
  · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    have hδR : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    have hbase_ge1 : (1 : ℝ) ≤ (2 * (δ : ℝ) + 1) / 6 := by linarith
    have hrpow_d := rpow_le_of_pow_le_pow hbase_ge1 hP.1.intMahlerMeasure_pos (by omega) hpow
    have hexp : (4 : ℝ) / 5 ≤ (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
      have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp).trans hrpow_d

/-- **Theorem 2B — Universal Odd-Boundary Doubled-Lift Power Law for `r = δ + 2` (`m = 2δ + 1 ≥ 7`)**:
For every `δ ≥ 3` and every `P ∈ 𝒫_{2δ + 1, δ + 2}` (of any even degree `d ≥ 2`),
`((2δ + 1) / 6)^d ≤ M(P)^(d + 1)` and `((2δ + 1) / 6)^(4 / 5) ≤ M(P)`. -/
theorem odd_boundary_neg_doubled_mahler_bound {δ : ℕ} {P : ℤ[X]}
    (hδ : 3 ≤ δ) (hP : InSingleResidueClass ((2 * δ + 1 : ℕ) : ℤ) ((δ : ℤ) + 2) P) :
    (((2 * (δ : ℝ) + 1) / 6) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 1)) ∧
      (((2 * (δ : ℝ) + 1) / 6) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P) := by
  set d : ℕ := P.natDegree
  set m : ℕ := 2 * δ + 1
  set Bm : ℤ[X] := (C (2 : ℤ) + X) - X ^ d * (1 + C (2 : ℤ) * X)
  obtain ⟨Q₀, hQ₀⟩ := single_class_general_telescoping_mod hP
  have hrm1 : (((δ : ℤ) + 2) - 1) = (δ : ℤ) + 1 := by ring
  rw [hrm1] at hQ₀
  have hBm_mod : ∃ QB : ℤ[X], Bm = C (m : ℤ) * QB + P * (C 2 * (1 - X)) := by
    refine ⟨C 2 * Q₀ + (X ^ d - X), ?_⟩
    have hM_eq : C (m : ℤ) = C 2 * C (δ : ℤ) + 1 := by
      dsimp [m]; simp
    have hC1 : C ((δ : ℤ) + 1) = C (δ : ℤ) + 1 := by simp
    calc
      Bm = C 2 * ((1 + (C (δ : ℤ) + 1) * X) - X ^ d * ((C (δ : ℤ) + 1) + X)) +
            (C 2 * C (δ : ℤ) + 1) * (X ^ d - X) := by dsimp [Bm]; simp only [map_ofNat]; ring
      _ = C 2 * ((1 + C ((δ : ℤ) + 1) * X) - X ^ d * (C ((δ : ℤ) + 1) + X)) +
            C (m : ℤ) * (X ^ d - X) := by rw [← hC1, ← hM_eq]
      _ = C 2 * (C (m : ℤ) * Q₀ + P * (1 - X)) + C (m : ℤ) * (X ^ d - X) := by rw [hQ₀]
      _ = C (m : ℤ) * (C 2 * Q₀ + (X ^ d - X)) + P * (C 2 * (1 - X)) := by ring
  rcases hBm_mod with ⟨QB, hQB⟩
  have hBm_deg : Bm.natDegree ≤ d + 1 := doubled_lift_neg_deg_le hP.1.twoLeDeg
  have h21mX : (C (2 : ℤ) * (1 - X) : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
    have hle1 : (C (2 : ℤ) * (1 - X) : ℤ[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by simpa using cyclotomic_binomial_sub_natDegree_le 1 1)
    omega
  have hres_dvd := pow_dvd_resultant_of_mod_mul P Bm (C 2 * (1 - X)) QB (m : ℤ) (d + 1) h21mX hQB
  have hres_ne : P.resultant Bm d (d + 1) ≠ 0 :=
    resultant_second_lift_neg1_ne_zero hP.1 (s := 2) (by decide)
  have hres_ge := pow_le_abs_resultant_of_dvd (by omega : (0 : ℤ) < (m : ℤ)) hres_dvd hres_ne
  have hres_le := abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P Bm (d + 1)
    hP.1.monic hBm_deg (by norm_num) (fun _ hz ↦ doubled_lift_neg_unitCircle_le d hz)
  have hpow : (((2 * (δ : ℝ) + 1) / 6) ^ d ≤ (intMahlerMeasure P) ^ (d + 1)) := by
    rw [div_pow, div_le_iff₀ (by positivity), mul_comm ((intMahlerMeasure P) ^ (d + 1))]
    have hm_cast : (2 * (δ : ℝ) + 1) = (m : ℝ) := by dsimp [m]; push_cast; ring
    rw [hm_cast]
    exact hres_ge.trans hres_le
  refine ⟨hpow, ?_⟩
  rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
  · have hquad := quadratic_single_class_mahlerMeasure_ge_delta (by omega : 1 ≤ m) hP hdeg2.symm
    have hdelta_eq : singleClassDelta m ((δ : ℤ) + 2) = δ := by
      have hrem : ((((δ : ℤ) + 2) - 1) % (m : ℤ)) = (δ : ℤ) + 1 := by
        have : (((δ : ℤ) + 2) - 1) = (δ : ℤ) + 1 := by ring
        rw [this, Int.emod_eq_of_lt (by omega) (by dsimp [m]; omega)]
      dsimp [singleClassDelta, singleClassCenteredShift, centeredResidue]
      rw [hrem]
      split_ifs with h2
      · exfalso; dsimp [m] at h2; omega
      · have hsub : (δ : ℤ) + 1 - (m : ℤ) = -(δ : ℤ) := by dsimp [m]; omega
        rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hdelta_eq] at hquad
    exact (odd_boundary_rpow_le_quadratic_floor hδ).trans hquad
  · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    have hδR : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    have hbase_ge1 : (1 : ℝ) ≤ (2 * (δ : ℝ) + 1) / 6 := by linarith
    have hrpow_d := rpow_le_of_pow_le_pow hbase_ge1 hP.1.intMahlerMeasure_pos (by omega) hpow
    have hexp : (4 : ℝ) / 5 ≤ (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
      have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp).trans hrpow_d

end TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds
