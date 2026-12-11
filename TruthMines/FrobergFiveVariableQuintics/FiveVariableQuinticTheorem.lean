import TruthMines.FrobergFiveVariableQuintics.ArtinianMinorEngine
import TruthMines.FrobergFiveVariableQuintics.SixToEightQuinticCertificates
import TruthMines.FrobergFiveVariableQuintics.NineToFourteenQuinticCertificates
import TruthMines.FrobergFiveVariableQuintics.HighCountQuinticCertificates

/-!
# Fröberg's Conjecture for Five-Variable Quintics over Characteristic `0` and `2`

This module combines:
1. The unconditional Koszul second-syzygy Fröberg lexicographic lower bound and endpoint
   injectivity/surjectivity propagation (`GradedPolynomialHilbert.lean`),
2. The Artinian monomial quotient reduction, odd-determinant `GF(2)` certificate soundness, and
   universal Macaulay principal-Zariski-openness (`ArtinianMinorEngine.lean`), and
3. The 19 pure-kernel `decide`-verified `GF(2)` left-inverse certificates across the seven
   intermediate generator blocks `6 ≤ r ≤ 125` (`SixToEightQuinticCertificates.lean`,
   `NineToFourteenQuinticCertificates.lean`, `HighCountQuinticCertificates.lean`),

to prove Fröberg's Conjecture for equal-degree quintics in five variables (`n = 5, d = 5`) for
**every** generator count `r : ℕ` over every field `K` with `CharZero K ∨ ringChar K = 2`.
-/

set_option autoImplicit false

namespace TruthMines.FrobergFiveVariableQuintics

open MvPolynomial Module

/-! ## Section 1: Polymorphic Endpoint & Koszul-Free Block Propagation Helpers -/

theorem forms_homog_of_verifyMinorCert {s j m : ℕ} {forms : BTree (List Mon5)}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hcert : verifyMinorCert s j m forms bTree bst cTree = true) :
    forms.all (fun ts => ts.all (isHomogDeg 5)) = true := by
  unfold verifyMinorCert at hcert
  cases hvc : verifyColTree s (j - 5) forms bTree bst 0 1 cTree with
  | none =>
    rw [hvc] at hcert
    simp at hcert
  | some res =>
    rw [hvc] at hcert
    rcases res with ⟨endIdx, _⟩
    simp only [Bool.and_eq_true] at hcert
    exact hcert.1.1.2

private theorem card_artinian5_of_koszulFree {q : ℕ} (hq5 : 5 ≤ q) (hq9 : q ≤ 9) :
    (partialArtinianExponents5 5 q).card =
      Nat.choose (q + 4) 4 - 5 * Nat.choose (q - 5 + 4) 4 := by
  rw [card_partialArtinianExponents5_eq_predicted (le_refl 5) q]
  have hcases : q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem frobergUntruncatedCoeff_five_of_lt_five (r : ℕ) {j : ℕ} (hj : j < 5) :
    0 < frobergUntruncatedCoeff 5 5 r j := by
  unfold frobergUntruncatedCoeff
  have hdiv : j / 5 = 0 := Nat.div_eq_of_lt hj
  rw [hdiv]
  simp
  exact Nat.choose_pos (by omega)

private theorem frobergUntruncatedCoeff_five_of_koszulFree (r : ℕ) {j : ℕ}
    (hj5 : 5 ≤ j) (hj9 : j ≤ 9) :
    frobergUntruncatedCoeff 5 5 r j =
      (Nat.choose (j + 4) 4 : ℤ) - (r : ℤ) * (Nat.choose (j - 5 + 4) 4 : ℤ) := by
  unfold frobergUntruncatedCoeff
  have hdiv : j / 5 = 1 := by omega
  rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.choose_one_right]
  ring

private theorem frobergUntruncatedCoeff_five_mono_r {r₁ r₂ j : ℕ}
    (hr : r₁ ≤ r₂) (hj5 : 5 ≤ j) (hj9 : j ≤ 9) :
    frobergUntruncatedCoeff 5 5 r₂ j ≤ frobergUntruncatedCoeff 5 5 r₁ j := by
  rw [frobergUntruncatedCoeff_five_of_koszulFree r₂ hj5 hj9,
    frobergUntruncatedCoeff_five_of_koszulFree r₁ hj5 hj9]
  have hmul : (r₁ : ℤ) * (Nat.choose (j - 5 + 4) 4 : ℤ) ≤
      (r₂ : ℤ) * (Nat.choose (j - 5 + 4) 4 : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)
  omega

/-- Downward & prefix propagation of an injective minor certificate at `(s_max, q)` (`5 ≤ q ≤ 9`):
certifying an `(s_max * Choose(q - 1, 4))`-minor in `A_q` with strict room
`(5 + s_max) * Choose(q - 1, 4) < Choose(q + 4, 4)` forces `macaulayMap` injectivity and exact
Fröberg upper bound `quotientHilbertFunc ≤ frobergPredictedHilbert` for every `s ≤ s_max` and every
`5 ≤ j ≤ q`. -/
theorem quotientHilbertFunc_le_predicted_of_inj_cert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s s_max q m_inj : ℕ} {forms : BTree (List Mon5)}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hs : s ≤ s_max) (hq5 : 5 ≤ q) (hq9 : q ≤ 9)
    (hm_inj : m_inj = s_max * Nat.choose (q - 5 + 4) 4)
    (hcap_strict : (5 + s_max) * Nat.choose (q - 5 + 4) 4 < Nat.choose (q + 4) 4)
    (hcert : verifyMinorCert s_max q m_inj forms bTree bst cTree = true)
    {j : ℕ} (hj5 : 5 ≤ j) (hjq : j ≤ q) :
    quotientHilbertFunc (artinianWitnessForms K forms s) j ≤
      frobergPredictedHilbert 5 5 (5 + s) j := by
  have hforms := forms_homog_of_verifyMinorCert hcert
  have hF_max := artinianWitnessForms_isHomogeneous K forms s_max hforms
  have hub_max := quotientHilbertFunc_le_of_verifyMinorCert (K := K) hchar hcert
  rw [card_artinian5_of_koszulFree hq5 hq9, hm_inj] at hub_max
  have hq_sum_max := quotientHilbertFunc_add_finrank (artinianWitnessForms K forms s_max) q
  rw [idealHomogSubmodule_eq_range_macaulayMap _ hF_max q hq5] at hq_sum_max
  have hrn_max := LinearMap.finrank_range_add_finrank_ker (macaulayMap _ hF_max q hq5)
  rw [finrank_pi_homogSpace] at hrn_max
  have hadd_mul : (5 + s_max) * Nat.choose (q - 5 + 4) 4 =
      5 * Nat.choose (q - 5 + 4) 4 + s_max * Nat.choose (q - 5 + 4) 4 :=
    add_mul 5 s_max _
  have heq_max :
      quotientHilbertFunc (artinianWitnessForms K forms s_max) q =
        Nat.choose (q + 4) 4 - (5 + s_max) * Nat.choose (q - 5 + 4) 4 := by
    omega
  have hpos_max : 0 < quotientHilbertFunc (artinianWitnessForms K forms s_max) q := by
    omega
  have hinj_max : Function.Injective
      (macaulayMap (artinianWitnessForms K forms s_max) hF_max q hq5) :=
    (macaulayMap_injective_iff_quotientHilbertFunc_eq _ hF_max hq5
      (le_of_lt hcap_strict)).mpr heq_max
  have hr_le : 5 + s ≤ 5 + s_max := Nat.add_le_add_left hs 5
  let F' : Fin (5 + s) → MvPolynomial (Fin 5) K :=
    fun i => artinianWitnessForms K forms s_max (Fin.castLE hr_le i)
  have hF' : ∀ i, (F' i).IsHomogeneous 5 := fun i => hF_max (Fin.castLE hr_le i)
  have hcast : F' = artinianWitnessForms K forms s := artinianWitnessForms_castLE K forms hs
  have hpos_F'_q : 0 < quotientHilbertFunc F' q :=
    lt_of_lt_of_le hpos_max
      (quotientHilbertFunc_prefix_ge hr_le (artinianWitnessForms K forms s_max) q)
  have hexact_m : ∀ m, 5 ≤ m → m ≤ q →
      quotientHilbertFunc F' m + (5 + s) * Nat.choose (m - 5 + 4) 4 =
        Nat.choose (m + 4) 4 := by
    intro m hm5 hmq
    have hinj_m : Function.Injective (macaulayMap F' hF' m hm5) :=
      macaulayMap_injective_propagate hr_le hm5 hmq _ hF_max hinj_max
    have hker0 : Module.finrank K (LinearMap.ker (macaulayMap F' hF' m hm5)) = 0 :=
      Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj_m)
    have hqm := quotientHilbertFunc_add_finrank F' m
    rw [idealHomogSubmodule_eq_range_macaulayMap F' hF' m hm5] at hqm
    have hrnm := LinearMap.finrank_range_add_finrank_ker (macaulayMap F' hF' m hm5)
    rw [finrank_pi_homogSpace, hker0, add_zero] at hrnm
    omega
  have hall_pos : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 5 5 (5 + s) m := by
    intro m hmj
    by_cases hm5 : m < 5
    · exact frobergUntruncatedCoeff_five_of_lt_five (5 + s) hm5
    · have hm5' : 5 ≤ m := Nat.not_lt.mp hm5
      have hmq : m ≤ q := le_trans hmj hjq
      have hm9 : m ≤ 9 := le_trans hmq hq9
      have hne0 : quotientHilbertFunc F' m ≠ 0 := fun h0 => by
        have hq0 := quotientHilbertFunc_eq_zero_of_ge F' h0 hmq
        omega
      have hsum_m := hexact_m m hm5' hmq
      rw [frobergUntruncatedCoeff_five_of_koszulFree (5 + s) hm5' hm9]
      omega
  have hfp_j : frobergPredictedHilbert 5 5 (5 + s) j =
      (frobergUntruncatedCoeff 5 5 (5 + s) j).toNat := by
    unfold frobergPredictedHilbert
    exact ite_eq_left_of_eq_true _ _ (eq_true hall_pos)
  have hsum_j := hexact_m j hj5 hjq
  rw [← hcast, hfp_j, frobergUntruncatedCoeff_five_of_koszulFree (5 + s) hj5 (le_trans hjq hq9)]
  omega

/-- Upward & extension propagation of a surjective minor certificate at `(s_min, q1)`:
certifying an `|A_{q1}|`-minor at `s_min` forces `quotientHilbertFunc = 0` at degree `q1` for
every `s ≥ s_min`. -/
theorem quotientHilbertFunc_eq_zero_of_surj_cert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s_min s q1 m_surj : ℕ} {forms : BTree (List Mon5)}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hs : s_min ≤ s)
    (hm_surj : frobergPredictedHilbert 5 5 5 q1 ≤ m_surj)
    (hcert : verifyMinorCert s_min q1 m_surj forms bTree bst cTree = true) :
    quotientHilbertFunc (artinianWitnessForms K forms s) q1 = 0 := by
  have hub := quotientHilbertFunc_le_of_verifyMinorCert (K := K) hchar hcert
  rw [card_partialArtinianExponents5_eq_predicted (le_refl 5) q1] at hub
  have h0_min : quotientHilbertFunc (artinianWitnessForms K forms s_min) q1 = 0 := by omega
  have hpre := quotientHilbertFunc_prefix_ge (Nat.add_le_add_left hs 5)
    (artinianWitnessForms K forms s) q1
  rw [artinianWitnessForms_castLE K forms hs, h0_min] at hpre
  omega

/-- Single-degree upper bound from a certified `m × m` minor at `(s, j)`. -/
private theorem quotientHilbertFunc_le_predicted_of_deg_cert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s j m : ℕ} {forms : BTree (List Mon5)}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hcert : verifyMinorCert s j m forms bTree bst cTree = true)
    (hbound : frobergPredictedHilbert 5 5 5 j - m ≤ frobergPredictedHilbert 5 5 (5 + s) j) :
    quotientHilbertFunc (artinianWitnessForms K forms s) j ≤
      frobergPredictedHilbert 5 5 (5 + s) j := by
  have hub := quotientHilbertFunc_le_of_verifyMinorCert (K := K) hchar hcert
  rw [card_partialArtinianExponents5_eq_predicted (le_refl 5) j] at hub
  exact le_trans hub hbound

/-- Complete interval-block attainment for any Koszul-free cutoff block `s ∈ [s_min, s_max]`
(`1 ≤ s_min`, `5 ≤ q ≤ 9`) from one injective certificate at `(s_max, q)` and one surjective
certificate at `(s_min, q + 1)`. -/
theorem witness_attainment_of_endpoint_block {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s_min s s_max q m_inj m_surj : ℕ} {forms : BTree (List Mon5)}
    {bInj : BTree ℕ} {bstInj : RowBST} {cInj : ColTree}
    {bSurj : BTree ℕ} {bstSurj : RowBST} {cSurj : ColTree}
    (hs1 : 1 ≤ s_min) (hs_lo : s_min ≤ s) (hs_hi : s ≤ s_max)
    (hq5 : 5 ≤ q) (hq9 : q ≤ 9)
    (hm_inj : m_inj = s_max * Nat.choose (q - 5 + 4) 4)
    (hcap_strict : (5 + s_max) * Nat.choose (q - 5 + 4) 4 < Nat.choose (q + 4) 4)
    (hinj : verifyMinorCert s_max q m_inj forms bInj bstInj cInj = true)
    (hm_surj : frobergPredictedHilbert 5 5 5 (q + 1) ≤ m_surj)
    (hsurj : verifyMinorCert s_min (q + 1) m_surj forms bSurj bstSurj cSurj = true)
    (hnonpos : frobergUntruncatedCoeff 5 5 (5 + s) (q + 1) ≤ 0) :
    ∃ F : Fin (5 + s) → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 5 (5 + s) j := by
  have hforms := forms_homog_of_verifyMinorCert hinj
  have hF := artinianWitnessForms_isHomogeneous K forms s hforms
  refine ⟨artinianWitnessForms K forms s, hF, ?_⟩
  refine quotientHilbertFunc_eq_froberg_of_upper_bounds (by omega)
    (artinianWitnessForms K forms s) hF hnonpos
    (quotientHilbertFunc_eq_zero_of_surj_cert hchar hs_lo hm_surj hsurj) ?_
  intro j hj5 hjq
  exact quotientHilbertFunc_le_predicted_of_inj_cert hchar hs_hi hq5 hq9 hm_inj hcap_strict
    hinj hj5 hjq

/-! ## Section 2: Attainment Across the Seven Certified Intermediate Blocks (`6 ≤ r ≤ 125`) -/

/-- Attainment for `r = 6` (`s = 1`, `q = 12`). -/
theorem exists_quintic_witness_six {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) :
    ∃ F : Fin 6 → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 5 6 j := by
  have hforms := forms_homog_of_verifyMinorCert sixQuinticsDegNineCert_ok
  have hF := artinianWitnessForms_isHomogeneous K sixQuinticsForms 1 hforms
  refine ⟨artinianWitnessForms K sixQuinticsForms 1, hF, ?_⟩
  refine quotientHilbertFunc_eq_froberg_of_upper_bounds (q := 12) (by decide)
    (artinianWitnessForms K sixQuinticsForms 1) hF (by decide)
    (quotientHilbertFunc_eq_zero_of_surj_cert hchar (le_refl 1) (by decide)
      sixQuinticsDegThirteenSurjCert_ok) ?_
  intro j hj5 hj12
  by_cases hj9 : j ≤ 9
  · exact quotientHilbertFunc_le_predicted_of_inj_cert hchar (le_refl 1)
      (by decide) (by decide) (by decide) (by decide) sixQuinticsDegNineCert_ok hj5 hj9
  · have hcases : j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact quotientHilbertFunc_le_predicted_of_deg_cert hchar sixQuinticsDegTenCert_ok (by decide)
    · exact quotientHilbertFunc_le_predicted_of_deg_cert hchar sixQuinticsDegElevenCert_ok
        (by decide)
    · exact quotientHilbertFunc_le_predicted_of_deg_cert hchar sixQuinticsDegTwelveCert_ok
        (by decide)

/-- Attainment for `r = 7` (`s = 2`, `q = 10`). -/
theorem exists_quintic_witness_seven {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) :
    ∃ F : Fin 7 → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 5 7 j := by
  have hforms := forms_homog_of_verifyMinorCert eightQuinticsDegNineInjCert_ok
  have hF := artinianWitnessForms_isHomogeneous K sevenEightQuinticsForms 2 hforms
  refine ⟨artinianWitnessForms K sevenEightQuinticsForms 2, hF, ?_⟩
  refine quotientHilbertFunc_eq_froberg_of_upper_bounds (q := 10) (by decide)
    (artinianWitnessForms K sevenEightQuinticsForms 2) hF (by decide)
    (quotientHilbertFunc_eq_zero_of_surj_cert hchar (le_refl 2) (by decide)
      sevenQuinticsDegElevenSurjCert_ok) ?_
  intro j hj5 hj10
  by_cases hj9 : j ≤ 9
  · exact quotientHilbertFunc_le_predicted_of_inj_cert hchar (by decide : 2 ≤ 3)
      (by decide) (by decide) (by decide) (by decide) eightQuinticsDegNineInjCert_ok hj5 hj9
  · have hj_eq : j = 10 := by omega
    subst hj_eq
    exact quotientHilbertFunc_le_predicted_of_deg_cert hchar sevenQuinticsDegTenCert_ok (by decide)

/-- Attainment for `r = 8` (`s = 3`, `q = 10`). -/
theorem exists_quintic_witness_eight {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) :
    ∃ F : Fin 8 → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 5 8 j := by
  have hforms := forms_homog_of_verifyMinorCert eightQuinticsDegNineInjCert_ok
  have hF := artinianWitnessForms_isHomogeneous K sevenEightQuinticsForms 3 hforms
  refine ⟨artinianWitnessForms K sevenEightQuinticsForms 3, hF, ?_⟩
  refine quotientHilbertFunc_eq_froberg_of_upper_bounds (q := 10) (by decide)
    (artinianWitnessForms K sevenEightQuinticsForms 3) hF (by decide)
    (quotientHilbertFunc_eq_zero_of_surj_cert hchar (by decide : 2 ≤ 3) (by decide)
      sevenQuinticsDegElevenSurjCert_ok) ?_
  intro j hj5 hj10
  by_cases hj9 : j ≤ 9
  · exact quotientHilbertFunc_le_predicted_of_inj_cert hchar (le_refl 3)
      (by decide) (by decide) (by decide) (by decide) eightQuinticsDegNineInjCert_ok hj5 hj9
  · have hj_eq : j = 10 := by omega
    subst hj_eq
    exact quotientHilbertFunc_le_predicted_of_deg_cert hchar eightQuinticsDegTenCert_ok (by decide)

/-- Attainment for `9 ≤ r ≤ 125` (`4 ≤ s ≤ 120`) across the five Koszul-free endpoint blocks. -/
theorem exists_quintic_witness_nine_to_125 {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) {s : ℕ} (hs4 : 4 ≤ s) (hs120 : s ≤ 120) :
    ∃ F : Fin (5 + s) → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 5 (5 + s) j := by
  by_cases hs5 : s ≤ 5
  · have hnp : frobergUntruncatedCoeff 5 5 (5 + s) 10 ≤ 0 := by
      have hc : s = 4 ∨ s = 5 := by omega
      rcases hc with rfl | rfl <;> decide
    exact witness_attainment_of_endpoint_block hchar (by decide) hs4 hs5
      (by decide) (by decide) (by decide) (by decide) tenQuinticsDegNineInjCert_ok
      (by decide) nineQuinticsDegTenSurjCert_ok hnp
  by_cases hs9 : s ≤ 9
  · have hlo : 6 ≤ s := by omega
    have hnp : frobergUntruncatedCoeff 5 5 (5 + s) 9 ≤ 0 :=
      le_trans (frobergUntruncatedCoeff_five_mono_r (Nat.add_le_add_left hlo 5)
        (by decide) (by decide)) (by decide)
    exact witness_attainment_of_endpoint_block hchar (by decide) hlo hs9
      (by decide) (by decide) (by decide) (by decide) fourteenQuinticsDegEightInjCert_ok
      (by decide) elevenQuinticsDegNineSurjCert_ok hnp
  by_cases hs16 : s ≤ 16
  · have hlo : 10 ≤ s := by omega
    have hnp : frobergUntruncatedCoeff 5 5 (5 + s) 8 ≤ 0 :=
      le_trans (frobergUntruncatedCoeff_five_mono_r (Nat.add_le_add_left hlo 5)
        (by decide) (by decide)) (by decide)
    exact witness_attainment_of_endpoint_block hchar (by decide) hlo hs16
      (by decide) (by decide) (by decide) (by decide) twentyOneQuinticsDegSevenInjCert_ok
      (by decide) fifteenQuinticsDegEightSurjCert_ok hnp
  by_cases hs36 : s ≤ 36
  · have hlo : 17 ≤ s := by omega
    have hnp : frobergUntruncatedCoeff 5 5 (5 + s) 7 ≤ 0 :=
      le_trans (frobergUntruncatedCoeff_five_mono_r (Nat.add_le_add_left hlo 5)
        (by decide) (by decide)) (by decide)
    exact witness_attainment_of_endpoint_block hchar (by decide) hlo hs36
      (by decide) (by decide) (by decide) (by decide) fortyOneQuinticsDegSixInjCert_ok
      (by decide) twentyTwoQuinticsDegSevenSurjCert_ok hnp
  · have hlo : 37 ≤ s := by omega
    have hnp : frobergUntruncatedCoeff 5 5 (5 + s) 6 ≤ 0 :=
      le_trans (frobergUntruncatedCoeff_five_mono_r (Nat.add_le_add_left hlo 5)
        (by decide) (by decide)) (by decide)
    exact witness_attainment_of_endpoint_block hchar (by decide) hlo hs120
      (by decide) (by decide) (by decide) (by decide) oneTwentyFiveQuinticsDegFiveInjCert_ok
      (by decide) fortyTwoQuinticsDegSixSurjCert_ok hnp

/-! ## Section 3: Main Theorems for All Generator Counts `r : ℕ` -/

/-- **All-Count Five-Variable Quintic Fröberg Witness Theorem (`CharZero K ∨ ringChar K = 2`)**:
for every field `K` of characteristic `0` or `2` and every generator count `r : ℕ`, there exists an
`r`-tuple `F` of homogeneous quintics in `K[X_0, ..., X_4]` whose graded quotient Hilbert function
equals Fröberg's predicted series `[(1 - t^5)^r / (1 - t)^5]_+` in every degree `j : ℕ`. -/
theorem exists_five_variable_quintic_froberg_witness {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) (r : ℕ) :
    ∃ F : Fin r → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 5 r j := by
  by_cases hr5 : r ≤ 5
  · exact exists_quintic_witness_of_le_five K hr5
  by_cases hr126 : 126 ≤ r
  · exact exists_quintic_witness_of_ge_126 K hr126
  have hr_cases : r = 6 ∨ r = 7 ∨ r = 8 ∨ (9 ≤ r ∧ r ≤ 125) := by omega
  rcases hr_cases with rfl | rfl | rfl | ⟨hr9, hr125⟩
  · exact exists_quintic_witness_six hchar
  · exact exists_quintic_witness_seven hchar
  · exact exists_quintic_witness_eight hchar
  · have hadd : 5 + (r - 5) = r := by omega
    obtain ⟨F₀, hF₀, hwit₀⟩ := exists_quintic_witness_nine_to_125 (K := K) hchar
      (s := r - 5) (by omega) (by omega)
    refine ⟨F₀ ∘ Fin.cast hadd.symm, fun i => hF₀ (Fin.cast hadd.symm i), fun j => ?_⟩
    have hrange : Set.range (F₀ ∘ Fin.cast hadd.symm) = Set.range F₀ := by
      ext p
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hadd.symm i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hadd i, by simp⟩
    have hsub : idealHomogSubmodule (F₀ ∘ Fin.cast hadd.symm) j = idealHomogSubmodule F₀ j := by
      ext p
      simp only [mem_idealHomogSubmodule, hrange]
    have h1 := quotientHilbertFunc_add_finrank (F₀ ∘ Fin.cast hadd.symm) j
    have h2 := quotientHilbertFunc_add_finrank F₀ j
    rw [hsub] at h1
    have h3 := hwit₀ j
    have h4 : frobergPredictedHilbert 5 5 (5 + (r - 5)) j = frobergPredictedHilbert 5 5 r j := by
      rw [hadd]
    omega

/-- **Principal Zariski-Open Fröberg Theorem for Five-Variable Quintics (`r ≥ 6`)**:
over every field `K` of characteristic `0` or `2` and for every `r ≥ 6`, there exists a nonzero
polynomial `P ∈ MvPolynomial (Fin r × QuinticMonomial) K` (`P ≠ 0`) on the `126r`-dimensional
coefficient space of `r`-tuples of five-variable quintics such that **every** tuple `c` in the
nonempty principal Zariski-open locus `{c | eval c P ≠ 0}` has Hilbert function identically equal to
`frobergPredictedHilbert 5 5 r` in all degrees `j : ℕ`. -/
theorem froberg_conjecture_five_variable_quintics_zariski_open {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) {r : ℕ} (hr : 6 ≤ r) :
    ∃ P : MvPolynomial (Fin r × QuinticMonomial) K,
      P ≠ 0 ∧
      ∀ c : Fin r × QuinticMonomial → K,
        MvPolynomial.eval c P ≠ 0 →
        ∀ j : ℕ,
          quotientHilbertFunc (quinticTupleOfCoeffs c) j =
            frobergPredictedHilbert 5 5 r j := by
  obtain ⟨F₀, hF₀, hwit₀⟩ := exists_five_variable_quintic_froberg_witness (K := K) hchar r
  obtain ⟨P, hP_ne, _, hopen⟩ := zariski_open_froberg_of_witness hr F₀ hF₀ hwit₀
  exact ⟨P, hP_ne, hopen⟩

end TruthMines.FrobergFiveVariableQuintics
