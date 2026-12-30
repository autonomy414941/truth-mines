module

public import TruthMines.Results.FrobergSixVariableQuartics.ArtinianMinorEngine
public import TruthMines.Results.FrobergSixVariableQuartics.Quartic7And8Certificates
public import TruthMines.Results.FrobergSixVariableQuartics.Quartic9To14Certificates
public import TruthMines.Results.FrobergSixVariableQuartics.HighCountQuarticCertificates

/-!
# Fröberg's Conjecture for Six-Variable Quartics over Characteristic `0` and `2`

This module combines:
1. The unconditional Koszul second-syzygy Fröberg lexicographic lower bound and endpoint
   injectivity/surjectivity propagation (`GradedPolynomialHilbert.lean`),
2. The Artinian monomial quotient reduction, 24-bit packed `GF(2)` certificate soundness, and
   universal Macaulay principal-Zariski-openness (`ArtinianMinorEngine.lean`), and
3. The 19 pure-kernel `decide`-verified `GF(2)` left-inverse certificates on the single nested
   120-form `{0, 1}` quartic sequence `quarticWitnessForms6Vars`
   (`Quartic7And8Certificates.lean`, `Quartic9To14Certificates.lean`,
   `HighCountQuarticCertificates.lean`),

to prove Fröberg's Conjecture for equal-degree quartics in six variables (`n = 6, d = 4`) for
**every** generator count `r : ℕ` over every field `K` with `CharZero K ∨ ringChar K = 2`,
including simultaneous attainment by **every `r`-prefix** of one universal `{0, 1}` quartic flag
`universalQuarticFlag6Vars K : ℕ → MvPolynomial (Fin 6) K` and nonempty principal Zariski-open loci
`D(P_r) ⊆ 𝔸^{126r}_K` for all `r ≥ 7`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FrobergSixVariableQuartics

open TruthMines.Core.Algebra.ArtinianMinorEngine

open MvPolynomial Module

/-! ## Section 1: Polymorphic Endpoint & Koszul-Free Block Propagation Helpers -/

private theorem card_artinian6_of_koszulFree {q : ℕ} (hq4 : 4 ≤ q) (hq7 : q ≤ 7) :
    (partialArtinianExponents6 6 q).card =
      Nat.choose (q + 5) 5 - 6 * Nat.choose (q - 4 + 5) 5 := by
  rw [card_partialArtinianExponents6_eq_predicted (le_refl 6) q]
  have hcases : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

private theorem frobergUntruncatedCoeff_six_of_lt_four (r : ℕ) {j : ℕ} (hj : j < 4) :
    0 < frobergUntruncatedCoeff 6 4 r j := by
  unfold frobergUntruncatedCoeff
  have hdiv : j / 4 = 0 := Nat.div_eq_of_lt hj
  rw [hdiv]
  simp
  exact Nat.choose_pos (by omega)

private theorem frobergUntruncatedCoeff_six_of_koszulFree (r : ℕ) {j : ℕ}
    (hj4 : 4 ≤ j) (hj7 : j ≤ 7) :
    frobergUntruncatedCoeff 6 4 r j =
      (Nat.choose (j + 5) 5 : ℤ) - (r : ℤ) * (Nat.choose (j - 4 + 5) 5 : ℤ) := by
  unfold frobergUntruncatedCoeff
  have hdiv : j / 4 = 1 := by omega
  rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.choose_one_right]
  ring

private theorem frobergUntruncatedCoeff_six_mono_r {r₁ r₂ j : ℕ}
    (hr : r₁ ≤ r₂) (hj4 : 4 ≤ j) (hj7 : j ≤ 7) :
    frobergUntruncatedCoeff 6 4 r₂ j ≤ frobergUntruncatedCoeff 6 4 r₁ j := by
  rw [frobergUntruncatedCoeff_six_of_koszulFree r₂ hj4 hj7,
    frobergUntruncatedCoeff_six_of_koszulFree r₁ hj4 hj7]
  have hmul : (r₁ : ℤ) * (Nat.choose (j - 4 + 5) 5 : ℤ) ≤
      (r₂ : ℤ) * (Nat.choose (j - 4 + 5) 5 : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)
  omega

/-- Downward & prefix propagation of an injective minor certificate at `(s_max, q)` (`4 ≤ q ≤ 7`):
certifying an `(s_max * Choose(q + 1, 5))`-minor in `A_q` with strict room
`(6 + s_max) * Choose(q + 1, 5) < Choose(q + 5, 5)` forces `macaulayMap` injectivity and exact
Fröberg upper bound `quotientHilbertFunc ≤ frobergPredictedHilbert` for every `s ≤ s_max` and every
`4 ≤ j ≤ q`. -/
theorem quotientHilbertFunc_le_predicted_of_inj_cert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s s_max q m_inj : ℕ} {forms : BTree (List (Mon6 × ℕ))}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hforms : validQuarticForms forms = true)
    (hs : s ≤ s_max) (hq4 : 4 ≤ q) (hq7 : q ≤ 7)
    (hm_inj : m_inj = s_max * Nat.choose (q - 4 + 5) 5)
    (hcap_strict : (6 + s_max) * Nat.choose (q - 4 + 5) 5 < Nat.choose (q + 5) 5)
    (hcert : verifyMinorCert s_max q m_inj forms bTree bst cTree = true)
    {j : ℕ} (hj4 : 4 ≤ j) (hjq : j ≤ q) :
    quotientHilbertFunc (artinianWitnessForms K forms s) j ≤
      frobergPredictedHilbert 6 4 (6 + s) j := by
  have hF_max := artinianWitnessForms_isHomogeneous K forms s_max hforms
  have hub_max := quotientHilbertFunc_le_of_verifyMinorCert (K := K) hchar hforms hcert
  rw [card_artinian6_of_koszulFree hq4 hq7, hm_inj] at hub_max
  have hq_sum_max := quotientHilbertFunc_add_finrank (artinianWitnessForms K forms s_max) q
  rw [idealHomogSubmodule_eq_range_macaulayMap _ hF_max q hq4] at hq_sum_max
  have hrn_max := LinearMap.finrank_range_add_finrank_ker (macaulayMap _ hF_max q hq4)
  rw [finrank_pi_homogSpace] at hrn_max
  have hadd_mul : (6 + s_max) * Nat.choose (q - 4 + 5) 5 =
      6 * Nat.choose (q - 4 + 5) 5 + s_max * Nat.choose (q - 4 + 5) 5 :=
    add_mul 6 s_max _
  have heq_max :
      quotientHilbertFunc (artinianWitnessForms K forms s_max) q =
        Nat.choose (q + 5) 5 - (6 + s_max) * Nat.choose (q - 4 + 5) 5 := by
    omega
  have hpos_max : 0 < quotientHilbertFunc (artinianWitnessForms K forms s_max) q := by
    omega
  have hinj_max : Function.Injective
      (macaulayMap (artinianWitnessForms K forms s_max) hF_max q hq4) :=
    (macaulayMap_injective_iff_quotientHilbertFunc_eq _ hF_max hq4
      (le_of_lt hcap_strict)).mpr heq_max
  have hr_le : 6 + s ≤ 6 + s_max := Nat.add_le_add_left hs 6
  let F' : Fin (6 + s) → MvPolynomial (Fin 6) K :=
    fun i => artinianWitnessForms K forms s_max (Fin.castLE hr_le i)
  have hF' : ∀ i, (F' i).IsHomogeneous 4 := fun i => hF_max (Fin.castLE hr_le i)
  have hcast : F' = artinianWitnessForms K forms s := artinianWitnessForms_castLE K forms hs
  have hpos_F'_q : 0 < quotientHilbertFunc F' q :=
    lt_of_lt_of_le hpos_max
      (quotientHilbertFunc_prefix_ge hr_le (artinianWitnessForms K forms s_max) q)
  have hexact_m : ∀ m, 4 ≤ m → m ≤ q →
      quotientHilbertFunc F' m + (6 + s) * Nat.choose (m - 4 + 5) 5 =
        Nat.choose (m + 5) 5 := by
    intro m hm4 hmq
    have hinj_m : Function.Injective (macaulayMap F' hF' m hm4) :=
      macaulayMap_injective_propagate hr_le hm4 hmq _ hF_max hinj_max
    have hker0 : Module.finrank K (LinearMap.ker (macaulayMap F' hF' m hm4)) = 0 :=
      Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj_m)
    have hqm := quotientHilbertFunc_add_finrank F' m
    rw [idealHomogSubmodule_eq_range_macaulayMap F' hF' m hm4] at hqm
    have hrnm := LinearMap.finrank_range_add_finrank_ker (macaulayMap F' hF' m hm4)
    rw [finrank_pi_homogSpace, hker0, add_zero] at hrnm
    omega
  have hall_pos : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 (6 + s) m := by
    intro m hmj
    by_cases hm4 : m < 4
    · exact frobergUntruncatedCoeff_six_of_lt_four (6 + s) hm4
    · have hm4' : 4 ≤ m := Nat.not_lt.mp hm4
      have hmq : m ≤ q := le_trans hmj hjq
      have hm7 : m ≤ 7 := le_trans hmq hq7
      have hne0 : quotientHilbertFunc F' m ≠ 0 := fun h0 => by
        have hq0 := quotientHilbertFunc_eq_zero_of_ge F' h0 hmq
        omega
      have hsum_m := hexact_m m hm4' hmq
      rw [frobergUntruncatedCoeff_six_of_koszulFree (6 + s) hm4' hm7]
      omega
  have hfp_j : frobergPredictedHilbert 6 4 (6 + s) j =
      (frobergUntruncatedCoeff 6 4 (6 + s) j).toNat := by
    unfold frobergPredictedHilbert
    exact ite_eq_left_of_eq_true _ _ (eq_true hall_pos)
  have hsum_j := hexact_m j hj4 hjq
  rw [← hcast, hfp_j, frobergUntruncatedCoeff_six_of_koszulFree (6 + s) hj4 (le_trans hjq hq7)]
  omega

/-- Upward & extension propagation of a surjective minor certificate at `(s_min, q1)`:
certifying an `|A_{q1}|`-minor at `s_min` forces `quotientHilbertFunc = 0` at degree `q1` for
every `s ≥ s_min`. -/
theorem quotientHilbertFunc_eq_zero_of_surj_cert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s_min s q1 m_surj : ℕ} {forms : BTree (List (Mon6 × ℕ))}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hforms : validQuarticForms forms = true)
    (hs : s_min ≤ s)
    (hm_surj : frobergPredictedHilbert 6 4 6 q1 ≤ m_surj)
    (hcert : verifyMinorCert s_min q1 m_surj forms bTree bst cTree = true) :
    quotientHilbertFunc (artinianWitnessForms K forms s) q1 = 0 := by
  have hub := quotientHilbertFunc_le_of_verifyMinorCert (K := K) hchar hforms hcert
  rw [card_partialArtinianExponents6_eq_predicted (le_refl 6) q1] at hub
  have h0_min : quotientHilbertFunc (artinianWitnessForms K forms s_min) q1 = 0 := by omega
  have hpre := quotientHilbertFunc_prefix_ge (Nat.add_le_add_left hs 6)
    (artinianWitnessForms K forms s) q1
  rw [artinianWitnessForms_castLE K forms hs, h0_min] at hpre
  omega

/-- Single-degree upper bound from a certified `m × m` minor at `(s, j)`. -/
private theorem quotientHilbertFunc_le_predicted_of_deg_cert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s j m : ℕ} {forms : BTree (List (Mon6 × ℕ))}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hforms : validQuarticForms forms = true)
    (hcert : verifyMinorCert s j m forms bTree bst cTree = true)
    (hbound : frobergPredictedHilbert 6 4 6 j - m ≤ frobergPredictedHilbert 6 4 (6 + s) j) :
    quotientHilbertFunc (artinianWitnessForms K forms s) j ≤
      frobergPredictedHilbert 6 4 (6 + s) j := by
  have hub := quotientHilbertFunc_le_of_verifyMinorCert (K := K) hchar hforms hcert
  rw [card_partialArtinianExponents6_eq_predicted (le_refl 6) j] at hub
  exact le_trans hub hbound

/-- Complete interval-block attainment on `artinianWitnessForms K forms s` for any Koszul-free
cutoff block `s ∈ [s_min, s_max]` (`1 ≤ s_min`, `4 ≤ q ≤ 7`) from one injective certificate at
`(s_max, q)` and one surjective certificate at `(s_min, q + 1)`. -/
theorem artinianWitnessForms_eq_froberg_of_endpoint_block {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s_min s s_max q m_inj m_surj : ℕ} {forms : BTree (List (Mon6 × ℕ))}
    {bInj : BTree ℕ} {bstInj : RowBST} {cInj : ColTree}
    {bSurj : BTree ℕ} {bstSurj : RowBST} {cSurj : ColTree}
    (hforms : validQuarticForms forms = true)
    (hs1 : 1 ≤ s_min) (hs_lo : s_min ≤ s) (hs_hi : s ≤ s_max)
    (hq4 : 4 ≤ q) (hq7 : q ≤ 7)
    (hm_inj : m_inj = s_max * Nat.choose (q - 4 + 5) 5)
    (hcap_strict : (6 + s_max) * Nat.choose (q - 4 + 5) 5 < Nat.choose (q + 5) 5)
    (hinj : verifyMinorCert s_max q m_inj forms bInj bstInj cInj = true)
    (hm_surj : frobergPredictedHilbert 6 4 6 (q + 1) ≤ m_surj)
    (hsurj : verifyMinorCert s_min (q + 1) m_surj forms bSurj bstSurj cSurj = true)
    (hnonpos : frobergUntruncatedCoeff 6 4 (6 + s) (q + 1) ≤ 0) :
    ∀ j : ℕ,
      quotientHilbertFunc (artinianWitnessForms K forms s) j =
        frobergPredictedHilbert 6 4 (6 + s) j := by
  have hF := artinianWitnessForms_isHomogeneous K forms s hforms
  refine quotientHilbertFunc_eq_froberg_of_upper_bounds (by omega)
    (artinianWitnessForms K forms s) hF hnonpos
    (quotientHilbertFunc_eq_zero_of_surj_cert hchar hforms hs_lo hm_surj hsurj) ?_
  intro j hj4 hjq
  exact quotientHilbertFunc_le_predicted_of_inj_cert hchar hforms hs_hi hq4 hq7 hm_inj hcap_strict
    hinj hj4 hjq

/-! ## Section 2: Exact Attainment on `quarticWitnessForms6Vars` for Every `s ≥ 1` -/

/-- Attainment on `quarticWitnessForms6Vars` for `r = 7` (`s = 1`, `q = 10`). -/
theorem artinianWitnessForms_7 {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) :
    ∀ j : ℕ,
      quotientHilbertFunc (artinianWitnessForms K quarticWitnessForms6Vars 1) j =
        frobergPredictedHilbert 6 4 7 j := by
  have hF := artinianWitnessForms_isHomogeneous K quarticWitnessForms6Vars 1
    quarticWitnessForms6Vars_valid
  refine quotientHilbertFunc_eq_froberg_of_upper_bounds (q := 10) (by decide)
    (artinianWitnessForms K quarticWitnessForms6Vars 1) hF (by decide)
    (quotientHilbertFunc_eq_zero_of_surj_cert hchar quarticWitnessForms6Vars_valid
      (le_refl 1) (by decide) quartics7Deg11SurjCert_ok) ?_
  intro j hj4 hj10
  by_cases hj7 : j ≤ 7
  · exact quotientHilbertFunc_le_predicted_of_inj_cert hchar quarticWitnessForms6Vars_valid
      (by decide : 1 ≤ 8) (by decide) (by decide) (by decide) (by decide)
      quartics14Deg7InjCert_ok hj4 hj7
  · have hcases : j = 8 ∨ j = 9 ∨ j = 10 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact quotientHilbertFunc_le_predicted_of_deg_cert hchar quarticWitnessForms6Vars_valid
        quartics7Deg8Cert_ok (by decide)
    · exact quotientHilbertFunc_le_predicted_of_deg_cert hchar quarticWitnessForms6Vars_valid
        quartics7Deg9Cert_ok (by decide)
    · exact quotientHilbertFunc_le_predicted_of_deg_cert hchar quarticWitnessForms6Vars_valid
        quartics7Deg10Cert_ok (by decide)

/-- Attainment on `quarticWitnessForms6Vars` for `r = 8` (`s = 2`, `q = 9`). -/
theorem artinianWitnessForms_8 {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) :
    ∀ j : ℕ,
      quotientHilbertFunc (artinianWitnessForms K quarticWitnessForms6Vars 2) j =
        frobergPredictedHilbert 6 4 8 j := by
  have hF := artinianWitnessForms_isHomogeneous K quarticWitnessForms6Vars 2
    quarticWitnessForms6Vars_valid
  refine quotientHilbertFunc_eq_froberg_of_upper_bounds (q := 9) (by decide)
    (artinianWitnessForms K quarticWitnessForms6Vars 2) hF (by decide)
    (quotientHilbertFunc_eq_zero_of_surj_cert hchar quarticWitnessForms6Vars_valid
      (le_refl 2) (by decide) quartics8Deg10SurjCert_ok) ?_
  intro j hj4 hj9
  by_cases hj7 : j ≤ 7
  · exact quotientHilbertFunc_le_predicted_of_inj_cert hchar quarticWitnessForms6Vars_valid
      (by decide : 2 ≤ 8) (by decide) (by decide) (by decide) (by decide)
      quartics14Deg7InjCert_ok hj4 hj7
  · have hcases : j = 8 ∨ j = 9 := by omega
    rcases hcases with rfl | rfl
    · exact quotientHilbertFunc_le_predicted_of_deg_cert hchar quarticWitnessForms6Vars_valid
        quartics8Deg8Cert_ok (by decide)
    · exact quotientHilbertFunc_le_predicted_of_deg_cert hchar quarticWitnessForms6Vars_valid
        quartics8Deg9Cert_ok (by decide)

/-- Attainment on `quarticWitnessForms6Vars` for `r = 9` (`s = 3`, `q = 8`). -/
theorem artinianWitnessForms_9 {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) :
    ∀ j : ℕ,
      quotientHilbertFunc (artinianWitnessForms K quarticWitnessForms6Vars 3) j =
        frobergPredictedHilbert 6 4 9 j := by
  have hF := artinianWitnessForms_isHomogeneous K quarticWitnessForms6Vars 3
    quarticWitnessForms6Vars_valid
  refine quotientHilbertFunc_eq_froberg_of_upper_bounds (q := 8) (by decide)
    (artinianWitnessForms K quarticWitnessForms6Vars 3) hF (by decide)
    (quotientHilbertFunc_eq_zero_of_surj_cert hchar quarticWitnessForms6Vars_valid
      (le_refl 3) (by decide) quartics9Deg9SurjCert_ok) ?_
  intro j hj4 hj8
  by_cases hj7 : j ≤ 7
  · exact quotientHilbertFunc_le_predicted_of_inj_cert hchar quarticWitnessForms6Vars_valid
      (by decide : 3 ≤ 8) (by decide) (by decide) (by decide) (by decide)
      quartics14Deg7InjCert_ok hj4 hj7
  · have hj_eq : j = 8 := by omega
    subst hj_eq
    exact quotientHilbertFunc_le_predicted_of_deg_cert hchar quarticWitnessForms6Vars_valid
      quartics9Deg8Cert_ok (by decide)

/-- Attainment on `quarticWitnessForms6Vars` for `r = 10` (`s = 4`, `q = 8`). -/
theorem artinianWitnessForms_10 {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) :
    ∀ j : ℕ,
      quotientHilbertFunc (artinianWitnessForms K quarticWitnessForms6Vars 4) j =
        frobergPredictedHilbert 6 4 10 j := by
  have hF := artinianWitnessForms_isHomogeneous K quarticWitnessForms6Vars 4
    quarticWitnessForms6Vars_valid
  refine quotientHilbertFunc_eq_froberg_of_upper_bounds (q := 8) (by decide)
    (artinianWitnessForms K quarticWitnessForms6Vars 4) hF (by decide)
    (quotientHilbertFunc_eq_zero_of_surj_cert hchar quarticWitnessForms6Vars_valid
      (by decide : 3 ≤ 4) (by decide) quartics9Deg9SurjCert_ok) ?_
  intro j hj4 hj8
  by_cases hj7 : j ≤ 7
  · exact quotientHilbertFunc_le_predicted_of_inj_cert hchar quarticWitnessForms6Vars_valid
      (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide)
      quartics14Deg7InjCert_ok hj4 hj7
  · have hj_eq : j = 8 := by omega
    subst hj_eq
    exact quotientHilbertFunc_le_predicted_of_deg_cert hchar quarticWitnessForms6Vars_valid
      quartics10Deg8Cert_ok (by decide)

/-- Attainment on `quarticWitnessForms6Vars` for `11 ≤ r ≤ 125` (`5 ≤ s ≤ 119`) across the four
Koszul-free endpoint blocks. -/
theorem artinianWitnessForms_11_to_125 {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) {s : ℕ} (hs5 : 5 ≤ s) (hs119 : s ≤ 119) :
    ∀ j : ℕ,
      quotientHilbertFunc (artinianWitnessForms K quarticWitnessForms6Vars s) j =
        frobergPredictedHilbert 6 4 (6 + s) j := by
  by_cases hs8 : s ≤ 8
  · have hnp : frobergUntruncatedCoeff 6 4 (6 + s) 8 ≤ 0 := by
      have hc : s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> decide
    exact artinianWitnessForms_eq_froberg_of_endpoint_block hchar quarticWitnessForms6Vars_valid
      (by decide) hs5 hs8 (by decide) (by decide) (by decide) (by decide)
      quartics14Deg7InjCert_ok (by decide) quartics11Deg8SurjCert_ok hnp
  by_cases hs15 : s ≤ 15
  · have hlo : 9 ≤ s := by omega
    have hnp : frobergUntruncatedCoeff 6 4 (6 + s) 7 ≤ 0 :=
      le_trans (frobergUntruncatedCoeff_six_mono_r (Nat.add_le_add_left hlo 6)
        (by decide) (by decide)) (by decide)
    exact artinianWitnessForms_eq_froberg_of_endpoint_block hchar quarticWitnessForms6Vars_valid
      (by decide) hlo hs15 (by decide) (by decide) (by decide) (by decide)
      quartics21Deg6InjCert_ok (by decide) quartics15Deg7SurjCert_ok hnp
  by_cases hs35 : s ≤ 35
  · have hlo : 16 ≤ s := by omega
    have hnp : frobergUntruncatedCoeff 6 4 (6 + s) 6 ≤ 0 :=
      le_trans (frobergUntruncatedCoeff_six_mono_r (Nat.add_le_add_left hlo 6)
        (by decide) (by decide)) (by decide)
    exact artinianWitnessForms_eq_froberg_of_endpoint_block hchar quarticWitnessForms6Vars_valid
      (by decide) hlo hs35 (by decide) (by decide) (by decide) (by decide)
      quartics41Deg5InjCert_ok (by decide) quartics22Deg6SurjCert_ok hnp
  · have hlo : 36 ≤ s := by omega
    have hnp : frobergUntruncatedCoeff 6 4 (6 + s) 5 ≤ 0 :=
      le_trans (frobergUntruncatedCoeff_six_mono_r (Nat.add_le_add_left hlo 6)
        (by decide) (by decide)) (by decide)
    exact artinianWitnessForms_eq_froberg_of_endpoint_block hchar quarticWitnessForms6Vars_valid
      (by decide) hlo hs119 (by decide) (by decide) (by decide) (by decide)
      quartics125Deg4InjCert_ok (by decide) quartics42Deg5SurjCert_ok hnp

/-- Attainment on `quarticWitnessForms6Vars` for `r ≥ 126` (`120 ≤ s`) via the full-`A_4`
surjective certificate `quartics126Deg4SurjCert_ok`. -/
theorem artinianWitnessForms_ge_126 {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) {s : ℕ} (hs120 : 120 ≤ s) :
    ∀ j : ℕ,
      quotientHilbertFunc (artinianWitnessForms K quarticWitnessForms6Vars s) j =
        frobergPredictedHilbert 6 4 (6 + s) j := by
  have hF := artinianWitnessForms_isHomogeneous K quarticWitnessForms6Vars s
    quarticWitnessForms6Vars_valid
  have hq4 : quotientHilbertFunc (artinianWitnessForms K quarticWitnessForms6Vars s) 4 = 0 :=
    quotientHilbertFunc_eq_zero_of_surj_cert hchar quarticWitnessForms6Vars_valid hs120 (by decide)
      quartics126Deg4SurjCert_ok
  intro j
  by_cases hj4 : j < 4
  · rw [quotientHilbertFunc_of_lt_four _ hF hj4, frobergPredictedHilbert_of_lt_four (6 + s) hj4]
  · have hj4' : 4 ≤ j := Nat.not_lt.mp hj4
    rw [quotientHilbertFunc_eq_zero_of_ge _ hq4 hj4']
    have hc4 : frobergUntruncatedCoeff 6 4 (6 + s) 4 = 126 - ((6 + s : ℕ) : ℤ) := by
      unfold frobergUntruncatedCoeff
      have hdiv : 4 / 4 = 1 := rfl
      have hc9 : Nat.choose 9 5 = 126 := by decide
      rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_one_right, hc9]
      ring
    have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 (6 + s) m) := fun hall => by
      have := hall 4 hj4'
      omega
    unfold frobergPredictedHilbert
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-! ## Section 3: Universal Nested `{0, 1}` Quartic Flag, All-Count Attainment, and Zariski Openness -/

/-- Universal sequence of `{0, 1}` homogeneous quartics in `MvPolynomial (Fin 6) K`:
`X_0^4, ..., X_5^4` followed by the 120 sparse `{0, 1}` quartics of `quarticWitnessForms6Vars`
(and `0` for indices `k ≥ 126`). -/
noncomputable def universalQuarticFlag6Vars (K : Type*) [Field K] (k : ℕ) :
    MvPolynomial (Fin 6) K :=
  if h : k < 6 then
    (MvPolynomial.X (⟨k, h⟩ : Fin 6)) ^ 4
  else
    formOfMonList K (quarticWitnessForms6Vars.getD [] (k - 6))

theorem universalQuarticFlag6Vars_isHomogeneous (K : Type*) [Field K] (k : ℕ) :
    (universalQuarticFlag6Vars K k).IsHomogeneous 4 := by
  unfold universalQuarticFlag6Vars
  split_ifs with h
  · exact MvPolynomial.isHomogeneous_X_pow (⟨k, h⟩ : Fin 6) 4
  · exact formOfMonList_isHomogeneous K
      (BTree.all_getD _ [] rfl quarticWitnessForms6Vars quarticWitnessForms6Vars_valid (k - 6))

/-- **Universal Nested Flag Fröberg Theorem for Six-Variable Quartics
(`CharZero K ∨ ringChar K = 2`)**:
over every field `K` of characteristic `0` or `2`, **every** `r`-prefix
`fun i : Fin r => universalQuarticFlag6Vars K i.1` (`r : ℕ`) of the single `{0, 1}` quartic sequence
`universalQuarticFlag6Vars K` simultaneously attains `frobergPredictedHilbert 6 4 r` in every degree
`j : ℕ`. -/
theorem universalQuarticFlag6Vars_quotientHilbertFunc {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) (r j : ℕ) :
    quotientHilbertFunc (fun i : Fin r => universalQuarticFlag6Vars K i.1) j =
      frobergPredictedHilbert 6 4 r j := by
  by_cases hr6 : r ≤ 6
  · have hpre : (fun i : Fin r => universalQuarticFlag6Vars K i.1) = pureFourthForms K r hr6 := by
      funext i
      have hlt : i.1 < 6 := lt_of_lt_of_le i.2 hr6
      simp [universalQuarticFlag6Vars, hlt, pureFourthForms]
    rw [hpre, quotientHilbertFunc_pureFourthForms K hr6 j,
      card_partialArtinianExponents6_eq_predicted hr6 j]
  · let s := r - 6
    have hadd : 6 + s = r := by omega
    have hwit_s : ∀ m : ℕ,
        quotientHilbertFunc (artinianWitnessForms K quarticWitnessForms6Vars s) m =
          frobergPredictedHilbert 6 4 (6 + s) m := by
      by_cases hs120 : 120 ≤ s
      · exact artinianWitnessForms_ge_126 hchar hs120
      · have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ (5 ≤ s ∧ s ≤ 119) := by omega
        rcases hs_cases with h1 | h2 | h3 | h4 | ⟨h5, h119⟩
        · rw [h1]; exact artinianWitnessForms_7 hchar
        · rw [h2]; exact artinianWitnessForms_8 hchar
        · rw [h3]; exact artinianWitnessForms_9 hchar
        · rw [h4]; exact artinianWitnessForms_10 hchar
        · exact artinianWitnessForms_11_to_125 hchar h5 h119
    let F₀ := artinianWitnessForms K quarticWitnessForms6Vars s
    have hcast : (fun i : Fin r => universalQuarticFlag6Vars K i.1) = F₀ ∘ Fin.cast hadd.symm := by
      funext i
      rfl
    have hrange : Set.range (F₀ ∘ Fin.cast hadd.symm) = Set.range F₀ := by
      ext p
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hadd.symm i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hadd i, by simp⟩
    have hsub : idealHomogSubmodule (F₀ ∘ Fin.cast hadd.symm) j = idealHomogSubmodule F₀ j := by
      ext p
      simp only [mem_idealHomogSubmodule, hrange]
    rw [hcast]
    have h1 := quotientHilbertFunc_add_finrank (F₀ ∘ Fin.cast hadd.symm) j
    have h2 := quotientHilbertFunc_add_finrank F₀ j
    rw [hsub] at h1
    have hq_eq : quotientHilbertFunc (F₀ ∘ Fin.cast hadd.symm) j = quotientHilbertFunc F₀ j := by
      omega
    rw [hq_eq, hwit_s j, hadd]

/-- **All-Count Six-Variable Quartic Fröberg Witness Theorem (`CharZero K ∨ ringChar K = 2`)**:
for every field `K` of characteristic `0` or `2` and every generator count `r : ℕ`, there exists an
`r`-tuple `F` of homogeneous quartics in `K[X_0, ..., X_5]` whose graded quotient Hilbert function
equals Fröberg's predicted series `[(1 - t^4)^r / (1 - t)^6]_+` in every degree `j : ℕ`. -/
theorem exists_six_variable_quartic_froberg_witness {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) (r : ℕ) :
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 4) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 6 4 r j :=
  ⟨fun i => universalQuarticFlag6Vars K i.1,
   fun i => universalQuarticFlag6Vars_isHomogeneous K i.1,
   universalQuarticFlag6Vars_quotientHilbertFunc hchar r⟩

/-- **Principal Zariski-Open Fröberg Theorem for Six-Variable Quartics (`r ≥ 7`)**:
over every field `K` of characteristic `0` or `2` and for every `r ≥ 7`, there exists a nonzero
polynomial `P ∈ MvPolynomial (Fin r × QuarticMonomial) K` (`P ≠ 0`) on the `126r`-dimensional
coefficient space of `r`-tuples of six-variable quartics such that **every** tuple `c` in the
nonempty principal Zariski-open locus `{c | eval c P ≠ 0}` has Hilbert function identically equal to
`frobergPredictedHilbert 6 4 r` in all degrees `j : ℕ`. -/
theorem froberg_conjecture_six_variable_quartics_zariski_open {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) {r : ℕ} (hr : 7 ≤ r) :
    ∃ P : MvPolynomial (Fin r × QuarticMonomial) K,
      P ≠ 0 ∧
      ∀ c : Fin r × QuarticMonomial → K,
        MvPolynomial.eval c P ≠ 0 →
        ∀ j : ℕ,
          quotientHilbertFunc (quarticTupleOfCoeffs c) j =
            frobergPredictedHilbert 6 4 r j := by
  obtain ⟨F₀, hF₀, hwit₀⟩ := exists_six_variable_quartic_froberg_witness (K := K) hchar r
  obtain ⟨P, hP_ne, _, hopen⟩ := zariski_open_froberg_of_witness hr F₀ hF₀ hwit₀
  exact ⟨P, hP_ne, hopen⟩

end TruthMines.Results.FrobergSixVariableQuartics
