module

public import TruthMines.TwinPrimeParityBarrier.MinimalModulusSeparation79_83

/-!
# Universal Combined-Modulus Separation Over All Admissible `DivisorExpr 34` Including `p = 79`

Using `DivisorExprModulusBridge.lean` and `MinimalModulusSeparation79_83.lean`, this module proves
universal budget-constrained dominance directly on **actual `DivisorExpr 34` expressions**
(`primeErasedScoreForm` vs `(wheel73 : ℝ) * tiltedOrdinaryForm`) across the **entire** admissible
combined-modulus family coprime to `wheel73 = ∏_{p ≤ 73} p` with `EU.combinedModulus ≤ 79`,
`EV.combinedModulus ≤ 83`, and squarefree `EF.combinedModulus ≤ 6557` (`= 79 * 83`):

1. **Universal `{79, 83}` `6557`-State Bound (`untitledOne_caseA_6557_le`)**:
   Across *all* (possibly asymmetric) `EF, EU, EV : DivisorExpr 34` with `EF.combinedModulus ∣ 6557`,
   `EU.combinedModulus ∣ 79`, and `EV.combinedModulus ∣ 6557` (including the single-prime baseline
   `F' = U' = 1 - S_79, V' = 0` of ratio `79 / 78 ≈ 1.012821`), every untitled Level-1 (`w = 0`)
   configuration has prime-to-ordinary ratio `≤ 1017 / 1000 = 1.017000`.
2. **Universal Single-Prime `q ≥ 89` Bound (`untitledOne_caseB_prime_ge_89_le`)**:
   Across *all* `EF, EU, EV : DivisorExpr 34` where `EF.combinedModulus = q` is any prime `q ≥ 89`
   coprime to `wheel73`, `EU.combinedModulus ∣ 79`, and `EV.combinedModulus ∣ 6557`, every untitled
   Level-1 configuration also satisfies ratio `≤ 1017 / 1000`.
3. **Master Universal Bound & `{79, 83}` Tilted Witness Dominance
   (`all_untitledOne_divisorExpr34_le_1017_div_1000`,
   `tiltedWitness79_83_beats_all_untitledOne`)**:
   Combines both cases via `dvd_6557_or_prime_ge_89_of_squarefree_coprime_wheel73_le_6557` and
   certifies an explicit Pythagorean tilted `DivisorExpr 34` witness `(u, w) = (3 / 5, -4 / 5)`
   achieving `17146555000 / 16759721823 > 1023 / 1000 > 1017 / 1000` directly on
   `primeErasedScoreForm` and `tiltedOrdinaryForm`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Exact Quartic Sum-of-Squares Pointwise Slices -/

private lemma slice0_79_83_le (f u v : ℝ) :
    (33 / (34 * 6396) : ℝ) * (2 * f * u - u ^ 2) +
      ((33 / (34 * 6396) : ℝ) - (1981 / (5000 * 34 * 78) : ℝ)) * u ^ 2 ≤
      (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) * tiltedTwoSquareCost 1 0 f (f - u) v := by
  by_cases h0 : f ^ 2 + (f - u) ^ 2 = 0
  · have hf : f = 0 := by nlinarith [sq_nonneg f, sq_nonneg (f - u)]
    have hu : u = 0 := by subst hf; nlinarith [sq_nonneg u]
    subst hf; subst hu; unfold tiltedTwoSquareCost; norm_num
  · have hpos : 0 < f ^ 2 + (f - u) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hq : f ^ 4 / (f ^ 2 + (f - u) ^ 2) ≤ tiltedTwoSquareCost 1 0 f (f - u) v := by
      unfold tiltedTwoSquareCost
      simpa [one_mul, zero_mul, sub_zero] using levelOne_ge_quartic_ratio hpos v
    have hmul := mul_le_mul_of_nonneg_left hq
      (show (0 : ℝ) ≤ (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) by positivity)
    suffices hrat : (33 / (34 * 6396) : ℝ) * (2 * f * u - u ^ 2) +
        ((33 / (34 * 6396) : ℝ) - (1981 / (5000 * 34 * 78) : ℝ)) * u ^ 2 ≤
        (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) * (f ^ 4 / (f ^ 2 + (f - u) ^ 2)) by linarith
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    have hsos : (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) * f ^ 4 -
        ((33 / (34 * 6396) : ℝ) * (2 * f * u - u ^ 2) +
          ((33 / (34 * 6396) : ℝ) - (1981 / (5000 * 34 * 78) : ℝ)) * u ^ 2) *
          (f ^ 2 + (f - u) ^ 2) =
        (1 / (34 * 78) : ℝ) *
          ((674271 / 1639250 : ℝ) *
              (f ^ 2 - (18031750 / 9215037 : ℝ) * f * u + (116 / 125 : ℝ) * u ^ 2) ^ 2 +
            (3290977296546359 / 51611310457687500 : ℝ) *
              (f - (5337868313775075 / 6581954593092718 : ℝ) * u) ^ 2 * u ^ 2 +
            (21747830122422112819603 / 674341816670452373843750000 : ℝ) * u ^ 4) := by ring
    have hnn : 0 ≤ (1 / (34 * 78) : ℝ) *
        ((674271 / 1639250 : ℝ) *
            (f ^ 2 - (18031750 / 9215037 : ℝ) * f * u + (116 / 125 : ℝ) * u ^ 2) ^ 2 +
          (3290977296546359 / 51611310457687500 : ℝ) *
            (f - (5337868313775075 / 6581954593092718 : ℝ) * u) ^ 2 * u ^ 2 +
          (21747830122422112819603 / 674341816670452373843750000 : ℝ) * u ^ 4) := by positivity
    linarith

private lemma slice1_79_83_le (f u v : ℝ) :
    (34 / (34 * 6396) : ℝ) * (2 * f * u - u ^ 2) +
      ((34 / (34 * 6396) : ℝ) - (3019 / (5000 * 49 * 78) : ℝ)) * u ^ 2 ≤
      (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) * tiltedTwoSquareCost 1 0 f (f - u) v := by
  by_cases h0 : f ^ 2 + (f - u) ^ 2 = 0
  · have hf : f = 0 := by nlinarith [sq_nonneg f, sq_nonneg (f - u)]
    have hu : u = 0 := by subst hf; nlinarith [sq_nonneg u]
    subst hf; subst hu; unfold tiltedTwoSquareCost; norm_num
  · have hpos : 0 < f ^ 2 + (f - u) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hq : f ^ 4 / (f ^ 2 + (f - u) ^ 2) ≤ tiltedTwoSquareCost 1 0 f (f - u) v := by
      unfold tiltedTwoSquareCost
      simpa [one_mul, zero_mul, sub_zero] using levelOne_ge_quartic_ratio hpos v
    have hmul := mul_le_mul_of_nonneg_left hq
      (show (0 : ℝ) ≤ (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) by positivity)
    suffices hrat : (34 / (34 * 6396) : ℝ) * (2 * f * u - u ^ 2) +
        ((34 / (34 * 6396) : ℝ) - (3019 / (5000 * 49 * 78) : ℝ)) * u ^ 2 ≤
        (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) * (f ^ 4 / (f ^ 2 + (f - u) ^ 2)) by linarith
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    have hsos : (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) * f ^ 4 -
        ((34 / (34 * 6396) : ℝ) * (2 * f * u - u ^ 2) +
          ((34 / (34 * 6396) : ℝ) - (3019 / (5000 * 49 * 78) : ℝ)) * u ^ 2) *
          (f ^ 2 + (f - u) ^ 2) =
        (1 / (49 * 78) : ℝ) *
          ((1943487 / 3278500 : ℝ) *
              (f ^ 2 - (3278500 / 1626183 : ℝ) * f * u + (983 / 1000 : ℝ) * u ^ 2) ^ 2 +
            (2508676580788237 / 109294539792750000 : ℝ) *
              (f - (2902436461618200 / 2508676580788237 : ℝ) * u) ^ 2 * u ^ 2 +
            (2153704308362857223606909 / 8224696170114235004500000000 : ℝ) * u ^ 4) := by ring
    have hnn : 0 ≤ (1 / (49 * 78) : ℝ) *
        ((1943487 / 3278500 : ℝ) *
            (f ^ 2 - (3278500 / 1626183 : ℝ) * f * u + (983 / 1000 : ℝ) * u ^ 2) ^ 2 +
          (2508676580788237 / 109294539792750000 : ℝ) *
            (f - (2902436461618200 / 2508676580788237 : ℝ) * u) ^ 2 * u ^ 2 +
          (2153704308362857223606909 / 8224696170114235004500000000 : ℝ) * u ^ 4) := by positivity
    linarith

private lemma caseB_mean_le (f u v : ℝ) :
    (1 / 78 : ℝ) * (2 * f * u - (499 / 500 : ℝ) * u ^ 2) ≤
      (1017 / 1000 : ℝ) * (1 / 79 : ℝ) * tiltedTwoSquareCost 1 0 f (f - u) v := by
  by_cases h0 : f ^ 2 + (f - u) ^ 2 = 0
  · have hf : f = 0 := by nlinarith [sq_nonneg f, sq_nonneg (f - u)]
    have hu : u = 0 := by subst hf; nlinarith [sq_nonneg u]
    subst hf; subst hu; unfold tiltedTwoSquareCost; norm_num
  · have hpos : 0 < f ^ 2 + (f - u) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hq : f ^ 4 / (f ^ 2 + (f - u) ^ 2) ≤ tiltedTwoSquareCost 1 0 f (f - u) v := by
      unfold tiltedTwoSquareCost
      simpa [one_mul, zero_mul, sub_zero] using levelOne_ge_quartic_ratio hpos v
    have hmul := mul_le_mul_of_nonneg_left hq
      (show (0 : ℝ) ≤ (1017 / 1000 : ℝ) * (1 / 79 : ℝ) by positivity)
    suffices hrat : (1 / 78 : ℝ) * (2 * f * u - (499 / 500 : ℝ) * u ^ 2) ≤
        (1017 / 1000 : ℝ) * (1 / 79 : ℝ) * (f ^ 4 / (f ^ 2 + (f - u) ^ 2)) by linarith
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    have hsos : (1017 / 1000 : ℝ) * (1 / 79 : ℝ) * f ^ 4 -
        (1 / 78 : ℝ) * (2 * f * u - (499 / 500 : ℝ) * u ^ 2) * (f ^ 2 + (f - u) ^ 2) =
        (1 / 79 : ℝ) *
          ((1017 / 1000 : ℝ) *
              (f ^ 2 - (79000 / 39663 : ℝ) * f * u + (969 / 1000 : ℝ) * u ^ 2) ^ 2 +
            (52046314639 / 773428500000 : ℝ) *
              (f - (47000655000 / 52046314639 : ℝ) * u) ^ 2 * u ^ 2 +
            (2016839342611616623 / 2029806270921000000000 : ℝ) * u ^ 4) := by ring
    have hnn : 0 ≤ (1 / 79 : ℝ) *
        ((1017 / 1000 : ℝ) *
            (f ^ 2 - (79000 / 39663 : ℝ) * f * u + (969 / 1000 : ℝ) * u ^ 2) ^ 2 +
          (52046314639 / 773428500000 : ℝ) *
            (f - (47000655000 / 52046314639 : ℝ) * u) ^ 2 * u ^ 2 +
          (2016839342611616623 / 2029806270921000000000 : ℝ) * u ^ 4) := by positivity
    linarith

private lemma hitRow_79_83_le {c : ℕ} (hc : c ≤ 33) (f u v : ℝ) :
    ((c : ℝ) / (34 * 6396 : ℝ)) * (2 * f * u - u ^ 2) ≤
      (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) * tiltedTwoSquareCost 1 0 f (f - u) v := by
  have hcost_nn : 0 ≤ tiltedTwoSquareCost 1 0 f (f - u) v :=
    tiltedTwoSquareCost_nonneg 1 0 f (f - u) v
  have hdom : 2 * f * u - u ^ 2 ≤ tiltedTwoSquareCost 1 0 f (f - u) v := by
    have hrew : 2 * f * u - u ^ 2 = f ^ 2 - (f - u) ^ 2 := by ring
    rw [hrew]
    exact (le_max_right 0 _).trans
      (tiltedTwoSquareCost_ge_max_zero_lorentz (by norm_num) f (f - u) v)
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) / (34 * 6396 : ℝ) := by positivity
  have hc_hi : (c : ℝ) / (34 * 6396 : ℝ) ≤ (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) := by
    have : (c : ℝ) ≤ 33 := by exact_mod_cast hc
    linarith
  by_cases hsign : 2 * f * u - u ^ 2 ≤ 0
  · have h1 : ((c : ℝ) / (34 * 6396 : ℝ)) * (2 * f * u - u ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc_nn hsign
    have h2 : 0 ≤ (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) * tiltedTwoSquareCost 1 0 f (f - u) v := by
      positivity
    linarith
  · have hpos : 0 < 2 * f * u - u ^ 2 := lt_of_not_ge hsign
    calc
      ((c : ℝ) / (34 * 6396 : ℝ)) * (2 * f * u - u ^ 2) ≤
          ((1017 / 1000 : ℝ) * (1 / 6557 : ℝ)) * (2 * f * u - u ^ 2) :=
        mul_le_mul_of_nonneg_right hc_hi hpos.le
      _ ≤ (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) * tiltedTwoSquareCost 1 0 f (f - u) v :=
        mul_le_mul_of_nonneg_left hdom (by positivity)

/-! ### Part 2: Case A (`EF.combinedModulus ∣ 6557`) and Case B (`EF.combinedModulus = q ≥ 89`) -/

/-- **Case A (`{79, 83}` Full `6557`-State Universal Bound)**:
Across *all* `EF, EU, EV : DivisorExpr 34` (asymmetric or symmetric) with `EF.combinedModulus ∣ 6557`,
`EU.combinedModulus ∣ 79`, and `EV.combinedModulus ∣ 6557`, the untitled Level-1 (`w = 0`) ratio is
at most `1017 / 1000`. -/
theorem untitledOne_caseA_6557_le (EF EU EV : DivisorExpr 34)
    (hpF : ∀ d ∈ EF.supp, ∀ i, 1 ≤ d i)
    (hpU : ∀ d ∈ EU.supp, ∀ i, 1 ≤ d i)
    (hpV : ∀ d ∈ EV.supp, ∀ i, 1 ≤ d i)
    (hdF : EF.combinedModulus ∣ 6557)
    (hdU : EU.combinedModulus ∣ 79)
    (hdV : EV.combinedModulus ∣ 6557) :
    (1 / 34 : ℝ) *
        (∑ i₀ : Fin 34, primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀ EF EU) ≤
      (1017 / 1000 : ℝ) *
        ((wheel73 : ℝ) *
          tiltedOrdinaryForm 1 0 wheel73 b0_wheel73 narrowTuple34Vec EF EU EV) := by
  have hp79 : Nat.Prime 79 := by decide
  have hp83 : Nat.Prime 83 := by decide
  have hcop79_83 : Nat.Coprime 79 83 := by decide
  have h6557 : 6557 = 79 * 83 := by norm_num
  have hsq6557 : Squarefree 6557 :=
    h6557 ▸ squarefree_mul_of_prime_ne hp79 hp83 (by norm_num)
  have hφ6557 : Nat.totient 6557 = 6396 := by
    rw [h6557, Nat.totient_mul hcop79_83, Nat.totient_prime hp79, Nat.totient_prime hp83]
  have hcopW : Nat.Coprime wheel73 6557 := by
    rw [← wheel73_eq_prod]
    exact coprime_list_prod_left primesUpTo73 6557 (by decide)
  have hdU6557 : EU.combinedModulus ∣ 6557 := dvd_trans hdU (by decide)
  rw [mul_tiltedOrdinaryForm_eq_mod_avg wheel73_pos (by norm_num : 1 ≤ 6557) hcopW
    1 0 b0_wheel73 narrowTuple34Vec EF EU EV hpF hpU hpV hdF hdU6557 hdV]
  have hprime_rw : (1 / 34 : ℝ) *
      (∑ i₀ : Fin 34, primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀ EF EU) =
      ∑ r ∈ Finset.range 6557,
        ((((Finset.univ : Finset (Fin 34)).filter
            (fun i₀ => Nat.Coprime 6557 (r + narrowTuple34Vec i₀))).card : ℝ) /
          (34 * 6396 : ℝ)) *
          (2 * EF.eval narrowTuple34Vec r * EU.eval narrowTuple34Vec r -
            EU.eval narrowTuple34Vec r ^ 2) := by
    have h1 : ∀ i₀ : Fin 34, primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀ EF EU =
        ∑ r ∈ Finset.range 6557,
          if Nat.Coprime 6557 (r + narrowTuple34Vec i₀) then
            (1 / 6396 : ℝ) *
              (2 * EF.eval narrowTuple34Vec r * EU.eval narrowTuple34Vec r -
                EU.eval narrowTuple34Vec r ^ 2)
          else 0 := fun i₀ => by
      rw [primeErasedScoreForm_eq_unitMod_avg wheel73_pos (by norm_num : 1 ≤ 6557) hsq6557 hcopW
        b0_wheel73 narrowTuple34Vec admissible_wheel73_narrowTuple34Vec i₀ EF EU
        hpF hpU hdF hdU6557, hφ6557, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hc : Nat.Coprime 6557 (r + narrowTuple34Vec i₀)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true hc)), (ite_eq_left_of_eq_true _ _ (eq_true hc))]
        norm_num
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false hc)),
          (ite_eq_right_of_eq_false _ _ (eq_false hc)), mul_zero]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hprime_rw, h6557, sum_range_mul_crt_eq (by norm_num) (by norm_num) hcop79_83,
    sum_range_mul_crt_eq (by norm_num) (by norm_num) hcop79_83]
  have hR_push : (1017 / 1000 : ℝ) *
      ((1 / ((79 * 83 : ℕ) : ℝ)) *
        ∑ r₁ ∈ Finset.range 79, ∑ r₂ ∈ Finset.range 83,
          tiltedTwoSquareCost 1 0
            (EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂))
            (EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) -
              EU.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂))
            (EV.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂))) =
      ∑ r₁ ∈ Finset.range 79, ∑ r₂ ∈ Finset.range 83,
        (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) *
          tiltedTwoSquareCost 1 0
            (EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂))
            (EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) -
              EU.eval narrowTuple34Vec r₁)
            (EV.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂)) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hu_mod : EU.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) =
        EU.eval narrowTuple34Vec r₁ := by
      rw [← DivisorExpr.eval_mod_eq_of_dvd narrowTuple34Vec EU hdU,
        crtLookup_mod_left hcop79_83 (Finset.mem_range.mp hr₁)]
    rw [hu_mod]; push_cast; ring
  rw [hR_push, ← h6557, sum_range_split_hit_free narrowTuple34Vec,
    sum_range_split_hit_free narrowTuple34Vec]
  have hinj79 := shifts34_mod_distinct_of_prime_ge_79 hp79 (le_refl 79)
  have hinj83 := shifts34_mod_distinct_of_prime_ge_79 hp83 (by norm_num)
  have hcards83 := card_hitModSet_and_freeModSet (by norm_num : 1 ≤ 83) narrowTuple34Vec hinj83
  refine add_le_add (Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ _ => ?_)
    (Finset.sum_le_sum fun r₁ hr₁ => ?_)
  · have hr₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hu_mod : EU.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) =
        EU.eval narrowTuple34Vec r₁ := by
      rw [← DivisorExpr.eval_mod_eq_of_dvd narrowTuple34Vec EU hdU,
        crtLookup_mod_left hcop79_83 hr₁_lt]
    rw [hu_mod]
    have hc_le : ((Finset.univ : Finset (Fin 34)).filter
        (fun i₀ => Nat.Coprime 6557 (crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀))).card ≤
        33 := by
      calc
        _ ≤ ((Finset.univ : Finset (Fin 34)).filter
              (fun i₀ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀))).card := by
              refine Finset.card_le_card fun i₀ hi₀ => ?_
              have hcop := (Finset.mem_filter.mp hi₀).2
              rw [h6557, Nat.coprime_mul_iff_left] at hcop
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun hd => ?_⟩
              have hm := crtLookup_mod_left hcop79_83 hr₁_lt r₂
              have := Nat.div_add_mod (crtLookup hcop79_83 r₁ r₂) 79
              have hrew : crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀ =
                  79 * (crtLookup hcop79_83 r₁ r₂ / 79) + (r₁ + narrowTuple34Vec i₀) := by omega
              exact (hp79.coprime_iff_not_dvd.mp hcop.1)
                (hrew ▸ dvd_add (dvd_mul_right 79 _) hd)
        _ = 33 := (card_surviving_shifts_on_hit_and_free (by norm_num) narrowTuple34Vec
                    hinj79 hr₁_lt).1 hr₁
    exact hitRow_79_83_le hc_le _ _ _
  · have hr₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hr₁_none := (Finset.mem_filter.mp hr₁).2
    rw [sum_range_split_hit_free narrowTuple34Vec, sum_range_split_hit_free narrowTuple34Vec]
    have hcop_iff83 : ∀ r₂ < 83, ∀ i₀ : Fin 34,
        Nat.Coprime 6557 (crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀) ↔
          ¬ (83 ∣ r₂ + narrowTuple34Vec i₀) := by
      intro r₂ hr₂_lt i₀
      rw [h6557, Nat.coprime_mul_iff_left, hp79.coprime_iff_not_dvd, hp83.coprime_iff_not_dvd]
      have h79_ok : ¬ (79 ∣ crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀) := by
        intro hd
        have hm := crtLookup_mod_left hcop79_83 hr₁_lt r₂
        have := Nat.div_add_mod (crtLookup hcop79_83 r₁ r₂) 79
        have hsplit : 79 * (crtLookup hcop79_83 r₁ r₂ / 79) + (r₁ + narrowTuple34Vec i₀) =
            crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀ := by omega
        exact hr₁_none ⟨i₀, (Nat.dvd_add_right (dvd_mul_right 79 _)).mp (hsplit ▸ hd)⟩
      have h83_iff : (83 ∣ crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀) ↔
          (83 ∣ r₂ + narrowTuple34Vec i₀) := by
        have hm := crtLookup_mod_right hcop79_83 r₁ hr₂_lt
        have := Nat.div_add_mod (crtLookup hcop79_83 r₁ r₂) 83
        have hsplit : crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀ =
            83 * (crtLookup hcop79_83 r₁ r₂ / 83) + (r₂ + narrowTuple34Vec i₀) := by omega
        rw [hsplit]
        exact ⟨fun h => (Nat.dvd_add_right (dvd_mul_right 83 _)).mp h,
          fun h => dvd_add (dvd_mul_right 83 _) h⟩
      rw [h83_iff]; exact ⟨fun h => h.2, fun h => ⟨h79_ok, h⟩⟩
    have hh_sum := Finset.sum_le_sum fun r₂ (_hr₂ : r₂ ∈ hitModSet narrowTuple34Vec 83) =>
      slice0_79_83_le (EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂))
        (EU.eval narrowTuple34Vec r₁) (EV.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂))
    have hf_sum := Finset.sum_le_sum fun r₂ (_hr₂ : r₂ ∈ freeModSet narrowTuple34Vec 83) =>
      slice1_79_83_le (EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂))
        (EU.eval narrowTuple34Vec r₁) (EV.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂))
    have hh_eq : (∑ r₂ ∈ hitModSet narrowTuple34Vec 83,
        ((((Finset.univ : Finset (Fin 34)).filter
            (fun i₀ => Nat.Coprime 6557
              (crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀))).card : ℝ) /
          (34 * 6396 : ℝ)) *
          (2 * EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) *
              EU.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) -
            EU.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) ^ 2)) =
        ∑ r₂ ∈ hitModSet narrowTuple34Vec 83,
          (33 / (34 * 6396) : ℝ) *
            (2 * EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) *
                EU.eval narrowTuple34Vec r₁ -
              EU.eval narrowTuple34Vec r₁ ^ 2) := by
      refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
      have hr₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hu_mod : EU.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) =
          EU.eval narrowTuple34Vec r₁ := by
        rw [← DivisorExpr.eval_mod_eq_of_dvd narrowTuple34Vec EU hdU,
          crtLookup_mod_left hcop79_83 hr₁_lt]
      have hfeq : ((Finset.univ : Finset (Fin 34)).filter
          (fun i₀ => Nat.Coprime 6557 (crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀))) =
          (Finset.univ : Finset (Fin 34)).filter
            (fun i₀ => ¬ (83 ∣ r₂ + narrowTuple34Vec i₀)) := by
        ext i₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcop_iff83 r₂ hr₂_lt i₀
      rw [hu_mod, hfeq, (card_surviving_shifts_on_hit_and_free (by norm_num) narrowTuple34Vec
        hinj83 hr₂_lt).1 hr₂]
      norm_num
    have hf_eq : (∑ r₂ ∈ freeModSet narrowTuple34Vec 83,
        ((((Finset.univ : Finset (Fin 34)).filter
            (fun i₀ => Nat.Coprime 6557
              (crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀))).card : ℝ) /
          (34 * 6396 : ℝ)) *
          (2 * EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) *
              EU.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) -
            EU.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) ^ 2)) =
        ∑ r₂ ∈ freeModSet narrowTuple34Vec 83,
          (34 / (34 * 6396) : ℝ) *
            (2 * EF.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) *
                EU.eval narrowTuple34Vec r₁ -
              EU.eval narrowTuple34Vec r₁ ^ 2) := by
      refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
      have hr₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hu_mod : EU.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂) =
          EU.eval narrowTuple34Vec r₁ := by
        rw [← DivisorExpr.eval_mod_eq_of_dvd narrowTuple34Vec EU hdU,
          crtLookup_mod_left hcop79_83 hr₁_lt]
      have hfeq : ((Finset.univ : Finset (Fin 34)).filter
          (fun i₀ => Nat.Coprime 6557 (crtLookup hcop79_83 r₁ r₂ + narrowTuple34Vec i₀))) =
          (Finset.univ : Finset (Fin 34)).filter
            (fun i₀ => ¬ (83 ∣ r₂ + narrowTuple34Vec i₀)) := by
        ext i₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcop_iff83 r₂ hr₂_lt i₀
      rw [hu_mod, hfeq, (card_surviving_shifts_on_hit_and_free (by norm_num) narrowTuple34Vec
        hinj83 hr₂_lt).2 hr₂]
      norm_num
    rw [hh_eq, hf_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, hcards83.1, nsmul_eq_mul] at hh_sum
    rw [Finset.sum_add_distrib, Finset.sum_const, hcards83.2.1, nsmul_eq_mul] at hf_sum
    push_cast at hh_sum hf_sum
    have hbalance : (34 : ℝ) *
          (((33 / (34 * 6396) : ℝ) - (1981 / (5000 * 34 * 78) : ℝ)) *
            EU.eval narrowTuple34Vec r₁ ^ 2) +
        ((83 : ℝ) - 34) *
          (((34 / (34 * 6396) : ℝ) - (3019 / (5000 * 49 * 78) : ℝ)) *
            EU.eval narrowTuple34Vec r₁ ^ 2) = 0 := by
      ring
    linarith

/-- **Case B (Universal Single-Prime `q ≥ 89` Untitled Level-1 Bound)**:
Across *all* `EF, EU, EV : DivisorExpr 34` where `EF.combinedModulus ∣ q` for a prime `q ≥ 89`
coprime to `wheel73`, `EU.combinedModulus ∣ 79`, and `EV.combinedModulus ∣ 6557`, the untitled
Level-1 (`w = 0`) ratio is at most `1017 / 1000`. -/
theorem untitledOne_caseB_prime_ge_89_le {q : ℕ} (hq : Nat.Prime q) (hq89 : 89 ≤ q)
    (hcopWq : Nat.Coprime wheel73 q)
    (EF EU EV : DivisorExpr 34)
    (hpF : ∀ d ∈ EF.supp, ∀ i, 1 ≤ d i)
    (hpU : ∀ d ∈ EU.supp, ∀ i, 1 ≤ d i)
    (hpV : ∀ d ∈ EV.supp, ∀ i, 1 ≤ d i)
    (hdF : EF.combinedModulus ∣ q)
    (hdU : EU.combinedModulus ∣ 79)
    (hdV : EV.combinedModulus ∣ 6557) :
    (1 / 34 : ℝ) *
        (∑ i₀ : Fin 34, primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀ EF EU) ≤
      (1017 / 1000 : ℝ) *
        ((wheel73 : ℝ) *
          tiltedOrdinaryForm 1 0 wheel73 b0_wheel73 narrowTuple34Vec EF EU EV) := by
  have hp79 : Nat.Prime 79 := by decide
  have hp83 : Nat.Prime 83 := by decide
  have hcop79_83 : Nat.Coprime 79 83 := by decide
  have h6557 : 6557 = 79 * 83 := by norm_num
  have hcop79q : Nat.Coprime 79 q :=
    hp79.coprime_iff_not_dvd.mpr fun hd => by
      have := (hq.dvd_iff_eq (by norm_num)).mp hd; omega
  have hcop83q : Nat.Coprime 83 q :=
    hp83.coprime_iff_not_dvd.mpr fun hd => by
      have := (hq.dvd_iff_eq (by norm_num)).mp hd; omega
  have hcop6557q : Nat.Coprime 6557 q := h6557 ▸ hcop79q.mul_left hcop83q
  have hcopW79 : Nat.Coprime wheel73 79 := by
    rw [← wheel73_eq_prod]; exact coprime_list_prod_left primesUpTo73 79 (by decide)
  have hcopW6557 : Nat.Coprime wheel73 6557 := by
    rw [← wheel73_eq_prod]; exact coprime_list_prod_left primesUpTo73 6557 (by decide)
  have hcopW_79q : Nat.Coprime wheel73 (79 * q) := hcopW79.mul_right hcopWq
  have hcopW_6557q : Nat.Coprime wheel73 (6557 * q) := hcopW6557.mul_right hcopWq
  have hsq79q : Squarefree (79 * q) := squarefree_mul_of_prime_ne hp79 hq (by omega)
  have hφ79q : Nat.totient (79 * q) = 78 * (q - 1) := by
    rw [Nat.totient_mul hcop79q, Nat.totient_prime hp79, Nat.totient_prime hq]
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hq1_pos_r : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have : 1 ≤ q - 1 := by omega
    exact_mod_cast this
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) hq.one_le)
  let fbar : ℝ := (1 / (q : ℝ)) * ∑ rq ∈ Finset.range q, EF.eval narrowTuple34Vec rq
  have hsum_f : (∑ rq ∈ Finset.range q, EF.eval narrowTuple34Vec rq) = (q : ℝ) * fbar := by
    dsimp [fbar]; field_simp [hq_pos_r.ne']
  have hsum_dev0 : (∑ rq ∈ Finset.range q, (EF.eval narrowTuple34Vec rq - fbar)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_f, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  let Sdev : ℝ := ∑ rq ∈ Finset.range q, (EF.eval narrowTuple34Vec rq - fbar) ^ 2
  have hSdev_nn : 0 ≤ Sdev := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let rhit : Fin 34 → ℕ := fun i₀ => (q - (narrowTuple34Vec i₀) % q) % q
  have hinjq := shifts34_mod_distinct_of_prime_ge_79 hq (by omega)
  have hrhit_inj : Function.Injective rhit := by
    intro i₁ i₂ heq
    dsimp [rhit] at heq
    have h1 : (narrowTuple34Vec i₁) % q < q := Nat.mod_lt _ hq.pos
    have h2 : (narrowTuple34Vec i₂) % q < q := Nat.mod_lt _ hq.pos
    have hm : (narrowTuple34Vec i₁) % q = (narrowTuple34Vec i₂) % q := by
      rw [← neg_mod_involutive h1, heq, neg_mod_involutive h2]
    exact hinjq hm
  have hrhit_sum_le : (∑ i₀ : Fin 34, (EF.eval narrowTuple34Vec (rhit i₀) - fbar) ^ 2) ≤ Sdev := by
    rw [← Finset.sum_image (f := fun rq => (EF.eval narrowTuple34Vec rq - fbar) ^ 2)
      (fun i₁ _ i₂ _ h => hrhit_inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro rq hrq
    rcases Finset.mem_image.mp hrq with ⟨i₀, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)
  -- Ordinary side lower bound
  have hdF_ord : EF.combinedModulus ∣ 6557 * q := dvd_trans hdF (dvd_mul_left q 6557)
  have hdU_ord : EU.combinedModulus ∣ 6557 * q :=
    dvd_trans hdU (dvd_trans (by decide : 79 ∣ 6557) (dvd_mul_right 6557 q))
  have hdV_ord : EV.combinedModulus ∣ 6557 * q := dvd_trans hdV (dvd_mul_right 6557 q)
  rw [mul_tiltedOrdinaryForm_eq_mod_avg wheel73_pos (Nat.mul_pos (by norm_num) hq.pos) hcopW_6557q
    1 0 b0_wheel73 narrowTuple34Vec EF EU EV hpF hpU hpV hdF_ord hdU_ord hdV_ord,
    sum_range_mul_crt_eq (by norm_num) hq.pos hcop6557q]
  have hord_lb :
      (∑ r6 ∈ Finset.range 6557,
        (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) *
          tiltedTwoSquareCost 1 0 fbar (fbar - EU.eval narrowTuple34Vec (r6 % 79))
            (EV.eval narrowTuple34Vec r6)) +
        (1017 / 1000 : ℝ) * (1 / (2 * (q : ℝ))) * Sdev ≤
      (1017 / 1000 : ℝ) *
        ((1 / ((6557 * q : ℕ) : ℝ)) *
          ∑ r6 ∈ Finset.range 6557, ∑ rq ∈ Finset.range q,
            tiltedTwoSquareCost 1 0
              (EF.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq))
              (EF.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq) -
                EU.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq))
              (EV.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq))) := by
    have hinner : ∀ r6 ∈ Finset.range 6557,
        (q : ℝ) * tiltedTwoSquareCost 1 0 fbar (fbar - EU.eval narrowTuple34Vec (r6 % 79))
            (EV.eval narrowTuple34Vec r6) + (1 / 2 : ℝ) * Sdev ≤
        ∑ rq ∈ Finset.range q,
          tiltedTwoSquareCost 1 0
            (EF.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq))
            (EF.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq) -
              EU.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq))
            (EV.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq)) := by
      intro r6 hr6
      have hr6_lt := Finset.mem_range.mp hr6
      let u := EU.eval narrowTuple34Vec (r6 % 79)
      let v := EV.eval narrowTuple34Vec r6
      have hcongr : (∑ rq ∈ Finset.range q,
          tiltedTwoSquareCost 1 0
            (EF.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq))
            (EF.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq) -
              EU.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq))
            (EV.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq))) =
          ∑ rq ∈ Finset.range q,
            (tiltedTwoSquareCost 1 0 fbar (fbar - u) v +
              2 * ((1 - v) * (fbar - v * (fbar - u)) + v ^ 2 * fbar) *
                (EF.eval narrowTuple34Vec rq - fbar) +
              ((1 - v) ^ 2 + v ^ 2) * (EF.eval narrowTuple34Vec rq - fbar) ^ 2) := by
        refine Finset.sum_congr rfl fun rq hrq => ?_
        have hrq_lt := Finset.mem_range.mp hrq
        have hf_m : EF.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq) =
            EF.eval narrowTuple34Vec rq := by
          rw [← DivisorExpr.eval_mod_eq_of_dvd narrowTuple34Vec EF hdF,
            crtLookup_mod_right hcop6557q r6 hrq_lt]
        have hu_m : EU.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq) = u := by
          dsimp [u]
          rw [← DivisorExpr.eval_mod_eq_of_dvd narrowTuple34Vec EU hdU,
            ← Nat.mod_mod_of_dvd _ (by decide : 79 ∣ 6557),
            crtLookup_mod_left hcop6557q hr6_lt rq]
        have hv_m : EV.eval narrowTuple34Vec (crtLookup hcop6557q r6 rq) = v := by
          dsimp [v]
          rw [← DivisorExpr.eval_mod_eq_of_dvd narrowTuple34Vec EV hdV,
            crtLookup_mod_left hcop6557q hr6_lt rq]
        rw [hf_m, hu_m, hv_m]
        unfold tiltedTwoSquareCost; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, hsum_dev0, mul_zero,
        add_zero, ← Finset.mul_sum]
      have hv_half : (1 / 2 : ℝ) ≤ (1 - v) ^ 2 + v ^ 2 := by
        have : (1 - v) ^ 2 + v ^ 2 - 1 / 2 = 2 * (v - 1 / 2) ^ 2 := by ring
        linarith [sq_nonneg (v - 1 / 2)]
      have hdev_mul := mul_le_mul_of_nonneg_right hv_half hSdev_nn
      dsimp [Sdev] at hdev_mul ⊢
      linarith
    have hsum6 := Finset.sum_le_sum hinner
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum6
    have hscale := mul_le_mul_of_nonneg_left hsum6
      (show (0 : ℝ) ≤ (1017 / 1000 : ℝ) * (1 / ((6557 * q : ℕ) : ℝ)) by positivity)
    have hrew_l : (1017 / 1000 : ℝ) * (1 / ((6557 * q : ℕ) : ℝ)) *
        ((∑ x ∈ Finset.range 6557,
            (q : ℝ) * tiltedTwoSquareCost 1 0 fbar (fbar - EU.eval narrowTuple34Vec (x % 79))
              (EV.eval narrowTuple34Vec x)) +
          (6557 : ℝ) * (1 / 2 * Sdev)) =
        (∑ r6 ∈ Finset.range 6557,
          (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) *
            tiltedTwoSquareCost 1 0 fbar (fbar - EU.eval narrowTuple34Vec (r6 % 79))
              (EV.eval narrowTuple34Vec r6)) +
          (1017 / 1000 : ℝ) * (1 / (2 * (q : ℝ))) * Sdev := by
      rw [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun r6 _ => ?_
        push_cast; field_simp [hq_pos_r.ne']
      · push_cast; field_simp [hq_pos_r.ne']
    rw [← hrew_l]
    simpa [mul_assoc] using hscale
  -- Prime side upper bound on M_prime = 79 * q
  have hdF_pri : EF.combinedModulus ∣ 79 * q := dvd_trans hdF (dvd_mul_left q 79)
  have hdU_pri : EU.combinedModulus ∣ 79 * q := dvd_trans hdU (dvd_mul_right 79 q)
  have hpri_ub :
      (1 / 34 : ℝ) *
        (∑ i₀ : Fin 34, primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀ EF EU) ≤
      (∑ r6 ∈ Finset.range 6557,
        (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) *
          tiltedTwoSquareCost 1 0 fbar (fbar - EU.eval narrowTuple34Vec (r6 % 79))
            (EV.eval narrowTuple34Vec r6)) +
        (1017 / 1000 : ℝ) * (1 / (2 * (q : ℝ))) * Sdev := by
    have hi₀_bound : ∀ i₀ : Fin 34,
        primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀ EF EU ≤
          (∑ r₁ ∈ (Finset.range 79).filter (fun r₁ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀)),
            (1 / 78 : ℝ) *
              (2 * fbar * EU.eval narrowTuple34Vec r₁ -
                (499 / 500 : ℝ) * EU.eval narrowTuple34Vec r₁ ^ 2)) +
            (79 : ℝ) * (500 / (78 * ((q : ℝ) - 1) ^ 2)) *
              (EF.eval narrowTuple34Vec (rhit i₀) - fbar) ^ 2 := by
      intro i₀
      rw [primeErasedScoreForm_eq_unitMod_avg wheel73_pos (Nat.mul_pos (by norm_num) hq.pos)
        hsq79q hcopW_79q b0_wheel73 narrowTuple34Vec admissible_wheel73_narrowTuple34Vec i₀
        EF EU hpF hpU hdF_pri hdU_pri, hφ79q, Finset.sum_filter,
        sum_range_mul_crt_eq (by norm_num) hq.pos hcop79q]
      have hsplit_crt :
          (1 / ((78 * (q - 1) : ℕ) : ℝ)) *
            (∑ r₁ ∈ Finset.range 79, ∑ rq ∈ Finset.range q,
              if Nat.Coprime (79 * q) (crtLookup hcop79q r₁ rq + narrowTuple34Vec i₀) then
                2 * EF.eval narrowTuple34Vec (crtLookup hcop79q r₁ rq) *
                    EU.eval narrowTuple34Vec (crtLookup hcop79q r₁ rq) -
                  EU.eval narrowTuple34Vec (crtLookup hcop79q r₁ rq) ^ 2
              else 0) =
          ∑ r₁ ∈ (Finset.range 79).filter (fun r₁ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀)),
            (1 / 78 : ℝ) *
              (2 * (fbar - (EF.eval narrowTuple34Vec (rhit i₀) - fbar) / ((q : ℝ) - 1)) *
                  EU.eval narrowTuple34Vec r₁ -
                EU.eval narrowTuple34Vec r₁ ^ 2) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
        have hr₁_lt := Finset.mem_range.mp hr₁
        by_cases h79 : ¬ (79 ∣ r₁ + narrowTuple34Vec i₀)
        · rw [(ite_eq_left_of_eq_true _ _ (eq_true h79))]
          have hinner_q :
              (∑ rq ∈ Finset.range q,
                if Nat.Coprime (79 * q) (crtLookup hcop79q r₁ rq + narrowTuple34Vec i₀) then
                  2 * EF.eval narrowTuple34Vec (crtLookup hcop79q r₁ rq) *
                      EU.eval narrowTuple34Vec (crtLookup hcop79q r₁ rq) -
                    EU.eval narrowTuple34Vec (crtLookup hcop79q r₁ rq) ^ 2
                else 0) =
              ∑ rq ∈ (Finset.range q).erase (rhit i₀),
                (2 * EF.eval narrowTuple34Vec rq * EU.eval narrowTuple34Vec r₁ -
                  EU.eval narrowTuple34Vec r₁ ^ 2) := by
            rw [← Finset.sum_filter]
            have hset : (Finset.range q).filter
                (fun rq => Nat.Coprime (79 * q)
                  (crtLookup hcop79q r₁ rq + narrowTuple34Vec i₀)) =
                (Finset.range q).erase (rhit i₀) := by
              ext rq
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hrq_r, hcop⟩
                have hrq_lt := Finset.mem_range.mp hrq_r
                rw [Nat.coprime_mul_iff_left, hq.coprime_iff_not_dvd] at hcop
                refine ⟨fun heq => hcop.2 ?_, hrq_r⟩
                have hm := crtLookup_mod_right hcop79q r₁ hrq_lt
                have := Nat.div_add_mod (crtLookup hcop79q r₁ rq) q
                have hrew : crtLookup hcop79q r₁ rq + narrowTuple34Vec i₀ =
                    q * (crtLookup hcop79q r₁ rq / q) + (rq + narrowTuple34Vec i₀) := by omega
                rw [hrew]
                exact dvd_add (dvd_mul_right q _)
                  ((mod_dvd_add_iff_eq_neg_mod hq.pos hrq_lt).mpr heq)
              · rintro ⟨hne, hrq_r⟩
                have hrq_lt := Finset.mem_range.mp hrq_r
                refine ⟨hrq_r, ?_⟩
                rw [Nat.coprime_mul_iff_left, hp79.coprime_iff_not_dvd, hq.coprime_iff_not_dvd]
                refine ⟨fun hd79 => h79 ?_, fun hdq => hne ?_⟩
                · have hm := crtLookup_mod_left hcop79q hr₁_lt rq
                  have := Nat.div_add_mod (crtLookup hcop79q r₁ rq) 79
                  have hsplit : 79 * (crtLookup hcop79q r₁ rq / 79) +
                      (r₁ + narrowTuple34Vec i₀) =
                      crtLookup hcop79q r₁ rq + narrowTuple34Vec i₀ := by omega
                  exact (Nat.dvd_add_right (dvd_mul_right 79 _)).mp (hsplit ▸ hd79)
                · have hm := crtLookup_mod_right hcop79q r₁ hrq_lt
                  have := Nat.div_add_mod (crtLookup hcop79q r₁ rq) q
                  have hsplit : q * (crtLookup hcop79q r₁ rq / q) +
                      (rq + narrowTuple34Vec i₀) =
                      crtLookup hcop79q r₁ rq + narrowTuple34Vec i₀ := by omega
                  exact (mod_dvd_add_iff_eq_neg_mod hq.pos hrq_lt).mp
                    ((Nat.dvd_add_right (dvd_mul_right q _)).mp (hsplit ▸ hdq))
            rw [hset]
            refine Finset.sum_congr rfl fun rq hrq => ?_
            have hrq_lt := Finset.mem_range.mp (Finset.mem_of_mem_erase hrq)
            rw [← DivisorExpr.eval_mod_eq_of_dvd narrowTuple34Vec EF hdF (crtLookup hcop79q r₁ rq),
              crtLookup_mod_right hcop79q r₁ hrq_lt,
              ← DivisorExpr.eval_mod_eq_of_dvd narrowTuple34Vec EU hdU (crtLookup hcop79q r₁ rq),
              crtLookup_mod_left hcop79q hr₁_lt rq]
          rw [hinner_q]
          have hmem_rhit : rhit i₀ ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)
          have herase_f : (∑ rq ∈ (Finset.range q).erase (rhit i₀), EF.eval narrowTuple34Vec rq) =
              (q : ℝ) * fbar - EF.eval narrowTuple34Vec (rhit i₀) := by
            have := Finset.sum_erase_add (Finset.range q)
              (fun rq => EF.eval narrowTuple34Vec rq) hmem_rhit
            linarith [hsum_f]
          have herase_card : ((Finset.range q).erase (rhit i₀)).card = q - 1 := by
            rw [Finset.card_erase_of_mem hmem_rhit, Finset.card_range]
          have hexp_er : (∑ rq ∈ (Finset.range q).erase (rhit i₀),
              (2 * EF.eval narrowTuple34Vec rq * EU.eval narrowTuple34Vec r₁ -
                EU.eval narrowTuple34Vec r₁ ^ 2)) =
              2 * ((q : ℝ) * fbar - EF.eval narrowTuple34Vec (rhit i₀)) *
                  EU.eval narrowTuple34Vec r₁ -
                ((q - 1 : ℕ) : ℝ) * EU.eval narrowTuple34Vec r₁ ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, herase_card, nsmul_eq_mul]
            refine congrArg₂ (· - ·) ?_ rfl
            rw [← herase_f, Finset.mul_sum, Finset.sum_mul]
          rw [hexp_er]
          have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
          push_cast [hq1_cast]
          field_simp [hq1_ne]
          ring
        · rw [(ite_eq_right_of_eq_false _ _ (eq_false h79))]
          have h0_sum : (∑ rq ∈ Finset.range q,
              if Nat.Coprime (79 * q) (crtLookup hcop79q r₁ rq + narrowTuple34Vec i₀) then
                2 * EF.eval narrowTuple34Vec (crtLookup hcop79q r₁ rq) *
                    EU.eval narrowTuple34Vec (crtLookup hcop79q r₁ rq) -
                  EU.eval narrowTuple34Vec (crtLookup hcop79q r₁ rq) ^ 2
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun rq _ => ?_
            have hnc : ¬ Nat.Coprime (79 * q) (crtLookup hcop79q r₁ rq + narrowTuple34Vec i₀) := by
              intro hc
              rw [Nat.coprime_mul_iff_left, hp79.coprime_iff_not_dvd] at hc
              have hd79 : 79 ∣ r₁ + narrowTuple34Vec i₀ := by
                by_contra hnd
                exact h79 hnd
              have hm := crtLookup_mod_left hcop79q hr₁_lt rq
              have := Nat.div_add_mod (crtLookup hcop79q r₁ rq) 79
              have hrew : crtLookup hcop79q r₁ rq + narrowTuple34Vec i₀ =
                  79 * (crtLookup hcop79q r₁ rq / 79) + (r₁ + narrowTuple34Vec i₀) := by omega
              exact hc.1 (hrew ▸ dvd_add (dvd_mul_right 79 _) hd79)
            rw [(ite_eq_right_of_eq_false _ _ (eq_false hnc))]
          rw [h0_sum, mul_zero]
      rw [hsplit_crt]
      have hterm_le :
          (∑ r₁ ∈ (Finset.range 79).filter (fun r₁ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀)),
            (1 / 78 : ℝ) *
              (2 * (fbar - (EF.eval narrowTuple34Vec (rhit i₀) - fbar) / ((q : ℝ) - 1)) *
                  EU.eval narrowTuple34Vec r₁ -
                EU.eval narrowTuple34Vec r₁ ^ 2)) ≤
          (∑ r₁ ∈ (Finset.range 79).filter (fun r₁ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀)),
            ((1 / 78 : ℝ) *
                (2 * fbar * EU.eval narrowTuple34Vec r₁ -
                  (499 / 500 : ℝ) * EU.eval narrowTuple34Vec r₁ ^ 2) +
              (500 / (78 * ((q : ℝ) - 1) ^ 2)) *
                (EF.eval narrowTuple34Vec (rhit i₀) - fbar) ^ 2)) := by
        refine Finset.sum_le_sum fun r₁ _ => ?_
        let d := EF.eval narrowTuple34Vec (rhit i₀) - fbar
        let u := EU.eval narrowTuple34Vec r₁
        have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
        have hsq_nn : 0 ≤ (1 / (78 * 500) : ℝ) * (u + 500 * d / ((q : ℝ) - 1)) ^ 2 := by positivity
        have hid : ((1 / 78 : ℝ) * (2 * fbar * u - (499 / 500 : ℝ) * u ^ 2) +
              (500 / (78 * ((q : ℝ) - 1) ^ 2)) * d ^ 2) -
            (1 / 78 : ℝ) * (2 * (fbar - d / ((q : ℝ) - 1)) * u - u ^ 2) =
            (1 / (78 * 500) : ℝ) * (u + 500 * d / ((q : ℝ) - 1)) ^ 2 := by
          field_simp [hq1_ne]; ring
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hterm_le
      have hcard_le79 :
          ((((Finset.range 79).filter
            (fun r₁ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀))).card : ℕ) : ℝ) ≤ 79 := by
        have := Finset.card_le_card (Finset.filter_subset
          (fun r₁ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀)) (Finset.range 79))
        rw [Finset.card_range] at this
        exact_mod_cast this
      have hmul79 := mul_le_mul_of_nonneg_right hcard_le79
        (show 0 ≤ (500 / (78 * ((q : ℝ) - 1) ^ 2)) *
          (EF.eval narrowTuple34Vec (rhit i₀) - fbar) ^ 2 by positivity)
      linarith
    have hsum_i₀ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 34))) fun i₀ _ => hi₀_bound i₀)
      (by norm_num : (0 : ℝ) ≤ 1 / 34)
    rw [Finset.sum_add_distrib, mul_add] at hsum_i₀
    -- Bound Part 1 (mean fbar term) against first ordinary sum
    have hpart1 :
        (1 / 34 : ℝ) *
          (∑ i₀ : Fin 34,
            ∑ r₁ ∈ (Finset.range 79).filter (fun r₁ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀)),
              (1 / 78 : ℝ) *
                (2 * fbar * EU.eval narrowTuple34Vec r₁ -
                  (499 / 500 : ℝ) * EU.eval narrowTuple34Vec r₁ ^ 2)) ≤
        ∑ r6 ∈ Finset.range 6557,
          (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) *
            tiltedTwoSquareCost 1 0 fbar (fbar - EU.eval narrowTuple34Vec (r6 % 79))
              (EV.eval narrowTuple34Vec r6) := by
      have hswap1 :
          (1 / 34 : ℝ) *
            (∑ i₀ : Fin 34,
              ∑ r₁ ∈ (Finset.range 79).filter (fun r₁ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀)),
                (1 / 78 : ℝ) *
                  (2 * fbar * EU.eval narrowTuple34Vec r₁ -
                    (499 / 500 : ℝ) * EU.eval narrowTuple34Vec r₁ ^ 2)) =
          ∑ r₁ ∈ Finset.range 79, ∑ _r₂ ∈ Finset.range 83,
            (1 / 83 : ℝ) *
              ((((Finset.univ : Finset (Fin 34)).filter
                  (fun i₀ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀))).card : ℝ) / 34) *
              ((1 / 78 : ℝ) *
                (2 * fbar * EU.eval narrowTuple34Vec r₁ -
                  (499 / 500 : ℝ) * EU.eval narrowTuple34Vec r₁ ^ 2)) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul]
        ring
      rw [hswap1, h6557, sum_range_mul_crt_eq (by norm_num) (by norm_num) hcop79_83]
      refine Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ _ => ?_
      have hr₁_lt := Finset.mem_range.mp hr₁
      rw [crtLookup_mod_left hcop79_83 hr₁_lt r₂]
      let u := EU.eval narrowTuple34Vec r₁
      let v := EV.eval narrowTuple34Vec (crtLookup hcop79_83 r₁ r₂)
      let c := ((Finset.univ : Finset (Fin 34)).filter
        (fun i₀ => ¬ (79 ∣ r₁ + narrowTuple34Vec i₀))).card
      have hc_le : (c : ℝ) / 34 ≤ 1 := by
        have : c ≤ 34 := (Finset.card_le_card (Finset.filter_subset _ _)).trans
          (by rw [Finset.card_univ, Fintype.card_fin])
        have : (c : ℝ) ≤ 34 := by exact_mod_cast this
        linarith
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) / 34 := div_nonneg (Nat.cast_nonneg c) (by norm_num)
      have hcost_nn := tiltedTwoSquareCost_nonneg 1 0 fbar (fbar - u) v
      have hm := caseB_mean_le fbar u v
      by_cases hs : (1 / 78 : ℝ) * (2 * fbar * u - (499 / 500 : ℝ) * u ^ 2) ≤ 0
      · have hneg : (1 / 83 : ℝ) * ((c : ℝ) / 34) *
            ((1 / 78 : ℝ) * (2 * fbar * u - (499 / 500 : ℝ) * u ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hc_nn) hs
        have hpos_r : 0 ≤ (1017 / 1000 : ℝ) * (1 / 6557 : ℝ) *
            tiltedTwoSquareCost 1 0 fbar (fbar - u) v :=
          mul_nonneg (by norm_num) hcost_nn
        linarith
      · have hpos_l : 0 < (1 / 78 : ℝ) * (2 * fbar * u - (499 / 500 : ℝ) * u ^ 2) :=
          lt_of_not_ge hs
        have hstep1 : ((c : ℝ) / 34) *
            ((1 / 78 : ℝ) * (2 * fbar * u - (499 / 500 : ℝ) * u ^ 2)) ≤
            1 * ((1 / 78 : ℝ) * (2 * fbar * u - (499 / 500 : ℝ) * u ^ 2)) :=
          mul_le_mul_of_nonneg_right hc_le hpos_l.le
        linarith
    -- Bound Part 2 (variance Sdev term)
    have hpart2 :
        (1 / 34 : ℝ) *
          (∑ i₀ : Fin 34,
            (79 : ℝ) * (500 / (78 * ((q : ℝ) - 1) ^ 2)) *
              (EF.eval narrowTuple34Vec (rhit i₀) - fbar) ^ 2) ≤
        (1017 / 1000 : ℝ) * (1 / (2 * (q : ℝ))) * Sdev := by
      rw [← Finset.mul_sum, ← mul_assoc]
      have hq89_r : (89 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq89
      have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have h1 := mul_le_mul_of_nonneg_left hrhit_sum_le
        (show 0 ≤ (1 / 34 : ℝ) * ((79 : ℝ) * (500 / (78 * ((q : ℝ) - 1) ^ 2))) by positivity)
      have hcoef : (1 / 34 : ℝ) * ((79 : ℝ) * (500 / (78 * ((q : ℝ) - 1) ^ 2))) ≤
          (1017 / 1000 : ℝ) * (1 / (2 * (q : ℝ))) := by
        rw [show (1 / 34 : ℝ) * ((79 : ℝ) * (500 / (78 * ((q : ℝ) - 1) ^ 2))) =
            (9875 / 663 : ℝ) / (((q : ℝ) - 1) ^ 2) by field_simp; ring,
          show (1017 / 1000 : ℝ) * (1 / (2 * (q : ℝ))) =
            (1017 / 2000 : ℝ) / (q : ℝ) by field_simp; ring,
          div_le_div_iff₀ (by positivity) hq_pos_r]
        have hpoly : (1017 / 2000 : ℝ) * ((q : ℝ) - 1) ^ 2 - (9875 / 663 : ℝ) * (q : ℝ) =
            (1017 / 2000 : ℝ) * ((q : ℝ) - 89) ^ 2 +
              (6182606 / 82875 : ℝ) * ((q : ℝ) - 89) +
              (216487789 / 82875 : ℝ) := by ring
        have hge0 : (0 : ℝ) ≤ (q : ℝ) - 89 := by linarith
        nlinarith [sq_nonneg ((q : ℝ) - 89)]
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hSdev_nn)
    linarith
  exact hpri_ub.trans hord_lb

/-! ### Part 3: Master Universal Theorem & `{79, 83}` Tilted Witness Dominance -/

/-- **Master Universal Bound Over ALL Admissible Untitled `DivisorExpr 34` (Including `p = 79`)**:
For **every** `EF, EU, EV : DivisorExpr 34` with positive divisors, `Squarefree EF.combinedModulus`,
`Nat.Coprime wheel73` on `EF, EU, EV`, `EU.combinedModulus ≤ 79`, `EV.combinedModulus ≤ 83`, and
`EF.combinedModulus ≤ 6557` (`= 79 * 83`), the untitled Level-1 (`w = 0`) ratio satisfies
`(1 / 34) * ∑ i₀, primeErasedScoreForm ≤ (1017 / 1000) * wheel73 * tiltedOrdinaryForm 1 0`. -/
theorem all_untitledOne_divisorExpr34_le_1017_div_1000
    (EF EU EV : DivisorExpr 34)
    (hpF : ∀ d ∈ EF.supp, ∀ i, 1 ≤ d i)
    (hpU : ∀ d ∈ EU.supp, ∀ i, 1 ≤ d i)
    (hpV : ∀ d ∈ EV.supp, ∀ i, 1 ≤ d i)
    (hsqF : Squarefree EF.combinedModulus)
    (hcopF : Nat.Coprime wheel73 EF.combinedModulus)
    (hcopU : Nat.Coprime wheel73 EU.combinedModulus)
    (hcopV : Nat.Coprime wheel73 EV.combinedModulus)
    (hLF : EF.combinedModulus ≤ 6557)
    (hLU : EU.combinedModulus ≤ 79)
    (hLV : EV.combinedModulus ≤ 83) :
    (1 / 34 : ℝ) *
        (∑ i₀ : Fin 34, primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀ EF EU) ≤
      (1017 / 1000 : ℝ) *
        ((wheel73 : ℝ) *
          tiltedOrdinaryForm 1 0 wheel73 b0_wheel73 narrowTuple34Vec EF EU EV) := by
  have hdU : EU.combinedModulus ∣ 79 :=
    dvd_79_of_coprime_wheel73_le_79 (DivisorExpr.combinedModulus_pos hpU) hLU hcopU
  have hdV : EV.combinedModulus ∣ 6557 :=
    dvd_6557_of_coprime_wheel73_le_83 (DivisorExpr.combinedModulus_pos hpV) hLV hcopV
  rcases dvd_6557_or_prime_ge_89_of_squarefree_coprime_wheel73_le_6557
    (DivisorExpr.combinedModulus_pos hpF) hLF hsqF hcopF with hdF6557 | ⟨hq, hq89⟩
  · exact untitledOne_caseA_6557_le EF EU EV hpF hpU hpV hdF6557 hdU hdV
  · exact untitledOne_caseB_prime_ge_89_le hq hq89 hcopF EF EU EV
      hpF hpU hpV (dvd_refl _) hdU hdV

/-- Polymorphic 2-band tilted outer weight `F = (11/20)(1 - S_{p₁}) + (9/20)(1 - S_{p₁})(1 - S_{p₂})`. -/
noncomputable def polyTiltedOuter (k p₁ p₂ : ℕ) : DivisorExpr k :=
  let EA := DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (bandDivisorExpr k p₁)
  let EB := DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (bandDivisorExpr k p₂)
  DivisorExpr.linComb (11 / 20) (9 / 20) EA (DivisorExpr.mul EA EB)

/-- Polymorphic inner weight `U = 1 - S_{p₁}`. -/
def polyTiltedInner (k p₁ : ℕ) : DivisorExpr k :=
  DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (bandDivisorExpr k p₁)

/-- Polymorphic short probe `V = (-27/20) S_{p₂}`. -/
noncomputable def polyTiltedProbe (k p₂ : ℕ) : DivisorExpr k :=
  DivisorExpr.linComb 0 (-27 / 20) (DivisorExpr.const 0) (bandDivisorExpr k p₂)

lemma polyTiltedInner_mod_and_pos {k p₁ : ℕ} (hp₁ : 1 ≤ p₁) :
    (polyTiltedInner k p₁).combinedModulus ∣ p₁ ∧
    (∀ d ∈ (polyTiltedInner k p₁).supp, ∀ i, 1 ≤ d i) := by
  unfold polyTiltedInner
  refine ⟨dvd_trans (DivisorExpr.combinedModulus_linComb_dvd 1 (-1) _ _) (Nat.lcm_dvd ?_ ?_),
    linCombSupport_pos (DivisorExpr.wellFormed_const 1 1).1 (pos_bandDivisorExpr hp₁)⟩
  · rw [DivisorExpr.combinedModulus_const]; exact one_dvd p₁
  · exact combinedModulus_bandDivisorExpr_dvd

lemma polyTiltedProbe_mod_and_pos {k p₂ : ℕ} (hp₂ : 1 ≤ p₂) :
    (polyTiltedProbe k p₂).combinedModulus ∣ p₂ ∧
    (∀ d ∈ (polyTiltedProbe k p₂).supp, ∀ i, 1 ≤ d i) := by
  unfold polyTiltedProbe
  refine ⟨dvd_trans (DivisorExpr.combinedModulus_linComb_dvd 0 (-27 / 20) _ _) (Nat.lcm_dvd ?_ ?_),
    linCombSupport_pos (DivisorExpr.wellFormed_const 1 0).1 (pos_bandDivisorExpr hp₂)⟩
  · rw [DivisorExpr.combinedModulus_const]; exact one_dvd p₂
  · exact combinedModulus_bandDivisorExpr_dvd

lemma polyTiltedOuter_mod_and_pos {k p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) :
    (polyTiltedOuter k p₁ p₂).combinedModulus ∣ p₁ * p₂ ∧
    (∀ d ∈ (polyTiltedOuter k p₁ p₂).supp, ∀ i, 1 ≤ d i) := by
  have h1 := polyTiltedInner_mod_and_pos (k := k) hp₁
  have h2 := polyTiltedInner_mod_and_pos (k := k) hp₂
  unfold polyTiltedOuter polyTiltedInner at *
  refine ⟨dvd_trans (DivisorExpr.combinedModulus_linComb_dvd (11 / 20) (9 / 20) _ _)
    (Nat.lcm_dvd (dvd_trans h1.1 (dvd_mul_right p₁ p₂))
      (dvd_trans (DivisorExpr.combinedModulus_mul_dvd _ _) (Nat.mul_dvd_mul h1.1 h2.1))),
    linCombSupport_pos h1.2 (lcmMulSupport_pos h1.2 h2.2)⟩

lemma polyTilted_eval_eq {k p₁ p₂ : ℕ} (h : Fin k → ℕ) (n : ℕ) :
    (polyTiltedOuter k p₁ p₂).eval h n =
      (11 / 20 : ℝ) * (1 - (bandDivisorExpr k p₁).eval h n) +
        (9 / 20 : ℝ) * ((1 - (bandDivisorExpr k p₁).eval h n) *
          (1 - (bandDivisorExpr k p₂).eval h n)) ∧
    (polyTiltedInner k p₁).eval h n = 1 - (bandDivisorExpr k p₁).eval h n ∧
    (polyTiltedProbe k p₂).eval h n = (-27 / 20 : ℝ) * (bandDivisorExpr k p₂).eval h n := by
  unfold polyTiltedOuter polyTiltedInner polyTiltedProbe
  simp only [DivisorExpr.eval_linComb, DivisorExpr.eval_mul, DivisorExpr.eval_const]
  refine ⟨by ring, by ring, by ring⟩

/-- Polymorphic evaluation of `(polyTiltedOuter k 79 83, polyTiltedInner k 79, polyTiltedProbe k 83)`
for any tuple `h : Fin k → ℕ` (`1 ≤ k`, `k ≤ 79`) whose shifts are distinct mod `79` and mod `83`
(avoiding concrete `Fin 34` `DecidableEq` unification in `whnf`). -/
theorem polyTilted79_83_forms_eq
    {k W : ℕ} (hk1 : 1 ≤ k) (hk79 : k ≤ 79) (hW : 1 ≤ W) (hcopW : Nat.Coprime W 6557)
    (b₀ : ℕ) (h : Fin k → ℕ) (hadm : ∀ i : Fin k, Nat.Coprime W (b₀ + h i))
    (hinj79 : Function.Injective (fun i : Fin k => (h i) % 79))
    (hinj83 : Function.Injective (fun i : Fin k => (h i) % 83)) :
    (W : ℝ) *
      tiltedOrdinaryForm (3 / 5) (-4 / 5) W b₀ h
        (polyTiltedOuter k 79 83) (polyTiltedInner k 79) (polyTiltedProbe k 83) =
      (1 / 6557 : ℝ) *
        ((((79 - k : ℕ) : ℝ) *
          ((k : ℝ) * tiltedTwoSquareCost (3 / 5) (-4 / 5) (11 / 20) (11 / 20 - 1) (-27 / 20) +
            ((83 - k : ℕ) : ℝ) * tiltedTwoSquareCost (3 / 5) (-4 / 5) 1 0 0))) ∧
    (∑ i₀ : Fin k, primeErasedScoreForm W b₀ h i₀
        (polyTiltedOuter k 79 83) (polyTiltedInner k 79)) =
      (1 / 6396 : ℝ) *
        (((79 - k : ℕ) : ℝ) *
          ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (2 * (11 / 20) * 1 - 1 ^ 2)) +
            ((83 - k : ℕ) : ℝ) * ((k : ℝ) * (2 * 1 * 1 - 1 ^ 2)))) := by
  have hp79 : Nat.Prime 79 := by decide
  have hp83 : Nat.Prime 83 := by decide
  have hcop79_83 : Nat.Coprime 79 83 := by decide
  have h6557 : 6557 = 79 * 83 := by norm_num
  have hsq6557 : Squarefree 6557 := h6557 ▸ squarefree_mul_of_prime_ne hp79 hp83 (by norm_num)
  have hφ6557 : Nat.totient 6557 = 6396 := by
    rw [h6557, Nat.totient_mul hcop79_83, Nat.totient_prime hp79, Nat.totient_prime hp83]
  rcases polyTiltedOuter_mod_and_pos (k := k) (by norm_num : 1 ≤ 79) (by norm_num : 1 ≤ 83)
    with ⟨hdF_raw, hpF⟩
  have hdF : (polyTiltedOuter k 79 83).combinedModulus ∣ 6557 := h6557 ▸ hdF_raw
  rcases polyTiltedInner_mod_and_pos (k := k) (by norm_num : 1 ≤ 79) with ⟨hdU, hpU⟩
  rcases polyTiltedProbe_mod_and_pos (k := k) (by norm_num : 1 ≤ 83) with ⟨hdV83, hpV⟩
  have hdU6557 : (polyTiltedInner k 79).combinedModulus ∣ 6557 := dvd_trans hdU (by decide)
  have hdV6557 : (polyTiltedProbe k 83).combinedModulus ∣ 6557 := dvd_trans hdV83 (by decide)
  have hc79 := card_hitModSet_and_freeModSet (by norm_num : 1 ≤ 79) h hinj79
  have hc83 := card_hitModSet_and_freeModSet (by norm_num : 1 ≤ 83) h hinj83
  have _ := hk1; have _ := hk79
  have hval : ∀ r₁ < 79, ∀ r₂ < 83,
      let r := crtLookup hcop79_83 r₁ r₂
      (r₁ ∈ hitModSet h 79 →
        (polyTiltedOuter k 79 83).eval h r = 0 ∧
        (polyTiltedInner k 79).eval h r = 0) ∧
      (r₁ ∈ freeModSet h 79 → r₂ ∈ hitModSet h 83 →
        (polyTiltedOuter k 79 83).eval h r = 11 / 20 ∧
        (polyTiltedInner k 79).eval h r = 1 ∧
        (polyTiltedProbe k 83).eval h r = -27 / 20) ∧
      (r₁ ∈ freeModSet h 79 → r₂ ∈ freeModSet h 83 →
        (polyTiltedOuter k 79 83).eval h r = 1 ∧
        (polyTiltedInner k 79).eval h r = 1 ∧
        (polyTiltedProbe k 83).eval h r = 0) := by
    intro r₁ hr₁ r₂ hr₂
    dsimp
    have hb79 := bandDivisorExpr_eval_on_hit_and_free (by norm_num : 1 < 79) h
      hinj79 (crtLookup hcop79_83 r₁ r₂)
    have hb83 := bandDivisorExpr_eval_on_hit_and_free (by norm_num : 1 < 83) h
      hinj83 (crtLookup hcop79_83 r₁ r₂)
    rw [crtLookup_mod_left hcop79_83 hr₁ r₂] at hb79
    rw [crtLookup_mod_right hcop79_83 r₁ hr₂] at hb83
    rcases polyTilted_eval_eq (k := k) (p₁ := 79) (p₂ := 83) h
      (crtLookup hcop79_83 r₁ r₂) with ⟨eF, eU, eV⟩
    rw [eF, eU, eV]
    refine ⟨fun hh1 => ⟨by rw [hb79.1 hh1]; ring, by rw [hb79.1 hh1]; ring⟩,
      fun hf1 hh2 => ⟨by rw [hb79.2 hf1, hb83.1 hh2]; norm_num, by rw [hb79.2 hf1]; norm_num,
        by rw [hb83.1 hh2]; norm_num⟩,
      fun hf1 hf2 => ⟨by rw [hb79.2 hf1, hb83.2 hf2]; norm_num, by rw [hb79.2 hf1]; norm_num,
        by rw [hb83.2 hf2]; norm_num⟩⟩
  refine ⟨?_, ?_⟩
  · rw [mul_tiltedOrdinaryForm_eq_mod_avg hW (by norm_num : 1 ≤ 6557) hcopW
      (3 / 5) (-4 / 5) b₀ h _ _ _ hpF hpU hpV hdF hdU6557 hdV6557,
      h6557, sum_range_mul_crt_eq (by norm_num) (by norm_num) hcop79_83,
      sum_range_split_hit_free h]
    have hh1_0 : (∑ r₁ ∈ hitModSet h 79, ∑ r₂ ∈ Finset.range 83,
        tiltedTwoSquareCost (3 / 5) (-4 / 5)
          ((polyTiltedOuter k 79 83).eval h (crtLookup hcop79_83 r₁ r₂))
          ((polyTiltedOuter k 79 83).eval h (crtLookup hcop79_83 r₁ r₂) -
            (polyTiltedInner k 79).eval h (crtLookup hcop79_83 r₁ r₂))
          ((polyTiltedProbe k 83).eval h (crtLookup hcop79_83 r₁ r₂))) = 0 := by
      refine Finset.sum_eq_zero fun r₁ hr₁ => Finset.sum_eq_zero fun r₂ hr₂ => ?_
      have hv := (hval r₁ (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
        r₂ (Finset.mem_range.mp hr₂)).1 hr₁
      rw [hv.1, hv.2]; unfold tiltedTwoSquareCost; ring
    have hf1_val : (∑ r₁ ∈ freeModSet h 79, ∑ r₂ ∈ Finset.range 83,
        tiltedTwoSquareCost (3 / 5) (-4 / 5)
          ((polyTiltedOuter k 79 83).eval h (crtLookup hcop79_83 r₁ r₂))
          ((polyTiltedOuter k 79 83).eval h (crtLookup hcop79_83 r₁ r₂) -
            (polyTiltedInner k 79).eval h (crtLookup hcop79_83 r₁ r₂))
          ((polyTiltedProbe k 83).eval h (crtLookup hcop79_83 r₁ r₂))) =
        ((79 - k : ℕ) : ℝ) *
          ((k : ℝ) * tiltedTwoSquareCost (3 / 5) (-4 / 5) (11 / 20) (11 / 20 - 1) (-27 / 20) +
            ((83 - k : ℕ) : ℝ) * tiltedTwoSquareCost (3 / 5) (-4 / 5) 1 0 0) := by
      calc
        _ = ∑ _r₁ ∈ freeModSet h 79,
              ((k : ℝ) * tiltedTwoSquareCost (3 / 5) (-4 / 5) (11 / 20) (11 / 20 - 1) (-27 / 20) +
                ((83 - k : ℕ) : ℝ) * tiltedTwoSquareCost (3 / 5) (-4 / 5) 1 0 0) := by
              refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
              have hr₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
              rw [sum_range_split_hit_free h]
              refine congrArg₂ (· + ·) ?_ ?_
              · calc
                  _ = ∑ _r₂ ∈ hitModSet h 83,
                        tiltedTwoSquareCost (3 / 5) (-4 / 5) (11 / 20) (11 / 20 - 1) (-27 / 20) := by
                        refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
                        have hv := (hval r₁ hr₁_lt r₂
                          (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)).2.1 hr₁ hr₂
                        rw [hv.1, hv.2.1, hv.2.2]
                  _ = _ := by rw [Finset.sum_const, hc83.1, nsmul_eq_mul]
              · calc
                  _ = ∑ _r₂ ∈ freeModSet h 83,
                        tiltedTwoSquareCost (3 / 5) (-4 / 5) 1 0 0 := by
                        refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
                        have hv := (hval r₁ hr₁_lt r₂
                          (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)).2.2 hr₁ hr₂
                        rw [hv.1, hv.2.1, hv.2.2]; norm_num
                  _ = _ := by rw [Finset.sum_const, hc83.2.1, nsmul_eq_mul]
        _ = _ := by rw [Finset.sum_const, hc79.2.1, nsmul_eq_mul]
    rw [hh1_0, zero_add, hf1_val]
    push_cast; ring
  · have hi : ∀ i₀ : Fin k, primeErasedScoreForm W b₀ h i₀
        (polyTiltedOuter k 79 83) (polyTiltedInner k 79) =
        ∑ r ∈ Finset.range 6557,
          if Nat.Coprime 6557 (r + h i₀) then
            (1 / 6396 : ℝ) *
              (2 * (polyTiltedOuter k 79 83).eval h r *
                  (polyTiltedInner k 79).eval h r -
                (polyTiltedInner k 79).eval h r ^ 2)
          else 0 := fun i₀ => by
      rw [primeErasedScoreForm_eq_unitMod_avg hW (by norm_num : 1 ≤ 6557) hsq6557
        hcopW b₀ h hadm i₀ _ _ hpF hpU hdF hdU6557, hφ6557, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hc : Nat.Coprime 6557 (r + h i₀)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true hc)), (ite_eq_left_of_eq_true _ _ (eq_true hc))]
        norm_num
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false hc)),
          (ite_eq_right_of_eq_false _ _ (eq_false hc)), mul_zero]
    simp_rw [hi]
    rw [Finset.sum_comm]
    have hsw : (∑ r ∈ Finset.range 6557, ∑ i₀ : Fin k,
        if Nat.Coprime 6557 (r + h i₀) then
          (1 / 6396 : ℝ) *
            (2 * (polyTiltedOuter k 79 83).eval h r *
                (polyTiltedInner k 79).eval h r -
              (polyTiltedInner k 79).eval h r ^ 2)
        else 0) =
        (1 / 6396 : ℝ) *
          ∑ r ∈ Finset.range (79 * 83),
            ((((Finset.univ : Finset (Fin k)).filter
                (fun i₀ => Nat.Coprime 6557 (r + h i₀))).card : ℝ) *
              (2 * (polyTiltedOuter k 79 83).eval h r *
                  (polyTiltedInner k 79).eval h r -
                (polyTiltedInner k 79).eval h r ^ 2)) := by
      rw [← h6557, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsw, sum_range_mul_crt_eq (by norm_num) (by norm_num) hcop79_83,
      sum_range_split_hit_free h]
    refine congrArg ((1 / 6396 : ℝ) * ·) ?_
    have hh1_0 : (∑ r₁ ∈ hitModSet h 79, ∑ r₂ ∈ Finset.range 83,
        ((((Finset.univ : Finset (Fin k)).filter
            (fun i₀ => Nat.Coprime 6557 (crtLookup hcop79_83 r₁ r₂ + h i₀))).card : ℝ) *
          (2 * (polyTiltedOuter k 79 83).eval h (crtLookup hcop79_83 r₁ r₂) *
              (polyTiltedInner k 79).eval h (crtLookup hcop79_83 r₁ r₂) -
            (polyTiltedInner k 79).eval h (crtLookup hcop79_83 r₁ r₂) ^ 2))) = 0 := by
      refine Finset.sum_eq_zero fun r₁ hr₁ => Finset.sum_eq_zero fun r₂ hr₂ => ?_
      have hv := (hval r₁ (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
        r₂ (Finset.mem_range.mp hr₂)).1 hr₁
      rw [hv.1, hv.2]; ring
    have hf1_val : (∑ r₁ ∈ freeModSet h 79, ∑ r₂ ∈ Finset.range 83,
        ((((Finset.univ : Finset (Fin k)).filter
            (fun i₀ => Nat.Coprime 6557 (crtLookup hcop79_83 r₁ r₂ + h i₀))).card : ℝ) *
          (2 * (polyTiltedOuter k 79 83).eval h (crtLookup hcop79_83 r₁ r₂) *
              (polyTiltedInner k 79).eval h (crtLookup hcop79_83 r₁ r₂) -
            (polyTiltedInner k 79).eval h (crtLookup hcop79_83 r₁ r₂) ^ 2))) =
        ((79 - k : ℕ) : ℝ) *
          ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (2 * (11 / 20) * 1 - 1 ^ 2)) +
            ((83 - k : ℕ) : ℝ) * ((k : ℝ) * (2 * 1 * 1 - 1 ^ 2))) := by
      calc
        _ = ∑ _r₁ ∈ freeModSet h 79,
              ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (2 * (11 / 20) * 1 - 1 ^ 2)) +
                ((83 - k : ℕ) : ℝ) * ((k : ℝ) * (2 * 1 * 1 - 1 ^ 2))) := by
              refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
              have hr₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
              have hr₁_none := (Finset.mem_filter.mp hr₁).2
              have hc83_iff : ∀ r₂ < 83, ∀ i₀ : Fin k,
                  Nat.Coprime 6557 (crtLookup hcop79_83 r₁ r₂ + h i₀) ↔
                    ¬ (83 ∣ r₂ + h i₀) := by
                intro r₂ hr₂_lt i₀
                rw [h6557, Nat.coprime_mul_iff_left, hp79.coprime_iff_not_dvd,
                  hp83.coprime_iff_not_dvd]
                have h79_ok : ¬ (79 ∣ crtLookup hcop79_83 r₁ r₂ + h i₀) := by
                  intro hd
                  have hm := crtLookup_mod_left hcop79_83 hr₁_lt r₂
                  have := Nat.div_add_mod (crtLookup hcop79_83 r₁ r₂) 79
                  have hsp : 79 * (crtLookup hcop79_83 r₁ r₂ / 79) + (r₁ + h i₀) =
                      crtLookup hcop79_83 r₁ r₂ + h i₀ := by omega
                  exact hr₁_none ⟨i₀, (Nat.dvd_add_right (dvd_mul_right 79 _)).mp (hsp ▸ hd)⟩
                have h83_i : (83 ∣ crtLookup hcop79_83 r₁ r₂ + h i₀) ↔ (83 ∣ r₂ + h i₀) := by
                  have hm := crtLookup_mod_right hcop79_83 r₁ hr₂_lt
                  have := Nat.div_add_mod (crtLookup hcop79_83 r₁ r₂) 83
                  have hsp : crtLookup hcop79_83 r₁ r₂ + h i₀ =
                      83 * (crtLookup hcop79_83 r₁ r₂ / 83) + (r₂ + h i₀) := by omega
                  rw [hsp]
                  exact ⟨fun h_d => (Nat.dvd_add_right (dvd_mul_right 83 _)).mp h_d,
                    fun h_d => dvd_add (dvd_mul_right 83 _) h_d⟩
                rw [h83_i]; exact ⟨fun h_c => h_c.2, fun h_c => ⟨h79_ok, h_c⟩⟩
              rw [sum_range_split_hit_free h]
              refine congrArg₂ (· + ·) ?_ ?_
              · calc
                  _ = ∑ _r₂ ∈ hitModSet h 83,
                        (((k - 1 : ℕ) : ℝ) * (2 * (11 / 20) * 1 - 1 ^ 2)) := by
                        refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
                        have hr₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
                        have hv := (hval r₁ hr₁_lt r₂ hr₂_lt).2.1 hr₁ hr₂
                        have hfeq : ((Finset.univ : Finset (Fin k)).filter
                            (fun i₀ => Nat.Coprime 6557 (crtLookup hcop79_83 r₁ r₂ + h i₀))) =
                            (Finset.univ : Finset (Fin k)).filter
                              (fun i₀ => ¬ (83 ∣ r₂ + h i₀)) := by
                          ext i₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                          exact hc83_iff r₂ hr₂_lt i₀
                        rw [hv.1, hv.2.1, hfeq, (card_surviving_shifts_on_hit_and_free
                          (by norm_num) h hinj83 hr₂_lt).1 hr₂]
                  _ = _ := by rw [Finset.sum_const, hc83.1, nsmul_eq_mul]
              · calc
                  _ = ∑ _r₂ ∈ freeModSet h 83,
                        ((k : ℝ) * (2 * 1 * 1 - 1 ^ 2)) := by
                        refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
                        have hr₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
                        have hv := (hval r₁ hr₁_lt r₂ hr₂_lt).2.2 hr₁ hr₂
                        have hfeq : ((Finset.univ : Finset (Fin k)).filter
                            (fun i₀ => Nat.Coprime 6557 (crtLookup hcop79_83 r₁ r₂ + h i₀))) =
                            (Finset.univ : Finset (Fin k)).filter
                              (fun i₀ => ¬ (83 ∣ r₂ + h i₀)) := by
                          ext i₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                          exact hc83_iff r₂ hr₂_lt i₀
                        rw [hv.1, hv.2.1, hfeq, (card_surviving_shifts_on_hit_and_free
                          (by norm_num) h hinj83 hr₂_lt).2 hr₂]
                  _ = _ := by rw [Finset.sum_const, hc83.2.1, nsmul_eq_mul]
        _ = _ := by rw [Finset.sum_const, hc79.2.1, nsmul_eq_mul]
    rw [hh1_0, zero_add, hf1_val]

/-- `{79, 83}` tilted outer weight `F` at `k = 34` (`combinedModulus ∣ 6557`). -/
noncomputable def tiltedWitness79_83Outer : DivisorExpr 34 :=
  polyTiltedOuter 34 79 83

/-- `{79, 83}` inner weight `U = 1 - S_79` at `k = 34` (`combinedModulus ∣ 79`). -/
def tiltedWitness79Inner : DivisorExpr 34 :=
  polyTiltedInner 34 79

/-- `{79, 83}` short probe `V = (-27/20) S_83` at `k = 34` (`combinedModulus ∣ 83`). -/
noncomputable def tiltedWitness83Probe : DivisorExpr 34 :=
  polyTiltedProbe 34 83

/-- **Full Admissible Combined-Modulus Certification & Strict Tilted Dominance at `k = 34`**:
`tiltedWitness79_83Outer`, `tiltedWitness79Inner`, `tiltedWitness83Probe` satisfy all combined-modulus
and squarefreeness budgets (`≤ 6557`, `≤ 79`, `≤ 83`, coprime to `wheel73`), and at Pythagorean tilt
`(u, w) = (3 / 5, -4 / 5)` achieve exact `wheel73 * tiltedOrdinaryForm = 94332393 / 262280000` and
average `primeErasedScoreForm = 1569 / 4264` (`ratio = 17146555000 / 16759721823 > 1023 / 1000 > 1017 / 1000`),
strictly beating **every** admissible untitled Level-1 and Depth-0 `DivisorExpr 34` (including
`1 - S_79` at `79 / 78 ≈ 1.012821`). -/
theorem tiltedWitness79_83_beats_all_untitledOne :
    Squarefree tiltedWitness79_83Outer.combinedModulus ∧
    Nat.Coprime wheel73 tiltedWitness79_83Outer.combinedModulus ∧
    Nat.Coprime wheel73 tiltedWitness79Inner.combinedModulus ∧
    Nat.Coprime wheel73 tiltedWitness83Probe.combinedModulus ∧
    tiltedWitness79_83Outer.combinedModulus ≤ 6557 ∧
    tiltedWitness79Inner.combinedModulus ≤ 79 ∧
    tiltedWitness83Probe.combinedModulus ≤ 83 ∧
    ((3 / 5 : ℝ) ^ 2 + (-4 / 5 : ℝ) ^ 2 = 1) ∧
    (1017 / 1000 : ℝ) < 1023 / 1000 ∧
    (1023 / 1000 : ℝ) *
        ((wheel73 : ℝ) *
          tiltedOrdinaryForm (3 / 5) (-4 / 5) wheel73 b0_wheel73 narrowTuple34Vec
            tiltedWitness79_83Outer tiltedWitness79Inner tiltedWitness83Probe) <
      (1 / 34 : ℝ) *
        ∑ i₀ : Fin 34, primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀
          tiltedWitness79_83Outer tiltedWitness79Inner := by
  have hp79 : Nat.Prime 79 := by decide
  have hp83 : Nat.Prime 83 := by decide
  have h6557 : 6557 = 79 * 83 := by norm_num
  have hsq6557 : Squarefree 6557 := h6557 ▸ squarefree_mul_of_prime_ne hp79 hp83 (by norm_num)
  have hcopW6557 : Nat.Coprime wheel73 6557 := by
    rw [← wheel73_eq_prod]; exact coprime_list_prod_left primesUpTo73 6557 (by decide)
  have hdF : tiltedWitness79_83Outer.combinedModulus ∣ 6557 :=
    h6557 ▸ (polyTiltedOuter_mod_and_pos (k := 34) (by norm_num) (by norm_num)).1
  have hdU : tiltedWitness79Inner.combinedModulus ∣ 79 :=
    (polyTiltedInner_mod_and_pos (k := 34) (by norm_num)).1
  have hdV83 : tiltedWitness83Probe.combinedModulus ∣ 83 :=
    (polyTiltedProbe_mod_and_pos (k := 34) (by norm_num)).1
  have hsqF : Squarefree tiltedWitness79_83Outer.combinedModulus :=
    fun d hd => hsq6557 d (dvd_trans hd hdF)
  have hdU6557 : tiltedWitness79Inner.combinedModulus ∣ 6557 := dvd_trans hdU (by decide)
  have hdV6557 : tiltedWitness83Probe.combinedModulus ∣ 6557 := dvd_trans hdV83 (by decide)
  refine ⟨hsqF, hcopW6557.coprime_dvd_right hdF, hcopW6557.coprime_dvd_right hdU6557,
    hcopW6557.coprime_dvd_right hdV6557, Nat.le_of_dvd (by norm_num) hdF,
    Nat.le_of_dvd (by norm_num) hdU, Nat.le_of_dvd (by norm_num) hdV83,
    by norm_num, by norm_num, ?_⟩
  rcases polyTilted79_83_forms_eq (k := 34) (by norm_num) (by norm_num) wheel73_pos hcopW6557
    b0_wheel73 narrowTuple34Vec admissible_wheel73_narrowTuple34Vec
    (shifts34_mod_distinct_of_prime_ge_79 hp79 (le_refl 79))
    (shifts34_mod_distinct_of_prime_ge_79 hp83 (by norm_num)) with ⟨hord, hpri⟩
  change (1023 / 1000 : ℝ) *
      ((wheel73 : ℝ) *
        tiltedOrdinaryForm (3 / 5) (-4 / 5) wheel73 b0_wheel73 narrowTuple34Vec
          (polyTiltedOuter 34 79 83) (polyTiltedInner 34 79) (polyTiltedProbe 34 83)) <
    (1 / 34 : ℝ) *
      ∑ i₀ : Fin 34, primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀
        (polyTiltedOuter 34 79 83) (polyTiltedInner 34 79)
  rw [hord, hpri]
  unfold tiltedTwoSquareCost
  norm_num

end TruthMines.TwinPrimeParityBarrier
