import TruthMines.RealGrothendieckConstant.HeadContractionIntSeq

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  uePackedRows36 uoPackedRows36 vePackedRows36 voPackedRows36


lemma innerInt_sq_sum_le {n : ℕ} (hn : n < 633) :
    (∑ r ∈ Finset.range 1472, (innerEvenInt n r ^ 2 + innerOddInt n r ^ 2)) ≤
      ((2 ^ 64 : ℕ) : ℤ) := by
  have hreal := sum_sq_norm_innerQuantComplex_le_one hn
  have hsplit :
      (∑ k ∈ Finset.range 2944, ‖innerQuantComplex n k‖ ^ 2) =
        ((∑ r ∈ Finset.range 1472, (innerEvenInt n r ^ 2 + innerOddInt n r ^ 2) : ℤ) : ℝ) /
          (2 : ℝ) ^ 64 := by
    have hind : ∀ m : ℕ,
        (∑ k ∈ Finset.range (2 * m), ‖innerQuantComplex n k‖ ^ 2) =
          ∑ r ∈ Finset.range m,
            (‖innerQuantComplex n (2 * r)‖ ^ 2 + ‖innerQuantComplex n (2 * r + 1)‖ ^ 2) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega_safe,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          ring
    rw [show (2944 : ℕ) = 2 * 1472 from rfl, hind 1472, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hev : ‖innerQuantComplex n (2 * r)‖ ^ 2 = (innerEvenInt n r : ℝ) ^ 2 / (2 : ℝ) ^ 64 := by
      unfold innerQuantComplex innerQuantEven innerEvenInt
      have hm : (2 * r) % 2 = 0 := by omega_safe
      have hd : (2 * r) / 2 = r := by omega_safe
      simp only [hm, hd, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hod : ‖innerQuantComplex n (2 * r + 1)‖ ^ 2 = (innerOddInt n r : ℝ) ^ 2 / (2 : ℝ) ^ 64 := by
      unfold innerQuantComplex innerQuantOdd innerOddInt
      have hm : (2 * r + 1) % 2 ≠ 0 := by omega_safe
      have hd : (2 * r + 1) / 2 = r := by omega_safe
      simp only [hm, hd, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    rw [hev, hod, Int.cast_add, Int.cast_pow, Int.cast_pow]
    ring
  rw [hsplit, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)] at hreal
  have hcast : ((∑ r ∈ Finset.range 1472, (innerEvenInt n r ^ 2 + innerOddInt n r ^ 2) : ℤ) : ℝ) ≤
      (((2 ^ 64 : ℕ) : ℤ) : ℝ) := by
    refine hreal.trans (le_of_eq ?_)
    norm_num
  exact_mod_cast hcast

lemma abs_innerInt_le {n r : ℕ} (hn : n < 633) (hr : r < 1472) :
    |innerEvenInt n r| ≤ ((2 ^ 32 : ℕ) : ℤ) ∧
      |innerOddInt n r| ≤ ((2 ^ 32 : ℕ) : ℤ) := by
  have hsum := innerInt_sq_sum_le hn
  have hterm : innerEvenInt n r ^ 2 + innerOddInt n r ^ 2 ≤ ((2 ^ 64 : ℕ) : ℤ) := by
    refine (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_range.mpr hr)).trans hsum
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hev_sq : |innerEvenInt n r| ^ 2 ≤ (((2 ^ 32 : ℕ) : ℤ)) ^ 2 := by
    rw [sq_abs]
    have : (((2 ^ 32 : ℕ) : ℤ)) ^ 2 = ((2 ^ 64 : ℕ) : ℤ) := by norm_num
    nlinarith [sq_nonneg (innerOddInt n r)]
  have hod_sq : |innerOddInt n r| ^ 2 ≤ (((2 ^ 32 : ℕ) : ℤ)) ^ 2 := by
    rw [sq_abs]
    have : (((2 ^ 32 : ℕ) : ℤ)) ^ 2 = ((2 ^ 64 : ℕ) : ℤ) := by norm_num
    nlinarith [sq_nonneg (innerEvenInt n r)]
  constructor
  · nlinarith [abs_nonneg (innerEvenInt n r)]
  · nlinarith [abs_nonneg (innerOddInt n r)]

lemma sum_abs_innerInt_mul_le {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    (∑ r ∈ Finset.range 1472,
      (|innerEvenInt nA r * innerEvenInt nB r| + |innerOddInt nA r * innerOddInt nB r|)) ≤
      ((2 ^ 64 : ℕ) : ℤ) := by
  have hsumA := innerInt_sq_sum_le hA
  have hsumB := innerInt_sq_sum_le hB
  have h2 : 2 * (∑ r ∈ Finset.range 1472,
      (|innerEvenInt nA r * innerEvenInt nB r| + |innerOddInt nA r * innerOddInt nB r|)) ≤
      (∑ r ∈ Finset.range 1472, (innerEvenInt nA r ^ 2 + innerOddInt nA r ^ 2)) +
      (∑ r ∈ Finset.range 1472, (innerEvenInt nB r ^ 2 + innerOddInt nB r ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [abs_mul, abs_mul]
    nlinarith [sq_abs (innerEvenInt nA r), sq_abs (innerEvenInt nB r),
      sq_abs (innerOddInt nA r), sq_abs (innerOddInt nB r),
      sq_nonneg (|innerEvenInt nA r| - |innerEvenInt nB r|),
      sq_nonneg (|innerOddInt nA r| - |innerOddInt nB r|)]
  linarith

lemma sum_abs_hadIntSeq_le {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    (∑ k ∈ Finset.range 1472, |hadEvenIntSeq nA nB k|) ≤ ((2 ^ 54 : ℕ) : ℤ) + 1472 ∧
    (∑ k ∈ Finset.range 1472, |hadOddIntSeq nA nB k|) ≤ ((2 ^ 54 : ℕ) : ℤ) + 1472 := by
  have hmul := sum_abs_innerInt_mul_le hA hB
  have hev_mul : (∑ k ∈ Finset.range 1472, |innerEvenInt nA k * innerEvenInt nB k|) ≤
      ((2 ^ 64 : ℕ) : ℤ) := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans hmul
    linarith [abs_nonneg (innerOddInt nA k * innerOddInt nB k)]
  have hod_mul : (∑ k ∈ Finset.range 1472, |innerOddInt nA k * innerOddInt nB k|) ≤
      ((2 ^ 64 : ℕ) : ℤ) := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans hmul
    linarith [abs_nonneg (innerEvenInt nA k * innerEvenInt nB k)]
  constructor
  · have hscaled : ((2 ^ 10 : ℕ) : ℤ) * (∑ k ∈ Finset.range 1472, |hadEvenIntSeq nA nB k|) ≤
        (∑ k ∈ Finset.range 1472, |innerEvenInt nA k * innerEvenInt nB k|) +
          1472 * (((2 ^ 10 : ℕ) : ℤ) - 1) := by
      rw [Finset.mul_sum]
      have h1 : (1472 : ℤ) * (((2 ^ 10 : ℕ) : ℤ) - 1) =
          ∑ _k ∈ Finset.range 1472, (((2 ^ 10 : ℕ) : ℤ) - 1) := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      unfold hadEvenIntSeq
      simp only [Finset.mem_range.mp hk, ↓reduceIte]
      exact intShrFloor_mul_abs_le 10 _
    have h64 : ((2 ^ 64 : ℕ) : ℤ) + 1472 * (((2 ^ 10 : ℕ) : ℤ) - 1) <
        ((2 ^ 10 : ℕ) : ℤ) * (((2 ^ 54 : ℕ) : ℤ) + 1473) := by norm_num
    omega_safe
  · have hscaled : ((2 ^ 10 : ℕ) : ℤ) * (∑ k ∈ Finset.range 1472, |hadOddIntSeq nA nB k|) ≤
        (∑ k ∈ Finset.range 1472, |innerOddInt nA k * innerOddInt nB k|) +
          1472 * (((2 ^ 10 : ℕ) : ℤ) - 1) := by
      rw [Finset.mul_sum]
      have h1 : (1472 : ℤ) * (((2 ^ 10 : ℕ) : ℤ) - 1) =
          ∑ _k ∈ Finset.range 1472, (((2 ^ 10 : ℕ) : ℤ) - 1) := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      unfold hadOddIntSeq
      simp only [Finset.mem_range.mp hk, ↓reduceIte]
      exact intShrFloor_mul_abs_le 10 _
    have h64 : ((2 ^ 64 : ℕ) : ℤ) + 1472 * (((2 ^ 10 : ℕ) : ℤ) - 1) <
        ((2 ^ 10 : ℕ) : ℤ) * (((2 ^ 54 : ℕ) : ℤ) + 1473) := by norm_num
    omega_safe

lemma sum_abs_intShrFloor_seq_le (K sh : ℕ) (f : ℕ → ℤ) {B : ℤ}
    (hsum : (∑ k ∈ Finset.range K, |f k|) ≤ B) :
    ((2 ^ sh : ℕ) : ℤ) * (∑ k ∈ Finset.range K, |intShrFloor sh (f k)|) ≤
      B + (K : ℤ) * (((2 ^ sh : ℕ) : ℤ) - 1) := by
  calc ((2 ^ sh : ℕ) : ℤ) * (∑ k ∈ Finset.range K, |intShrFloor sh (f k)|)
      = ∑ k ∈ Finset.range K, ((2 ^ sh : ℕ) : ℤ) * |intShrFloor sh (f k)| := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range K, (|f k| + (((2 ^ sh : ℕ) : ℤ) - 1)) :=
        Finset.sum_le_sum fun k _ => intShrFloor_mul_abs_le sh (f k)
    _ = (∑ k ∈ Finset.range K, |f k|) + (K : ℤ) * (((2 ^ sh : ℕ) : ℤ) - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ B + (K : ℤ) * (((2 ^ sh : ℕ) : ℤ) - 1) := add_le_add hsum le_rfl

lemma abs_term_le_sum_range {K k : ℕ} (f : ℕ → ℤ) (hk : k < K) :
    |f k| ≤ ∑ i ∈ Finset.range K, |f i| :=
  Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)

lemma sum_abs_shiftSeq_one_le (K : ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range K, |shiftSeq 1 f k|) ≤ ∑ k ∈ Finset.range K, |f k| := by
  rcases K with _ | K'
  · simp
  · rw [Finset.sum_range_succ']
    have h0 : |shiftSeq 1 f 0| = 0 := by simp [shiftSeq]
    rw [h0, add_zero]
    have heq : (∑ k ∈ Finset.range K', |shiftSeq 1 f (k + 1)|) =
        ∑ k ∈ Finset.range K', |f k| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold shiftSeq
      have : 1 ≤ k + 1 := by omega_safe
      simp [this]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ K')) (fun _ _ _ => abs_nonneg _)

lemma quarticIntSeq_headroom_and_bounds {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    let aS := hadEvenIntSeq nA nB
    let dS := hadOddIntSeq nA nB
    let aSq := fun k => intShrFloor 54 (cauchySeq aS aS k)
    let dSq := fun k => intShrFloor 54 (cauchySeq dS dS k)
    let adPr := fun k => intShrFloor 54 (cauchySeq aS dS k)
    let sumAD := fun k => aSq k + shiftSeq 1 dSq k
    let wtEv : ℤ := if nB = nA then 4 else 8
    let wtOd : ℤ := if nB = nA then 1 else 2
    (∀ k < 1472, |cauchySeq aS aS k| < ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |cauchySeq dS dS k| < ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |cauchySeq aS dS k| < ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |wtEv * cauchySeq adPr sumAD k| < ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |wtOd * (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k)| <
      ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |quarticEvenIntSeq nA nB k| < ((2 ^ 61 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |quarticOddIntSeq nA nB k| < ((2 ^ 61 : ℕ) : ℤ)) := by
  intro aS dS aSq dSq adPr sumAD wtEv wtOd
  obtain ⟨haS_sum, hdS_sum⟩ := sum_abs_hadIntSeq_le hA hB
  set B1 : ℤ := ((2 ^ 54 : ℕ) : ℤ) + 1472
  have haa_sum : (∑ k ∈ Finset.range 1472, |cauchySeq aS aS k|) ≤ B1 * B1 :=
    (sum_abs_cauchySeq_le 1472 aS aS).trans
      (mul_le_mul haS_sum haS_sum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have hdd_sum : (∑ k ∈ Finset.range 1472, |cauchySeq dS dS k|) ≤ B1 * B1 :=
    (sum_abs_cauchySeq_le 1472 dS dS).trans
      (mul_le_mul hdS_sum hdS_sum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have had_sum : (∑ k ∈ Finset.range 1472, |cauchySeq aS dS k|) ≤ B1 * B1 :=
    (sum_abs_cauchySeq_le 1472 aS dS).trans
      (mul_le_mul haS_sum hdS_sum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have hB1_sq_lt : B1 * B1 < ((2 ^ 110 : ℕ) : ℤ) := by dsimp only [B1]; norm_num
  have haSq_sum : (∑ k ∈ Finset.range 1472, |aSq k|) < ((2 ^ 55 : ℕ) : ℤ) := by
    have h := sum_abs_intShrFloor_seq_le 1472 54 (cauchySeq aS aS) haa_sum
    have hnum : B1 * B1 + 1472 * (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 55 : ℕ) : ℤ) := by dsimp only [B1]; norm_num
    rw [show ((1472 : ℕ) : ℤ) = 1472 by norm_num] at h
    nlinarith [show (0 : ℤ) < ((2 ^ 54 : ℕ) : ℤ) by positivity]
  have hdSq_sum : (∑ k ∈ Finset.range 1472, |dSq k|) < ((2 ^ 55 : ℕ) : ℤ) := by
    have h := sum_abs_intShrFloor_seq_le 1472 54 (cauchySeq dS dS) hdd_sum
    have hnum : B1 * B1 + 1472 * (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 55 : ℕ) : ℤ) := by dsimp only [B1]; norm_num
    rw [show ((1472 : ℕ) : ℤ) = 1472 by norm_num] at h
    nlinarith [show (0 : ℤ) < ((2 ^ 54 : ℕ) : ℤ) by positivity]
  have hadPr_sum : (∑ k ∈ Finset.range 1472, |adPr k|) < ((2 ^ 55 : ℕ) : ℤ) := by
    have h := sum_abs_intShrFloor_seq_le 1472 54 (cauchySeq aS dS) had_sum
    have hnum : B1 * B1 + 1472 * (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 55 : ℕ) : ℤ) := by dsimp only [B1]; norm_num
    rw [show ((1472 : ℕ) : ℤ) = 1472 by norm_num] at h
    nlinarith [show (0 : ℤ) < ((2 ^ 54 : ℕ) : ℤ) by positivity]
  have hsh_dSq_sum : (∑ k ∈ Finset.range 1472, |shiftSeq 1 dSq k|) < ((2 ^ 55 : ℕ) : ℤ) :=
    lt_of_le_of_lt (sum_abs_shiftSeq_one_le 1472 dSq) hdSq_sum
  have hsumAD_sum : (∑ k ∈ Finset.range 1472, |sumAD k|) < ((2 ^ 56 : ℕ) : ℤ) := by
    have htri : (∑ k ∈ Finset.range 1472, |sumAD k|) ≤
        (∑ k ∈ Finset.range 1472, |aSq k|) + (∑ k ∈ Finset.range 1472, |shiftSeq 1 dSq k|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => abs_add_le _ _
    have h2 : ((2 ^ 55 : ℕ) : ℤ) + ((2 ^ 55 : ℕ) : ℤ) = ((2 ^ 56 : ℕ) : ℤ) := by norm_num
    linarith
  have hEv_prod_sum : (∑ k ∈ Finset.range 1472, |cauchySeq adPr sumAD k|) <
      ((2 ^ 111 : ℕ) : ℤ) := by
    have h := sum_abs_cauchySeq_le 1472 adPr sumAD
    have hnnA : 0 ≤ ∑ i ∈ Finset.range 1472, |adPr i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnnB : 0 ≤ ∑ j ∈ Finset.range 1472, |sumAD j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpow : ((2 ^ 55 : ℕ) : ℤ) * ((2 ^ 56 : ℕ) : ℤ) = ((2 ^ 111 : ℕ) : ℤ) := by norm_num
    nlinarith
  have hsSq_sum : (∑ k ∈ Finset.range 1472, |cauchySeq sumAD sumAD k|) <
      ((2 ^ 112 : ℕ) : ℤ) := by
    have h := sum_abs_cauchySeq_le 1472 sumAD sumAD
    have hnn : 0 ≤ ∑ i ∈ Finset.range 1472, |sumAD i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpow : ((2 ^ 56 : ℕ) : ℤ) * ((2 ^ 56 : ℕ) : ℤ) = ((2 ^ 112 : ℕ) : ℤ) := by norm_num
    nlinarith
  have hpSq_sum : (∑ k ∈ Finset.range 1472, |cauchySeq aSq (shiftSeq 1 dSq) k|) <
      ((2 ^ 110 : ℕ) : ℤ) := by
    have h := sum_abs_cauchySeq_le 1472 aSq (shiftSeq 1 dSq)
    have hnnA : 0 ≤ ∑ i ∈ Finset.range 1472, |aSq i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnnB : 0 ≤ ∑ j ∈ Finset.range 1472, |shiftSeq 1 dSq j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpow : ((2 ^ 55 : ℕ) : ℤ) * ((2 ^ 55 : ℕ) : ℤ) = ((2 ^ 110 : ℕ) : ℤ) := by norm_num
    nlinarith
  have hwtEv : |wtEv| ≤ 8 := by dsimp only [wtEv]; split_ifs <;> norm_num
  have hwtOd : |wtOd| ≤ 2 := by dsimp only [wtOd]; split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact lt_of_le_of_lt ((abs_term_le_sum_range _ hk).trans haa_sum)
      (lt_trans hB1_sq_lt (by norm_num))
  · intro k hk
    exact lt_of_le_of_lt ((abs_term_le_sum_range _ hk).trans hdd_sum)
      (lt_trans hB1_sq_lt (by norm_num))
  · intro k hk
    exact lt_of_le_of_lt ((abs_term_le_sum_range _ hk).trans had_sum)
      (lt_trans hB1_sq_lt (by norm_num))
  · intro k hk
    rw [abs_mul]
    have h1 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hEv_prod_sum
    have h2 : (8 : ℤ) * ((2 ^ 111 : ℕ) : ℤ) < ((2 ^ 126 : ℕ) : ℤ) := by norm_num
    nlinarith [abs_nonneg (cauchySeq adPr sumAD k)]
  · intro k hk
    rw [abs_mul]
    have h1 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hsSq_sum
    have h2 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hpSq_sum
    have htri := abs_add_le (cauchySeq sumAD sumAD k) (4 * cauchySeq aSq (shiftSeq 1 dSq) k)
    rw [abs_mul, show |(4 : ℤ)| = 4 by norm_num] at htri
    have hnum : (2 : ℤ) * (((2 ^ 112 : ℕ) : ℤ) + 4 * ((2 ^ 110 : ℕ) : ℤ)) <
        ((2 ^ 126 : ℕ) : ℤ) := by norm_num
    nlinarith [abs_nonneg (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k)]
  · intro k hk
    unfold quarticEvenIntSeq
    have hsc := intShrFloor_mul_abs_le 54 (wtEv * cauchySeq adPr sumAD k)
    rw [abs_mul] at hsc
    have h1 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hEv_prod_sum
    have hnum : (8 : ℤ) * ((2 ^ 111 : ℕ) : ℤ) + (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 61 : ℕ) : ℤ) := by norm_num
    nlinarith [abs_nonneg (cauchySeq adPr sumAD k)]
  · intro k hk
    unfold quarticOddIntSeq
    have hsc := intShrFloor_mul_abs_le 54
      (wtOd * (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k))
    rw [abs_mul] at hsc
    have h1 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hsSq_sum
    have h2 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hpSq_sum
    have htri := abs_add_le (cauchySeq sumAD sumAD k) (4 * cauchySeq aSq (shiftSeq 1 dSq) k)
    rw [abs_mul, show |(4 : ℤ)| = 4 by norm_num] at htri
    have hnum : (2 : ℤ) * (((2 ^ 112 : ℕ) : ℤ) + 4 * ((2 ^ 110 : ℕ) : ℤ)) +
        (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 61 : ℕ) : ℤ) := by norm_num
    nlinarith [abs_nonneg (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k)]

lemma sum_abs_outerVeInt_lt {q : ℕ} (hq : q < 104) :
    (∑ n ∈ Finset.range 633, |outerVeInt q n|) < ((2 ^ 33 : ℕ) : ℤ) := by
  have h := (checkAll104SlotsL1_imp outerRightFactorVeL1_ok).2 q hq
  have hcast : (∑ n ∈ Finset.range 633, |outerVeInt q n|) =
      ((∑ n ∈ Finset.range 633, (packed36Coeff (vePackedCols36.getD n 0) q).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => Int.abs_eq_natAbs _
  rw [hcast]
  exact_mod_cast h

lemma sum_abs_outerVoInt_lt {q : ℕ} (hq : q < 104) :
    (∑ n ∈ Finset.range 633, |outerVoInt q n|) < ((2 ^ 33 : ℕ) : ℤ) := by
  have h := (checkAll104SlotsL1_imp outerRightFactorVoL1_ok).2 q hq
  have hcast : (∑ n ∈ Finset.range 633, |outerVoInt q n|) =
      ((∑ n ∈ Finset.range 633, (packed36Coeff (voPackedCols36.getD n 0) q).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => Int.abs_eq_natAbs _
  rw [hcast]
  exact_mod_cast h

lemma sum_abs_outerUeInt_lt {a : ℕ} (ha : a < 1472) :
    (∑ q ∈ Finset.range 104, |outerUeInt a q|) < ((2 ^ 33 : ℕ) : ℤ) := by
  have h := (checkAll1472RowsL1_imp outerLeftFactorUeL1_ok).2 a ha
  have hcast : (∑ q ∈ Finset.range 104, |outerUeInt a q|) =
      ((∑ q ∈ Finset.range 104, (packed36Coeff (uePackedRows36.getD a 0) q).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => Int.abs_eq_natAbs _
  rw [hcast]
  exact_mod_cast h

lemma sum_abs_outerUoInt_lt {a : ℕ} (ha : a < 1472) :
    (∑ q ∈ Finset.range 104, |outerUoInt a q|) < ((2 ^ 33 : ℕ) : ℤ) := by
  have h := (checkAll1472RowsL1_imp outerLeftFactorUoL1_ok).2 a ha
  have hcast : (∑ q ∈ Finset.range 104, |outerUoInt a q|) =
      ((∑ q ∈ Finset.range 104, (packed36Coeff (uoPackedRows36.getD a 0) q).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => Int.abs_eq_natAbs _
  rw [hcast]
  exact_mod_cast h

lemma rowVecIntSeq_headroom_and_bounds {nA q k : ℕ}
    (hnA : nA < 633) (hq : q < 104) (hk : k < 1472) :
    |∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |rowVecEvenIntSeq nA q k| < ((2 ^ 63 : ℕ) : ℤ) ∧
    |rowVecOddIntSeq nA q k| < ((2 ^ 63 : ℕ) : ℤ) := by
  have hVe := sum_abs_outerVeInt_lt hq
  have hVo := sum_abs_outerVoInt_lt hq
  have hsub : Finset.Ico nA 633 ⊆ Finset.range 633 := fun x hx =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
  have hev_raw : |∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k| <
      ((2 ^ 94 : ℕ) : ℤ) := by
    have h1 : |∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k| ≤
        (∑ nB ∈ Finset.Ico nA 633, |outerVeInt q nB|) * ((2 ^ 61 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun nB hnB => ?_)
      rw [abs_mul]
      have hqbd := (quarticIntSeq_headroom_and_bounds hnA (Finset.mem_Ico.mp hnB).2).2.2.2.2.2.1 k hk
      exact mul_le_mul_of_nonneg_left (le_of_lt hqbd) (abs_nonneg _)
    have h2 : (∑ nB ∈ Finset.Ico nA 633, |outerVeInt q nB|) ≤
        ∑ nB ∈ Finset.range 633, |outerVeInt q nB| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    have hpow : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 61 : ℕ) : ℤ) = ((2 ^ 94 : ℕ) : ℤ) := by norm_num
    nlinarith [show (0 : ℤ) < ((2 ^ 61 : ℕ) : ℤ) by positivity]
  have hod_raw : |∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k| <
      ((2 ^ 94 : ℕ) : ℤ) := by
    have h1 : |∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k| ≤
        (∑ nB ∈ Finset.Ico nA 633, |outerVoInt q nB|) * ((2 ^ 61 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun nB hnB => ?_)
      rw [abs_mul]
      have hqbd := (quarticIntSeq_headroom_and_bounds hnA (Finset.mem_Ico.mp hnB).2).2.2.2.2.2.2 k hk
      exact mul_le_mul_of_nonneg_left (le_of_lt hqbd) (abs_nonneg _)
    have h2 : (∑ nB ∈ Finset.Ico nA 633, |outerVoInt q nB|) ≤
        ∑ nB ∈ Finset.range 633, |outerVoInt q nB| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    have hpow : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 61 : ℕ) : ℤ) = ((2 ^ 94 : ℕ) : ℤ) := by norm_num
    nlinarith [show (0 : ℤ) < ((2 ^ 61 : ℕ) : ℤ) by positivity]
  refine ⟨lt_trans hev_raw (by norm_num), lt_trans hod_raw (by norm_num), ?_, ?_⟩
  · unfold rowVecEvenIntSeq
    have hsc := intShrFloor_mul_abs_le 32 (∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k)
    have hnum : ((2 ^ 94 : ℕ) : ℤ) + (((2 ^ 32 : ℕ) : ℤ) - 1) <
        ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 63 : ℕ) : ℤ) := by norm_num
    nlinarith [show (0 : ℤ) < ((2 ^ 32 : ℕ) : ℤ) by positivity]
  · unfold rowVecOddIntSeq
    have hsc := intShrFloor_mul_abs_le 32 (∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k)
    have hnum : ((2 ^ 94 : ℕ) : ℤ) + (((2 ^ 32 : ℕ) : ℤ) - 1) <
        ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 63 : ℕ) : ℤ) := by norm_num
    nlinarith [show (0 : ℤ) < ((2 ^ 32 : ℕ) : ℤ) by positivity]

lemma rowDotIntSeq_headroom_and_bounds {a nA k : ℕ}
    (ha : a < 1472) (hnA : nA < 633) (hk : k < 1472) :
    |∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |rowDotEvenIntSeq a nA k| < ((2 ^ 65 : ℕ) : ℤ) ∧
    |rowDotOddIntSeq a nA k| < ((2 ^ 65 : ℕ) : ℤ) := by
  have hUe := sum_abs_outerUeInt_lt ha
  have hUo := sum_abs_outerUoInt_lt ha
  have hev_raw : |∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k| <
      ((2 ^ 96 : ℕ) : ℤ) := by
    have h1 : |∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k| ≤
        (∑ q ∈ Finset.range 104, |outerUeInt a q|) * ((2 ^ 63 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (rowVecIntSeq_headroom_and_bounds hnA (Finset.mem_range.mp hq) hk).2.2.1)
        (abs_nonneg _)
    have hpow : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 63 : ℕ) : ℤ) = ((2 ^ 96 : ℕ) : ℤ) := by norm_num
    nlinarith [show (0 : ℤ) < ((2 ^ 63 : ℕ) : ℤ) by positivity]
  have hod_raw : |∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k| <
      ((2 ^ 96 : ℕ) : ℤ) := by
    have h1 : |∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k| ≤
        (∑ q ∈ Finset.range 104, |outerUoInt a q|) * ((2 ^ 63 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (rowVecIntSeq_headroom_and_bounds hnA (Finset.mem_range.mp hq) hk).2.2.2)
        (abs_nonneg _)
    have hpow : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 63 : ℕ) : ℤ) = ((2 ^ 96 : ℕ) : ℤ) := by norm_num
    nlinarith [show (0 : ℤ) < ((2 ^ 63 : ℕ) : ℤ) by positivity]
  refine ⟨lt_trans hev_raw (by norm_num), lt_trans hod_raw (by norm_num), ?_, ?_⟩
  · unfold rowDotEvenIntSeq
    have hsc := intShrFloor_mul_abs_le 32 (∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k)
    have hnum : ((2 ^ 96 : ℕ) : ℤ) + (((2 ^ 32 : ℕ) : ℤ) - 1) <
        ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 65 : ℕ) : ℤ) := by norm_num
    nlinarith [show (0 : ℤ) < ((2 ^ 32 : ℕ) : ℤ) by positivity]
  · unfold rowDotOddIntSeq
    have hsc := intShrFloor_mul_abs_le 32 (∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k)
    have hnum : ((2 ^ 96 : ℕ) : ℤ) + (((2 ^ 32 : ℕ) : ℤ) - 1) <
        ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 65 : ℕ) : ℤ) := by norm_num
    nlinarith [show (0 : ℤ) < ((2 ^ 32 : ℕ) : ℤ) by positivity]

lemma sum_abs_outerMatInt_lt {a nLo count : ℕ} (ha : a < 1472) (hcnt : nLo + count ≤ 633) :
    (∑ r ∈ Finset.range count, |outerMatEvenInt a (nLo + r)|) < ((2 ^ 57 : ℕ) : ℤ) ∧
    (∑ r ∈ Finset.range count, |outerMatOddInt a (nLo + r)|) < ((2 ^ 57 : ℕ) : ℤ) := by
  have hsub_sum : ∀ f : ℕ → ℤ, (∀ n, 0 ≤ f n) →
      (∑ r ∈ Finset.range count, f (nLo + r)) ≤ ∑ n ∈ Finset.range 633, f n := by
    intro f hnn
    have hinj : (Finset.range count).image (fun r => nLo + r) ⊆ Finset.range 633 := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr ⊢; omega_safe
    rw [← Finset.sum_image (fun r1 _ r2 _ h => by omega_safe)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hinj (fun x _ _ => hnn x)
  have hUe := sum_abs_outerUeInt_lt ha
  have hUo := sum_abs_outerUoInt_lt ha
  constructor
  · refine lt_of_le_of_lt (hsub_sum _ (fun _ => abs_nonneg _)) ?_
    have hdot_sum : (∑ n ∈ Finset.range 633,
        |∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q n|) < ((2 ^ 66 : ℕ) : ℤ) := by
      calc (∑ n ∈ Finset.range 633, |∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q n|)
          ≤ ∑ n ∈ Finset.range 633, ∑ q ∈ Finset.range 104, |outerUeInt a q| * |outerVeInt q n| :=
            Finset.sum_le_sum fun n _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun q _ => abs_mul _ _))
        _ = ∑ q ∈ Finset.range 104, |outerUeInt a q| * (∑ n ∈ Finset.range 633, |outerVeInt q n|) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ q ∈ Finset.range 104, |outerUeInt a q| * ((2 ^ 33 : ℕ) : ℤ) :=
            Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
              (le_of_lt (sum_abs_outerVeInt_lt (Finset.mem_range.mp hq))) (abs_nonneg _)
        _ = (∑ q ∈ Finset.range 104, |outerUeInt a q|) * ((2 ^ 33 : ℕ) : ℤ) := (Finset.sum_mul _ _ _).symm
        _ < ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 33 : ℕ) : ℤ) := by
            nlinarith [show (0 : ℤ) < ((2 ^ 33 : ℕ) : ℤ) by positivity]
        _ = ((2 ^ 66 : ℕ) : ℤ) := by norm_num
    have hsc := sum_abs_intShrFloor_seq_le 633 10
      (fun n => ∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q n) (le_of_lt hdot_sum)
    have hnum : ((2 ^ 66 : ℕ) : ℤ) + 633 * (((2 ^ 10 : ℕ) : ℤ) - 1) <
        ((2 ^ 10 : ℕ) : ℤ) * ((2 ^ 57 : ℕ) : ℤ) := by norm_num
    rw [show ((633 : ℕ) : ℤ) = 633 by norm_num] at hsc
    unfold outerMatEvenInt
    nlinarith [show (0 : ℤ) < ((2 ^ 10 : ℕ) : ℤ) by positivity]
  · refine lt_of_le_of_lt (hsub_sum _ (fun _ => abs_nonneg _)) ?_
    have hdot_sum : (∑ n ∈ Finset.range 633,
        |∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q n|) < ((2 ^ 66 : ℕ) : ℤ) := by
      calc (∑ n ∈ Finset.range 633, |∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q n|)
          ≤ ∑ n ∈ Finset.range 633, ∑ q ∈ Finset.range 104, |outerUoInt a q| * |outerVoInt q n| :=
            Finset.sum_le_sum fun n _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun q _ => abs_mul _ _))
        _ = ∑ q ∈ Finset.range 104, |outerUoInt a q| * (∑ n ∈ Finset.range 633, |outerVoInt q n|) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ q ∈ Finset.range 104, |outerUoInt a q| * ((2 ^ 33 : ℕ) : ℤ) :=
            Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
              (le_of_lt (sum_abs_outerVoInt_lt (Finset.mem_range.mp hq))) (abs_nonneg _)
        _ = (∑ q ∈ Finset.range 104, |outerUoInt a q|) * ((2 ^ 33 : ℕ) : ℤ) := (Finset.sum_mul _ _ _).symm
        _ < ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 33 : ℕ) : ℤ) := by
            nlinarith [show (0 : ℤ) < ((2 ^ 33 : ℕ) : ℤ) by positivity]
        _ = ((2 ^ 66 : ℕ) : ℤ) := by norm_num
    have hsc := sum_abs_intShrFloor_seq_le 633 10
      (fun n => ∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q n) (le_of_lt hdot_sum)
    have hnum : ((2 ^ 66 : ℕ) : ℤ) + 633 * (((2 ^ 10 : ℕ) : ℤ) - 1) <
        ((2 ^ 10 : ℕ) : ℤ) * ((2 ^ 57 : ℕ) : ℤ) := by norm_num
    rw [show ((633 : ℕ) : ℤ) = 633 by norm_num] at hsc
    unfold outerMatOddInt
    nlinarith [show (0 : ℤ) < ((2 ^ 10 : ℕ) : ℤ) by positivity]

lemma bandIntSeq_headroom {nLo count a k : ℕ}
    (ha : a < 1472) (hcnt : nLo + count ≤ 633) (hk : k < 1472) :
    |∑ r ∈ Finset.range count, outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |∑ r ∈ Finset.range count, outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k| <
      ((2 ^ 126 : ℕ) : ℤ) := by
  obtain ⟨hMe, hMo⟩ := sum_abs_outerMatInt_lt ha hcnt
  constructor
  · have h1 : |∑ r ∈ Finset.range count, outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k| ≤
        (∑ r ∈ Finset.range count, |outerMatEvenInt a (nLo + r)|) * ((2 ^ 65 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      rw [abs_mul]
      have hn : nLo + r < 633 := by rw [Finset.mem_range] at hr; omega_safe
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (rowDotIntSeq_headroom_and_bounds ha hn hk).2.2.1) (abs_nonneg _)
    have hnum : ((2 ^ 57 : ℕ) : ℤ) * ((2 ^ 65 : ℕ) : ℤ) < ((2 ^ 126 : ℕ) : ℤ) := by norm_num
    nlinarith
  · have h1 : |∑ r ∈ Finset.range count, outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k| ≤
        (∑ r ∈ Finset.range count, |outerMatOddInt a (nLo + r)|) * ((2 ^ 65 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      rw [abs_mul]
      have hn : nLo + r < 633 := by rw [Finset.mem_range] at hr; omega_safe
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (rowDotIntSeq_headroom_and_bounds ha hn hk).2.2.2) (abs_nonneg _)
    have hnum : ((2 ^ 57 : ℕ) : ℤ) * ((2 ^ 65 : ℕ) : ℤ) < ((2 ^ 126 : ℕ) : ℤ) := by norm_num
    nlinarith

lemma pengQuantSeq_facts :
    mkPengQ1Scaled54.length = 41 ∧
    (∀ x ∈ mkPengQ1Scaled54, -(((1 <<< 126 : ℕ) : ℤ)) ≤ x) ∧
    (∑ k ∈ Finset.range 41, |pengQuantSeq k|) ≤ ((2 ^ 54 : ℕ) : ℤ) := by
  decide +kernel

lemma pengQuantSeq_eq_zero_of_ge {k : ℕ} (hk : 41 ≤ k) : pengQuantSeq k = 0 := by
  unfold pengQuantSeq
  have hlen : mkPengQ1Scaled54.length = 41 := pengQuantSeq_facts.1
  rw [List.getD, List.getElem?_eq_none (by omega_safe), Option.getD_none]

lemma sum_abs_pengQuantSeq_le (K : ℕ) :
    (∑ k ∈ Finset.range K, |pengQuantSeq k|) ≤ ((2 ^ 54 : ℕ) : ℤ) := by
  have h41 := pengQuantSeq_facts.2.2
  by_cases hK : K ≤ 41
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
      (fun _ _ _ => abs_nonneg _)).trans h41
  · have hsplit : Finset.range K = Finset.range 41 ∪ Finset.Ico 41 K := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
    have hz : ∑ k ∈ Finset.Ico 41 K, |pengQuantSeq k| = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [pengQuantSeq_eq_zero_of_ge (Finset.mem_Ico.mp hk).1, abs_zero]
    rw [hz, add_zero]
    exact h41

lemma sum_abs_quantPengPowSeq_le :
    ∀ j : ℕ, (∑ k ∈ Finset.range 1472, |quantPengPowSeq j k|) ≤
      ((2 ^ 54 : ℕ) : ℤ) + 736 * (j : ℤ)
  | 0 => by
      rw [Finset.sum_eq_single 0]
      · simp [quantPengPowSeq]
      · intro k _ hk0; simp [quantPengPowSeq, hk0]
      · intro h; simp at h
  | j + 1 => by
      have ih := sum_abs_quantPengPowSeq_le j
      set S : ℤ := ((2 ^ 54 : ℕ) : ℤ)
      set H : ℤ := ((2 ^ 53 : ℕ) : ℤ)
      have hpt : ∀ k : ℕ,
          S * |quantPengPowSeq (j + 1) k| ≤
            |cauchySeq (quantPengPowSeq j) pengQuantSeq k| + H := by
        intro k
        unfold quantPengPowSeq
        have hr := intShrFloor_round_abs_sub_le 54 (by decide)
          (cauchySeq (quantPengPowSeq j) pengQuantSeq k)
        have htri : |S * intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + H)| ≤
            |cauchySeq (quantPengPowSeq j) pengQuantSeq k| +
              |S * intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + H) -
                cauchySeq (quantPengPowSeq j) pengQuantSeq k| := by
          have hid : S * intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + H) =
              cauchySeq (quantPengPowSeq j) pengQuantSeq k +
                (S * intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + H) -
                  cauchySeq (quantPengPowSeq j) pengQuantSeq k) := by ring
          conv_lhs => rw [hid]
          exact abs_add_le _ _
        rw [abs_mul, abs_of_pos (by dsimp only [S]; positivity)] at htri
        exact htri.trans (add_le_add le_rfl hr)
      have hsum_sc : S * (∑ k ∈ Finset.range 1472, |quantPengPowSeq (j + 1) k|) ≤
          (∑ k ∈ Finset.range 1472, |cauchySeq (quantPengPowSeq j) pengQuantSeq k|) +
            1472 * H := by
        rw [Finset.mul_sum]
        have hH : 1472 * H = ∑ _k ∈ Finset.range 1472, H := by simp
        rw [hH, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => hpt k
      have hcau := (sum_abs_cauchySeq_le 1472 (quantPengPowSeq j) pengQuantSeq).trans
        (mul_le_mul ih (sum_abs_pengQuantSeq_le 1472)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
      have h1472H : (1472 : ℤ) * H = 736 * S := by dsimp only [H, S]; norm_num
      have hS_pos : 0 < S := by dsimp only [S]; positivity
      push_cast
      nlinarith

lemma quantPengPowSeq_step_headroom {j k : ℕ} (hj : j ≤ 2944) (hk : k < 1472) :
    |cauchySeq (quantPengPowSeq j) pengQuantSeq k| < ((2 ^ 125 : ℕ) : ℤ) := by
  have h1 := abs_term_le_sum_range (K := 1472) (cauchySeq (quantPengPowSeq j) pengQuantSeq) hk
  have h2 := sum_abs_cauchySeq_le 1472 (quantPengPowSeq j) pengQuantSeq
  have h3 := sum_abs_quantPengPowSeq_le j
  have h4 := sum_abs_pengQuantSeq_le 1472
  have hj_z : (j : ℤ) ≤ 2944 := by exact_mod_cast hj
  have hnnA : 0 ≤ ∑ i ∈ Finset.range 1472, |quantPengPowSeq j i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnnB : 0 ≤ ∑ i ∈ Finset.range 1472, |pengQuantSeq i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnum : (((2 ^ 54 : ℕ) : ℤ) + 736 * 2944) * ((2 ^ 54 : ℕ) : ℤ) <
      ((2 ^ 125 : ℕ) : ℤ) := by norm_num
  nlinarith

end

end TruthMines.RealGrothendieckConstant
