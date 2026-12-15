import TruthMines.RealGrothendieckConstant.HeadContractionRowSquare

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

private lemma cTableApprox_odd_sum_abstract
    (M : ℕ) (box : Finset (Fin 4 → ℕ))
    (T : ℕ × (Fin 4 → ℕ) → ℝ)
    (hT_zero : ∀ jb, Even (jb.1 + ∑ r : Fin 4, jb.2 r) → T jb = 0)
    (BE BO : ℕ → Polynomial ℝ) (P Q : Polynomial ℝ)
    (hPQ : ∀ j B m,
      (P ^ j * (-Polynomial.X) ^ B).coeff m =
        (-1 : ℝ) ^ B *
          (if j + B ≤ m ∧ (m - (j + B)) % 2 = 0 then (Q ^ j).coeff ((m - (j + B)) / 2) else 0))
    (k : ℕ)
    (hsq_ev : ∀ a d,
      (∑ β ∈ box.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1), (T (2 * a, β)) ^ 2) =
      (BE a).coeff d)
    (hsq_od : ∀ a d,
      (∑ β ∈ box.filter (fun β => ∑ r : Fin 4, β r = 2 * d), (T (2 * a + 1, β)) ^ 2) =
      (BO a).coeff d) :
    (∑ jb ∈ (Finset.range (2 * M) ×ˢ box).filter (fun jb => Odd (jb.1 + ∑ r : Fin 4, jb.2 r)),
      (T jb) ^ 2 * (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin 4, jb.2 r)).coeff (2 * k + 1)) =
    (∑ a ∈ Finset.range M,
      Polynomial.X ^ a * (BO a * Q ^ (2 * a + 1) - BE a * Q ^ (2 * a))).coeff k := by
  have hfull :
      (∑ jb ∈ (Finset.range (2 * M) ×ˢ box).filter (fun jb => Odd (jb.1 + ∑ r : Fin 4, jb.2 r)),
        (T jb) ^ 2 * (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin 4, jb.2 r)).coeff (2 * k + 1)) =
      (∑ jb ∈ Finset.range (2 * M) ×ˢ box,
        (T jb) ^ 2 * (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin 4, jb.2 r)).coeff (2 * k + 1)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun jb hmem hnot => ?_
    rw [Finset.mem_filter] at hnot
    have hev : Even (jb.1 + ∑ r : Fin 4, jb.2 r) :=
      Nat.not_odd_iff_even.mp (fun ho => hnot ⟨hmem, ho⟩)
    rw [hT_zero jb hev, zero_pow two_ne_zero, zero_mul]
  rw [hfull, Finset.sum_product]
  have hj_split : ∀ g : ℕ → ℝ,
      (∑ j ∈ Finset.range (2 * M), g j) =
        ∑ a ∈ Finset.range M, (g (2 * a) + g (2 * a + 1)) := by
    intro g
    clear hfull
    induction M with
    | zero => simp
    | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
  rw [hj_split, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_X_pow_mul_shift, Polynomial.coeff_sub]
  have hev_sum :
      (∑ β ∈ box,
        (T (2 * a, β)) ^ 2 * (P ^ (2 * a) * (-Polynomial.X) ^ (∑ r : Fin 4, β r)).coeff (2 * k + 1)) =
      -(if a ≤ k then (BE a * Q ^ (2 * a)).coeff (k - a) else 0) := by
    have hvan : ∀ β ∈ box,
        (T (2 * a, β)) ^ 2 * (P ^ (2 * a) * (-Polynomial.X) ^ (∑ r : Fin 4, β r)).coeff (2 * k + 1) =
        if a ≤ k ∧ (∑ r : Fin 4, β r) % 2 = 1 ∧ (∑ r : Fin 4, β r) / 2 ≤ k - a then
          -((T (2 * a, β)) ^ 2 * (Q ^ (2 * a)).coeff ((k - a) - (∑ r : Fin 4, β r) / 2))
        else 0 := by
      intro β _
      by_cases hmod : (∑ r : Fin 4, β r) % 2 = 1
      · have hod_pow : (-1 : ℝ) ^ (∑ r : Fin 4, β r) = -1 :=
          Odd.neg_one_pow (Nat.odd_iff.mpr hmod)
        rw [hPQ, hod_pow]
        set d := (∑ r : Fin 4, β r) / 2
        have hB : ∑ r : Fin 4, β r = 2 * d + 1 := by omega
        by_cases hcond : a ≤ k ∧ d ≤ k - a
        · have hle : 2 * a + (2 * d + 1) ≤ 2 * k + 1 := by omega
          have hev_diff : (2 * k + 1 - (2 * a + (2 * d + 1))) % 2 = 0 := by omega
          have hdiv_diff : (2 * k + 1 - (2 * a + (2 * d + 1))) / 2 = (k - a) - d := by omega
          have hmod2 : (2 * d + 1) % 2 = 1 := by omega
          have hd2 : (2 * d + 1) / 2 = d := by omega
          rw [hB]
          simp only [hcond.1, hcond.2, hmod2, hd2, hle, hev_diff, hdiv_diff, and_self, ↓reduceIte]
          ring
        · have hnot : ¬ (2 * a + (2 * d + 1) ≤ 2 * k + 1 ∧
              (2 * k + 1 - (2 * a + (2 * d + 1))) % 2 = 0) := by omega
          rw [hB]
          have hnotCond : ¬ (a ≤ k ∧ (2 * d + 1) % 2 = 1 ∧ d ≤ k - a) := by omega
          rw [if_neg hnot, if_neg hnotCond]; ring
      · have hev : Even (2 * a + ∑ r : Fin 4, β r) := by
          rw [Nat.even_iff]; omega
        rw [hT_zero (2 * a, β) hev, zero_pow two_ne_zero, zero_mul]
        simp [hmod]
    rw [Finset.sum_congr rfl hvan]
    by_cases hak : a ≤ k
    · simp only [hak, true_and, ↓reduceIte, ← Finset.sum_filter]
      set Sev := box.filter
        (fun β => (∑ r : Fin 4, β r) % 2 = 1 ∧ (∑ r : Fin 4, β r) / 2 ≤ k - a)
      have hmaps : ∀ β ∈ Sev, (∑ r : Fin 4, β r) / 2 ∈ Finset.range (k - a + 1) := by
        intro β hβ
        have := (Finset.mem_filter.mp hβ).2.2
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun d e => (BE a).coeff d * (Q ^ (2 * a)).coeff e)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hfib : Sev.filter (fun β => (∑ r : Fin 4, β r) / 2 = d) =
          box.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1) := by
        have hd_le : d ≤ k - a := by rw [Finset.mem_range] at hd; omega
        ext β; simp only [Sev, Finset.mem_filter]
        exact ⟨fun ⟨⟨hβ, hm, _⟩, hdiv⟩ => ⟨hβ, by omega⟩,
               fun ⟨hβ, hsum⟩ => ⟨⟨hβ, by omega, by omega⟩, by omega⟩⟩
      rw [hfib, ← hsq_ev a d, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hsum : (∑ r : Fin 4, β r) / 2 = d := by
        have := (Finset.mem_filter.mp hβ).2; omega
      rw [hsum]
    · simp [hak]
  have hod_sum :
      (∑ β ∈ box,
        (T (2 * a + 1, β)) ^ 2 * (P ^ (2 * a + 1) * (-Polynomial.X) ^ (∑ r : Fin 4, β r)).coeff (2 * k + 1)) =
      (if a ≤ k then (BO a * Q ^ (2 * a + 1)).coeff (k - a) else 0) := by
    have hvan : ∀ β ∈ box,
        (T (2 * a + 1, β)) ^ 2 * (P ^ (2 * a + 1) * (-Polynomial.X) ^ (∑ r : Fin 4, β r)).coeff (2 * k + 1) =
        if a ≤ k ∧ (∑ r : Fin 4, β r) % 2 = 0 ∧ (∑ r : Fin 4, β r) / 2 ≤ k - a then
          (T (2 * a + 1, β)) ^ 2 * (Q ^ (2 * a + 1)).coeff ((k - a) - (∑ r : Fin 4, β r) / 2)
        else 0 := by
      intro β _
      by_cases hmod : (∑ r : Fin 4, β r) % 2 = 0
      · have hev_pow : (-1 : ℝ) ^ (∑ r : Fin 4, β r) = 1 :=
          Even.neg_one_pow (Nat.even_iff.mpr hmod)
        rw [hPQ, hev_pow]
        set d := (∑ r : Fin 4, β r) / 2
        have hB : ∑ r : Fin 4, β r = 2 * d := by omega
        by_cases hcond : a ≤ k ∧ d ≤ k - a
        · have hle : (2 * a + 1) + 2 * d ≤ 2 * k + 1 := by omega
          have hev_diff : (2 * k + 1 - ((2 * a + 1) + 2 * d)) % 2 = 0 := by omega
          have hdiv_diff : (2 * k + 1 - ((2 * a + 1) + 2 * d)) / 2 = (k - a) - d := by omega
          have hmod2 : (2 * d) % 2 = 0 := by omega
          have hd2 : (2 * d) / 2 = d := by omega
          rw [hB]
          simp only [hcond.1, hcond.2, hmod2, hd2, hle, hev_diff, hdiv_diff, and_self, ↓reduceIte]
          ring
        · have hnot : ¬ ((2 * a + 1) + 2 * d ≤ 2 * k + 1 ∧
              (2 * k + 1 - ((2 * a + 1) + 2 * d)) % 2 = 0) := by omega
          rw [hB]
          have hnotCond : ¬ (a ≤ k ∧ (2 * d) % 2 = 0 ∧ d ≤ k - a) := by omega
          rw [if_neg hnot, if_neg hnotCond]; ring
      · have hev : Even ((2 * a + 1) + ∑ r : Fin 4, β r) := by
          rw [Nat.even_iff]; omega
        rw [hT_zero (2 * a + 1, β) hev, zero_pow two_ne_zero, zero_mul]
        simp [hmod]
    rw [Finset.sum_congr rfl hvan]
    by_cases hak : a ≤ k
    · simp only [hak, true_and, ↓reduceIte, ← Finset.sum_filter]
      set Sod := box.filter
        (fun β => (∑ r : Fin 4, β r) % 2 = 0 ∧ (∑ r : Fin 4, β r) / 2 ≤ k - a)
      have hmaps : ∀ β ∈ Sod, (∑ r : Fin 4, β r) / 2 ∈ Finset.range (k - a + 1) := by
        intro β hβ
        have := (Finset.mem_filter.mp hβ).2.2
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun d e => (BO a).coeff d * (Q ^ (2 * a + 1)).coeff e)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hfib : Sod.filter (fun β => (∑ r : Fin 4, β r) / 2 = d) =
          box.filter (fun β => ∑ r : Fin 4, β r = 2 * d) := by
        have hd_le : d ≤ k - a := by rw [Finset.mem_range] at hd; omega
        ext β; simp only [Sod, Finset.mem_filter]
        exact ⟨fun ⟨⟨hβ, hm, _⟩, hdiv⟩ => ⟨hβ, by omega⟩,
               fun ⟨hβ, hsum⟩ => ⟨⟨hβ, by omega, by omega⟩, by omega⟩⟩
      rw [hfib, ← hsq_od a d, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hsum : (∑ r : Fin 4, β r) / 2 = d := by
        have := (Finset.mem_filter.mp hβ).2; omega
      rw [hsum]
    · simp [hak]
  rw [hev_sum, hod_sum]
  split_ifs <;> ring

attribute [local irreducible] auxDegreeBox exactBandPolyEven exactBandPolyOdd pengCompressedPoly in
theorem cTableApprox_odd_eq_exactMiniBandPoly_coeff {k : ℕ} (_hk : k < 1472) :
    cTableApprox (2 * k + 1) = (π / 2) * (exactMiniBandPoly 0 633).coeff k := by
  have h := cTableApprox_odd_sum_abstract 1472 auxDegreeBox
    tableHermiteApprox (fun _ hev => tableHermiteApprox_eq_zero_of_even hev)
    (exactBandPolyEven 0 633) (exactBandPolyOdd 0 633)
    pengPreprocessorPoly pengCompressedPoly pengPower_mul_neg_X_pow_coeff
    k sum_auxDegreeBox_tableHermiteApprox_sq_even sum_auxDegreeBox_tableHermiteApprox_sq_odd
  have h2944 : 2 * 1472 = 2944 := by decide
  rw [h2944] at h
  have hlhs : cTableApprox (2 * k + 1) =
      (π / 2) *
        (∑ jb ∈ (Finset.range 2944 ×ˢ auxDegreeBox).filter (fun jb => Odd (jb.1 + ∑ r : Fin 4, jb.2 r)),
          (tableHermiteApprox jb) ^ 2 *
            (pengPreprocessorPoly ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin 4, jb.2 r)).coeff (2 * k + 1)) := by
    rw [cTableApprox, headOddIndexSet, headFullBox]
  have hrhs : (exactMiniBandPoly 0 633).coeff k =
      (∑ a ∈ Finset.range 1472,
        Polynomial.X ^ a *
          (exactBandPolyOdd 0 633 a * pengCompressedPoly ^ (2 * a + 1) -
           exactBandPolyEven 0 633 a * pengCompressedPoly ^ (2 * a))).coeff k := by
    rw [exactMiniBandPoly]
  rw [hlhs, h, ← hrhs]

@[simp] lemma natCasesOn_eta {α : Type} (e : ℕ) (k : ℕ → α) :
    Nat.casesOn (motive := fun _ => α) e (k 0) (fun p => k (Nat.succ p)) = k e := by
  cases e <;> rfl

@[simp] lemma boolCasesOn_eta {α : Type} (e : Bool) (k : Bool → α) :
    Bool.casesOn (motive := fun _ => α) e (k false) (k true) = k e := by
  cases e <;> rfl

end

end TruthMines.RealGrothendieckConstant
