import TruthMines.RealGrothendieckConstant.InnerWaveHermiteSlicesHi

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68
  innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68
  innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68
  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68
  pop32ToGroup innerSeedE1Twos321
  build4SuperTilesCPS strictRevSuperTilesCPS
  mkSwarSumSpec mkSwarSumSpecStrict mkRev512Steps160 mkRev2048Steps192 mkExpandStrideSteps
  mkInnerPowerStageCPS unbiasTwosInner

attribute [local irreducible]
  mkInnerFastStageVal liftInnerStageMod
  innerEtaHi64 outerGershColNormHi32
  innerCheckpointFundamentalMid innerCheckpointFundamentalTop
  innerCheckpointSubharmonicMid innerCheckpointSubharmonicTop
  innerCheckpointLowMid innerCheckpointLowTop
  innerCheckpointLowerMidMid innerCheckpointLowerMidTop
  innerCheckpointMidCore innerCheckpointMidTop
  innerCheckpointUpperMidCore innerCheckpointUpperMidTop
  innerCheckpointHighMid


private lemma sum_sq_midHermiteApprox_sub_tableHermiteApprox_le :
    (∑ jb ∈ headFullBox, (midHermiteApprox jb - tableHermiteApprox jb) ^ 2) ≤
      (11 / 100000000 : ℝ) ^ 2 := by
  obtain ⟨hl2_all, hprop_bd⟩ := allInnerStages_certified
  let X : ℕ → (ℕ × (Fin 4 → ℕ)) → ℝ := fun n jb =>
    if jb.1 % 2 = 0 then
      outerEvenMatrix (jb.1 / 2) n *
        ((∏ r : Fin 4, innerExactComplex n (jb.2 r)).im -
          (∏ r : Fin 4, innerQuantComplex n (jb.2 r)).im)
    else
      outerOddMatrix (jb.1 / 2) n *
        ((∏ r : Fin 4, innerExactComplex n (jb.2 r)).re -
          (∏ r : Fin 4, innerQuantComplex n (jb.2 r)).re)
  have hdiff_eq : ∀ jb ∈ headFullBox,
      midHermiteApprox jb - tableHermiteApprox jb = ∑ n ∈ Finset.Icc 1 632, X n jb := by
    intro jb hjb
    have hbeta : ∀ r : Fin 4, jb.2 r < 2944 := by
      intro r
      have hp := (Finset.mem_product.mp hjb).2
      unfold auxDegreeBox at hp
      exact Finset.mem_range.mp (Fintype.mem_piFinset.mp hp r)
    have hprod0 : (∏ r : Fin 4, innerQuantComplex 0 (jb.2 r)) =
        (∏ r : Fin 4, innerExactComplex 0 (jb.2 r)) :=
      Finset.prod_congr rfl fun r _ => innerQuantComplex_zero_eq (hbeta r)
    rw [midHermiteApprox_eq_sum, tableHermiteApprox]
    have hrange_split : Finset.range 633 = insert 0 (Finset.Icc 1 632) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega_safe
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 632 := by simp
    split_ifs with hj
    · rw [← Finset.sum_sub_distrib, hrange_split, Finset.sum_insert h0_not]
      have hz0 : outerEvenMatrix (jb.1 / 2) 0 * (∏ r : Fin 4, innerExactComplex 0 (jb.2 r)).im -
          outerEvenMatrix (jb.1 / 2) 0 * (∏ r : Fin 4, innerQuantComplex 0 (jb.2 r)).im = 0 := by
        rw [hprod0, sub_self]
      rw [hz0, zero_add]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [X]; simp [hj, mul_sub]
    · rw [← Finset.sum_sub_distrib, hrange_split, Finset.sum_insert h0_not]
      have hz0 : outerOddMatrix (jb.1 / 2) 0 * (∏ r : Fin 4, innerExactComplex 0 (jb.2 r)).re -
          outerOddMatrix (jb.1 / 2) 0 * (∏ r : Fin 4, innerQuantComplex 0 (jb.2 r)).re = 0 := by
        rw [hprod0, sub_self]
      rw [hz0, zero_add]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [X]; simp [hj, mul_sub]
  have hsum_rew :
      (∑ jb ∈ headFullBox, (midHermiteApprox jb - tableHermiteApprox jb) ^ 2) =
        ∑ jb ∈ headFullBox, (∑ n ∈ Finset.Icc 1 632, X n jb) ^ 2 :=
    Finset.sum_congr rfl fun jb hjb => by rw [hdiff_eq jb hjb]
  rw [hsum_rew]
  let b : ℕ → ℝ := fun n =>
    ((4 * (innerEtaHi64.getD (n - 1) 0) * (outerGershColNormHi32.getD n 0) : ℕ) : ℝ) / (2 : ℝ) ^ 96
  have hX_n : ∀ n ∈ Finset.Icc 1 632,
      (∑ jb ∈ headFullBox, (X n jb) ^ 2) ≤ (b n) ^ 2 := by
    intro n hn
    have hn_lt : n < 633 := by have := Finset.mem_Icc.mp hn; omega_safe
    unfold headFullBox
    rw [Finset.sum_product]
    -- Split `j ∈ Finset.range 2944` into `2 * a` and `2 * a + 1` (`a < 1472`):
    have hj_split : ∀ f : ℕ → ℝ,
        (∑ j ∈ Finset.range 2944, f j) =
          (∑ a ∈ Finset.range 1472, (f (2 * a) + f (2 * a + 1))) := by
      intro f
      have hind : ∀ m : ℕ,
          (∑ j ∈ Finset.range (2 * m), f j) =
            ∑ a ∈ Finset.range m, (f (2 * a) + f (2 * a + 1)) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
              Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
      exact hind 1472
    rw [hj_split]
    have h4D := four_factor_complex_sq_bound (innerExactComplex n) (innerQuantComplex n)
      (by positivity : (0 : ℝ) ≤ (innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)
      (sum_sq_norm_innerExactComplex_le_one n)
      (sum_sq_norm_innerQuantComplex_le_one hn_lt)
      (hl2_all n hn)
    have ha_le : ∀ a ∈ Finset.range 1472,
        (∑ β ∈ auxDegreeBox, (X n (2 * a, β)) ^ 2 +
          ∑ β ∈ auxDegreeBox, (X n (2 * a + 1, β)) ^ 2) ≤
        ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2) *
          (4 * ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)) ^ 2 := by
      intro a _
      have hev_a :
          (∑ β ∈ auxDegreeBox, (X n (2 * a, β)) ^ 2) ≤
            (outerEvenMatrix a n) ^ 2 *
              (∑ β ∈ auxDegreeBox,
                ‖(∏ r : Fin 4, innerExactComplex n (β r)) -
                  (∏ r : Fin 4, innerQuantComplex n (β r))‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun β _ => ?_
        dsimp only [X]
        have hev : (2 * a) % 2 = 0 := by omega_safe
        have hd : (2 * a) / 2 = a := by omega_safe
        simp only [hev, hd, ↓reduceIte, mul_pow, ← Complex.sub_im]
        rw [← sq_abs ((∏ r : Fin 4, innerExactComplex n (β r) - ∏ r : Fin 4, innerQuantComplex n (β r)).im)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2) (sq_nonneg _)
      have hod_a :
          (∑ β ∈ auxDegreeBox, (X n (2 * a + 1, β)) ^ 2) ≤
            (outerOddMatrix a n) ^ 2 *
              (∑ β ∈ auxDegreeBox,
                ‖(∏ r : Fin 4, innerExactComplex n (β r)) -
                  (∏ r : Fin 4, innerQuantComplex n (β r))‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun β _ => ?_
        dsimp only [X]
        have hod : (2 * a + 1) % 2 ≠ 0 := by omega_safe
        have hd : (2 * a + 1) / 2 = a := by omega_safe
        simp only [hod, hd, ↓reduceIte, mul_pow, ← Complex.sub_re]
        rw [← sq_abs ((∏ r : Fin 4, innerExactComplex n (β r) - ∏ r : Fin 4, innerQuantComplex n (β r)).re)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) (sq_nonneg _)
      calc (∑ β ∈ auxDegreeBox, (X n (2 * a, β)) ^ 2 +
              ∑ β ∈ auxDegreeBox, (X n (2 * a + 1, β)) ^ 2)
          ≤ ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2) *
              (∑ β ∈ auxDegreeBox,
                ‖(∏ r : Fin 4, innerExactComplex n (β r)) -
                  (∏ r : Fin 4, innerQuantComplex n (β r))‖ ^ 2) := by
            linarith
        _ ≤ ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2) *
              (4 * ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)) ^ 2 :=
            mul_le_mul_of_nonneg_left h4D (add_nonneg (sq_nonneg _) (sq_nonneg _))
    refine (Finset.sum_le_sum ha_le).trans ?_
    rw [← Finset.sum_mul]
    have hcol := outerMatrixColSq_le hn_lt
    calc (∑ a ∈ Finset.range 1472, ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2)) *
          (4 * ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)) ^ 2
        ≤ ((outerGershColNormHi32.getD n 0 : ℝ) / (2 : ℝ) ^ 32) ^ 2 *
            (4 * ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcol (sq_nonneg _)
      _ = (b n) ^ 2 := by dsimp only [b]; push_cast; ring
  have hmink := finset_sum_sq_triangle (Finset.Icc 1 632) headFullBox X b
    (fun _ _ => by dsimp only [b]; positivity) hX_n
  refine hmink.trans ?_
  have hb_sum_le : (∑ n ∈ Finset.Icc 1 632, b n) ≤ 11 / 100000000 := by
    dsimp only [b]
    rw [← Finset.sum_div, ← Nat.cast_sum, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast :
        (((∑ n ∈ Finset.Icc 1 632,
          4 * innerEtaHi64.getD (n - 1) 0 * outerGershColNormHi32.getD n 0) * 100000000 : ℕ) : ℝ) ≤
        ((11 * 2 ^ 96 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hprop_bd
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at hcast
  exact pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => by dsimp only [b]; positivity) hb_sum_le 2

/-- **Certified 5D Odd-Parity Hermite–Fourier Table `ℓ²` Perturbation Bound**:
`(∑ jb ∈ headOddIndexSet, (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2)`
`  ≤ (39 / 100000000 : ℝ) ^ 2`. -/
theorem sum_sq_hermiteSignCoeff_sub_tableHermiteApprox_le :
    (∑ jb ∈ headOddIndexSet,
      (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2) ≤
      (39 / 100000000 : ℝ) ^ 2 := by
  have hfull := finset_l2_triangle headFullBox
    (hermiteSignCoeff doublyPeriodicShift) midHermiteApprox tableHermiteApprox
    (by norm_num : (0 : ℝ) ≤ 28 / 100000000)
    (by norm_num : (0 : ℝ) ≤ 11 / 100000000)
    sum_sq_hermiteSignCoeff_sub_midHermiteApprox_le
    sum_sq_midHermiteApprox_sub_tableHermiteApprox_le
  have hsub :
      (∑ jb ∈ headOddIndexSet,
        (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2) ≤
      (∑ jb ∈ headFullBox,
        (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  exact hsub.trans (hfull.trans (le_of_eq (by norm_num)))


end

end TruthMines.RealGrothendieckConstant
