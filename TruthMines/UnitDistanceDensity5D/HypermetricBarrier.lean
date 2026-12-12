import TruthMines.UnitDistanceDensity5D.HypermetricSum

/-!
# The arbitrary-arity integer hypermetric barrier in five dimensions

For distinct points write `S = ∑ bᵢ`, `Q = ∑ bᵢ²`. A negative coefficient costs at least
two units of `Q - S`. The spectral estimate is already strict if the cost reaches four,
or if the sum lies outside the integers 3 through 10. The remaining profiles have a
single negative coefficient, equal to −1, and four through eleven positive unit weights.
For these profiles we use the angular certificate about the negative point.
Finally, completing a square gives the corresponding moment inequality for every integer shift.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity5D

noncomputable section

open Finset

namespace Hypermetric

variable {m : ℕ} {pts : Fin m → Space5} {w : ℝ}

private theorem gap (z : ℤ) : 0 ≤ (z : ℝ)^2 - z := by
  rcases le_or_gt z 0 with hz | hz
  · have : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    linarith [sq_nonneg (z : ℝ)]
  · have : 1 ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    nlinarith

private theorem gap_two {z : ℤ} (hz : z ≠ 0) (ho : z ≠ 1) : 2 ≤ (z : ℝ)^2 - z := by
  rcases le_or_gt z 0 with h | h
  · have : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    nlinarith
  · have : 2 ≤ (z : ℝ) := by exact_mod_cast (show 2 ≤ z by omega)
    nlinarith

private theorem remaining {S Q : ℝ} (hQ : 0 ≤ Q) (hg : 2 ≤ Q-S)
    (hs : dualWeightInf*Q + dualWeightZero*S^2 - S ≤ 0) :
    Q-S < 4 ∧ 2 < S ∧ S < 11 := by
  have hw : 422/10000 ≤ dualWeightZero := le_trans (by norm_num) besselDualOpt_gt_rat.le
  have h : 4675/10000*Q + 422/10000*S^2 - S ≤ 0 := by
    linarith only [hs, mul_le_mul_of_nonneg_right inf_lower.le hQ,
      mul_le_mul_of_nonneg_right hw (sq_nonneg S)]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h, sq_nonneg (S - 5325/844)]
  · linarith only [h, hg, sq_nonneg (S - 2)]
  · linarith only [h, hg, sq_nonneg (S - 11)]

private theorem profile_positive (hinj : Function.Injective pts)
    (b : Fin m → ℤ) (hw : 0 ≤ w) (n : Fin m) (hn : b n = -1)
    (hb : ∀ i, i ≠ n → b i = 0 ∨ b i = 1)
    (hk : (univ.filter fun i => b i = 1).card ∈ Set.Icc 4 11) :
    0 < (hypermetricCut5D pts b hw).dualExpectation := by
  let P := univ.filter fun i => b i = 1
  let X (i : Fin m) := pts i - pts n
  have hne (i : Fin m) (hi : i ∈ P) : X i ≠ 0 := by
    have him := (mem_filter.mp hi).2
    exact sub_ne_zero.mpr (hinj.ne (by rintro rfl; omega))
  have hs := one_negative P ⟨le_trans (by decide : 1 ≤ 4) hk.1, hk.2⟩ X hne
  let F (i j : Fin m) := if i = j then 0 else smooth (dist (X i) (X j))
  let G (i : Fin m) := smooth ‖X i‖
  have he (i j : Fin m) :
      (hypermetricCut5D pts b hw).coeff i j * dualCorrKernel (pts i) (pts j) =
        besselDualOpt * ((if i = n then if j = n then 2 else 0 else 0) +
          (if i ∈ P then if j ∈ P then F i j else 0 else 0) -
          (if i = n then if j ∈ P then G j else 0 else 0) -
          (if j = n then if i ∈ P then G i else 0 else 0)) := by
    dsimp [hypermetricCut5D, dualCorrKernel, F, G, P, X]
    rw [dist_sub_right]
    by_cases hij : i = j
    · subst j
      by_cases hi : i = n
      · subst i
        norm_num [hn, dualNormCorr_zero, mul_comm]
      · rcases hb i hi with he | he <;> simp [hi, he]
    rw [dualNormCorr_of_ne_zero (dist_ne_zero.mpr (hinj.ne hij))]
    by_cases hi : i = n
    · subst i
      rcases hb j (Ne.symm hij) with he | he <;>
        simp [he, hn, hij, Ne.symm hij, smooth, ← dist_eq_norm, dist_comm (pts n) (pts j)]
      ring
    by_cases hj : j = n
    · subst j
      rcases hb i hi with he | he <;> simp [he, hn, hi, smooth, ← dist_eq_norm]
      ring
    rcases hb i hi with hi' | hi' <;> rcases hb j hj with hj' | hj' <;>
      simp [hi', hj', hi, hj, hij, smooth]
  change 0 < ∑ i : Fin m, ∑ j : Fin m,
    (hypermetricCut5D pts b hw).coeff i j * dualCorrKernel (pts i) (pts j)
  simp_rw [he, ← mul_sum]
  refine mul_pos besselDualOpt_pos ?_
  have hF : (∑ i ∈ P, ∑ j ∈ P, F i j) =
      ∑ i, if i ∈ P then ∑ j, if j ∈ P then F i j else 0 else 0 := by
    simp [P, sum_filter]
  have hG : (∑ i ∈ P, G i) = ∑ i, if i ∈ P then G i else 0 := by
    simp [P, sum_filter]
  change 2*(∑ i ∈ P, G i) < 2 + ∑ i ∈ P, ∑ j ∈ P, F i j at hs
  rw [hF, hG] at hs
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
    sum_ite_irrel, sum_const_zero]
  linarith only [hs]

private theorem positive (hinj : Function.Injective pts)
    (b : Fin m → ℤ) (hw : 0 ≤ w) (n : Fin m) (hn : b n < 0) :
    0 < (hypermetricCut5D pts b hw).dualExpectation := by
  let S := ∑ i, (b i : ℝ)
  let Q := ∑ i, (b i : ℝ)^2
  by_cases hs : 0 < dualWeightInf*Q + dualWeightZero*S^2 - S
  · exact lt_of_lt_of_le (mul_pos besselDualOpt_pos hs)
      (hypermetricCut5D_dualExpectation_ge_of_injective hinj b hw)
  let f (i : Fin m) := (b i : ℝ)^2 - b i
  have hf (i : Fin m) (_ : i ∈ univ.erase n) : 0 ≤ f i := gap _
  have hn' : 2 ≤ f n := gap_two (by omega) (by omega)
  have he : f n + (∑ i ∈ univ.erase n, f i) = Q-S := by
    rw [add_sum_erase _ _ (mem_univ n)]
    dsimp [f, Q, S]
    rw [sum_sub_distrib]
  have hu : f n ≤ Q-S := by linarith only [he, sum_nonneg hf]
  have ⟨hl, hlo, hhi⟩ := remaining (show 0 ≤ Q from sum_nonneg fun _ _ => sq_nonneg _)
    (hn'.trans hu) (le_of_not_gt hs)
  have hn1 : b n = -1 := by
    by_contra h
    have h' : (b n : ℝ) ≤ -2 := by exact_mod_cast (show b n ≤ -2 by omega)
    dsimp [f] at hu
    nlinarith only [h', hu, hl]
  have hb (i : Fin m) (hi : i ≠ n) : b i = 0 ∨ b i = 1 := by
    by_contra! h
    have h' : 2 ≤ f i := gap_two h.1 h.2
    have hle := single_le_sum hf (mem_erase.mpr ⟨hi, mem_univ i⟩)
    linarith only [h', hle, hn', he, hl]
  refine profile_positive hinj b hw n hn1 hb ?_
  have hcard : S = ((univ.filter fun i => b i = 1).card : ℝ) - 1 := by
    calc S = ∑ i, ((if b i = 1 then (1 : ℝ) else 0) - (if i = n then 1 else 0)) := by
            refine sum_congr rfl fun i _ => ?_
            by_cases hi : i = n
            · subst i; norm_num [hn1]
            · rcases hb i hi with h | h <;> simp [h, hi]
      _ = _ := by rw [sum_sub_distrib, ← sum_filter]; simp
  rw [hcard] at hlo hhi
  have h₁ : 3 < (univ.filter fun i => b i = 1).card := by
    exact_mod_cast (show 3 < ((univ.filter fun i => b i = 1).card : ℝ) by linarith)
  have h₂ : (univ.filter fun i => b i = 1).card < 12 := by
    exact_mod_cast (show ((univ.filter fun i => b i = 1).card : ℝ) < 12 by linarith)
  exact ⟨h₁, Nat.le_of_lt_succ h₂⟩

private theorem nonnegative (pts : Fin m → Space5) (b : Fin m → ℤ) (hw : 0 ≤ w) :
    0 ≤ (hypermetricCut5D pts b hw).dualExpectation := by
  obtain ⟨k, _, p, hinj, c, he, _⟩ := exists_injective_hypermetric_eq pts b hw
  rw [he]
  by_cases h : ∀ i, 0 ≤ c i
  · unfold AvoidingCut5D.dualExpectation hypermetricCut5D
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg ?_ (dualCorrKernel_nonneg _ _)
    dsimp only
    split
    · exact gap _
    · exact mul_nonneg (by exact_mod_cast h i) (by exact_mod_cast h j)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact (positive hinj c hw i hi).le

end Hypermetric

/-- On distinct points every integer profile with a negative coefficient has strictly
positive expectation, regardless of the coefficient sum. -/
theorem hypermetricCut5D_dualExpectation_pos_of_negative {m : ℕ} {pts : Fin m → Space5}
    (hinj : Function.Injective pts) (b : Fin m → ℤ) {w : ℝ} (hw : 0 ≤ w)
    (hneg : ∃ i, b i < 0) : 0 < (hypermetricCut5D pts b hw).dualExpectation := by
  obtain ⟨i, hi⟩ := hneg
  exact Hypermetric.positive hinj b hw i hi

/-- The Bessel witness satisfies every pure integer hypermetric cut
`(∑ bᵢ Xᵢ)(∑ bᵢ Xᵢ - 1) ≥ 0`, allowing arbitrary finite tuples and repeated points. -/
theorem hypermetricCut5D_dualExpectation_nonneg {m : ℕ}
    (pts : Fin m → Space5) (b : Fin m → ℤ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ (hypermetricCut5D pts b hw).dualExpectation :=
  Hypermetric.nonnegative pts b hw

private theorem shifted_nonneg {m : ℕ} (pts : Fin m → Space5) (b : Fin m → ℤ)
    (t : ℤ) (ht : 0 ≤ t) :
    0 ≤ (∑ i, ∑ j, (b i : ℝ) * b j * dualCorrKernel (pts i) (pts j)) -
      (2*(t : ℝ)+1)*besselDualOpt*(∑ i, (b i : ℝ)) + (t : ℝ)*(t+1) := by
  have he := hypermetricCut5D_dualExpectation_eq pts b (w := 1) zero_le_one
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simpa [he] using hypermetricCut5D_dualExpectation_nonneg pts b (w := 1) zero_le_one
  obtain ⟨k, _, p, hinj, c, hE, hS⟩ :=
    exists_injective_hypermetric_eq pts b (w := 1) zero_le_one
  let Q := ∑ i, (c i : ℝ)^2
  let S := ∑ i, (c i : ℝ)
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hQS : S ≤ Q := sum_le_sum fun i _ => sub_nonneg.mp (Hypermetric.gap (c i))
  have hs : 46/100*S ≤ dualWeightInf*Q := by
    linarith only [mul_le_mul_of_nonneg_right Hypermetric.inf_lower.le hQ, hQS, hQ]
  have h := hypermetricCut5D_dualExpectation_ge_of_injective hinj c (w := 1) zero_le_one
  change besselDualOpt*(dualWeightInf*Q + besselDualOpt*S^2 - S) ≤ _ at h
  rw [← hE, he, hS] at h
  rw [hS]
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  linarith only [h, ht', mul_le_mul_of_nonneg_left hs besselDualOpt_pos.le,
    sq_nonneg (besselDualOpt*S - t - 27/100)]

/-- The first and second moments of the witness also satisfy every integer translate
`(Z-t)(Z-t-1) ≥ 0` of the hypermetric inequality, where `Z = ∑ bᵢ Xᵢ`.
This evaluates the constant term separately from the homogeneous cut dual. -/
theorem shiftedHypermetric5D_dualExpectation_nonneg {m : ℕ}
    (pts : Fin m → Space5) (b : Fin m → ℤ) (t : ℤ) :
    0 ≤ (∑ i, ∑ j, (b i : ℝ) * b j * dualCorrKernel (pts i) (pts j)) -
      (2*(t : ℝ)+1)*besselDualOpt*(∑ i, (b i : ℝ)) + (t : ℝ)*(t+1) := by
  rcases le_or_gt 0 t with ht | ht
  · exact shifted_nonneg pts b t ht
  have h := shifted_nonneg pts (fun i => -b i) (-t-1) (by omega)
  simp only [Int.cast_neg, Int.cast_sub, Int.cast_one, neg_mul_neg, sum_neg_distrib] at h
  linarith only [h]

end

end TruthMines.UnitDistanceDensity5D
