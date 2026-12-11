import TruthMines.BapatQPermanent.Scan

/-!
# Certificate for an integer matrix of order 272

The data are two Gaussian integers per row. The hypotheses use only row
lengths and two polynomial norms. They are checked independently in the
accompanying exact-arithmetic experiment.
-/

noncomputable section

namespace TruthMines.BapatQPermanent

open TruthMines.CholletBipartiteCorrelations

variable {n : ℕ}

def complexRows (z : Fin n → Bool → ℤ × ℤ) (i : Fin n) (k : Bool) : ℂ :=
  ⟨8 * (z i k).1, 8 * (z i k).2⟩

def entries (z : Fin n → Bool → ℤ × ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => 128 * (∑ k, ((z i k).1 * (z j k).1 + (z i k).2 * (z j k).2)) +
    if i = j then 1 else 0

theorem entries_cast (z : Fin n → Bool → ℤ × ℤ) :
    (entries z).map Int.cast = realGram (complexRows z) + (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases h : i = j <;>
    simp [entries, realGram, complexRows, gram, Complex.mul_re, h] <;> ring

private theorem off_diagonal {A : Matrix (Fin n) (Fin n) ℝ} {q : ℝ}
    (h : realQPermanent A 1 < realQPermanent A q) : ∃ i j, i ≠ j ∧ A i j ≠ 0 := by
  by_contra! hn
  refine h.ne ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases he : ∀ i, σ i = i
  · have hi : inversions σ = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [he i, he j]
      split
      · next hh => exact (hh.1.not_gt hh.2).elim
      · rfl
    rw [hi, pow_zero, pow_zero]
  · push Not at he
    obtain ⟨i, hi⟩ := he
    have hz : ∏ j, A (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hn _ _ hi)
    rw [hz, mul_zero, mul_zero]

def inflation (v : Fin n → Bool → ℂ) : ℝ :=
  ∏ i, (1 + 1 / realGram v i i)

private theorem margin {p w d : ℝ}
    (h : 1001 * 36856 * p * d ≤ 2000 * w) :
    1001 / 1000 * (272 * 271) * (d * p) ≤ 2 * (2 * w) := by
  linarith

/-- A finite norm certificate for the specified matrix and interval. -/
theorem certificate (z : Fin 272 → Bool → ℤ × ℤ)
    (hd : ∀ i, 0 < realGram (complexRows z) i i)
    (hp : 0 < fischerNormSq ((scan (complexRows z)).full))
    (hw : 1001 * 36856 * fischerNormSq ((scan (complexRows z)).full) *
      inflation (complexRows z) ≤ 2000 * fischerNormSq ((scan (complexRows z)).both)) :
    let A : Matrix (Fin 272) (Fin 272) ℝ := (entries z).map Int.cast
    A.PosDef ∧ (∃ i j, i ≠ j ∧ A i j ≠ 0) ∧
      StrictAntiOn (realQPermanent A) (Set.Icc (24999999 / 25000000) 1) ∧
      10000001 / 10000000 * realQPermanent A 1 < realQPermanent A (24999999 / 25000000) := by
  dsimp only
  rw [entries_cast]
  rw [(scan_polynomials _).1] at hp hw
  rw [(scan_polynomials _).2] at hw
  let v := complexRows z
  have ha := realGram_posDef v
  have hb := diagonal_bound (paired v) (paired_gram v) hd
  have hm := signedSum_mono (paired v) (paired_gram v)
  rw [signedSum_gram _ (paired_gram v)] at hm
  rw [realQPermanent_one_gram _ (paired_gram v)] at hb
  have hl := pure_bound (show 0 < 272 by decide) v
  rw [binary_mass] at hl
  have hs := (mul_le_mul_of_nonneg_left hb.2 (show (0 : ℝ) ≤ 1001 / 1000 * (272 * 271)
    by positivity)).trans ((margin hw).trans (hl.trans hm))
  have h := order_272_comparison ha.posSemidef (hp.trans_le hb.1) hs
  have hc := h.1 (show (24999999 / 25000000 : ℝ) ∈ Set.Icc (24999999 / 25000000) 1 by
    norm_num) (show (1 : ℝ) ∈ Set.Icc (24999999 / 25000000) 1 by norm_num) (by norm_num)
  exact ⟨ha, off_diagonal hc, h⟩

private theorem inversions_fix_zero (σ : Equiv.Perm (Fin n)) :
    inversions (Equiv.Perm.decomposeFin.symm (0, σ)) = inversions σ := by
  simp only [inversions, Fin.sum_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ]
  simp

/-- A leading identity entry preserves the full inversion-weighted polynomial. -/
theorem pad_zero (z : Fin n → Bool → ℤ × ℤ) :
    realQPermanent ((entries (n := n + 1) (Fin.cons 0 z)).map Int.cast) =
      realQPermanent ((entries z).map Int.cast) := by
  funext q
  unfold realQPermanent
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
    Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [inversions_fix_zero, Fin.prod_univ_succ]
    simp [entries, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro σ _
    rw [Fin.prod_univ_succ]
    simp [entries, Equiv.Perm.decomposeFin_symm_apply_zero, hi]
  · simp

/-- The very same polynomial occurs at each larger order. -/
theorem lift_counterexample {q : ℝ} (z : Fin n → Bool → ℤ × ℤ)
    (h : realQPermanent ((entries z).map Int.cast) 1 <
      realQPermanent ((entries z).map Int.cast) q) {N : ℕ} (hN : n ≤ N) :
    ∃ H : Matrix (Fin N) (Fin N) ℤ, (H.map Int.cast : Matrix _ _ ℝ).PosDef ∧
      (∃ i j, i ≠ j ∧ H i j ≠ 0) ∧
      realQPermanent (H.map Int.cast) = realQPermanent ((entries z).map Int.cast) := by
  have exist : ∃ w : Fin N → Bool → ℤ × ℤ,
      realQPermanent ((entries w).map Int.cast) = realQPermanent ((entries z).map Int.cast) := by
    induction hN with
    | refl => exact ⟨z, rfl⟩
    | step _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨Fin.cons 0 w, (pad_zero w).trans hw⟩
  obtain ⟨w, hw⟩ := exist
  rw [← hw] at h
  refine ⟨entries w, ?_, ?_, hw⟩
  · rw [entries_cast]
    exact realGram_posDef _
  · simpa using off_diagonal h

end TruthMines.BapatQPermanent
