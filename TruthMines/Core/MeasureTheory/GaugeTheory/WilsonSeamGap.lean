module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
public import Mathlib.Tactic.Linarith

/-!
# A transfer gap from temporal partition ratios

A coarse representation can preserve partition functions without carrying
a positive transfer operator or a matching theory of observables. It suffices
to estimate the temporal doubling defect with fixed spatial periods. The
multiplicative constant and the onset of decay can depend on those periods.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamGap

open Filter Set WilsonTransfer

variable {ι : Type*} {lam : ι → ℝ}

/-- A nonnegative summable spectrum with positive trace has a top level. -/
theorem exists_top {A : ℝ} (hs : HasSum lam A) (ha : 0 < A)
    (hn : ∀ k, 0 ≤ lam k) :
    ∃ i, 0 < lam i ∧ ∀ j, lam j ≤ lam i := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, 0 < lam k := by
    by_contra! h
    have hz : lam = fun _ => 0 := funext fun j => le_antisymm (h j) (hn j)
    rw [hz] at hs
    exact ha.ne' (hs.unique hasSum_zero)
  have he : ∀ᶠ i in cofinite, lam i < lam k :=
    hs.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hk)
  have hf := eventually_cofinite.mp he
  let s := hf.toFinset
  have hm (j : ι) : j ∈ s ↔ lam k ≤ lam j := by simp [s]
  obtain ⟨i, hi, h⟩ := s.exists_max_image lam ⟨k, (hm k).mpr le_rfl⟩
  refine ⟨i, hk.trans_le ((hm i).mp hi), fun j => ?_⟩
  by_cases hj : j ∈ s
  · exact h j hj
  · exact (le_of_not_ge (mt (hm j).mpr hj)).trans ((hm i).mp hi)

/-- A defect estimate at one pair of periods bounds each non-leading
weight, including weights in nontrivial electric sectors. -/
theorem level_bound {A B ε : ℝ} {i j : ι} {T : ℕ}
    (hn : ∀ k, 0 ≤ lam k) (ht : ∀ k, lam k ≤ lam i) (hj : j ≠ i)
    (ha : HasSum (fun k => lam k ^ T) A) (hb : HasSum (fun k => lam k ^ (2*T)) B)
    (hp : 0 < A) (he : 0 ≤ ε) (hd : A^2 ≤ (1+ε)*B) :
    lam j ^ T ≤ ε * lam i ^ T := by
  classical
  have hba : B ≤ lam i ^ T * A := by
    apply le_of_tendsto_of_tendsto hb (ha.mul_left (lam i ^ T))
    apply Eventually.of_forall
    intro s
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn k) (ht k) T) (pow_nonneg (hn k) T)
  have hpair : lam j ^ T + lam i ^ T ≤ A := by
    have h := ha.summable.sum_le_tsum ({j,i} : Finset ι)
      (fun k _ => pow_nonneg (hn k) T)
    rwa [ha.tsum_eq, Finset.sum_pair hj] at h
  have hA : A ≤ (1+ε) * lam i ^ T := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, ← sq]
    exact hd.trans (mul_le_mul_of_nonneg_left hba (by linarith))
  linarith

/-- A fixed prefactor disappears along arbitrarily long time cylinders. -/
theorem rate_of_powers {x y C : ℝ} (hy : 0 ≤ y)
    (h : ∀ᶠ n : ℕ in atTop, x^n ≤ C * y^n) : x ≤ y := by
  by_contra! hxy
  have hp : 0 < x := hy.trans_lt hxy
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hy hp.le)
    ((div_lt_one hp).mpr hxy)).const_mul C
  have hz : (1 : ℝ) ≤ C * 0 := by
    apply ge_of_tendsto ht
    filter_upwards [h] with n hn
    rw [div_pow, ← mul_div_assoc]
    exact (one_le_div (pow_pos hp n)).mpr hn
  linarith

/-- A partition-only hypothesis on the original 4D Wilson law implies
a quantitative spectral bound on the whole physical Hilbert basis.
Choose D to include any fixed blocking and temporal divisibility factors.
The input can be obtained by two-cut comparison of effective densities
even in the absence of reflection positivity of those densities. -/
theorem wilson_gap (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {β : ℝ} (hβ : 0 ≤ β) (D : ℕ) [NeZero D] {q C : ℝ}
    (hq : 0 ≤ q) (h1 : q < 1) (hc : 0 ≤ C)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (partitionFunction N (Fin.cons (D*n) S) β)^2 ≤
        (1+C*q^n) * partitionFunction N (Fin.cons (2*(D*n)) S) β) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N))) (lam : ι → ℝ) (i : ι),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, spatialPhysicalWilsonTransfer (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      0 < lam i ∧ ∀ j, j ≠ i → lam j ^ D ≤ q * lam i ^ D ∧ lam j < lam i := by
  obtain ⟨ι, e, lam, hn, hspec, hsum⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  have hs := hsum 1
  simp only [pow_one] at hs
  obtain ⟨i, hi, htop⟩ := exists_top hs (partitionFunction_pos _ _ _) hn
  refine ⟨ι, e, lam, i, hn, hspec, hi, fun j hj => ?_⟩
  have bound : lam j ^ D ≤ q * lam i ^ D := by
    apply rate_of_powers (C := C)
      (mul_nonneg hq (pow_nonneg (hn i) D))
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hb hpos
    have : NeZero n := ⟨hpos.ne'⟩
    have h := level_bound hn htop hj (hsum (D*n)) (hsum (2*(D*n)))
      (partitionFunction_pos _ _ _) (mul_nonneg hc (pow_nonneg hq n)) hb
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    exact h
  refine ⟨bound, ?_⟩
  by_contra! hj'
  exact (not_lt_of_ge (pow_le_pow_left₀ (hn i) hj' D))
    (bound.trans_lt (mul_lt_of_lt_one_left (pow_pos hi D) h1))

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamGap
