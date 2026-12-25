module

public import TruthMines.Results.PolyaEigenvalueConjecture.BesselZeroAndWeylConstants

/-!
# Discrete spectra and Neumann counting inequalities

The forest estimate uses the equivalence between strict and inclusive counting
to pass from an upper bound on the first Riesz mean to a strict counting bound.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter MeasureTheory Set

@[expose] public section

namespace TruthMines.Results.PolyaEigenvalueConjecture

noncomputable section

/-! ## Section 1. Discrete Spectra, Counting Functions, and Riesz Means -/

@[simp]
lemma mem_sublevelFinset_iff {S : DiscreteSpectrum} {lam : ℝ} {k : ℕ} :
    k ∈ sublevelFinset S lam ↔ S.eig k ≤ lam := by
  simp [sublevelFinset]

@[simp]
lemma mem_strictSublevelFinset_iff {S : DiscreteSpectrum} {lam : ℝ} {k : ℕ} :
    k ∈ strictSublevelFinset S lam ↔ S.eig k < lam := by
  simp [strictSublevelFinset]

private lemma finset_eq_range_card_of_downward_closed (F : Finset ℕ)
    (hdown : ∀ {a b : ℕ}, a ≤ b → b ∈ F → a ∈ F) :
    F = Finset.range F.card := by
  refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) (by simp)
  rw [Finset.mem_range]
  by_contra hge
  have hsub : Finset.range (c + 1) ⊆ F := fun a ha =>
    hdown (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hc
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  omega

lemma sublevelFinset_eq_range (S : DiscreteSpectrum) (lam : ℝ) :
    sublevelFinset S lam = Finset.range (countingFn S lam) := by
  unfold countingFn
  refine finset_eq_range_card_of_downward_closed _ (fun hab hb => ?_)
  rw [mem_sublevelFinset_iff] at hb ⊢
  exact (S.eig_mono hab).trans hb

lemma strictSublevelFinset_eq_range (S : DiscreteSpectrum) (lam : ℝ) :
    strictSublevelFinset S lam = Finset.range (strictCountingFn S lam) := by
  unfold strictCountingFn
  refine finset_eq_range_card_of_downward_closed _ (fun hab hb => ?_)
  rw [mem_strictSublevelFinset_iff] at hb ⊢
  exact lt_of_le_of_lt (S.eig_mono hab) hb

lemma eig_le_iff_lt_countingFn {S : DiscreteSpectrum} {lam : ℝ} {k : ℕ} :
    S.eig k ≤ lam ↔ k < countingFn S lam := by
  rw [← mem_sublevelFinset_iff, sublevelFinset_eq_range, Finset.mem_range]

lemma lt_eig_iff_countingFn_le {S : DiscreteSpectrum} {lam : ℝ} {k : ℕ} :
    lam < S.eig k ↔ countingFn S lam ≤ k := by
  rw [← not_le, eig_le_iff_lt_countingFn, not_lt]

lemma eig_lt_iff_lt_strictCountingFn {S : DiscreteSpectrum} {lam : ℝ} {k : ℕ} :
    S.eig k < lam ↔ k < strictCountingFn S lam := by
  rw [← mem_strictSublevelFinset_iff, strictSublevelFinset_eq_range, Finset.mem_range]

lemma le_eig_iff_strictCountingFn_le {S : DiscreteSpectrum} {lam : ℝ} {k : ℕ} :
    lam ≤ S.eig k ↔ strictCountingFn S lam ≤ k := by
  rw [← not_lt, eig_lt_iff_lt_strictCountingFn, not_lt]

lemma strictCountingFn_le_countingFn (S : DiscreteSpectrum) (lam : ℝ) :
    strictCountingFn S lam ≤ countingFn S lam :=
  Finset.card_le_card (fun _ hk =>
    mem_sublevelFinset_iff.mpr (le_of_lt (mem_strictSublevelFinset_iff.mp hk)))

/-- Exact local constancy of `countingFn S` just below `lam`: there exists `t₀ < lam` such that
`countingFn S t = strictCountingFn S lam` for every `t ∈ (t₀, lam)`. -/
lemma exists_left_neighborhood_countingFn_eq_strictCountingFn
    (S : DiscreteSpectrum) {lam : ℝ} (hlam : 0 < lam) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < lam ∧
      ∀ t ∈ Set.Ioo t₀ lam, countingFn S t = strictCountingFn S lam := by
  let K := strictCountingFn S lam
  have hlam_le_K : lam ≤ S.eig K := le_eig_iff_strictCountingFn_le.mpr le_rfl
  by_cases hK : K = 0
  · refine ⟨0, le_rfl, hlam, fun t ht => ?_⟩
    have ht_lt : t < S.eig 0 := lt_of_lt_of_le ht.2 (hK ▸ hlam_le_K)
    have hle0 : countingFn S t ≤ 0 := lt_eig_iff_countingFn_le.mp ht_lt
    omega
  · have hKm1_lt : K - 1 < K := by omega
    have heig_lt : S.eig (K - 1) < lam := eig_lt_iff_lt_strictCountingFn.mpr hKm1_lt
    refine ⟨S.eig (K - 1), S.eig_nonneg (K - 1), heig_lt, fun t ht => ?_⟩
    have hge : K ≤ countingFn S t := by
      have : K - 1 < countingFn S t := eig_le_iff_lt_countingFn.mp (le_of_lt ht.1)
      omega
    have hle : countingFn S t ≤ K :=
      lt_eig_iff_countingFn_le.mp (lt_of_lt_of_le ht.2 hlam_le_K)
    exact le_antisymm hle hge

/-- Pólya's Neumann conjecture (`α = 1`). -/
def SatisfiesNeumannPolya (S : DiscreteSpectrum) : Prop :=
  SatisfiesNeumannPolyaScaled S 1

/-- **Neumann Three-Way Equivalence (`N⁻(λ)` ↔ `N(λ)` ↔ Eigenvalue Upper Bound)**:
For any Neumann discrete spectrum (`S.eig 0 = 0`) and any `α > 0`, the `α`-scaled lower bound on
the strict counting function `N⁻(λ)` (`λ > 0`), the `α`-scaled lower bound on the inclusive
counting function `N(λ)` (`λ > 0`), and the eigenvalue upper bound
`α C_W(d) |Ω| μ_{k+1}^{d/2} ≤ k` (`∀ k ≥ 1`) are pairwise equivalent. -/
theorem neumannPolyaScaled_equivalences
    (S : DiscreteSpectrum) (hzero : S.eig 0 = 0) {α : ℝ} (hα : 0 < α) :
    (SatisfiesNeumannPolyaScaled S α ↔
      ∀ lam : ℝ, 0 < lam →
        α * weylConstant S.dim * S.vol * lam ^ ((S.dim : ℝ) / 2) ≤ (countingFn S lam : ℝ)) ∧
    (SatisfiesNeumannPolyaScaled S α ↔
      ∀ k : ℕ, 1 ≤ k →
        α * weylConstant S.dim * S.vol * (S.eig k) ^ ((S.dim : ℝ) / 2) ≤ (k : ℝ)) := by
  have hd_pos : 0 < (S.dim : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (S.dim : ℝ) := by exact_mod_cast S.one_le_dim
    linarith
  have hcoef_pos : 0 < α * weylConstant S.dim * S.vol :=
    mul_pos (mul_pos hα (weylConstant_pos S.dim)) S.vol_pos
  have h_strict_to_incl : SatisfiesNeumannPolyaScaled S α →
      ∀ lam : ℝ, 0 < lam →
        α * weylConstant S.dim * S.vol * lam ^ ((S.dim : ℝ) / 2) ≤ (countingFn S lam : ℝ) := by
    intro h lam hlam
    exact (h lam hlam).trans (by exact_mod_cast strictCountingFn_le_countingFn S lam)
  have h_incl_to_strict :
      (∀ lam : ℝ, 0 < lam →
        α * weylConstant S.dim * S.vol * lam ^ ((S.dim : ℝ) / 2) ≤ (countingFn S lam : ℝ)) →
      SatisfiesNeumannPolyaScaled S α := by
    intro h lam hlam
    obtain ⟨t₀, ht₀_nn, ht₀_lt, hconst⟩ :=
      exists_left_neighborhood_countingFn_eq_strictCountingFn S hlam
    by_contra hgt
    push Not at hgt
    let f : ℝ → ℝ := fun t => α * weylConstant S.dim * S.vol * t ^ ((S.dim : ℝ) / 2)
    have hcont : ContinuousAt f lam := by
      refine continuousAt_const.mul ?_
      exact ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hlam))
    have hev : ∀ᶠ t in 𝓝 lam, (strictCountingFn S lam : ℝ) < f t :=
      hcont.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    let t := max ((t₀ + lam) / 2) (lam - ε / 2)
    have ht_lt_lam : t < lam := max_lt (by linarith) (by linarith)
    have ht_gt_t₀ : t₀ < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht_pos : 0 < t := lt_of_le_of_lt ht₀_nn ht_gt_t₀
    have ht_dist : dist t lam < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : lam - ε / 2 ≤ t := le_max_right _ _
      linarith
    have hft_gt : (strictCountingFn S lam : ℝ) < f t := hball ht_dist
    have hft_le : f t ≤ (countingFn S t : ℝ) := h t ht_pos
    rw [hconst t ⟨ht_gt_t₀, ht_lt_lam⟩] at hft_le
    linarith
  have h_strict_to_eig : SatisfiesNeumannPolyaScaled S α →
      ∀ k : ℕ, 1 ≤ k →
        α * weylConstant S.dim * S.vol * (S.eig k) ^ ((S.dim : ℝ) / 2) ≤ (k : ℝ) := by
    intro h k hk1
    rcases eq_or_lt_of_le (S.eig_nonneg k) with heq0 | hpos_k
    · rw [← heq0, Real.zero_rpow (ne_of_gt hd_pos), mul_zero]
      positivity
    · have hle_k : strictCountingFn S (S.eig k) ≤ k :=
        le_eig_iff_strictCountingFn_le.mp le_rfl
      exact (h (S.eig k) hpos_k).trans (by exact_mod_cast hle_k)
  have h_eig_to_strict :
      (∀ k : ℕ, 1 ≤ k →
        α * weylConstant S.dim * S.vol * (S.eig k) ^ ((S.dim : ℝ) / 2) ≤ (k : ℝ)) →
      SatisfiesNeumannPolyaScaled S α := by
    intro h lam hlam
    let K := strictCountingFn S lam
    have h0_lt : 0 < K := by
      rw [← eig_lt_iff_lt_strictCountingFn, hzero]
      exact hlam
    have hK1 : 1 ≤ K := by omega
    have hlam_le : lam ≤ S.eig K := le_eig_iff_strictCountingFn_le.mpr le_rfl
    have hrpow_le : lam ^ ((S.dim : ℝ) / 2) ≤ (S.eig K) ^ ((S.dim : ℝ) / 2) :=
      Real.rpow_le_rpow (le_of_lt hlam) hlam_le (le_of_lt hd_pos)
    calc α * weylConstant S.dim * S.vol * lam ^ ((S.dim : ℝ) / 2)
        ≤ α * weylConstant S.dim * S.vol * (S.eig K) ^ ((S.dim : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hcoef_pos)
      _ ≤ (K : ℝ) := h K hK1
  exact ⟨⟨h_strict_to_incl, h_incl_to_strict⟩, ⟨h_strict_to_eig, h_eig_to_strict⟩⟩

end

end TruthMines.Results.PolyaEigenvalueConjecture

end
