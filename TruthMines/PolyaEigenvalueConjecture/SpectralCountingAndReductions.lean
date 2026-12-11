import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TruthMines.Core.BetaIntegral
import TruthMines.PolyaEigenvalueConjecture.BesselZeroAndWeylConstants

/-!
# Spectral Counting Functions, Pólya Equivalences, Aizenman–Lieb Lifting, and Laptev Products

This module develops the non-weakening spectral counting and Riesz-mean framework for Pólya's
Dirichlet and Neumann eigenvalue conjectures across all Euclidean dimensions `d ≥ 1`:

* **Discrete Spectra, Counting Functions, and Riesz Means (`DiscreteSpectrum`)**:
  models discrete monotone unbounded non-negative eigenvalue sequences `0 ≤ eig 0 ≤ eig 1 ≤ ⋯` on a
  `d`-dimensional domain of volume `vol > 0`, proves downward-closedness
  `sublevelFinset S lam = Finset.range (countingFn S lam)` and
  `strictSublevelFinset S lam = Finset.range (strictCountingFn S lam)`, and constructs concrete
  `1`-dimensional Dirichlet and Neumann interval spectra satisfying Pólya's inequalities.
* **Three-Way Counting / Strict-Counting / Eigenvalue Equivalences**:
  proves the exact equivalence between `α`-scaled Dirichlet Pólya counting bounds and eigenvalue
  lower bounds (`dirichletPolyaScaled_iff_eigenvalue_lower`), and the three-way equivalence between
  `α`-scaled Neumann counting bounds `N(λ)`, strict counting bounds `N⁻(λ)`, and eigenvalue upper
  bounds (`neumannPolyaScaled_tfae`).
* **Homothety Invariance and Pólya (1961) Congruent-Tiling Reductions**:
  proves exact scale invariance of counting functions, Riesz means, and `α`-scaled Pólya predicates
  under domain homothety `c • Ω`, together with Pólya's 1961 asymptotic packing/covering tiling
  theorems (`polya_tiling_dirichlet`, `polya_tiling_neumann`).
* **Aizenman–Lieb Beta-Integral Riesz-Mean Lifting and Laptev's (1997) Cartesian Product Theorem**:
  uses `TruthMines.Core.BetaIntegral.real_betaIntegral_eq` to prove the exact Aizenman–Lieb
  integral identity and semiclassical monotonicity (`aizenman_lieb_dirichlet_lifting`,
  `aizenman_lieb_neumann_lifting`), and deduces both Laptev's Dirichlet product theorem
  (`laptev_product_dirichlet_polya`: for `d₁ ≥ 2`, if `S₁` satisfies Dirichlet Pólya and `S₂`
  satisfies Riesz-`1` Berezin–Li–Yau, then `S₁ × S₂` satisfies Dirichlet Pólya) and its Neumann
  dual (`laptev_product_neumann_scaled`: for `d₁ ≥ 2`, if `S₁` satisfies `α₁`-scaled Neumann Pólya
  and `S₂` satisfies `α₂`-scaled Riesz-`1` Kröger, then `S₁ × S₂` satisfies `(α₁ * α₂)`-scaled
  Neumann Pólya).
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter MeasureTheory Set

namespace TruthMines.PolyaEigenvalueConjecture

noncomputable section

/-! ## Section 1. Discrete Spectra, Counting Functions, and Riesz Means -/

/-- A discrete monotone unbounded non-negative Laplacian eigenvalue sequence on a `d`-dimensional
domain (`d ≥ 1`) of volume `vol > 0`, indexed with multiplicity from `0`. -/
structure DiscreteSpectrum where
  dim : ℕ
  one_le_dim : 1 ≤ dim
  vol : ℝ
  vol_pos : 0 < vol
  eig : ℕ → ℝ
  eig_nonneg : ∀ k : ℕ, 0 ≤ eig k
  eig_mono : Monotone eig
  eig_tendsto : Tendsto eig atTop atTop

lemma finite_sublevel (S : DiscreteSpectrum) (lam : ℝ) :
    ({k : ℕ | S.eig k ≤ lam} : Set ℕ).Finite := by
  obtain ⟨B, hB⟩ := (tendsto_atTop.mp S.eig_tendsto (lam + 1)).exists_forall_of_atTop
  refine (Set.finite_Iio B).subset (fun k hk => ?_)
  change S.eig k ≤ lam at hk
  by_contra hge
  have hlt : lam + 1 ≤ S.eig k := hB k (not_lt.mp hge)
  linarith

lemma finite_strictSublevel (S : DiscreteSpectrum) (lam : ℝ) :
    ({k : ℕ | S.eig k < lam} : Set ℕ).Finite :=
  (finite_sublevel S lam).subset (fun _ (hk : S.eig _ < lam) => le_of_lt hk)

/-- Finite index set `{k : ℕ | S.eig k ≤ lam}`. -/
def sublevelFinset (S : DiscreteSpectrum) (lam : ℝ) : Finset ℕ :=
  (finite_sublevel S lam).toFinset

/-- Finite index set `{k : ℕ | S.eig k < lam}`. -/
def strictSublevelFinset (S : DiscreteSpectrum) (lam : ℝ) : Finset ℕ :=
  (finite_strictSublevel S lam).toFinset

/-- Inclusive eigenvalue counting function `N(λ) = #{k : S.eig k ≤ λ}`. -/
def countingFn (S : DiscreteSpectrum) (lam : ℝ) : ℕ :=
  (sublevelFinset S lam).card

/-- Strict eigenvalue counting function `N⁻(λ) = #{k : S.eig k < λ}`. -/
def strictCountingFn (S : DiscreteSpectrum) (lam : ℝ) : ℕ :=
  (strictSublevelFinset S lam).card

/-- Riesz mean of order `γ ≥ 0`: `R_γ(λ) = ∑_{S.eig k ≤ λ} (λ - S.eig k)^γ`. -/
def rieszMean (S : DiscreteSpectrum) (γ lam : ℝ) : ℝ :=
  ∑ k ∈ sublevelFinset S lam, (lam - S.eig k) ^ γ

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

lemma countingFn_mono (S : DiscreteSpectrum) : Monotone (countingFn S) :=
  fun _ _ hab => Finset.card_le_card (fun _ hk =>
    mem_sublevelFinset_iff.mpr ((mem_sublevelFinset_iff.mp hk).trans hab))

lemma strictCountingFn_mono (S : DiscreteSpectrum) : Monotone (strictCountingFn S) :=
  fun _ _ hab => Finset.card_le_card (fun _ hk =>
    mem_strictSublevelFinset_iff.mpr (lt_of_lt_of_le (mem_strictSublevelFinset_iff.mp hk) hab))

lemma countingFn_eq_zero_of_neg (S : DiscreteSpectrum) {lam : ℝ} (hlam : lam < 0) :
    countingFn S lam = 0 := by
  unfold countingFn
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  linarith [S.eig_nonneg k, mem_sublevelFinset_iff.mp hk]

lemma rieszMean_zero (S : DiscreteSpectrum) (lam : ℝ) :
    rieszMean S 0 lam = (countingFn S lam : ℝ) := by
  unfold rieszMean countingFn
  simp

lemma rieszMean_nonneg (S : DiscreteSpectrum) {γ : ℝ} ( lam : ℝ) :
    0 ≤ rieszMean S γ lam := by
  unfold rieszMean
  refine Finset.sum_nonneg (fun k hk => ?_)
  exact Real.rpow_nonneg (sub_nonneg.mpr (mem_sublevelFinset_iff.mp hk)) γ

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
/-! ## Section 2. Pólya Predicates, Eigenvalue Equivalences, Homothety, and Tiling Reductions -/

/-- `α`-scaled Dirichlet Pólya upper counting bound (`α = 1` is Pólya's Dirichlet conjecture). -/
def SatisfiesDirichletPolyaScaled (S : DiscreteSpectrum) (α : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    (countingFn S lam : ℝ) ≤ α * weylConstant S.dim * S.vol * lam ^ ((S.dim : ℝ) / 2)

/-- Pólya's Dirichlet conjecture (`α = 1`). -/
def SatisfiesDirichletPolya (S : DiscreteSpectrum) : Prop :=
  SatisfiesDirichletPolyaScaled S 1

/-- `α`-scaled Neumann Pólya strict-counting lower bound (`α = 1` is Pólya's Neumann conjecture;
`α = 2 / (d + 2)` is Kröger's universal bound). -/
def SatisfiesNeumannPolyaScaled (S : DiscreteSpectrum) (α : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    α * weylConstant S.dim * S.vol * lam ^ ((S.dim : ℝ) / 2) ≤ (strictCountingFn S lam : ℝ)

/-- Pólya's Neumann conjecture (`α = 1`). -/
def SatisfiesNeumannPolya (S : DiscreteSpectrum) : Prop :=
  SatisfiesNeumannPolyaScaled S 1

/-- **Dirichlet Counting-to-Eigenvalue Equivalence**:
For any positive discrete spectrum (`∀ k, 0 < S.eig k`) and any `α > 0`, the `α`-scaled Dirichlet
Pólya upper counting bound for all `λ > 0` holds if and only if every eigenvalue satisfies
`k + 1 ≤ α C_W(d) |Ω| λ_{k+1}^{d/2}`. -/
theorem dirichletPolyaScaled_iff_eigenvalue_lower
    (S : DiscreteSpectrum) (hpos : ∀ k : ℕ, 0 < S.eig k) {α : ℝ} (hα : 0 < α) :
    SatisfiesDirichletPolyaScaled S α ↔
      ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤
        α * weylConstant S.dim * S.vol * (S.eig k) ^ ((S.dim : ℝ) / 2) := by
  constructor
  · intro h k
    have hk_lt : k < countingFn S (S.eig k) := eig_le_iff_lt_countingFn.mp le_rfl
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (countingFn S (S.eig k) : ℝ) := by exact_mod_cast hk_lt
    exact hk_le.trans (h (S.eig k) (hpos k))
  · intro h lam hlam
    let N := countingFn S lam
    by_cases hN : N = 0
    · simp only [N] at hN
      rw [hN, Nat.cast_zero]
      have hw := weylConstant_pos S.dim
      have hv := S.vol_pos
      have hrp := Real.rpow_pos_of_pos hlam ((S.dim : ℝ) / 2)
      positivity
    · have hNm1_lt : N - 1 < N := by omega
      have heig_le : S.eig (N - 1) ≤ lam := eig_le_iff_lt_countingFn.mpr hNm1_lt
      have hN_eq : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
        have : N - 1 + 1 = N := by omega
        rw [this]
      have hrpow_le : (S.eig (N - 1)) ^ ((S.dim : ℝ) / 2) ≤ lam ^ ((S.dim : ℝ) / 2) :=
        Real.rpow_le_rpow (S.eig_nonneg _) heig_le (by positivity)
      have hcoef_nn : 0 ≤ α * weylConstant S.dim * S.vol := by
        have hw := weylConstant_pos S.dim
        have hv := S.vol_pos
        positivity
      calc (countingFn S lam : ℝ) = ((N - 1 + 1 : ℕ) : ℝ) := hN_eq.symm
        _ ≤ α * weylConstant S.dim * S.vol * (S.eig (N - 1)) ^ ((S.dim : ℝ) / 2) := h (N - 1)
        _ ≤ α * weylConstant S.dim * S.vol * lam ^ ((S.dim : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hrpow_le hcoef_nn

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

/-- Concrete `1`-dimensional Dirichlet spectrum `λ_{k+1} = (π (k + 1) / L)²` on `(0, L)`. -/
def oneDimIntervalDirichletSpectrum (L : ℝ) (hL : 0 < L) : DiscreteSpectrum where
  dim := 1
  one_le_dim := le_rfl
  vol := L
  vol_pos := hL
  eig k := (Real.pi * ((k + 1 : ℕ) : ℝ) / L) ^ 2
  eig_nonneg _ := sq_nonneg _
  eig_mono := by
    intro a b hab
    have ha : 0 ≤ Real.pi * ((a + 1 : ℕ) : ℝ) / L := by positivity
    have hle : Real.pi * ((a + 1 : ℕ) : ℝ) / L ≤ Real.pi * ((b + 1 : ℕ) : ℝ) / L := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hL)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hab 1)
        (le_of_lt Real.pi_pos)
    exact sq_le_sq' (by linarith) hle
  eig_tendsto := by
    have hlin : Tendsto (fun k : ℕ => (Real.pi / L) * ((k + 1 : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop := by
        have : (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) = fun k : ℕ => (k : ℝ) + 1 := by
          ext k; push_cast; ring
        rw [this]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact h1.const_mul_atTop (div_pos Real.pi_pos hL)
    have hsq := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hlin
    refine hsq.congr (fun k => ?_)
    dsimp; ring

/-- Concrete `1`-dimensional Neumann spectrum `μ_{k+1} = (π k / L)²` on `(0, L)`. -/
def oneDimIntervalNeumannSpectrum (L : ℝ) (hL : 0 < L) : DiscreteSpectrum where
  dim := 1
  one_le_dim := le_rfl
  vol := L
  vol_pos := hL
  eig k := (Real.pi * (k : ℝ) / L) ^ 2
  eig_nonneg _ := sq_nonneg _
  eig_mono := by
    intro a b hab
    have ha : 0 ≤ Real.pi * (a : ℝ) / L := by positivity
    have hle : Real.pi * (a : ℝ) / L ≤ Real.pi * (b : ℝ) / L := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hL)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (le_of_lt Real.pi_pos)
    exact sq_le_sq' (by linarith) hle
  eig_tendsto := by
    have hlin : Tendsto (fun k : ℕ => (Real.pi / L) * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos Real.pi_pos hL)
    have hsq := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hlin
    refine hsq.congr (fun k => ?_)
    dsimp; ring

lemma weylConstant_one : weylConstant 1 = 1 / Real.pi := by
  unfold weylConstant unitBallVolume
  have hg32 : Real.Gamma ((1 : ℝ) / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [Nat.cast_one, pow_one, ← Real.sqrt_eq_rpow, hg32]
  have hpi_ne : √Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hpi_sq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt (le_of_lt Real.pi_pos)
  field_simp

/-- Non-vacuity witness: `(0, L)` satisfies Pólya's Dirichlet conjecture. -/
theorem oneDimIntervalDirichletSpectrum_satisfies_dirichletPolya {L : ℝ} (hL : 0 < L) :
    SatisfiesDirichletPolya (oneDimIntervalDirichletSpectrum L hL) := by
  unfold SatisfiesDirichletPolya
  rw [dirichletPolyaScaled_iff_eigenvalue_lower _ (fun k => by
      dsimp [oneDimIntervalDirichletSpectrum]; positivity) one_pos]
  intro k
  dsimp [oneDimIntervalDirichletSpectrum]
  rw [Nat.cast_one, weylConstant_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by positivity : 0 ≤ Real.pi * ((k + 1 : ℕ) : ℝ) / L)]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL
  field_simp
  exact le_rfl

/-- Non-vacuity witness: `(0, L)` satisfies Pólya's Neumann conjecture. -/
theorem oneDimIntervalNeumannSpectrum_satisfies_neumannPolya {L : ℝ} (hL : 0 < L) :
    SatisfiesNeumannPolya (oneDimIntervalNeumannSpectrum L hL) := by
  unfold SatisfiesNeumannPolya
  rw [(neumannPolyaScaled_equivalences _ (by simp [oneDimIntervalNeumannSpectrum]) one_pos).2]
  intro k _
  dsimp [oneDimIntervalNeumannSpectrum]
  rw [Nat.cast_one, weylConstant_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by positivity : 0 ≤ Real.pi * (k : ℝ) / L)]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL
  field_simp
  exact le_rfl

/-- Homothetic rescaling `c • Ω` (`c > 0`): volume scales by `c^d` and eigenvalues by `c^{-2}`. -/
def DiscreteSpectrum.homothety (S : DiscreteSpectrum) (c : ℝ) (hc : 0 < c) : DiscreteSpectrum where
  dim := S.dim
  one_le_dim := S.one_le_dim
  vol := c ^ S.dim * S.vol
  vol_pos := mul_pos (pow_pos hc S.dim) S.vol_pos
  eig k := S.eig k / c ^ 2
  eig_nonneg k := div_nonneg (S.eig_nonneg k) (sq_nonneg c)
  eig_mono _ _ hab := div_le_div_of_nonneg_right (S.eig_mono hab) (sq_nonneg c)
  eig_tendsto := S.eig_tendsto.atTop_div_const (sq_pos_of_pos hc)

lemma countingFn_homothety (S : DiscreteSpectrum) {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    countingFn (S.homothety c hc) lam = countingFn S (c ^ 2 * lam) := by
  unfold countingFn
  congr 1
  ext k
  simp only [mem_sublevelFinset_iff, DiscreteSpectrum.homothety]
  rw [div_le_iff₀ (sq_pos_of_pos hc), mul_comm]

lemma strictCountingFn_homothety (S : DiscreteSpectrum) {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    strictCountingFn (S.homothety c hc) lam = strictCountingFn S (c ^ 2 * lam) := by
  unfold strictCountingFn
  congr 1
  ext k
  simp only [mem_strictSublevelFinset_iff, DiscreteSpectrum.homothety]
  rw [div_lt_iff₀ (sq_pos_of_pos hc), mul_comm]

@[simp]
lemma homothety_dim (S : DiscreteSpectrum) {c : ℝ} (hc : 0 < c) :
    (S.homothety c hc).dim = S.dim := rfl

@[simp]
lemma homothety_vol (S : DiscreteSpectrum) {c : ℝ} (hc : 0 < c) :
    (S.homothety c hc).vol = c ^ S.dim * S.vol := rfl

/-- **Scale Invariance of `α`-Scaled Dirichlet and Neumann Pólya Bounds under Homothety**:
Rescaling a domain by `c > 0` preserves both `SatisfiesDirichletPolyaScaled` and
`SatisfiesNeumannPolyaScaled` without loss. -/
theorem polyaScaled_homothety_iff (S : DiscreteSpectrum) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    (SatisfiesDirichletPolyaScaled (S.homothety c hc) α ↔ SatisfiesDirichletPolyaScaled S α) ∧
    (SatisfiesNeumannPolyaScaled (S.homothety c hc) α ↔ SatisfiesNeumannPolyaScaled S α) := by
  have hscale : ∀ lam : ℝ, 0 < lam →
      α * weylConstant S.dim * (c ^ S.dim * S.vol) * lam ^ ((S.dim : ℝ) / 2) =
        α * weylConstant S.dim * S.vol * (c ^ 2 * lam) ^ ((S.dim : ℝ) / 2) := by
    intro lam hlam
    have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
    have hc_pow : (c ^ 2) ^ ((S.dim : ℝ) / 2) = c ^ S.dim := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul (le_of_lt hc)]
      have : ((2 : ℕ) : ℝ) * ((S.dim : ℝ) / 2) = (S.dim : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [Real.mul_rpow hc2_nn (le_of_lt hlam), hc_pow]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h μ hμ
    have hlam : 0 < μ / c ^ 2 := div_pos hμ (sq_pos_of_pos hc)
    have h1 := h (μ / c ^ 2) hlam
    rw [countingFn_homothety, homothety_dim, homothety_vol, hscale _ hlam,
      mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hc))] at h1
    exact h1
  · intro h lam hlam
    rw [countingFn_homothety, homothety_dim, homothety_vol, hscale lam hlam]
    exact h (c ^ 2 * lam) (mul_pos (sq_pos_of_pos hc) hlam)
  · intro h μ hμ
    have hlam : 0 < μ / c ^ 2 := div_pos hμ (sq_pos_of_pos hc)
    have h1 := h (μ / c ^ 2) hlam
    rw [strictCountingFn_homothety, homothety_dim, homothety_vol, hscale _ hlam,
      mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hc))] at h1
    exact h1
  · intro h lam hlam
    rw [strictCountingFn_homothety, homothety_dim, homothety_vol, hscale lam hlam]
    exact h (c ^ 2 * lam) (mul_pos (sq_pos_of_pos hc) hlam)

/-- **Pólya's (1961) Congruent Tiling Reduction (Dirichlet & Neumann)**:
If `m_n ≥ 1` congruent tiles of volume `S.vol` pack (for Dirichlet) or cover (for Neumann) a
reference sequence of domains of volume `V_n > 0` with asymptotic packing/covering efficiency
`(m_n * S.vol) / V_n → 1` and Weyl counting asymptotics `N_ref(n, λ) / V_n → C_W(d) λ^{d/2}`, then
variational superadditivity `m_n * N(λ) ≤ N_ref(n, λ)` implies `SatisfiesDirichletPolya S` and
variational subadditivity `N_ref(n, λ) ≤ m_n * N(λ)` (with `S.eig 0 = 0`) implies
`SatisfiesNeumannPolya S`. -/
theorem polya_congruent_tiling_reduction
    (S : DiscreteSpectrum) (tiles : ℕ → ℕ) (refVol : ℕ → ℝ) (refCount : ℕ → ℝ → ℕ)
    (hrefVol_pos : ∀ n, 0 < refVol n)
    (hdensity : Tendsto (fun n => ((tiles n : ℝ) * S.vol) / refVol n) atTop (𝓝 1))
    (hweyl : ∀ lam > 0,
      Tendsto (fun n => (refCount n lam : ℝ) / refVol n) atTop
        (𝓝 (weylConstant S.dim * lam ^ ((S.dim : ℝ) / 2)))) :
    ((∀ n : ℕ, ∀ lam > 0, tiles n * countingFn S lam ≤ refCount n lam) →
      SatisfiesDirichletPolya S) ∧
    (S.eig 0 = 0 →
      (∀ n : ℕ, ∀ lam > 0, refCount n lam ≤ tiles n * countingFn S lam) →
      SatisfiesNeumannPolya S) := by
  refine ⟨?_, ?_⟩
  · intro hsuper lam hlam
    have hlhs : Tendsto
        (fun n => (((tiles n : ℝ) * S.vol) / refVol n) * ((countingFn S lam : ℝ) / S.vol))
        atTop (𝓝 (1 * ((countingFn S lam : ℝ) / S.vol))) :=
      hdensity.mul tendsto_const_nhds
    have hle : ∀ n : ℕ,
        (((tiles n : ℝ) * S.vol) / refVol n) * ((countingFn S lam : ℝ) / S.vol) ≤
          (refCount n lam : ℝ) / refVol n := by
      intro n
      have hV_ne : S.vol ≠ 0 := ne_of_gt S.vol_pos
      have heq : (((tiles n : ℝ) * S.vol) / refVol n) * ((countingFn S lam : ℝ) / S.vol) =
          ((tiles n : ℝ) * (countingFn S lam : ℝ)) / refVol n := by
        field_simp
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (hrefVol_pos n))
      exact_mod_cast hsuper n lam hlam
    have hlim_le := le_of_tendsto_of_tendsto hlhs (hweyl lam hlam) (Eventually.of_forall hle)
    rw [one_mul, div_le_iff₀ S.vol_pos] at hlim_le
    linarith
  · intro hzero hsub
    unfold SatisfiesNeumannPolya
    rw [(neumannPolyaScaled_equivalences S hzero one_pos).1]
    intro μ hμ
    have hrhs : Tendsto
        (fun n => (((tiles n : ℝ) * S.vol) / refVol n) * ((countingFn S μ : ℝ) / S.vol))
        atTop (𝓝 (1 * ((countingFn S μ : ℝ) / S.vol))) :=
      hdensity.mul tendsto_const_nhds
    have hge : ∀ n : ℕ,
        (refCount n μ : ℝ) / refVol n ≤
          (((tiles n : ℝ) * S.vol) / refVol n) * ((countingFn S μ : ℝ) / S.vol) := by
      intro n
      have hV_ne : S.vol ≠ 0 := ne_of_gt S.vol_pos
      have heq : (((tiles n : ℝ) * S.vol) / refVol n) * ((countingFn S μ : ℝ) / S.vol) =
          ((tiles n : ℝ) * (countingFn S μ : ℝ)) / refVol n := by field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hsub n μ hμ)
        (le_of_lt (hrefVol_pos n))
    have hlim_ge := le_of_tendsto_of_tendsto (hweyl μ hμ) hrhs (Eventually.of_forall hge)
    rw [one_mul, le_div_iff₀ S.vol_pos] at hlim_ge
    linarith

/-! ## Section 3. Aizenman–Lieb Beta-Integral Riesz Lifting and Laptev's Product Theorem -/

/-- Semiclassical Riesz-mean constant
`L^{cl}_{γ, d} = (Γ(γ + 1) Γ(d/2 + 1) / Γ(γ + 1 + d/2)) * C_W(d)`. -/
def semiclassicalRieszConstant (d : ℕ) (γ : ℝ) : ℝ :=
  (Real.Gamma (γ + 1) * Real.Gamma ((d : ℝ) / 2 + 1) / Real.Gamma (γ + 1 + (d : ℝ) / 2)) *
    weylConstant d

lemma semiclassicalRieszConstant_pos (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < semiclassicalRieszConstant d γ := by
  unfold semiclassicalRieszConstant
  have hg1 : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := gamma_half_dim_add_one_pos d
  have hg3 : 0 < Real.Gamma (γ + 1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hw : 0 < weylConstant d := weylConstant_pos d
  positivity

@[simp]
lemma semiclassicalRieszConstant_zero (d : ℕ) :
    semiclassicalRieszConstant d 0 = weylConstant d := by
  unfold semiclassicalRieszConstant
  rw [zero_add, Real.Gamma_one, one_mul, add_comm (1 : ℝ) ((d : ℝ) / 2),
    div_self (ne_of_gt (gamma_half_dim_add_one_pos d)), one_mul]

lemma semiclassicalRieszConstant_one (d : ℕ) :
    semiclassicalRieszConstant d 1 = krogerFactor d * weylConstant d := by
  unfold semiclassicalRieszConstant krogerFactor
  have h1 : (1 : ℝ) + 1 = 2 := by norm_num
  have harg : (2 : ℝ) + (d : ℝ) / 2 = ((d : ℝ) / 2 + 1) + 1 := by ring
  rw [h1, Real.Gamma_two, one_mul, harg,
    Real.Gamma_add_one (ne_of_gt (by positivity : 0 < (d : ℝ) / 2 + 1))]
  have hg_ne : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := ne_of_gt (gamma_half_dim_add_one_pos d)
  have hd_ne : (d : ℝ) + 2 ≠ 0 := by positivity
  congr 1
  field_simp

/-- **Exact Weyl–Riesz Dimension-Addition Identity**:
`C_W(d₁) * L^{cl}_{d₁ / 2, d₂} = C_W(d₁ + d₂)`. -/
theorem weylConstant_mul_semiclassicalRieszConstant_half (d₁ d₂ : ℕ) :
    weylConstant d₁ * semiclassicalRieszConstant d₂ ((d₁ : ℝ) / 2) =
      weylConstant (d₁ + d₂) := by
  unfold semiclassicalRieszConstant weylConstant unitBallVolume
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hg1_ne : Real.Gamma ((d₁ : ℝ) / 2 + 1) ≠ 0 := ne_of_gt (gamma_half_dim_add_one_pos d₁)
  have hg2_ne : Real.Gamma ((d₂ : ℝ) / 2 + 1) ≠ 0 := ne_of_gt (gamma_half_dim_add_one_pos d₂)
  have hg12_arg : (d₁ : ℝ) / 2 + 1 + (d₂ : ℝ) / 2 = ((d₁ + d₂ : ℕ) : ℝ) / 2 + 1 := by
    push_cast; ring
  have hg12_ne : Real.Gamma (((d₁ + d₂ : ℕ) : ℝ) / 2 + 1) ≠ 0 :=
    ne_of_gt (gamma_half_dim_add_one_pos (d₁ + d₂))
  have hpi_add : Real.pi ^ ((d₁ : ℝ) / 2) * Real.pi ^ ((d₂ : ℝ) / 2) =
      Real.pi ^ (((d₁ + d₂ : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add hpi_pos]
    congr 1; push_cast; ring
  have h2pi_add : (2 * Real.pi) ^ (d₁ + d₂) = (2 * Real.pi) ^ d₁ * (2 * Real.pi) ^ d₂ :=
    pow_add (2 * Real.pi) d₁ d₂
  have h2pi1_ne : (2 * Real.pi) ^ d₁ ≠ 0 := pow_ne_zero d₁ (by positivity)
  have h2pi2_ne : (2 * Real.pi) ^ d₂ ≠ 0 := pow_ne_zero d₂ (by positivity)
  rw [hg12_arg, h2pi_add]
  field_simp
  rw [← hpi_add]

private lemma single_mode_beta_intervalIntegrable_and_eq
    {γ δ E lam : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (hE0 : 0 ≤ E) (hElam : E ≤ lam) :
    let g : ℝ → ℝ := fun τ => (lam - τ) ^ (δ - 1) * (if E ≤ τ then (τ - E) ^ γ else 0)
    IntervalIntegrable g volume 0 lam ∧
      (∫ τ in Set.Ioo (0 : ℝ) lam, g τ) =
        (Real.Gamma (γ + 1) * Real.Gamma δ / Real.Gamma (γ + 1 + δ)) * (lam - E) ^ (γ + δ) := by
  intro g
  rcases eq_or_lt_of_le hElam with rfl | hElt
  · have hlam0 : 0 ≤ E := hE0
    have hg_zero_ioo : ∀ τ ∈ Set.Ioo (0 : ℝ) E, g τ = 0 := by
      intro τ hτ
      dsimp [g]
      simp only [not_le.mpr hτ.2, ↓reduceIte, mul_zero]
    have hint_ioo : IntegrableOn g (Set.Ioo (0 : ℝ) E) :=
      (integrableOn_zero (s := Set.Ioo (0 : ℝ) E)).congr_fun
        (fun τ hτ => (hg_zero_ioo τ hτ).symm) measurableSet_Ioo
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hlam0).mpr hint_ioo, ?_⟩
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hg_zero_ioo,
      MeasureTheory.integral_zero, sub_self, Real.zero_rpow (by positivity), mul_zero]
  · set M : ℝ := lam - E
    have hM_pos : 0 < M := sub_pos.mpr hElt
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have h_beta_int : IntegrableOn
        (fun s : ℝ => s ^ ((γ + 1) - 1) * (1 - s) ^ (δ - 1)) (Set.Ioo (0 : ℝ) 1) :=
      TruthMines.Core.BetaIntegral.integrableOn_beta_Ioo (by linarith) hδ
    have h_scaled_ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        g (M * s + E) = M ^ (γ + δ - 1) * (s ^ ((γ + 1) - 1) * (1 - s) ^ (δ - 1)) := by
      intro s hs
      dsimp [g]
      have hE_le : E ≤ M * s + E := le_add_of_nonneg_left (mul_nonneg (le_of_lt hM_pos) (le_of_lt hs.1))
      simp only [hE_le, ↓reduceIte]
      have hsub1 : lam - (M * s + E) = M * (1 - s) := by dsimp [M]; ring
      have hsub2 : M * s + E - E = M * s := by ring
      rw [hsub1, hsub2, Real.mul_rpow (le_of_lt hM_pos) (by linarith [hs.2]),
        Real.mul_rpow (le_of_lt hM_pos) (le_of_lt hs.1)]
      have hM_comb : M ^ (δ - 1) * M ^ γ = M ^ (γ + δ - 1) := by
        rw [← Real.rpow_add hM_pos]; congr 1; ring
      have hs_exp : γ = (γ + 1) - 1 := by ring
      calc (M ^ (δ - 1) * (1 - s) ^ (δ - 1)) * (M ^ γ * s ^ γ)
          = (M ^ (δ - 1) * M ^ γ) * (s ^ γ * (1 - s) ^ (δ - 1)) := by ring
        _ = M ^ (γ + δ - 1) * (s ^ ((γ + 1) - 1) * (1 - s) ^ (δ - 1)) := by
          rw [hM_comb, ← hs_exp]
    have hint_01 : IntervalIntegrable (fun s => g (M * s + E)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact IntegrableOn.congr_fun (h_beta_int.const_mul (M ^ (γ + δ - 1)))
        (fun s hs => (h_scaled_ioo s hs).symm) measurableSet_Ioo
    have hint_0M : IntervalIntegrable (fun y => g (y + E)) volume 0 M := by
      have h1 := hint_01.comp_mul_left (c := M⁻¹)
      have hb1 : (0 : ℝ) / M⁻¹ = 0 := by simp
      have hb2 : (1 : ℝ) / M⁻¹ = M := by field_simp
      rw [hb1, hb2] at h1
      refine h1.congr (fun y _ => ?_)
      congr 2; field_simp
    have hint_Elam : IntervalIntegrable g volume E lam := by
      have h2 := hint_0M.comp_add_right (-E)
      have hb1 : (0 : ℝ) - -E = E := by ring
      have hb2 : M - -E = lam := by dsimp [M]; ring
      rw [hb1, hb2] at h2
      refine h2.congr (fun τ _ => ?_)
      congr 1; ring
    have hg_zero_0E : ∀ τ ∈ Set.Ioo (0 : ℝ) E, g τ = 0 := by
      intro τ hτ
      dsimp [g]
      simp only [not_le.mpr hτ.2, ↓reduceIte, mul_zero]
    have hint_0E : IntervalIntegrable g volume 0 E := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hE0]
      exact (integrableOn_zero (s := Set.Ioo (0 : ℝ) E)).congr_fun
        (fun τ hτ => (hg_zero_0E τ hτ).symm) measurableSet_Ioo
    have hint_0lam : IntervalIntegrable g volume 0 lam := hint_0E.trans hint_Elam
    refine ⟨hint_0lam, ?_⟩
    have hlam_nn : 0 ≤ lam := le_of_lt (lt_of_le_of_lt hE0 hElt)
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlam_nn,
      ← intervalIntegral.integral_add_adjacent_intervals hint_0E hint_Elam]
    have hint0E_val : (∫ τ in (0 : ℝ)..E, g τ) = 0 := by
      rw [intervalIntegral.integral_of_le hE0, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hg_zero_0E,
        MeasureTheory.integral_zero]
    have hintElam_val : (∫ τ in E..lam, g τ) =
        (Real.Gamma (γ + 1) * Real.Gamma δ / Real.Gamma (γ + 1 + δ)) * M ^ (γ + δ) := by
      have haff := intervalIntegral.smul_integral_comp_mul_add M E (f := g) (a := (0 : ℝ)) (b := 1)
      have hb1 : M * 0 + E = E := by ring
      have hb2 : M * 1 + E = lam := by dsimp [M]; ring
      rw [hb1, hb2, smul_eq_mul] at haff
      rw [← haff, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_scaled_ioo,
        MeasureTheory.integral_const_mul,
        TruthMines.Core.BetaIntegral.real_betaIntegral_eq (by linarith) hδ]
      have hM_pow : M * M ^ (γ + δ - 1) = M ^ (γ + δ) := by
        calc M * M ^ (γ + δ - 1)
            = M ^ (1 : ℝ) * M ^ (γ + δ - 1) := by rw [Real.rpow_one]
          _ = M ^ (1 + (γ + δ - 1)) := (Real.rpow_add hM_pos 1 _).symm
          _ = M ^ (γ + δ) := by congr 1; ring
      calc M * (M ^ (γ + δ - 1) * (Real.Gamma (γ + 1) * Real.Gamma δ / Real.Gamma (γ + 1 + δ)))
          = (Real.Gamma (γ + 1) * Real.Gamma δ / Real.Gamma (γ + 1 + δ)) *
              (M * M ^ (γ + δ - 1)) := by ring
        _ = (Real.Gamma (γ + 1) * Real.Gamma δ / Real.Gamma (γ + 1 + δ)) * M ^ (γ + δ) := by
          rw [hM_pow]
    rw [hint0E_val, zero_add, hintElam_val]

/-- **Aizenman–Lieb Beta-Integral Identity for Riesz Means**:
For every discrete spectrum `S`, `γ ≥ 0`, `δ > 0`, and `λ > 0`,
`∫_{0 < τ < λ} (λ - τ)^{δ - 1} R_γ(S, τ) dτ = B(γ + 1, δ) R_{γ + δ}(S, λ)`. -/
theorem aizenman_lieb_riesz_integral_identity
    (S : DiscreteSpectrum) {γ δ lam : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (hlam : 0 < lam) :
    IntegrableOn (fun τ : ℝ => (lam - τ) ^ (δ - 1) * rieszMean S γ τ) (Set.Ioo (0 : ℝ) lam) ∧
      (∫ τ in Set.Ioo (0 : ℝ) lam, (lam - τ) ^ (δ - 1) * rieszMean S γ τ) =
        (Real.Gamma (γ + 1) * Real.Gamma δ / Real.Gamma (γ + 1 + δ)) *
          rieszMean S (γ + δ) lam := by
  let F := sublevelFinset S lam
  let term : ℕ → ℝ → ℝ := fun k τ =>
    (lam - τ) ^ (δ - 1) * (if S.eig k ≤ τ then (τ - S.eig k) ^ γ else 0)
  have hdecomp : ∀ τ ∈ Set.Ioo (0 : ℝ) lam,
      (lam - τ) ^ (δ - 1) * rieszMean S γ τ = ∑ k ∈ F, term k τ := by
    intro τ hτ
    dsimp [term, rieszMean]
    rw [← Finset.mul_sum]
    congr 1
    have hsub : sublevelFinset S τ ⊆ F := fun k hk =>
      mem_sublevelFinset_iff.mpr ((mem_sublevelFinset_iff.mp hk).trans (le_of_lt hτ.2))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [mem_sublevelFinset_iff.mp hk, ↓reduceIte]
    · intro k _ hk_not
      have hnot : ¬ S.eig k ≤ τ := fun hle => hk_not (mem_sublevelFinset_iff.mpr hle)
      simp only [hnot, ↓reduceIte]
  have hterm_int : ∀ k ∈ F, IntegrableOn (term k) (Set.Ioo (0 : ℝ) lam) := by
    intro k hk
    have h1 := (single_mode_beta_intervalIntegrable_and_eq hγ hδ (S.eig_nonneg k)
      (mem_sublevelFinset_iff.mp hk)).1
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hlam)).mp h1
  have hsum_int : IntegrableOn (fun τ => ∑ k ∈ F, term k τ) (Set.Ioo (0 : ℝ) lam) :=
    integrable_finsetSum F hterm_int
  have hint : IntegrableOn (fun τ => (lam - τ) ^ (δ - 1) * rieszMean S γ τ)
      (Set.Ioo (0 : ℝ) lam) :=
    hsum_int.congr_fun (fun τ hτ => (hdecomp τ hτ).symm) measurableSet_Ioo
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hdecomp,
    integral_finsetSum F hterm_int]
  have hterm_val : ∀ k ∈ F,
      (∫ τ in Set.Ioo (0 : ℝ) lam, term k τ) =
        (Real.Gamma (γ + 1) * Real.Gamma δ / Real.Gamma (γ + 1 + δ)) *
          (lam - S.eig k) ^ (γ + δ) := by
    intro k hk
    exact (single_mode_beta_intervalIntegrable_and_eq hγ hδ (S.eig_nonneg k)
      (mem_sublevelFinset_iff.mp hk)).2
  rw [Finset.sum_congr rfl hterm_val, ← Finset.mul_sum]
  rfl

private lemma power_law_beta_integral
    {p δ lam : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hlam : 0 < lam) :
    IntegrableOn (fun τ : ℝ => (lam - τ) ^ (δ - 1) * τ ^ p) (Set.Ioo (0 : ℝ) lam) ∧
      (∫ τ in Set.Ioo (0 : ℝ) lam, (lam - τ) ^ (δ - 1) * τ ^ p) =
        (Real.Gamma (p + 1) * Real.Gamma δ / Real.Gamma (p + 1 + δ)) * lam ^ (p + δ) := by
  have h := single_mode_beta_intervalIntegrable_and_eq (le_of_lt hp) hδ le_rfl (le_of_lt hlam)
  have hcongr : ∀ τ ∈ Set.Ioo (0 : ℝ) lam,
      (lam - τ) ^ (δ - 1) * τ ^ p =
        (lam - τ) ^ (δ - 1) * (if (0 : ℝ) ≤ τ then (τ - 0) ^ p else 0) := by
    intro τ hτ
    simp only [le_of_lt hτ.1, ↓reduceIte, sub_zero]
  have hint0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hlam)).mp h.1
  refine ⟨hint0.congr_fun (fun τ hτ => (hcongr τ hτ).symm) measurableSet_Ioo, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr, h.2, sub_zero]

/-- **Aizenman–Lieb Semiclassical Monotonicity (Dirichlet Upper & Neumann Lower Lifting)**:
For any `γ ≥ 0`, `δ > 0`, and `α : ℝ`:
* if `R_γ(S, τ) ≤ α L^{cl}_{γ, d} |Ω| τ^{γ + d/2}` for all `τ > 0`, then
  `R_{γ + δ}(S, λ) ≤ α L^{cl}_{γ + δ, d} |Ω| λ^{γ + δ + d/2}` for all `λ > 0`;
* if `R_γ(S, τ) ≥ α L^{cl}_{γ, d} |Ω| τ^{γ + d/2}` for all `τ > 0`, then
  `R_{γ + δ}(S, λ) ≥ α L^{cl}_{γ + δ, d} |Ω| λ^{γ + δ + d/2}` for all `λ > 0`. -/
theorem aizenman_lieb_semiclassical_lifting
    (S : DiscreteSpectrum) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (α : ℝ) :
    ((∀ τ > 0, rieszMean S γ τ ≤
        α * semiclassicalRieszConstant S.dim γ * S.vol * τ ^ (γ + (S.dim : ℝ) / 2)) →
      ∀ lam > 0, rieszMean S (γ + δ) lam ≤
        α * semiclassicalRieszConstant S.dim (γ + δ) * S.vol *
          lam ^ (γ + δ + (S.dim : ℝ) / 2)) ∧
    ((∀ τ > 0,
        α * semiclassicalRieszConstant S.dim γ * S.vol * τ ^ (γ + (S.dim : ℝ) / 2) ≤
          rieszMean S γ τ) →
      ∀ lam > 0,
        α * semiclassicalRieszConstant S.dim (γ + δ) * S.vol *
          lam ^ (γ + δ + (S.dim : ℝ) / 2) ≤ rieszMean S (γ + δ) lam) := by
  have hd_pos : 0 < (S.dim : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (S.dim : ℝ) := by exact_mod_cast S.one_le_dim
    linarith
  have hp_pos : 0 < γ + (S.dim : ℝ) / 2 := by linarith
  have hB_pos : 0 < Real.Gamma (γ + 1) * Real.Gamma δ / Real.Gamma (γ + 1 + δ) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hδ))
      (Real.Gamma_pos_of_pos (by linarith))
  have hgamma_cancel :
      (α * semiclassicalRieszConstant S.dim γ * S.vol) *
        (Real.Gamma (γ + (S.dim : ℝ) / 2 + 1) * Real.Gamma δ /
          Real.Gamma (γ + (S.dim : ℝ) / 2 + 1 + δ)) =
      (Real.Gamma (γ + 1) * Real.Gamma δ / Real.Gamma (γ + 1 + δ)) *
        (α * semiclassicalRieszConstant S.dim (γ + δ) * S.vol) := by
    unfold semiclassicalRieszConstant
    have hg1_ne : Real.Gamma (γ + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
    have hgδ_ne : Real.Gamma δ ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hδ)
    have hg1δ_ne : Real.Gamma (γ + 1 + δ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
    have hgd1 : γ + (S.dim : ℝ) / 2 + 1 = γ + 1 + (S.dim : ℝ) / 2 := by ring
    have hgd2 : γ + 1 + (S.dim : ℝ) / 2 + δ = γ + δ + 1 + (S.dim : ℝ) / 2 := by ring
    have hg1δ_eq : γ + δ + 1 = γ + 1 + δ := by ring
    rw [hgd1, hgd2, hg1δ_eq]
    have hgp_ne : Real.Gamma (γ + 1 + (S.dim : ℝ) / 2) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
    have hgpδ_ne : Real.Gamma (γ + 1 + δ + (S.dim : ℝ) / 2) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
    field_simp
  refine ⟨?_, ?_⟩
  · intro h_up lam hlam
    obtain ⟨hint_lhs, hlhs_eq⟩ := aizenman_lieb_riesz_integral_identity S hγ hδ hlam
    obtain ⟨hint_pow, hpow_eq⟩ := power_law_beta_integral hp_pos hδ hlam
    let c : ℝ := α * semiclassicalRieszConstant S.dim γ * S.vol
    have hint_rhs : IntegrableOn (fun τ => c * ((lam - τ) ^ (δ - 1) * τ ^ (γ + (S.dim : ℝ) / 2)))
        (Set.Ioo (0 : ℝ) lam) := hint_pow.const_mul c
    have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo
      (fun τ hτ => by
        have hw_pos : 0 ≤ (lam - τ) ^ (δ - 1) :=
          Real.rpow_nonneg (by linarith [hτ.2]) _
        have hstep := mul_le_mul_of_nonneg_left (h_up τ hτ.1) hw_pos
        linarith)
    rw [MeasureTheory.integral_const_mul, hlhs_eq, hpow_eq] at hmono
    have hexp_eq : γ + (S.dim : ℝ) / 2 + δ = γ + δ + (S.dim : ℝ) / 2 := by ring
    rw [hexp_eq, ← mul_assoc, hgamma_cancel, mul_assoc] at hmono
    exact le_of_mul_le_mul_left hmono hB_pos
  · intro h_lo lam hlam
    obtain ⟨hint_rhs, hrhs_eq⟩ := aizenman_lieb_riesz_integral_identity S hγ hδ hlam
    obtain ⟨hint_pow, hpow_eq⟩ := power_law_beta_integral hp_pos hδ hlam
    let c : ℝ := α * semiclassicalRieszConstant S.dim γ * S.vol
    have hint_lhs : IntegrableOn (fun τ => c * ((lam - τ) ^ (δ - 1) * τ ^ (γ + (S.dim : ℝ) / 2)))
        (Set.Ioo (0 : ℝ) lam) := hint_pow.const_mul c
    have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo
      (fun τ hτ => by
        have hw_pos : 0 ≤ (lam - τ) ^ (δ - 1) :=
          Real.rpow_nonneg (by linarith [hτ.2]) _
        have hstep := mul_le_mul_of_nonneg_left (h_lo τ hτ.1) hw_pos
        linarith)
    rw [MeasureTheory.integral_const_mul, hrhs_eq, hpow_eq] at hmono
    have hexp_eq : γ + (S.dim : ℝ) / 2 + δ = γ + δ + (S.dim : ℝ) / 2 := by ring
    rw [hexp_eq, ← mul_assoc, hgamma_cancel, mul_assoc] at hmono
    exact le_of_mul_le_mul_left hmono hB_pos

/-- Predicate specifying that `Sprod` is the Cartesian-product spectrum of `S₁` and `S₂`
(`dim = d₁ + d₂`, `vol = V₁ * V₂`, and `N_{S₁ × S₂}(λ) = ∑_{S₂.eig k ≤ λ} N₁(λ - S₂.eig k)`). -/
structure IsCartesianProductSpectrum (S₁ S₂ Sprod : DiscreteSpectrum) : Prop where
  dim_eq : Sprod.dim = S₁.dim + S₂.dim
  vol_eq : Sprod.vol = S₁.vol * S₂.vol
  countingFn_eq : ∀ lam : ℝ, 0 < lam →
    countingFn Sprod lam = ∑ k ∈ sublevelFinset S₂ lam, countingFn S₁ (lam - S₂.eig k)

/-- **Laptev's (1997) Cartesian Product Theorem for Dirichlet Pólya**:
If `S₁` has dimension `d₁ ≥ 2`, `0 < S₁.eig 0`, and satisfies Pólya's Dirichlet conjecture, and
`S₂` satisfies the Riesz-`1` Berezin–Li–Yau inequality
`R_1(S₂, μ) ≤ (2 / (d₂ + 2)) C_W(d₂) |Ω₂| μ^{1 + d₂/2}` (which holds unconditionally for every
bounded open `Ω₂ ⊂ ℝ^{d₂}`), then any Cartesian product spectrum `Sprod` of `S₁` and `S₂`
satisfies Pólya's Dirichlet conjecture in dimension `d₁ + d₂`. -/
theorem laptev_product_dirichlet_polya
    {S₁ S₂ Sprod : DiscreteSpectrum}
    (hprod : IsCartesianProductSpectrum S₁ S₂ Sprod)
    (hd₁ : 2 ≤ S₁.dim) (hS₁_pos : 0 < S₁.eig 0)
    (hPolya₁ : SatisfiesDirichletPolya S₁)
    (hBLY₂ : ∀ μ > 0,
      rieszMean S₂ 1 μ ≤
        krogerFactor S₂.dim * weylConstant S₂.dim * S₂.vol * μ ^ (1 + (S₂.dim : ℝ) / 2)) :
    SatisfiesDirichletPolya Sprod := by
  have hBLY₂' : ∀ μ > 0,
      rieszMean S₂ 1 μ ≤
        1 * semiclassicalRieszConstant S₂.dim 1 * S₂.vol * μ ^ (1 + (S₂.dim : ℝ) / 2) := by
    intro μ hμ
    rw [one_mul, semiclassicalRieszConstant_one]
    exact hBLY₂ μ hμ
  have hriesz_d1 : ∀ lam > 0,
      rieszMean S₂ ((S₁.dim : ℝ) / 2) lam ≤
        semiclassicalRieszConstant S₂.dim ((S₁.dim : ℝ) / 2) * S₂.vol *
          lam ^ ((S₁.dim : ℝ) / 2 + (S₂.dim : ℝ) / 2) := by
    by_cases heq2 : S₁.dim = 2
    · intro lam hlam
      have hhalf : ((S₁.dim : ℝ) / 2) = 1 := by rw [heq2]; norm_num
      rw [hhalf]
      simpa [one_mul] using hBLY₂' lam hlam
    · have hgt2 : 2 < S₁.dim := lt_of_le_of_ne hd₁ (Ne.symm heq2)
      have hδ_pos : 0 < (S₁.dim : ℝ) / 2 - 1 := by
        have : (2 : ℝ) < (S₁.dim : ℝ) := by exact_mod_cast hgt2
        linarith
      have hlift := (aizenman_lieb_semiclassical_lifting S₂ zero_le_one hδ_pos 1).1 hBLY₂'
      intro lam hlam
      have hsum : 1 + ((S₁.dim : ℝ) / 2 - 1) = (S₁.dim : ℝ) / 2 := by ring
      simpa [hsum, one_mul] using hlift lam hlam
  intro lam hlam
  rw [hprod.countingFn_eq lam hlam, Nat.cast_sum]
  have hd₁_pos : 0 < (S₁.dim : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (S₁.dim : ℝ) := by exact_mod_cast hd₁
    linarith
  have hterm_le : ∀ k ∈ sublevelFinset S₂ lam,
      (countingFn S₁ (lam - S₂.eig k) : ℝ) ≤
        weylConstant S₁.dim * S₁.vol * (lam - S₂.eig k) ^ ((S₁.dim : ℝ) / 2) := by
    intro k hk
    have hle := mem_sublevelFinset_iff.mp hk
    rcases eq_or_lt_of_le (sub_nonneg.mpr hle) with hzero | hpos
    · rw [← hzero]
      have hc0 : countingFn S₁ 0 = 0 := lt_eig_iff_countingFn_le.mp hS₁_pos |> Nat.eq_zero_of_le_zero
      rw [hc0, Nat.cast_zero, Real.zero_rpow (ne_of_gt hd₁_pos), mul_zero]
    · simpa [SatisfiesDirichletPolya, SatisfiesDirichletPolyaScaled, one_mul] using
        hPolya₁ (lam - S₂.eig k) hpos
  calc (∑ k ∈ sublevelFinset S₂ lam, (countingFn S₁ (lam - S₂.eig k) : ℝ))
      ≤ ∑ k ∈ sublevelFinset S₂ lam,
          weylConstant S₁.dim * S₁.vol * (lam - S₂.eig k) ^ ((S₁.dim : ℝ) / 2) :=
        Finset.sum_le_sum hterm_le
    _ = weylConstant S₁.dim * S₁.vol * rieszMean S₂ ((S₁.dim : ℝ) / 2) lam := by
        rw [← Finset.mul_sum]; rfl
    _ ≤ weylConstant S₁.dim * S₁.vol *
          (semiclassicalRieszConstant S₂.dim ((S₁.dim : ℝ) / 2) * S₂.vol *
            lam ^ ((S₁.dim : ℝ) / 2 + (S₂.dim : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hriesz_d1 lam hlam)
          (mul_nonneg (le_of_lt (weylConstant_pos S₁.dim)) (le_of_lt S₁.vol_pos))
    _ = 1 * weylConstant Sprod.dim * Sprod.vol * lam ^ ((Sprod.dim : ℝ) / 2) := by
        rw [hprod.dim_eq, hprod.vol_eq, ← weylConstant_mul_semiclassicalRieszConstant_half]
        have hexp : (S₁.dim : ℝ) / 2 + (S₂.dim : ℝ) / 2 = ((S₁.dim + S₂.dim : ℕ) : ℝ) / 2 := by
          push_cast; ring
        rw [hexp]; ring

/-- **Dual Laptev Cartesian Product Theorem for `α`-Scaled Neumann Bounds**:
If `S₁` (`d₁ ≥ 2`, `S₁.eig 0 = 0`) satisfies `α₁`-scaled Neumann Pólya (`α₁ > 0`), and `S₂`
(`S₂.eig 0 = 0`) satisfies `α₂`-scaled Riesz-`1` Kröger (`α₂ > 0`, where `α₂ = 1` holds for all
bounded domains with discrete Neumann spectrum), then any Cartesian product spectrum `Sprod`
(`Sprod.eig 0 = 0`) satisfies `(α₁ * α₂)`-scaled Neumann Pólya in dimension `d₁ + d₂` without
dimension decay. -/
theorem laptev_product_neumann_scaled
    {S₁ S₂ Sprod : DiscreteSpectrum}
    (hprod : IsCartesianProductSpectrum S₁ S₂ Sprod)
    (hd₁ : 2 ≤ S₁.dim)
    (hzero₁ : S₁.eig 0 = 0) (hzeroprod : Sprod.eig 0 = 0)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hNeum₁ : SatisfiesNeumannPolyaScaled S₁ α₁)
    (hKroger₂ : ∀ μ > 0,
      α₂ * (krogerFactor S₂.dim * weylConstant S₂.dim) * S₂.vol *
        μ ^ (1 + (S₂.dim : ℝ) / 2) ≤ rieszMean S₂ 1 μ) :
    SatisfiesNeumannPolyaScaled Sprod (α₁ * α₂) := by
  rw [(neumannPolyaScaled_equivalences Sprod hzeroprod (mul_pos hα₁ hα₂)).1]
  have hNeum₁_incl := (neumannPolyaScaled_equivalences S₁ hzero₁ hα₁).1.mp hNeum₁
  have hKroger₂' : ∀ μ > 0,
      α₂ * semiclassicalRieszConstant S₂.dim 1 * S₂.vol * μ ^ (1 + (S₂.dim : ℝ) / 2) ≤
        rieszMean S₂ 1 μ := by
    intro μ hμ
    rw [semiclassicalRieszConstant_one]
    exact hKroger₂ μ hμ
  have hriesz_d1 : ∀ lam > 0,
      α₂ * semiclassicalRieszConstant S₂.dim ((S₁.dim : ℝ) / 2) * S₂.vol *
        lam ^ ((S₁.dim : ℝ) / 2 + (S₂.dim : ℝ) / 2) ≤
          rieszMean S₂ ((S₁.dim : ℝ) / 2) lam := by
    by_cases heq2 : S₁.dim = 2
    · intro lam hlam
      have hhalf : ((S₁.dim : ℝ) / 2) = 1 := by rw [heq2]; norm_num
      rw [hhalf]
      exact hKroger₂' lam hlam
    · have hgt2 : 2 < S₁.dim := lt_of_le_of_ne hd₁ (Ne.symm heq2)
      have hδ_pos : 0 < (S₁.dim : ℝ) / 2 - 1 := by
        have : (2 : ℝ) < (S₁.dim : ℝ) := by exact_mod_cast hgt2
        linarith
      have hlift := (aizenman_lieb_semiclassical_lifting S₂ zero_le_one hδ_pos α₂).2 hKroger₂'
      intro lam hlam
      have hsum : 1 + ((S₁.dim : ℝ) / 2 - 1) = (S₁.dim : ℝ) / 2 := by ring
      simpa [hsum] using hlift lam hlam
  intro lam hlam
  rw [hprod.countingFn_eq lam hlam, Nat.cast_sum]
  have hd₁_pos : 0 < (S₁.dim : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (S₁.dim : ℝ) := by exact_mod_cast hd₁
    linarith
  have hterm_ge : ∀ k ∈ sublevelFinset S₂ lam,
      α₁ * weylConstant S₁.dim * S₁.vol * (lam - S₂.eig k) ^ ((S₁.dim : ℝ) / 2) ≤
        (countingFn S₁ (lam - S₂.eig k) : ℝ) := by
    intro k hk
    have hle := mem_sublevelFinset_iff.mp hk
    rcases eq_or_lt_of_le (sub_nonneg.mpr hle) with hzero | hpos
    · rw [← hzero, Real.zero_rpow (ne_of_gt hd₁_pos), mul_zero]
      positivity
    · exact hNeum₁_incl (lam - S₂.eig k) hpos
  calc (α₁ * α₂) * weylConstant Sprod.dim * Sprod.vol * lam ^ ((Sprod.dim : ℝ) / 2)
      = (α₁ * weylConstant S₁.dim * S₁.vol) *
          (α₂ * semiclassicalRieszConstant S₂.dim ((S₁.dim : ℝ) / 2) * S₂.vol *
            lam ^ ((S₁.dim : ℝ) / 2 + (S₂.dim : ℝ) / 2)) := by
        rw [hprod.dim_eq, hprod.vol_eq, ← weylConstant_mul_semiclassicalRieszConstant_half]
        have hexp : ((S₁.dim + S₂.dim : ℕ) : ℝ) / 2 = (S₁.dim : ℝ) / 2 + (S₂.dim : ℝ) / 2 := by
          push_cast; ring
        rw [hexp]; ring
    _ ≤ (α₁ * weylConstant S₁.dim * S₁.vol) * rieszMean S₂ ((S₁.dim : ℝ) / 2) lam :=
        mul_le_mul_of_nonneg_left (hriesz_d1 lam hlam)
          (mul_nonneg (mul_nonneg (le_of_lt hα₁) (le_of_lt (weylConstant_pos S₁.dim)))
            (le_of_lt S₁.vol_pos))
    _ = ∑ k ∈ sublevelFinset S₂ lam,
          α₁ * weylConstant S₁.dim * S₁.vol * (lam - S₂.eig k) ^ ((S₁.dim : ℝ) / 2) := by
        rw [← Finset.mul_sum]; rfl
    _ ≤ ∑ k ∈ sublevelFinset S₂ lam, (countingFn S₁ (lam - S₂.eig k) : ℝ) :=
        Finset.sum_le_sum hterm_ge

end

end TruthMines.PolyaEigenvalueConjecture
