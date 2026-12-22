module

public import TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov.PhysicalWindow
public import TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov.UpperBound

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

variable {m d : ℕ} [NeZero m]

/-- The optimized Gosset–Mozgunov global lower bound from an open chain
gap lower bound `ε` at size `n`. -/
noncomputable def gapLowerBound (n : ℕ) (ε : ℝ) : ℝ :=
  (5 / 6 : ℝ) * (((n : ℝ) ^ 2 + n) / ((n : ℝ) ^ 2 - 4)) *
    (ε - 6 / ((n : ℝ) * (n + 1)))

/-- Operator-inequality form of the optimized Gosset–Mozgunov criterion. -/
theorem gosset_mozgunov_gap_certificate (P : PeriodicProjectorChain m d) (n : ℕ) (ε : ℝ)
    (hn : 2 < n) (hm : 2 * n < m) (hε : 0 ≤ ε)
    (hLocal : GapCertificate (P.openWindow 0 n) ε) :
    GapCertificate P.hamiltonian (gapLowerBound n ε) := by
  let ℓ := n - 1
  let L : ℝ := ℓ
  let S := ∑ j ∈ Finset.range ℓ, weight ℓ j
  let β := overlap ℓ 1
  let H := P.hamiltonian
  let A := fun k => P.openWindow k (ℓ + 1)
  let B := fun k => P.weightedWindow k ℓ
  let γ := gapLowerBound n ε
  have hℓ : 1 < ℓ := by dsimp only [ℓ]; omega
  have hℓn : ℓ + 1 = n := by dsimp only [ℓ]; omega
  have hmℓ : 2 * ℓ < m := by dsimp only [ℓ]; omega
  have hLocalA (k : ZMod m) : (A k * A k - ε • A k).PosSemidef := by
    dsimp only [A]
    rw [hℓn]
    exact translated_gap P n ε hLocal k
  have hLower : (L ^ 2 • (∑ k, B k * B k) - (L * ε * S ^ 2) • H).PosSemidef :=
    sum_deformed_squares_lower A B H ε L S (L ^ 2) hε
      (fun k => openWindow_psd P k ℓ) (fun k => weightedWindow_psd P k ℓ) hLocalA
      (fun k => weightedWindow_domination P k ℓ) (sum_openWindows P ℓ) (sum_weightedWindows P ℓ)
  have hDiff : overlap ℓ 0 - β = S := overlap_zero_sub_one hℓ.le
  have hUpper : (β • (H * H) + S • H - ∑ k, B k * B k).PosSemidef := by
    have h := weightedSquares_upper P hmℓ hℓ
    change (β • (H * H) + (overlap ℓ 0 - β) • H - ∑ k, B k * B k).PosSemidef at h
    rwa [hDiff] at h
  have hnR : 2 < (n : ℝ) := by exact_mod_cast hn
  have hL : 1 < L := by
    change (1 : ℝ) < (ℓ : ℝ)
    exact_mod_cast hℓ
  have hβ : 0 < β := by
    dsimp only [β]
    rw [overlap_one hℓ.le]
    change 0 < L * (L + 1) * (L + 2) * (L - 1) * (L + 3) / 30
    have hL₀ : 0 < L := by linarith
    have hLm : 0 < L - 1 := sub_pos.mpr hL
    positivity
  have hscale : 0 < L ^ 2 * β := by
    have hL₀ : 0 < L := by linarith
    positivity
  have hγ : (L ^ 2 * β) * γ = L * ε * S ^ 2 - L ^ 2 * S := by
    have hn₁ : 1 ≤ n := by omega
    have hcast : (ℓ : ℝ) = (n : ℝ) - 1 := by
      simpa only [ℓ, Nat.cast_one] using (Nat.cast_sub (R := ℝ) hn₁)
    have hN : (n : ℝ) ^ 2 - 4 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg ((n : ℝ) - 2)])
    have hn₀ : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hnplus : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
    dsimp only [L, β, γ, S, gapLowerBound]
    rw [overlap_one hℓ.le, weight_sum, hcast]
    field_simp [hN, hn₀, hnplus]
    ring
  have h := (hUpper.smul (sq_nonneg L)).add hLower
  have he : L ^ 2 • (β • (H * H) + S • H - ∑ k, B k * B k) +
      (L ^ 2 • (∑ k, B k * B k) - (L * ε * S ^ 2) • H) =
      (L ^ 2 * β) • (H * H - γ • H) := by
    simp only [smul_add, smul_sub, smul_smul, hγ]
    module
  rw [he] at h
  have hh := h.smul (inv_nonneg.mpr hscale.le)
  rw [smul_smul, inv_mul_cancel₀ hscale.ne', one_smul] at hh
  exact hh

/-- Gosset–Mozgunov, Theorem 3. A frustration-free periodic nearest-neighbor
spin chain has ground energy zero. A lower bound `ε` on the positive
spectrum of the isolated open `n`-site window gives the bound
`gapLowerBound n ε` on every positive periodic-chain eigenvalue. -/
theorem gosset_mozgunov_gap [NeZero d] (P : PeriodicProjectorChain m d) (n : ℕ) (ε : ℝ)
    (hn : 2 < n) (hm : 2 * n < m) (hε : 0 ≤ ε) (hff : P.FrustrationFree)
    (hLocal : ∀ i, 0 < (isolatedWindow_psd P n).isHermitian.eigenvalues i →
      ε ≤ (isolatedWindow_psd P n).isHermitian.eigenvalues i) :
    (∃ i, (hamiltonian_psd P).isHermitian.eigenvalues i = 0) ∧
      ∀ i, 0 < (hamiltonian_psd P).isHermitian.eigenvalues i →
        gapLowerBound n ε ≤ (hamiltonian_psd P).isHermitian.eigenvalues i := by
  refine ⟨hamiltonian_has_zero_eigenvalue P hff, ?_⟩
  apply (gap_iff_positive_eigenvalues _ (hamiltonian_psd P) _).mp
  apply gosset_mozgunov_gap_certificate P n ε hn hm hε
  apply (isolatedWindow_gap_iff P n ε).mpr
  exact (gap_iff_positive_eigenvalues _ (isolatedWindow_psd P n) ε).mpr hLocal

end TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov
