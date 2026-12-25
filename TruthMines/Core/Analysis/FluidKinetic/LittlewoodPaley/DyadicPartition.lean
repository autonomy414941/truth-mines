module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.EmbeddingAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Periodic Littlewood–Paley Dyadic Partition of Unity

This module constructs a dimension-generic (`d : ℕ`) smooth, even, radial Littlewood–Paley
dyadic partition of unity on `Space d = ℝ^d`, defines the spectral frequency blocks `Δ_j`
(`j : ℤ`, supported for `j ≥ -1`) and low-frequency partial-sum operators `S_j = ∑_{k=-1}^{j-1} Δ_k`
on periodic Fourier sequences and on `PeriodicSobolev d s`, and proves:

* **Partition of unity**: `sum_dyadicSymbol_Ico`, `hasSum_dyadicSymbol`, and `H^s`-norm convergence
  `hasSum_freqBlockCLM`, `tendsto_lowFreqCLM`.
* **Finite-overlap orthogonality**: `dyadicSymbol_mul_eq_zero` (`|j - k| ≥ 2`),
  `freqBlockCLM_comp_eq_zero`, and the uniform square-sum equivalence
  `1 / 2 ≤ ∑' n : ℕ, (dyadicSymbol d ((n : ℤ) - 1) ξ) ^ 2 ≤ 1`.
* **Sobolev-weight comparability** on dyadic supports (`sobolevWeight_bounds_on_dyadicSymbol`),
  and `L²` Bernstein inequalities (`norm_partialDeriv_freqBlock_le`,
  `norm_sq_freqBlock_le_sum_partialDeriv`, `norm_blockPoly_le_l2_bernstein`).
* **Bony spectral localization**: exact annulus support of `S_{j-1} u · Δ_j v`
  (`dyadicSymbol_mul_low_mul_dyadic_eq_zero`) and exact ball support of `Δ_j u · Δ_k v` for
  `|j - k| ≤ 1` (`dyadicSymbol_remainder_eq_zero`).

Design note: `NavierStokes.VorticityBKM` defines a `d = 3` bump `dyadicCutoff` with radii `(1, 2)`
for the Biot–Savart BKM inequality. Here we use radii `(1, 3/2)` in arbitrary dimension `d : ℕ` so
that `0 ≤ lpShell ≤ 1` follows automatically from disjoint transition regions and the standard Bony
paraproduct `T_u v = ∑_{j ≥ 1} S_{j-1} u · Δ_j v` has strict annulus localization.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace TruthMines.Core.EuclideanPeriodization
open Filter Topology MeasureTheory TruthMines.Core.EuclideanPeriodization TruthMines.Core.Analysis.FluidKinetic

/-! ## Integer Frequency Vectors and Relation to `torusFreq` -/

/-- Unscaled integer frequency vector `k ∈ ℝ^d` associated to a Fourier mode `k : Fin d → ℤ`. -/
def intFreq {d : ℕ} (k : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 fun i : Fin d => (k i : ℝ)

@[simp]
theorem intFreq_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    intFreq k i = (k i : ℝ) := rfl

@[simp]
theorem intFreq_zero {d : ℕ} : intFreq (d := d) 0 = 0 := by
  ext i; simp [intFreq]

theorem intFreq_neg {d : ℕ} (k : Fin d → ℤ) : intFreq (-k) = -intFreq k := by
  ext i; simp [intFreq]

theorem intFreq_add {d : ℕ} (k m : Fin d → ℤ) : intFreq (k + m) = intFreq k + intFreq m := by
  ext i; simp [intFreq]

theorem intFreq_sub {d : ℕ} (k m : Fin d → ℤ) : intFreq (k - m) = intFreq k - intFreq m := by
  ext i; simp [intFreq]

theorem torusFreq_eq_two_pi_smul_intFreq {d : ℕ} (k : Fin d → ℤ) :
    torusFreq k = (2 * Real.pi) • intFreq k := by
  ext i; simp [torusFreq_apply, intFreq_apply]

theorem norm_torusFreq_eq {d : ℕ} (k : Fin d → ℤ) :
    ‖torusFreq k‖ = 2 * Real.pi * ‖intFreq k‖ := by
  rw [torusFreq_eq_two_pi_smul_intFreq, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem one_le_norm_intFreq {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    1 ≤ ‖intFreq k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1z : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
  have h1r : (1 : ℝ) ≤ |intFreq k i| := by
    change (1 : ℝ) ≤ |(k i : ℝ)|
    exact_mod_cast h1z
  exact h1r.trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (intFreq k) i)

theorem mem_freqCube_of_norm_intFreq_le {d R : ℕ} {k : Fin d → ℤ}
    (hk : ‖intFreq k‖ ≤ (R : ℝ)) : k ∈ freqCube d R := by
  rw [mem_freqCube_iff]
  intro i
  have hle1 : |(k i : ℝ)| ≤ ‖intFreq k‖ := by
    simpa only [Real.norm_eq_abs, intFreq_apply] using PiLp.norm_apply_le (intFreq k) i
  exact_mod_cast hle1.trans hk

/-! ## Smooth Even Bump Functions and Dyadic Symbols -/

/-- Even-symmetrized smooth radial bump function on `Space d` equal to `1` on `‖ξ‖ ≤ rIn` and `0`
on `‖ξ‖ ≥ rOut`. -/
def symmBump (d : ℕ) (rIn rOut : ℝ) (hrIn : 0 < rIn) (h : rIn < rOut) (ξ : Space d) : ℝ :=
  let b : ContDiffBump (0 : Space d) := ⟨rIn, rOut, hrIn, h⟩
  (b ξ + b (-ξ)) / 2

theorem contDiff_symmBump (d : ℕ) (rIn rOut : ℝ) (hrIn : 0 < rIn) (h : rIn < rOut) :
    ContDiff ℝ (⊤ : ℕ∞) (symmBump d rIn rOut hrIn h) := by
  let b : ContDiffBump (0 : Space d) := ⟨rIn, rOut, hrIn, h⟩
  exact (b.contDiff.add (b.contDiff.comp contDiff_neg)).div_const 2

theorem symmBump_neg (d : ℕ) (rIn rOut : ℝ) (hrIn : 0 < rIn) (h : rIn < rOut) (ξ : Space d) :
    symmBump d rIn rOut hrIn h (-ξ) = symmBump d rIn rOut hrIn h ξ := by
  unfold symmBump; simp [add_comm]

theorem symmBump_nonneg (d : ℕ) (rIn rOut : ℝ) (hrIn : 0 < rIn) (h : rIn < rOut) (ξ : Space d) :
    0 ≤ symmBump d rIn rOut hrIn h ξ := by
  let b : ContDiffBump (0 : Space d) := ⟨rIn, rOut, hrIn, h⟩
  exact div_nonneg (add_nonneg b.nonneg b.nonneg) (by norm_num)

theorem symmBump_le_one (d : ℕ) (rIn rOut : ℝ) (hrIn : 0 < rIn) (h : rIn < rOut) (ξ : Space d) :
    symmBump d rIn rOut hrIn h ξ ≤ 1 := by
  let b : ContDiffBump (0 : Space d) := ⟨rIn, rOut, hrIn, h⟩
  change (b ξ + b (-ξ)) / 2 ≤ 1
  linarith [b.le_one (x := ξ), b.le_one (x := -ξ)]

theorem symmBump_eq_one_of_norm_le {d : ℕ} {rIn rOut : ℝ} {hrIn : 0 < rIn} {h : rIn < rOut}
    {ξ : Space d} (hξ : ‖ξ‖ ≤ rIn) : symmBump d rIn rOut hrIn h ξ = 1 := by
  let b : ContDiffBump (0 : Space d) := ⟨rIn, rOut, hrIn, h⟩
  have h1 : b ξ = 1 := b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right])
  have h2 : b (-ξ) = 1 :=
    b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, norm_neg])
  change (b ξ + b (-ξ)) / 2 = 1
  linarith

theorem symmBump_eq_zero_of_norm_ge {d : ℕ} {rIn rOut : ℝ} {hrIn : 0 < rIn} {h : rIn < rOut}
    {ξ : Space d} (hξ : rOut ≤ ‖ξ‖) : symmBump d rIn rOut hrIn h ξ = 0 := by
  let b : ContDiffBump (0 : Space d) := ⟨rIn, rOut, hrIn, h⟩
  have h1 : b ξ = 0 := b.zero_of_le_dist (by simpa [dist_zero_right])
  have h2 : b (-ξ) = 0 := b.zero_of_le_dist (by simpa [dist_zero_right, norm_neg])
  change (b ξ + b (-ξ)) / 2 = 0
  linarith

/-- Smooth even low-frequency cutoff `χ ∈ C_c^∞(ℝ^d)` with `χ = 1` on `‖ξ‖ ≤ 1` and `χ = 0` on
`‖ξ‖ ≥ 3 / 2`. -/
def lpCutoff (d : ℕ) : Space d → ℝ :=
  symmBump d 1 (3 / 2) zero_lt_one (by norm_num)

/-- Smooth even dyadic shell `φ(ξ) = χ(ξ / 2) - χ(ξ) ∈ C_c^∞(ℝ^d)` supported in `{1 < ‖ξ‖ < 3}`. -/
def lpShell (d : ℕ) (ξ : Space d) : ℝ :=
  lpCutoff d ((2 : ℝ)⁻¹ • ξ) - lpCutoff d ξ

/-- Thickened smooth low-frequency cutoff `χ̃ ∈ C_c^∞(ℝ^d)` with `χ̃ = 1` on `‖ξ‖ ≤ 3 / 2` and
`χ̃ = 0` on `‖ξ‖ ≥ 2`, used in Bernstein kernel estimates. -/
def thickLowCutoff (d : ℕ) : Space d → ℝ :=
  symmBump d (3 / 2) 2 (by norm_num) (by norm_num)

/-- Thickened smooth annulus cutoff `φ̃ ∈ C_c^∞(ℝ^d)` with `φ̃ = 1` on `1 ≤ ‖ξ‖ ≤ 3` and
`φ̃ = 0` for `‖ξ‖ ≤ 1 / 2` or `‖ξ‖ ≥ 4`. -/
def thickShellCutoff (d : ℕ) (ξ : Space d) : ℝ :=
  thickLowCutoff d ((2 : ℝ)⁻¹ • ξ) - thickLowCutoff d ((2 : ℝ) • ξ)

theorem contDiff_lpCutoff (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lpCutoff d) :=
  contDiff_symmBump d 1 (3 / 2) zero_lt_one (by norm_num)

theorem contDiff_lpShell (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lpShell d) :=
  ((contDiff_lpCutoff d).comp (contDiff_const_smul (2 : ℝ)⁻¹)).sub (contDiff_lpCutoff d)

theorem contDiff_thickLowCutoff (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (thickLowCutoff d) :=
  contDiff_symmBump d (3 / 2) 2 (by norm_num) (by norm_num)

theorem contDiff_thickShellCutoff (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (thickShellCutoff d) :=
  ((contDiff_thickLowCutoff d).comp (contDiff_const_smul (2 : ℝ)⁻¹)).sub
    ((contDiff_thickLowCutoff d).comp (contDiff_const_smul (2 : ℝ)))

theorem lpCutoff_neg {d : ℕ} (ξ : Space d) : lpCutoff d (-ξ) = lpCutoff d ξ :=
  symmBump_neg d 1 (3 / 2) zero_lt_one (by norm_num) ξ

theorem lpCutoff_nonneg {d : ℕ} (ξ : Space d) : 0 ≤ lpCutoff d ξ :=
  symmBump_nonneg d 1 (3 / 2) zero_lt_one (by norm_num) ξ

theorem lpCutoff_le_one {d : ℕ} (ξ : Space d) : lpCutoff d ξ ≤ 1 :=
  symmBump_le_one d 1 (3 / 2) zero_lt_one (by norm_num) ξ

theorem lpCutoff_eq_one_of_norm_le {d : ℕ} {ξ : Space d} (hξ : ‖ξ‖ ≤ 1) : lpCutoff d ξ = 1 :=
  symmBump_eq_one_of_norm_le hξ

theorem lpCutoff_eq_zero_of_norm_ge {d : ℕ} {ξ : Space d} (hξ : 3 / 2 ≤ ‖ξ‖) : lpCutoff d ξ = 0 :=
  symmBump_eq_zero_of_norm_ge hξ

theorem lpShell_neg {d : ℕ} (ξ : Space d) : lpShell d (-ξ) = lpShell d ξ := by
  simp [lpShell, smul_neg, lpCutoff_neg]

theorem lpShell_eq_zero_of_norm_le {d : ℕ} {ξ : Space d} (hξ : ‖ξ‖ ≤ 1) : lpShell d ξ = 0 := by
  unfold lpShell
  rw [lpCutoff_eq_one_of_norm_le (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      lpCutoff_eq_one_of_norm_le hξ, sub_self]

theorem lpShell_eq_zero_of_norm_ge {d : ℕ} {ξ : Space d} (hξ : 3 ≤ ‖ξ‖) : lpShell d ξ = 0 := by
  unfold lpShell
  rw [lpCutoff_eq_zero_of_norm_ge (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      lpCutoff_eq_zero_of_norm_ge (by linarith), sub_self]

theorem lpShell_nonneg {d : ℕ} (ξ : Space d) : 0 ≤ lpShell d ξ := by
  unfold lpShell
  by_cases h : ‖ξ‖ ≤ 3 / 2
  · have hhalf : ‖(2 : ℝ)⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    rw [lpCutoff_eq_one_of_norm_le hhalf]
    linarith [lpCutoff_le_one ξ]
  · rw [lpCutoff_eq_zero_of_norm_ge (le_of_not_ge h), sub_zero]
    exact lpCutoff_nonneg _

theorem lpShell_le_one {d : ℕ} (ξ : Space d) : lpShell d ξ ≤ 1 := by
  unfold lpShell
  linarith [lpCutoff_le_one ((2 : ℝ)⁻¹ • ξ), lpCutoff_nonneg ξ]

theorem thickLowCutoff_eq_one_of_norm_le {d : ℕ} {ξ : Space d} (hξ : ‖ξ‖ ≤ 3 / 2) :
    thickLowCutoff d ξ = 1 :=
  symmBump_eq_one_of_norm_le hξ

theorem thickLowCutoff_eq_zero_of_norm_ge {d : ℕ} {ξ : Space d} (hξ : 2 ≤ ‖ξ‖) :
    thickLowCutoff d ξ = 0 :=
  symmBump_eq_zero_of_norm_ge hξ

theorem thickShellCutoff_eq_one_of_mem {d : ℕ} {ξ : Space d} (h1 : 1 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 3) :
    thickShellCutoff d ξ = 1 := by
  unfold thickShellCutoff
  rw [thickLowCutoff_eq_one_of_norm_le
        (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      thickLowCutoff_eq_zero_of_norm_ge
        (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      sub_zero]

theorem thickShellCutoff_eq_zero_of_norm_le {d : ℕ} {ξ : Space d} (hξ : ‖ξ‖ ≤ 1 / 2) :
    thickShellCutoff d ξ = 0 := by
  unfold thickShellCutoff
  rw [thickLowCutoff_eq_one_of_norm_le
        (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      thickLowCutoff_eq_one_of_norm_le
        (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      sub_self]

theorem thickShellCutoff_eq_zero_of_norm_ge {d : ℕ} {ξ : Space d} (hξ : 4 ≤ ‖ξ‖) :
    thickShellCutoff d ξ = 0 := by
  unfold thickShellCutoff
  rw [thickLowCutoff_eq_zero_of_norm_ge
        (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      thickLowCutoff_eq_zero_of_norm_ge
        (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      sub_self]

/-! ## Indexed Littlewood–Paley Symbols `ψ_j` and `χ_j` (`j : ℤ`) -/

/-- The `j`-th Littlewood–Paley dyadic Fourier multiplier symbol on `Space d`:
`0` for `j < -1`, `lpCutoff d ξ` for `j = -1`, and `lpShell d (2^{-j} • ξ)` for `j ≥ 0`. -/
def dyadicSymbol (d : ℕ) (j : ℤ) (ξ : Space d) : ℝ :=
  if j < -1 then 0
  else if j = -1 then lpCutoff d ξ
  else lpShell d ((2 : ℝ) ^ (-j) • ξ)

/-- The low-frequency partial-sum symbol `∑_{k = -1}^{j - 1} dyadicSymbol d k ξ`:
`0` for `j ≤ -1` and `lpCutoff d (2^{-j} • ξ)` for `j ≥ 0`. -/
def lowSymbol (d : ℕ) (j : ℤ) (ξ : Space d) : ℝ :=
  if j ≤ -1 then 0 else lpCutoff d ((2 : ℝ) ^ (-j) • ξ)

theorem dyadicSymbol_neg {d : ℕ} (j : ℤ) (ξ : Space d) :
    dyadicSymbol d j (-ξ) = dyadicSymbol d j ξ := by
  unfold dyadicSymbol
  split_ifs
  · rfl
  · exact lpCutoff_neg ξ
  · rw [smul_neg, lpShell_neg]

theorem lowSymbol_neg {d : ℕ} (j : ℤ) (ξ : Space d) :
    lowSymbol d j (-ξ) = lowSymbol d j ξ := by
  unfold lowSymbol
  split_ifs
  · rfl
  · rw [smul_neg, lpCutoff_neg]

theorem dyadicSymbol_nonneg {d : ℕ} (j : ℤ) (ξ : Space d) : 0 ≤ dyadicSymbol d j ξ := by
  unfold dyadicSymbol
  split_ifs
  · exact le_rfl
  · exact lpCutoff_nonneg ξ
  · exact lpShell_nonneg _

theorem dyadicSymbol_le_one {d : ℕ} (j : ℤ) (ξ : Space d) : dyadicSymbol d j ξ ≤ 1 := by
  unfold dyadicSymbol
  split_ifs
  · exact zero_le_one
  · exact lpCutoff_le_one ξ
  · exact lpShell_le_one _

theorem lowSymbol_nonneg {d : ℕ} (j : ℤ) (ξ : Space d) : 0 ≤ lowSymbol d j ξ := by
  unfold lowSymbol
  split_ifs
  · exact le_rfl
  · exact lpCutoff_nonneg _

theorem lowSymbol_le_one {d : ℕ} (j : ℤ) (ξ : Space d) : lowSymbol d j ξ ≤ 1 := by
  unfold lowSymbol
  split_ifs
  · exact zero_le_one
  · exact lpCutoff_le_one _

theorem dyadicSymbol_of_lt {d : ℕ} {j : ℤ} (hj : j < -1) (ξ : Space d) :
    dyadicSymbol d j ξ = 0 := by simp [dyadicSymbol, hj]

theorem dyadicSymbol_neg_one {d : ℕ} (ξ : Space d) :
    dyadicSymbol d (-1) ξ = lpCutoff d ξ := by simp [dyadicSymbol]

theorem dyadicSymbol_of_nonneg {d : ℕ} {j : ℤ} (hj : 0 ≤ j) (ξ : Space d) :
    dyadicSymbol d j ξ = lpShell d ((2 : ℝ) ^ (-j) • ξ) := by
  unfold dyadicSymbol
  simp only [show ¬ j < -1 by omega, show j ≠ -1 by omega, ↓reduceIte]

theorem lowSymbol_of_nonneg {d : ℕ} {j : ℤ} (hj : 0 ≤ j) (ξ : Space d) :
    lowSymbol d j ξ = lpCutoff d ((2 : ℝ) ^ (-j) • ξ) := by
  unfold lowSymbol
  simp only [show ¬ j ≤ -1 by omega, ↓reduceIte]

theorem lowSymbol_of_le {d : ℕ} {j : ℤ} (hj : j ≤ -1) (ξ : Space d) :
    lowSymbol d j ξ = 0 := by
  unfold lowSymbol
  simp only [hj, ↓reduceIte]

theorem dyadicSymbol_eq_zero_of_norm_le {d : ℕ} {j : ℤ} (hj : 0 ≤ j) {ξ : Space d}
    (hξ : ‖ξ‖ ≤ (2 : ℝ) ^ j) : dyadicSymbol d j ξ = 0 := by
  rw [dyadicSymbol_of_nonneg hj]
  apply lpShell_eq_zero_of_norm_le
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (2 : ℝ) ^ (-j) * ‖ξ‖
      ≤ (2 : ℝ) ^ (-j) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hξ (by positivity)
    _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]

theorem dyadicSymbol_eq_zero_of_norm_ge {d : ℕ} {j : ℤ} (hj : -1 ≤ j) {ξ : Space d}
    (hξ : 3 * (2 : ℝ) ^ j ≤ ‖ξ‖) : dyadicSymbol d j ξ = 0 := by
  by_cases h1 : j = -1
  · subst h1
    rw [dyadicSymbol_neg_one]
    apply lpCutoff_eq_zero_of_norm_ge
    norm_num at hξ; exact hξ
  · have hj0 : 0 ≤ j := by omega
    rw [dyadicSymbol_of_nonneg hj0]
    apply lpShell_eq_zero_of_norm_ge
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (3 : ℝ) = (2 : ℝ) ^ (-j) * (3 * (2 : ℝ) ^ j) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-j)) 3, mul_assoc,
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
      _ ≤ (2 : ℝ) ^ (-j) * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ (by positivity)

theorem norm_lt_of_dyadicSymbol_ne_zero {d : ℕ} {j : ℤ} (hj : -1 ≤ j) {ξ : Space d}
    (h : dyadicSymbol d j ξ ≠ 0) : ‖ξ‖ < 3 * (2 : ℝ) ^ j := by
  by_contra hc
  exact h (dyadicSymbol_eq_zero_of_norm_ge hj (le_of_not_gt hc))

theorem norm_gt_of_dyadicSymbol_ne_zero {d : ℕ} {j : ℤ} (hj : 0 ≤ j) {ξ : Space d}
    (h : dyadicSymbol d j ξ ≠ 0) : (2 : ℝ) ^ j < ‖ξ‖ := by
  by_contra hc
  exact h (dyadicSymbol_eq_zero_of_norm_le hj (le_of_not_gt hc))

theorem lowSymbol_eq_zero_of_norm_ge {d : ℕ} {j : ℤ} {ξ : Space d}
    (hξ : (3 / 2 : ℝ) * (2 : ℝ) ^ j ≤ ‖ξ‖) : lowSymbol d j ξ = 0 := by
  by_cases hj : j ≤ -1
  · exact lowSymbol_of_le hj ξ
  · rw [lowSymbol_of_nonneg (by omega)]
    apply lpCutoff_eq_zero_of_norm_ge
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (3 / 2 : ℝ) = (2 : ℝ) ^ (-j) * ((3 / 2 : ℝ) * (2 : ℝ) ^ j) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-j)) (3 / 2), mul_assoc,
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
      _ ≤ (2 : ℝ) ^ (-j) * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ (by positivity)

theorem norm_lt_of_lowSymbol_ne_zero {d : ℕ} {j : ℤ} {ξ : Space d}
    (h : lowSymbol d j ξ ≠ 0) : ‖ξ‖ < (3 / 2 : ℝ) * (2 : ℝ) ^ j := by
  by_contra hc
  exact h (lowSymbol_eq_zero_of_norm_ge (le_of_not_gt hc))

theorem lowSymbol_eq_one_of_norm_le {d : ℕ} {j : ℤ} (hj : 0 ≤ j) {ξ : Space d}
    (hξ : ‖ξ‖ ≤ (2 : ℝ) ^ j) : lowSymbol d j ξ = 1 := by
  rw [lowSymbol_of_nonneg hj]
  apply lpCutoff_eq_one_of_norm_le
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (2 : ℝ) ^ (-j) * ‖ξ‖
      ≤ (2 : ℝ) ^ (-j) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hξ (by positivity)
    _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]

/-- Exact telescoping identity: `∑_{k = -1}^{j - 1} dyadicSymbol d k ξ = lowSymbol d j ξ`. -/
theorem sum_dyadicSymbol_Ico {d : ℕ} (j : ℤ) (ξ : Space d) :
    ∑ k ∈ Finset.Ico (-1 : ℤ) j, dyadicSymbol d k ξ = lowSymbol d j ξ := by
  by_cases hj : j ≤ 0
  · by_cases h0 : j = 0
    · subst h0
      have hico : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
      rw [hico, Finset.sum_singleton, dyadicSymbol_neg_one, lowSymbol_of_nonneg le_rfl]
      simp
    · have hempty : Finset.Ico (-1 : ℤ) j = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, lowSymbol_of_le (by omega)]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, j = (n : ℤ) := ⟨j.toNat, by omega⟩
    subst hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        have hico : Finset.Ico (-1 : ℤ) 1 = {-1, 0} := by decide
        simp only [Nat.cast_one, zero_add]
        rw [hico, Finset.sum_pair (by norm_num), dyadicSymbol_neg_one,
            dyadicSymbol_of_nonneg le_rfl, lowSymbol_of_nonneg (by norm_num)]
        simp only [neg_zero, zpow_zero, one_smul, lpShell, zpow_neg_one]
        ring
      · have hpos : (0 : ℤ) < (n : ℤ) := by omega
        have hstep : Finset.Ico (-1 : ℤ) ((n + 1 : ℕ) : ℤ) =
            insert (n : ℤ) (Finset.Ico (-1 : ℤ) (n : ℤ)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hstep, Finset.sum_insert (by simp), ih (by omega),
            dyadicSymbol_of_nonneg hpos.le, lowSymbol_of_nonneg hpos.le,
            lowSymbol_of_nonneg (by omega)]
        unfold lpShell
        have hsc : (2 : ℝ)⁻¹ • ((2 : ℝ) ^ (-(n : ℤ)) • ξ) = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) • ξ := by
          rw [smul_smul]; congr 1
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              zpow_neg_one, mul_comm]
        rw [hsc]; ring

theorem lowSymbol_succ_sub {d : ℕ} {j : ℤ} (hj : -1 ≤ j) (ξ : Space d) :
    lowSymbol d (j + 1) ξ - lowSymbol d j ξ = dyadicSymbol d j ξ := by
  rw [← sum_dyadicSymbol_Ico, ← sum_dyadicSymbol_Ico]
  have hstep : Finset.Ico (-1 : ℤ) (j + 1) = insert j (Finset.Ico (-1 : ℤ) j) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hstep, Finset.sum_insert (by simp), add_sub_cancel_right]

/-- At every `ξ ∈ Space d`, `dyadicSymbol d ((n : ℤ) - 1) ξ` vanishes for all sufficiently large
`n`, and the full series sums identically to `1`. -/
theorem hasSum_dyadicSymbol {d : ℕ} (ξ : Space d) :
    HasSum (fun n : ℕ => dyadicSymbol d ((n : ℤ) - 1) ξ) 1 := by
  let N : ℕ := ⌈‖ξ‖⌉₊
  have hzero : ∀ n : ℕ, n ∉ Finset.range (N + 2) → dyadicSymbol d ((n : ℤ) - 1) ξ = 0 := by
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    apply dyadicSymbol_eq_zero_of_norm_le (by omega)
    calc ‖ξ‖ ≤ (N : ℝ) := Nat.le_ceil ‖ξ‖
      _ ≤ (n : ℝ) - 1 := by
          have : N + 1 ≤ n := by omega
          have : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
      _ ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := by
          have hm : 0 ≤ (n : ℤ) - 1 := by omega
          let m : ℕ := ((n : ℤ) - 1).toNat
          have hmeq : (m : ℤ) = (n : ℤ) - 1 := Int.toNat_of_nonneg hm
          rw [← hmeq, zpow_natCast]
          have : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
          have : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast this
          have hm_real : (m : ℝ) = (n : ℝ) - 1 := by exact_mod_cast hmeq
          linarith
  have hsum : ∑ n ∈ Finset.range (N + 2), dyadicSymbol d ((n : ℤ) - 1) ξ = 1 := by
    have hbij : ∑ n ∈ Finset.range (N + 2), dyadicSymbol d ((n : ℤ) - 1) ξ =
        ∑ k ∈ Finset.Ico (-1 : ℤ) ((N + 1 : ℕ) : ℤ), dyadicSymbol d k ξ := by
      refine Finset.sum_bij (fun n _ => (n : ℤ) - 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Ico]; omega
      · intro a _ b _ h; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        refine ⟨(k + 1).toNat, ?_, ?_⟩
        · simp only [Finset.mem_range]; omega
        · omega
    rw [hbij, sum_dyadicSymbol_Ico]
    apply lowSymbol_eq_one_of_norm_le (by omega)
    calc ‖ξ‖ ≤ (N : ℝ) := Nat.le_ceil ‖ξ‖
      _ ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      _ ≤ (2 : ℝ) ^ ((N + 1 : ℕ) : ℤ) := by
          rw [zpow_natCast]
          exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

theorem tsum_dyadicSymbol {d : ℕ} (ξ : Space d) :
    ∑' n : ℕ, dyadicSymbol d ((n : ℤ) - 1) ξ = 1 :=
  (hasSum_dyadicSymbol ξ).tsum_eq

/-! ## Finite-Overlap Orthogonality and Square-Sum Equivalence -/

/-- **Almost-orthogonality of Littlewood–Paley shells**:
`ψ_j(ξ) * ψ_k(ξ) = 0` whenever `|j - k| ≥ 2`. -/
theorem dyadicSymbol_mul_eq_zero {d : ℕ} {j k : ℤ} (hjk : 2 ≤ |j - k|) (ξ : Space d) :
    dyadicSymbol d j ξ * dyadicSymbol d k ξ = 0 := by
  by_cases hj : j < -1
  · simp [dyadicSymbol_of_lt hj]
  by_cases hk : k < -1
  · simp [dyadicSymbol_of_lt hk]
  push Not at hj hk
  have hlt_or : j + 2 ≤ k ∨ k + 2 ≤ j := by
    rw [le_abs] at hjk; omega
  rcases hlt_or with h | h
  · by_cases h1 : dyadicSymbol d j ξ = 0
    · simp [h1]
    · have hnorm : ‖ξ‖ < 3 * (2 : ℝ) ^ j := norm_lt_of_dyadicSymbol_ne_zero hj h1
      have hzero : dyadicSymbol d k ξ = 0 := by
        apply dyadicSymbol_eq_zero_of_norm_le (by omega)
        calc ‖ξ‖ ≤ 3 * (2 : ℝ) ^ j := hnorm.le
          _ ≤ 4 * (2 : ℝ) ^ j := by
              have : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
              linarith
          _ = (2 : ℝ) ^ (j + 2) := by
              rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
          _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) h
      simp [hzero]
  · by_cases h1 : dyadicSymbol d k ξ = 0
    · simp [h1]
    · have hnorm : ‖ξ‖ < 3 * (2 : ℝ) ^ k := norm_lt_of_dyadicSymbol_ne_zero hk h1
      have hzero : dyadicSymbol d j ξ = 0 := by
        apply dyadicSymbol_eq_zero_of_norm_le (by omega)
        calc ‖ξ‖ ≤ 3 * (2 : ℝ) ^ k := hnorm.le
          _ ≤ 4 * (2 : ℝ) ^ k := by
              have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
              linarith
          _ = (2 : ℝ) ^ (k + 2) := by
              rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
          _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) h
      simp [hzero]

theorem dyadicSymbol_sq_summable {d : ℕ} (ξ : Space d) :
    Summable (fun n : ℕ => dyadicSymbol d ((n : ℤ) - 1) ξ ^ 2) := by
  refine (hasSum_dyadicSymbol ξ).summable.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
  have h0 := dyadicSymbol_nonneg ((n : ℤ) - 1) ξ
  have h1 := dyadicSymbol_le_one ((n : ℤ) - 1) ξ
  nlinarith

/-- Uniform square-sum upper bound: `∑' n, ψ_{n-1}(ξ)² ≤ 1`. -/
theorem tsum_dyadicSymbol_sq_le_one {d : ℕ} (ξ : Space d) :
    ∑' n : ℕ, dyadicSymbol d ((n : ℤ) - 1) ξ ^ 2 ≤ 1 := by
  rw [← tsum_dyadicSymbol ξ]
  refine (dyadicSymbol_sq_summable ξ).tsum_le_tsum (fun n => ?_) (hasSum_dyadicSymbol ξ).summable
  have h0 := dyadicSymbol_nonneg ((n : ℤ) - 1) ξ
  have h1 := dyadicSymbol_le_one ((n : ℤ) - 1) ξ
  nlinarith

/-- Uniform square-sum lower bound: `1 / 2 ≤ ∑' n, ψ_{n-1}(ξ)²` (at most two consecutive terms
are nonzero at any `ξ`). -/
theorem half_le_tsum_dyadicSymbol_sq {d : ℕ} (ξ : Space d) :
    (1 / 2 : ℝ) ≤ ∑' n : ℕ, dyadicSymbol d ((n : ℤ) - 1) ξ ^ 2 := by
  have hsum := hasSum_dyadicSymbol ξ
  by_cases hex : ∃ n : ℕ, dyadicSymbol d ((n : ℤ) - 1) ξ ≠ 0
  · let m : ℕ := Nat.find hex
    have hm_ne : dyadicSymbol d ((m : ℤ) - 1) ξ ≠ 0 := Nat.find_spec hex
    have hzero : ∀ n : ℕ, n ∉ ({m, m + 1} : Finset ℕ) → dyadicSymbol d ((n : ℤ) - 1) ξ = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      by_cases hlt : n < m
      · exact not_not.mp (Nat.find_min hex hlt)
      · have hge : m + 2 ≤ n := by omega
        have hmul := dyadicSymbol_mul_eq_zero (j := (m : ℤ) - 1) (k := (n : ℤ) - 1)
          (by rw [le_abs]; omega) ξ
        exact (mul_eq_zero.mp hmul).resolve_left hm_ne
    have hpair : dyadicSymbol d ((m : ℤ) - 1) ξ + dyadicSymbol d (((m + 1 : ℕ) : ℤ) - 1) ξ = 1 := by
      have h1 := hsum.unique (hasSum_sum_of_ne_finset_zero hzero)
      rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self m))] at h1
      exact h1.symm
    have hsq_sum :
        dyadicSymbol d ((m : ℤ) - 1) ξ ^ 2 + dyadicSymbol d (((m + 1 : ℕ) : ℤ) - 1) ξ ^ 2 ≤
          ∑' n : ℕ, dyadicSymbol d ((n : ℤ) - 1) ξ ^ 2 := by
      have h := (dyadicSymbol_sq_summable ξ).sum_le_tsum ({m, m + 1} : Finset ℕ)
        (fun _ _ => sq_nonneg _)
      rwa [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self m))] at h
    nlinarith [sq_nonneg (dyadicSymbol d ((m : ℤ) - 1) ξ -
      dyadicSymbol d (((m + 1 : ℕ) : ℤ) - 1) ξ)]
  · push Not at hex
    have h0 := hsum.unique (by simpa only [hex] using hasSum_zero)
    norm_num at h0

/-! ## Bony Paraproduct Spectral Localization Lemmas -/

/-- Exact annulus localization of a Bony paraproduct term `S_{j-1}(η) * Δ_j(ζ)` for `j ≥ 1`:
`(1 / 4) * 2^j < ‖η + ζ‖ < (15 / 4) * 2^j`. -/
theorem lowSymbol_mul_dyadicSymbol_support {d : ℕ} {j : ℤ} (hj : 1 ≤ j) {η ζ : Space d}
    (h : lowSymbol d (j - 1) η * dyadicSymbol d j ζ ≠ 0) :
    (1 / 4 : ℝ) * (2 : ℝ) ^ j < ‖η + ζ‖ ∧ ‖η + ζ‖ < (15 / 4 : ℝ) * (2 : ℝ) ^ j := by
  have h1 : lowSymbol d (j - 1) η ≠ 0 := left_ne_zero_of_mul h
  have h2 : dyadicSymbol d j ζ ≠ 0 := right_ne_zero_of_mul h
  have hη : ‖η‖ < (3 / 2 : ℝ) * (2 : ℝ) ^ (j - 1) := norm_lt_of_lowSymbol_ne_zero h1
  have hζ_lo : (2 : ℝ) ^ j < ‖ζ‖ := norm_gt_of_dyadicSymbol_ne_zero (by omega) h2
  have hζ_hi : ‖ζ‖ < 3 * (2 : ℝ) ^ j := norm_lt_of_dyadicSymbol_ne_zero (by omega) h2
  have hpow : (2 : ℝ) ^ (j - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ j := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
  rw [hpow] at hη
  constructor
  · have htri : ‖ζ‖ - ‖η‖ ≤ ‖η + ζ‖ := by
      have := norm_sub_le (η + ζ) η
      rw [add_sub_cancel_left] at this
      linarith
    linarith
  · have htri : ‖η + ζ‖ ≤ ‖η‖ + ‖ζ‖ := norm_add_le η ζ
    linarith

/-- Spectral overlap bound for `Δ_ℓ (S_{j-1} u · Δ_j v)` (`j ≥ 1`, `ℓ ≥ -1`):
vanishes unless `j - 3 ≤ ℓ ≤ j + 1`. -/
theorem dyadicSymbol_mul_low_mul_dyadic_eq_zero {d : ℕ} {ℓ j : ℤ} (hℓ : -1 ≤ ℓ) (hj : 1 ≤ j)
    (hsep : ℓ < j - 3 ∨ j + 1 < ℓ) (η ζ : Space d) :
    dyadicSymbol d ℓ (η + ζ) * (lowSymbol d (j - 1) η * dyadicSymbol d j ζ) = 0 := by
  by_cases h : lowSymbol d (j - 1) η * dyadicSymbol d j ζ = 0
  · simp [h]
  · obtain ⟨hlo, hhi⟩ := lowSymbol_mul_dyadicSymbol_support hj h
    have hz : dyadicSymbol d ℓ (η + ζ) = 0 := by
      rcases hsep with hlt | hgt
      · apply dyadicSymbol_eq_zero_of_norm_ge hℓ
        have hle : ℓ + 4 ≤ j := by omega
        have hp : 3 * (2 : ℝ) ^ ℓ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ j := by
          calc 3 * (2 : ℝ) ^ ℓ
              ≤ 4 * (2 : ℝ) ^ ℓ := by
                  have : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
                  linarith
            _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (ℓ + 4) := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ j := by
                gcongr; norm_num
        linarith
      · apply dyadicSymbol_eq_zero_of_norm_le (by omega)
        have hle : j + 2 ≤ ℓ := by omega
        have hp : (15 / 4 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ℓ := by
          calc (15 / 4 : ℝ) * (2 : ℝ) ^ j
              ≤ 4 * (2 : ℝ) ^ j := by
                  have : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
                  linarith
            _ = (2 : ℝ) ^ (j + 2) := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            _ ≤ (2 : ℝ) ^ ℓ := zpow_le_zpow_right₀ (by norm_num) hle
        linarith
    simp [hz]

/-- Spectral ball localization of a Bony remainder term `Δ_j(η) * Δ_k(ζ)` with `|j - k| ≤ 1`:
`‖η + ζ‖ < 6 * 2^(max j k)`. -/
theorem dyadicSymbol_pair_sum_support {d : ℕ} {j k : ℤ} (hj : -1 ≤ j) (hk : -1 ≤ k)
    {η ζ : Space d} (h : dyadicSymbol d j η * dyadicSymbol d k ζ ≠ 0) :
    ‖η + ζ‖ < 6 * (2 : ℝ) ^ (max j k) := by
  have hη : ‖η‖ < 3 * (2 : ℝ) ^ j := norm_lt_of_dyadicSymbol_ne_zero hj (left_ne_zero_of_mul h)
  have hζ : ‖ζ‖ < 3 * (2 : ℝ) ^ k := norm_lt_of_dyadicSymbol_ne_zero hk (right_ne_zero_of_mul h)
  have hpj : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (max j k) := zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _)
  have hpk : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (max j k) := zpow_le_zpow_right₀ (by norm_num) (le_max_right _ _)
  calc ‖η + ζ‖ ≤ ‖η‖ + ‖ζ‖ := norm_add_le η ζ
    _ < 3 * (2 : ℝ) ^ j + 3 * (2 : ℝ) ^ k := add_lt_add hη hζ
    _ ≤ 3 * (2 : ℝ) ^ (max j k) + 3 * (2 : ℝ) ^ (max j k) := by linarith
    _ = 6 * (2 : ℝ) ^ (max j k) := by ring

/-- Spectral overlap bound for `Δ_ℓ (Δ_j u · Δ_k v)` (`j, k ≥ -1`): vanishes whenever
`max j k + 3 ≤ ℓ`. -/
theorem dyadicSymbol_remainder_eq_zero {d : ℕ} {ℓ j k : ℤ} (hj : -1 ≤ j) (hk : -1 ≤ k)
    (hsep : max j k + 3 ≤ ℓ) (η ζ : Space d) :
    dyadicSymbol d ℓ (η + ζ) * (dyadicSymbol d j η * dyadicSymbol d k ζ) = 0 := by
  by_cases h : dyadicSymbol d j η * dyadicSymbol d k ζ = 0
  · simp [h]
  · have hsum := dyadicSymbol_pair_sum_support hj hk h
    have hz : dyadicSymbol d ℓ (η + ζ) = 0 := by
      apply dyadicSymbol_eq_zero_of_norm_le (by omega)
      calc ‖η + ζ‖ ≤ 6 * (2 : ℝ) ^ (max j k) := hsum.le
        _ ≤ 8 * (2 : ℝ) ^ (max j k) := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (max j k) := by positivity
            linarith
        _ = (2 : ℝ) ^ (max j k + 3) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        _ ≤ (2 : ℝ) ^ ℓ := zpow_le_zpow_right₀ (by norm_num) hsep
    simp [hz]

/-! ## Sobolev-Weight Comparability on Dyadic Supports -/

/-- Explicit lower comparability constant for `(1 + ‖2π k‖²) ^ (s / 2) / 2^(js)` on the support
of `dyadicSymbol d j (intFreq k)` (`j ≥ -1`). -/
def weightLowConst (s : ℝ) : ℝ :=
  min (min (1 * (2 : ℝ) ^ s) (((1 + (3 * Real.pi) ^ 2) ^ (s / 2)) * (2 : ℝ) ^ s))
      (min ((2 * Real.pi) ^ s) ((1 + (6 * Real.pi) ^ 2) ^ (s / 2)))

/-- Explicit upper comparability constant for `(1 + ‖2π k‖²) ^ (s / 2) / 2^(js)` on the support
of `dyadicSymbol d j (intFreq k)` (`j ≥ -1`). -/
def weightHighConst (s : ℝ) : ℝ :=
  max (max (1 * (2 : ℝ) ^ s) (((1 + (3 * Real.pi) ^ 2) ^ (s / 2)) * (2 : ℝ) ^ s))
      (max ((2 * Real.pi) ^ s) ((1 + (6 * Real.pi) ^ 2) ^ (s / 2)))

theorem weightLowConst_pos (s : ℝ) : 0 < weightLowConst s := by
  unfold weightLowConst; positivity

theorem weightHighConst_pos (s : ℝ) : 0 < weightHighConst s := by
  unfold weightHighConst; positivity

theorem sobolevWeight_bounds_on_dyadicSymbol {d : ℕ} (s : ℝ) {j : ℤ} (hj : -1 ≤ j)
    {k : Fin d → ℤ} (h : dyadicSymbol d j (intFreq k) ≠ 0) :
    weightLowConst s * (2 : ℝ) ^ ((j : ℝ) * s) ≤ sobolevWeight s k ∧
      sobolevWeight s k ≤ weightHighConst s * (2 : ℝ) ^ ((j : ℝ) * s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm_eq : ‖torusFreq k‖ = 2 * Real.pi * ‖intFreq k‖ := norm_torusFreq_eq k
  by_cases hj1 : j = -1
  · subst hj1
    have hlt : ‖intFreq k‖ < 3 / 2 := by
      have hlt0 := norm_lt_of_dyadicSymbol_ne_zero (by omega) h
      norm_num at hlt0
      exact hlt0
    have hlo : (1 : ℝ) ≤ 1 + ‖torusFreq k‖ ^ 2 := one_le_one_add_norm_torusFreq_sq k
    have hhi : 1 + ‖torusFreq k‖ ^ 2 ≤ 1 + (3 * Real.pi) ^ 2 := by
      rw [hnorm_eq]
      have : 2 * Real.pi * ‖intFreq k‖ ≤ 3 * Real.pi := by nlinarith
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (norm_nonneg (intFreq k))]
    have hpow : (2 : ℝ) ^ s * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      push_cast; simp
    by_cases hs : 0 ≤ s
    · constructor
      · calc weightLowConst s * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s)
            ≤ (1 * (2 : ℝ) ^ s) * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by
              gcongr; exact (min_le_left _ _).trans (min_le_left _ _)
          _ = 1 := by rw [one_mul, hpow]
          _ ≤ sobolevWeight s k := one_le_sobolevWeight hs k
      · calc sobolevWeight s k
            ≤ (1 + (3 * Real.pi) ^ 2) ^ (s / 2) :=
              Real.rpow_le_rpow (by positivity) hhi (by linarith)
          _ = ((1 + (3 * Real.pi) ^ 2) ^ (s / 2) * (2 : ℝ) ^ s) *
                (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by rw [mul_assoc, hpow, mul_one]
          _ ≤ weightHighConst s * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by
              gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
    · have hs' : s ≤ 0 := le_of_not_ge hs
      constructor
      · calc weightLowConst s * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s)
            ≤ ((1 + (3 * Real.pi) ^ 2) ^ (s / 2) * (2 : ℝ) ^ s) *
                (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by
              gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
          _ = (1 + (3 * Real.pi) ^ 2) ^ (s / 2) := by rw [mul_assoc, hpow, mul_one]
          _ ≤ sobolevWeight s k :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hhi (by linarith)
      · calc sobolevWeight s k
            ≤ 1 := by simpa only [sobolevWeight_zero] using sobolevWeight_mono hs' k
          _ = (1 * (2 : ℝ) ^ s) * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by rw [one_mul, hpow]
          _ ≤ weightHighConst s * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by
              gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  · have hj0 : 0 ≤ j := by omega
    have hgt : (2 : ℝ) ^ j < ‖intFreq k‖ := norm_gt_of_dyadicSymbol_ne_zero hj0 h
    have hlt : ‖intFreq k‖ < 3 * (2 : ℝ) ^ j := norm_lt_of_dyadicSymbol_ne_zero hj h
    have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_zpow₀ (by norm_num) hj0
    have hlo : (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 2 ≤ 1 + ‖torusFreq k‖ ^ 2 := by
      rw [hnorm_eq]
      have h1 : 2 * Real.pi * (2 : ℝ) ^ j ≤ 2 * Real.pi * ‖intFreq k‖ := by gcongr
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      linarith
    have hhi : 1 + ‖torusFreq k‖ ^ 2 ≤ (1 + (6 * Real.pi) ^ 2) * ((2 : ℝ) ^ j) ^ 2 := by
      rw [hnorm_eq]
      have h1 : 2 * Real.pi * ‖intFreq k‖ ≤ 6 * Real.pi * (2 : ℝ) ^ j := by nlinarith
      have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (norm_nonneg (intFreq k))]
    have hfac : (((2 : ℝ) ^ j) ^ 2) ^ (s / 2) = (2 : ℝ) ^ ((j : ℝ) * s) := by
      rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_natCast ((2 : ℝ) ^ (j : ℝ)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hpow_lo : ((2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 2) ^ (s / 2) =
        (2 * Real.pi) ^ s * (2 : ℝ) ^ ((j : ℝ) * s) := by
      rw [Real.mul_rpow (by positivity) (by positivity), hfac,
          ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    have hpow_hi : ((1 + (6 * Real.pi) ^ 2) * ((2 : ℝ) ^ j) ^ 2) ^ (s / 2) =
        (1 + (6 * Real.pi) ^ 2) ^ (s / 2) * (2 : ℝ) ^ ((j : ℝ) * s) := by
      rw [Real.mul_rpow (by positivity) (by positivity), hfac]
    by_cases hs : 0 ≤ s
    · constructor
      · calc weightLowConst s * (2 : ℝ) ^ ((j : ℝ) * s)
            ≤ (2 * Real.pi) ^ s * (2 : ℝ) ^ ((j : ℝ) * s) := by
              gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
          _ = ((2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 2) ^ (s / 2) := hpow_lo.symm
          _ ≤ sobolevWeight s k :=
              Real.rpow_le_rpow (by positivity) hlo (by linarith)
      · calc sobolevWeight s k
            ≤ ((1 + (6 * Real.pi) ^ 2) * ((2 : ℝ) ^ j) ^ 2) ^ (s / 2) :=
              Real.rpow_le_rpow (by positivity) hhi (by linarith)
          _ = (1 + (6 * Real.pi) ^ 2) ^ (s / 2) * (2 : ℝ) ^ ((j : ℝ) * s) := hpow_hi
          _ ≤ weightHighConst s * (2 : ℝ) ^ ((j : ℝ) * s) := by
              gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
    · have hs' : s ≤ 0 := le_of_not_ge hs
      constructor
      · calc weightLowConst s * (2 : ℝ) ^ ((j : ℝ) * s)
            ≤ (1 + (6 * Real.pi) ^ 2) ^ (s / 2) * (2 : ℝ) ^ ((j : ℝ) * s) := by
              gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
          _ = ((1 + (6 * Real.pi) ^ 2) * ((2 : ℝ) ^ j) ^ 2) ^ (s / 2) := hpow_hi.symm
          _ ≤ sobolevWeight s k :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hhi (by linarith)
      · calc sobolevWeight s k
            ≤ ((2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 2) ^ (s / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
          _ = (2 * Real.pi) ^ s * (2 : ℝ) ^ ((j : ℝ) * s) := hpow_lo
          _ ≤ weightHighConst s * (2 : ℝ) ^ ((j : ℝ) * s) := by
              gcongr; exact (le_max_left _ _).trans (le_max_right _ _)

/-! ## Trigonometric Polynomial Blocks on `UnitAddTorus (Fin d)` -/

/-- Finite frequency cube containing the support of `dyadicSymbol d j (intFreq ·)` and
`lowSymbol d j (intFreq ·)` for every `j : ℤ`. -/
def blockCube (d : ℕ) (j : ℤ) : Finset (Fin d → ℤ) :=
  freqCube d (3 * 2 ^ j.toNat)

theorem mem_blockCube_of_dyadicSymbol_ne_zero {d : ℕ} {j : ℤ} (hj : -1 ≤ j)
    {k : Fin d → ℤ} (h : dyadicSymbol d j (intFreq k) ≠ 0) : k ∈ blockCube d j := by
  apply mem_freqCube_of_norm_intFreq_le
  have hlt := norm_lt_of_dyadicSymbol_ne_zero hj h
  push_cast
  calc ‖intFreq k‖ ≤ 3 * (2 : ℝ) ^ j := hlt.le
    _ ≤ 3 * (2 : ℝ) ^ j.toNat := by
        rw [← zpow_natCast]
        gcongr; norm_num
        omega

theorem mem_blockCube_of_lowSymbol_ne_zero {d : ℕ} {j : ℤ}
    {k : Fin d → ℤ} (h : lowSymbol d j (intFreq k) ≠ 0) : k ∈ blockCube d j := by
  apply mem_freqCube_of_norm_intFreq_le
  have hlt := norm_lt_of_lowSymbol_ne_zero h
  push_cast
  calc ‖intFreq k‖ ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ j := hlt.le
    _ ≤ 3 * (2 : ℝ) ^ j.toNat := by
        rw [← zpow_natCast]
        have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j.toNat : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (j.toNat : ℤ) := by positivity
        linarith

/-- The `j`-th Littlewood–Paley frequency block `Δ_j c` evaluated as a continuous trigonometric
polynomial on `UnitAddTorus (Fin d)` for any Fourier coefficient sequence `c : (Fin d → ℤ) → ℂ`. -/
def blockPoly (d : ℕ) (j : ℤ) (c : (Fin d → ℤ) → ℂ) : C(UnitAddTorus (Fin d), ℂ) :=
  ∑ k ∈ blockCube d j, ((dyadicSymbol d j (intFreq k) : ℂ) * c k) • UnitAddTorus.mFourier k

/-- The low-frequency partial-sum operator `S_j c` evaluated as a continuous trigonometric
polynomial on `UnitAddTorus (Fin d)`. -/
def lowPoly (d : ℕ) (j : ℤ) (c : (Fin d → ℤ) → ℂ) : C(UnitAddTorus (Fin d), ℂ) :=
  ∑ k ∈ blockCube d j, ((lowSymbol d j (intFreq k) : ℂ) * c k) • UnitAddTorus.mFourier k

theorem norm_mFourier_apply {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [fourier_apply]

theorem blockPoly_zero (d : ℕ) (j : ℤ) : blockPoly d j 0 = 0 := by
  ext x; simp [blockPoly]

theorem blockPoly_add (d : ℕ) (j : ℤ) (c₁ c₂ : (Fin d → ℤ) → ℂ) :
    blockPoly d j (c₁ + c₂) = blockPoly d j c₁ + blockPoly d j c₂ := by
  ext x
  simp [blockPoly, mul_add, add_mul]
  rw [Finset.sum_add_distrib]

theorem blockPoly_sub (d : ℕ) (j : ℤ) (c₁ c₂ : (Fin d → ℤ) → ℂ) :
    blockPoly d j (c₁ - c₂) = blockPoly d j c₁ - blockPoly d j c₂ := by
  ext x
  simp [blockPoly, mul_sub, sub_mul]

theorem blockPoly_smul (d : ℕ) (j : ℤ) (a : ℂ) (c : (Fin d → ℤ) → ℂ) :
    blockPoly d j (a • c) = a • blockPoly d j c := by
  ext x
  simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem lowPoly_zero (d : ℕ) (j : ℤ) : lowPoly d j 0 = 0 := by
  ext x; simp [lowPoly]

theorem lowPoly_add (d : ℕ) (j : ℤ) (c₁ c₂ : (Fin d → ℤ) → ℂ) :
    lowPoly d j (c₁ + c₂) = lowPoly d j c₁ + lowPoly d j c₂ := by
  ext x
  simp [lowPoly, mul_add, add_mul]
  rw [Finset.sum_add_distrib]

theorem lowPoly_smul (d : ℕ) (j : ℤ) (a : ℂ) (c : (Fin d → ℤ) → ℂ) :
    lowPoly d j (a • c) = a • lowPoly d j c := by
  ext x
  simp only [lowPoly, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem mFourierCoeff_finset_sum_mFourier {d : ℕ} (S : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (⇑(∑ m ∈ S, a m • UnitAddTorus.mFourier m : C(UnitAddTorus (Fin d), ℂ))) k =
      if k ∈ S then a k else 0 := by
  have heq : (⇑(∑ m ∈ S, a m • UnitAddTorus.mFourier m : C(UnitAddTorus (Fin d), ℂ))) =
      fun x => ∑ m ∈ S, a m * UnitAddTorus.mFourier m x := by
    ext x; simp [ContinuousMap.coe_sum, Finset.sum_apply]
  rw [heq]
  unfold UnitAddTorus.mFourierCoeff
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum
        (f := fun m x => UnitAddTorus.mFourier (-k) x * (a m * UnitAddTorus.mFourier m x)) S
        fun m _ =>
          ((UnitAddTorus.mFourier (-k)).continuous.mul
            (continuous_const.mul (UnitAddTorus.mFourier m).continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)]
  have horth : ∀ m : Fin d → ℤ,
      ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) x * (a m * UnitAddTorus.mFourier m x) =
        if m = k then a k else 0 := by
    intro m
    have hre : (fun x : UnitAddTorus (Fin d) =>
        UnitAddTorus.mFourier (-k) x * (a m * UnitAddTorus.mFourier m x)) =
        fun x => a m * (conj (UnitAddTorus.mFourier k x) * UnitAddTorus.mFourier m x) := by
      ext x; rw [UnitAddTorus.mFourier_neg]; ring
    rw [hre, MeasureTheory.integral_const_mul]
    have hin := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) k m
    have hinner_eq : ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
        UnitAddTorus.mFourierLp (d := Fin d) 2 m⟫_ℂ =
        ∫ x : UnitAddTorus (Fin d),
          conj (UnitAddTorus.mFourier k x) * UnitAddTorus.mFourier m x := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 k,
        UnitAddTorus.coeFn_mFourierLp 2 m] with x hk hm
      rw [hk, hm, RCLike.inner_apply, mul_comm]
    rw [← hinner_eq, hin]
    by_cases h : k = m
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [horth]
  simp [Finset.sum_ite_eq']

@[simp]
theorem mFourierCoeff_blockPoly {d : ℕ} (j : ℤ) (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(blockPoly d j c)) k =
      (dyadicSymbol d j (intFreq k) : ℂ) * c k := by
  unfold blockPoly
  rw [mFourierCoeff_finset_sum_mFourier]
  split_ifs with hk
  · rfl
  · by_cases hj : j < -1
    · simp [dyadicSymbol_of_lt hj]
    · have hz : dyadicSymbol d j (intFreq k) = 0 := by
        by_contra hne
        exact hk (mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hne)
      simp [hz]

@[simp]
theorem mFourierCoeff_lowPoly {d : ℕ} (j : ℤ) (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(lowPoly d j c)) k =
      (lowSymbol d j (intFreq k) : ℂ) * c k := by
  unfold lowPoly
  rw [mFourierCoeff_finset_sum_mFourier]
  split_ifs with hk
  · rfl
  · have hz : lowSymbol d j (intFreq k) = 0 := by
      by_contra hne
      exact hk (mem_blockCube_of_lowSymbol_ne_zero hne)
    simp [hz]

theorem blockPoly_blockPoly_eq_zero {d : ℕ} {j k : ℤ} (hjk : 2 ≤ |j - k|)
    (c : (Fin d → ℤ) → ℂ) :
    blockPoly d j (fun m => UnitAddTorus.mFourierCoeff (⇑(blockPoly d k c)) m) = 0 := by
  ext x
  change (∑ m ∈ blockCube d j,
      ((dyadicSymbol d j (intFreq m) : ℂ) *
        UnitAddTorus.mFourierCoeff (⇑(blockPoly d k c)) m) • UnitAddTorus.mFourier m) x = 0
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    mFourierCoeff_blockPoly]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hz : (dyadicSymbol d j (intFreq m) : ℂ) * (dyadicSymbol d k (intFreq m) : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, dyadicSymbol_mul_eq_zero hjk, Complex.ofReal_zero]
  rw [← mul_assoc, hz, zero_mul, zero_mul]

/-- Exact Parseval identity for a single frequency block `blockPoly d j c`. -/
theorem eLpNorm_two_blockPoly_sq {d : ℕ} {j : ℤ} (hj : -1 ≤ j) (c : (Fin d → ℤ) → ℂ) :
    (eLpNorm (⇑(blockPoly d j c)) 2 volume).toReal ^ 2 =
      ∑ k ∈ blockCube d j, dyadicSymbol d j (intFreq k) ^ 2 * ‖c k‖ ^ 2 := by
  let g : TorusL2 d := ContinuousMap.toLp 2 volume ℂ (blockPoly d j c)
  have hnorm : ‖g‖ = (eLpNorm (⇑(blockPoly d j c)) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp volume (blockPoly d j c))]
  rw [← hnorm]
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff g
  have hnorm_sq : ∫ x : UnitAddTorus (Fin d), ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
    have h := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def g g)
    have hself : RCLike.re (K := ℂ) ⟪g, g⟫_ℂ = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
    rw [hself, ← integral_re (L2.integrable_inner g g)] at h
    rw [h]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [RCLike.re_to_complex, ← Complex.ofReal_pow]
  rw [hnorm_sq] at hparseval
  have hg_coeff : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (⇑g) k = (dyadicSymbol d j (intFreq k) : ℂ) * c k := fun k => by
    rw [show g = ContinuousMap.toLp 2 volume ℂ (blockPoly d j c) from rfl,
        UnitAddTorus.mFourierCoeff_toLp, mFourierCoeff_blockPoly]
  have hfin : HasSum (fun k : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff (⇑g) k‖ ^ 2)
      (∑ k ∈ blockCube d j, dyadicSymbol d j (intFreq k) ^ 2 * ‖c k‖ ^ 2) := by
    refine (hasSum_sum_of_ne_finset_zero (fun k hk => ?_)).congr_fun fun k => ?_
    · have hz : dyadicSymbol d j (intFreq k) = 0 := by
        by_contra hne; exact hk (mem_blockCube_of_dyadicSymbol_ne_zero hj hne)
      simp [hz]
    · rw [hg_coeff k, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (dyadicSymbol_nonneg j _), mul_pow]
  exact hparseval.unique hfin

/-! ## Spectral Littlewood–Paley Operators on `PeriodicSobolev d s` -/

/-- The `j`-th Littlewood–Paley frequency block operator `Δ_j : H^s(𝕋^d) →L[ℂ] H^t(𝕋^d)`, which
is bounded for all real orders `s, t : ℝ` (smoothing operator). -/
def freqBlockCLM (d : ℕ) (s t : ℝ) (j : ℤ) :
    PeriodicSobolev d s →L[ℂ] PeriodicSobolev d t :=
  let C : ℝ := if -1 ≤ j then
      Finset.sup' (blockCube d j)
        ⟨0, mem_freqCube_iff.mpr fun _ => by simp⟩
        (fun k => sobolevWeight (t - s) k)
    else 0
  have hC : 0 ≤ C := by
    dsimp only [C]; split_ifs
    · exact le_trans (sobolevWeight_nonneg (t - s) 0)
        (Finset.le_sup' (fun k => sobolevWeight (t - s) k)
          (mem_freqCube_iff.mpr fun _ => by simp : (0 : Fin d → ℤ) ∈ blockCube d j))
    · exact le_rfl
  PeriodicSobolev.multiplierCLM s t (fun k => (dyadicSymbol d j (intFreq k) : ℂ)) hC fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (dyadicSymbol_nonneg j _)]
    dsimp only [C]
    split_ifs with hj
    · by_cases hne : dyadicSymbol d j (intFreq k) = 0
      · rw [hne, zero_mul]
        exact le_trans (sobolevWeight_nonneg (t - s) 0)
          (Finset.le_sup' (fun m => sobolevWeight (t - s) m)
            (mem_freqCube_iff.mpr fun _ => by simp : (0 : Fin d → ℤ) ∈ blockCube d j))
      · calc dyadicSymbol d j (intFreq k) * sobolevWeight (t - s) k
            ≤ 1 * sobolevWeight (t - s) k :=
              mul_le_mul_of_nonneg_right (dyadicSymbol_le_one j _) (sobolevWeight_nonneg _ _)
          _ = sobolevWeight (t - s) k := one_mul _
          _ ≤ _ := Finset.le_sup' (fun m => sobolevWeight (t - s) m)
                (mem_blockCube_of_dyadicSymbol_ne_zero hj hne)
    · rw [dyadicSymbol_of_lt (by omega), zero_mul]

@[simp]
theorem coeff_freqBlockCLM {d : ℕ} (s t : ℝ) (j : ℤ) (f : PeriodicSobolev d s)
    (k : Fin d → ℤ) :
    (freqBlockCLM d s t j f).coeff k = (dyadicSymbol d j (intFreq k) : ℂ) * f.coeff k := by
  simp [freqBlockCLM]

/-- The low-frequency partial-sum operator `S_j : H^s(𝕋^d) →L[ℂ] H^t(𝕋^d)`. -/
def lowFreqCLM (d : ℕ) (s t : ℝ) (j : ℤ) :
    PeriodicSobolev d s →L[ℂ] PeriodicSobolev d t :=
  let C : ℝ := Finset.sup' (blockCube d j)
      ⟨0, mem_freqCube_iff.mpr fun _ => by simp⟩
      (fun k => sobolevWeight (t - s) k)
  have hC : 0 ≤ C := le_trans (sobolevWeight_nonneg (t - s) 0)
    (Finset.le_sup' (fun k => sobolevWeight (t - s) k)
      (mem_freqCube_iff.mpr fun _ => by simp : (0 : Fin d → ℤ) ∈ blockCube d j))
  PeriodicSobolev.multiplierCLM s t (fun k => (lowSymbol d j (intFreq k) : ℂ)) hC fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (lowSymbol_nonneg j _)]
    by_cases hne : lowSymbol d j (intFreq k) = 0
    · rw [hne, zero_mul]; exact hC
    · calc lowSymbol d j (intFreq k) * sobolevWeight (t - s) k
          ≤ 1 * sobolevWeight (t - s) k :=
            mul_le_mul_of_nonneg_right (lowSymbol_le_one j _) (sobolevWeight_nonneg _ _)
        _ = sobolevWeight (t - s) k := one_mul _
        _ ≤ C := Finset.le_sup' (fun m => sobolevWeight (t - s) m)
              (mem_blockCube_of_lowSymbol_ne_zero hne)

@[simp]
theorem coeff_lowFreqCLM {d : ℕ} (s t : ℝ) (j : ℤ) (f : PeriodicSobolev d s)
    (k : Fin d → ℤ) :
    (lowFreqCLM d s t j f).coeff k = (lowSymbol d j (intFreq k) : ℂ) * f.coeff k := by
  simp [lowFreqCLM]

theorem norm_freqBlockCLM_self_le {d : ℕ} (s : ℝ) (j : ℤ) (f : PeriodicSobolev d s) :
    ‖freqBlockCLM d s s j f‖ ≤ ‖f‖ := by
  have hsq : ‖freqBlockCLM d s s j f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    refine hasSum_le (fun k => ?_) (PeriodicSobolev.hasSum_norm_sq_eq _)
      (PeriodicSobolev.hasSum_norm_sq_eq f)
    rw [coeff_freqBlockCLM, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (dyadicSymbol_nonneg j _), mul_pow]
    have h1 : dyadicSymbol d j (intFreq k) ^ 2 ≤ 1 := by
      have h0 := dyadicSymbol_nonneg j (intFreq k)
      have hle := dyadicSymbol_le_one j (intFreq k)
      nlinarith
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (by positivity)
  nlinarith [norm_nonneg (freqBlockCLM d s s j f), norm_nonneg f]

theorem freqBlockCLM_comp_eq_zero {d : ℕ} (s t u : ℝ) {j k : ℤ} (hjk : 2 ≤ |j - k|)
    (f : PeriodicSobolev d s) :
    freqBlockCLM d t u j (freqBlockCLM d s t k f) = 0 := by
  apply PeriodicSobolev.ext_coeff
  intro m
  simp only [coeff_freqBlockCLM, PeriodicSobolev.coeff_zero, ← mul_assoc, ← Complex.ofReal_mul,
    dyadicSymbol_mul_eq_zero hjk, Complex.ofReal_zero, zero_mul]

theorem isRealValued_freqBlockCLM {d : ℕ} (s t : ℝ) (j : ℤ) {f : PeriodicSobolev d s}
    (hf : PeriodicSobolev.IsRealValued f) :
    PeriodicSobolev.IsRealValued (freqBlockCLM d s t j f) := by
  intro k
  simp only [coeff_freqBlockCLM, intFreq_neg, dyadicSymbol_neg, map_mul, Complex.conj_ofReal, hf k]

/-- Littlewood–Paley series convergence in `H^s(𝕋^d)`:
`∑' n : ℕ, Δ_{n - 1} f = f` unconditionally in the `H^s(𝕋^d)` norm. -/
theorem hasSum_freqBlockCLM {d : ℕ} (s : ℝ) (f : PeriodicSobolev d s) :
    HasSum (fun n : ℕ => freqBlockCLM d s s ((n : ℤ) - 1) f) f := by
  change Tendsto (fun T : Finset ℕ => ∑ n ∈ T, freqBlockCLM d s s ((n : ℤ) - 1) f) atTop (nhds f)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum := PeriodicSobolev.summable_norm_sq f
  have ht : Tendsto (fun T : Finset (Fin d → ℤ) =>
      ∑ k ∈ T, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2) atTop
      (nhds (∑' k : Fin d → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2)) :=
    hsum.hasSum
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨S, hS'⟩ := ht (ε ^ 2) (sq_pos_of_pos hε)
  have hS : ∑' k : Fin d → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 -
      ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 < ε ^ 2 := by
    have := hS' S le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  let M : ℕ := S.sup (fun k => ⌈‖intFreq k‖⌉₊) + 2
  refine ⟨Finset.range M, fun T hT => ?_⟩
  rw [dist_eq_norm]
  have hsq_lt : ‖(∑ n ∈ T, freqBlockCLM d s s ((n : ℤ) - 1) f) - f‖ ^ 2 < ε ^ 2 := by
    have hsub : ‖(∑ n ∈ T, freqBlockCLM d s s ((n : ℤ) - 1) f) - f‖ ^ 2 ≤
        ∑' k : Fin d → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 -
          ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 := by
      rw [PeriodicSobolev.norm_sq_eq_tsum]
      have hterm_le : ∀ k : Fin d → ℤ,
          (1 + ‖torusFreq k‖ ^ 2) ^ s *
              ‖((∑ n ∈ T, freqBlockCLM d s s ((n : ℤ) - 1) f) - f).coeff k‖ ^ 2 ≤
            if k ∈ S then 0 else (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 := by
        intro k
        rw [PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_sum]
        simp_rw [coeff_freqBlockCLM]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum]
        split_ifs with hk
        · have hzero_out : ∀ n : ℕ, n ∉ T → dyadicSymbol d ((n : ℤ) - 1) (intFreq k) = 0 := by
            intro n hn
            have hnM : M ≤ n := by
              by_contra hlt
              exact hn (hT (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
            apply dyadicSymbol_eq_zero_of_norm_le (by omega)
            calc ‖intFreq k‖
                ≤ (⌈‖intFreq k‖⌉₊ : ℝ) := Nat.le_ceil _
              _ ≤ ((S.sup (fun m => ⌈‖intFreq m‖⌉₊) : ℕ) : ℝ) :=
                  Nat.cast_le.mpr (Finset.le_sup (f := fun m => ⌈‖intFreq m‖⌉₊) hk)
              _ ≤ (n : ℝ) - 1 := by
                  have hsup : S.sup (fun m => ⌈‖intFreq m‖⌉₊) + 1 ≤ n := by omega
                  have hsup' : ((S.sup (fun m => ⌈‖intFreq m‖⌉₊) + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
                    Nat.cast_le.mpr hsup
                  push_cast at hsup'; linarith
              _ ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := by
                  have hm : 0 ≤ (n : ℤ) - 1 := by omega
                  let r : ℕ := ((n : ℤ) - 1).toNat
                  have hreq : (r : ℤ) = (n : ℤ) - 1 := Int.toNat_of_nonneg hm
                  rw [← hreq, zpow_natCast]
                  have hr : (r : ℝ) ≤ (2 : ℝ) ^ r := by
                    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
                  have hr' : (r : ℝ) = (n : ℝ) - 1 := by exact_mod_cast hreq
                  linarith
          have h1 : ∑ n ∈ T, dyadicSymbol d ((n : ℤ) - 1) (intFreq k) = 1 :=
            (hasSum_sum_of_ne_finset_zero hzero_out).unique (hasSum_dyadicSymbol (intFreq k))
          rw [h1, Complex.ofReal_one, one_mul, sub_self, norm_zero]
          simp
        · have h0 : 0 ≤ ∑ n ∈ T, dyadicSymbol d ((n : ℤ) - 1) (intFreq k) :=
            Finset.sum_nonneg fun n _ => dyadicSymbol_nonneg _ _
          have hle1 : ∑ n ∈ T, dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ≤ 1 :=
            ((hasSum_dyadicSymbol (intFreq k)).summable.sum_le_tsum T
              (fun n _ => dyadicSymbol_nonneg _ _)).trans_eq (tsum_dyadicSymbol (intFreq k))
          have hfac :
              ‖((∑ n ∈ T, dyadicSymbol d ((n : ℤ) - 1) (intFreq k) : ℝ) : ℂ) * f.coeff k -
                  f.coeff k‖ =
                (1 - ∑ n ∈ T, dyadicSymbol d ((n : ℤ) - 1) (intFreq k)) * ‖f.coeff k‖ := by
            rw [show ((∑ n ∈ T, dyadicSymbol d ((n : ℤ) - 1) (intFreq k) : ℝ) : ℂ) * f.coeff k -
                    f.coeff k =
                  -((1 - ∑ n ∈ T, dyadicSymbol d ((n : ℤ) - 1) (intFreq k) : ℝ) : ℂ) * f.coeff k by
                  push_cast; ring,
                norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          rw [hfac, mul_pow]
          have hsq1 : (1 - ∑ n ∈ T, dyadicSymbol d ((n : ℤ) - 1) (intFreq k)) ^ 2 ≤ 1 := by
            nlinarith
          exact mul_le_mul_of_nonneg_left
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _))
            (by positivity)
      have hdom : Summable (fun k : Fin d → ℤ =>
          if k ∈ S then 0 else (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2) :=
        hsum.of_nonneg_of_le (fun k => by split_ifs <;> positivity) fun k => by
          split_ifs <;> [positivity; exact le_rfl]
      have hle_tsum := (PeriodicSobolev.summable_norm_sq _).tsum_le_tsum hterm_le hdom
      have heq_sub :
          (∑' k : Fin d → ℤ,
            if k ∈ S then 0 else (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2) =
            ∑' k : Fin d → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 -
              ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 := by
        have hind : Summable (fun k : Fin d → ℤ =>
            if k ∈ S then (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 else 0) :=
          hsum.of_nonneg_of_le (fun k => by split_ifs <;> positivity) fun k => by
            split_ifs <;> [exact le_rfl; positivity]
        have hadd := hind.tsum_add hdom
        have hcomb : (fun k : Fin d → ℤ =>
            (if k ∈ S then (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 else 0) +
              (if k ∈ S then 0 else (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2)) =
            fun k => (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 := by
          ext k; split_ifs <;> ring
        have hite : (∑' k : Fin d → ℤ,
            if k ∈ S then (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 else 0) =
            ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 := by
          rw [tsum_eq_sum (s := S) fun k hk => by simp [hk]]
          exact Finset.sum_congr rfl fun k hk => by simp [hk]
        rw [hcomb, hite] at hadd
        linarith
      exact hle_tsum.trans_eq heq_sub
    exact hsub.trans_lt hS
  nlinarith [norm_nonneg ((∑ n ∈ T, freqBlockCLM d s s ((n : ℤ) - 1) f) - f)]

/-- `S_j f → f` strongly in `H^s(𝕋^d)` as `j → ∞`. -/
theorem tendsto_lowFreqCLM {d : ℕ} (s : ℝ) (f : PeriodicSobolev d s) :
    Tendsto (fun n : ℕ => lowFreqCLM d s s (n : ℤ) f) atTop (nhds f) := by
  refine ((hasSum_freqBlockCLM s f).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
  apply PeriodicSobolev.ext_coeff
  intro k
  simp only [Function.comp_apply, PeriodicSobolev.coeff_sum, coeff_freqBlockCLM, coeff_lowFreqCLM,
    ← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 2
  rw [← sum_dyadicSymbol_Ico]
  refine Finset.sum_bij (fun m _ => (m : ℤ) - 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ico]; omega
  · intro a _ b _ h; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨(j + 1).toNat, by simp only [Finset.mem_range]; omega, by omega⟩

/-! ## Sharp `L²` Bernstein Inequalities on Dyadic Blocks -/

/-- Upper `L²` Bernstein derivative bound on `Δ_j f` (`j ≥ 0`):
`‖∂_i (Δ_j f)‖_{H^s} ≤ (6π) * 2^j * ‖Δ_j f‖_{H^s}`. -/
theorem norm_partialDeriv_freqBlock_le {d : ℕ} (s : ℝ) {j : ℤ} (hj : 0 ≤ j)
    (i : Fin d) (f : PeriodicSobolev d s) :
    ‖partialDerivCLM i s (freqBlockCLM d s (s + 1) j f)‖ ≤
      (6 * Real.pi) * (2 : ℝ) ^ j * ‖freqBlockCLM d s s j f‖ := by
  have hsq :
      ‖partialDerivCLM i s (freqBlockCLM d s (s + 1) j f)‖ ^ 2 ≤
        ((6 * Real.pi) * (2 : ℝ) ^ j * ‖freqBlockCLM d s s j f‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k => ?_) (PeriodicSobolev.hasSum_norm_sq_eq _)
      ((PeriodicSobolev.hasSum_norm_sq_eq _).mul_left _)
    simp only [coeff_partialDerivCLM, coeff_freqBlockCLM, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases h0 : dyadicSymbol d j (intFreq k) = 0
    · simp [h0]
    · have hlt : ‖intFreq k‖ < 3 * (2 : ℝ) ^ j := norm_lt_of_dyadicSymbol_ne_zero (by omega) h0
      have hcoord : |torusFreq k i| ≤ 6 * Real.pi * (2 : ℝ) ^ j := by
        calc |torusFreq k i|
            ≤ ‖torusFreq k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusFreq k) i
          _ = 2 * Real.pi * ‖intFreq k‖ := norm_torusFreq_eq k
          _ ≤ 2 * Real.pi * (3 * (2 : ℝ) ^ j) := by gcongr
          _ = 6 * Real.pi * (2 : ℝ) ^ j := by ring
      have hsq_coord : torusFreq k i ^ 2 ≤ (6 * Real.pi * (2 : ℝ) ^ j) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      have hstep := mul_le_mul_of_nonneg_right hsq_coord
        (mul_nonneg (sq_nonneg (dyadicSymbol d j (intFreq k))) (sq_nonneg ‖f.coeff k‖))
      have hstep' := mul_le_mul_of_nonneg_left hstep
        (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s)
      linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Lower `L²` Bernstein derivative bound on `Δ_j f` (`j ≥ 0`):
`((2π) * 2^j)² * ‖Δ_j f‖_{H^s}² ≤ ∑ i, ‖∂_i (Δ_j f)‖_{H^s}²`. -/
theorem norm_sq_freqBlock_le_sum_partialDeriv {d : ℕ} (s : ℝ) {j : ℤ} (hj : 0 ≤ j)
    (f : PeriodicSobolev d s) :
    ((2 * Real.pi) * (2 : ℝ) ^ j) ^ 2 * ‖freqBlockCLM d s s j f‖ ^ 2 ≤
      ∑ i : Fin d, ‖partialDerivCLM i s (freqBlockCLM d s (s + 1) j f)‖ ^ 2 := by
  have hl := (PeriodicSobolev.hasSum_norm_sq_eq (freqBlockCLM d s s j f)).mul_left
    (((2 * Real.pi) * (2 : ℝ) ^ j) ^ 2)
  have hr := hasSum_sum (s := Finset.univ) fun i _ =>
    PeriodicSobolev.hasSum_norm_sq_eq (partialDerivCLM i s (freqBlockCLM d s (s + 1) j f))
  refine hasSum_le (fun k => ?_) hl hr
  simp only [coeff_partialDerivCLM, coeff_freqBlockCLM, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  by_cases h0 : dyadicSymbol d j (intFreq k) = 0
  · simp [h0]
  · have hgt : (2 : ℝ) ^ j < ‖intFreq k‖ := norm_gt_of_dyadicSymbol_ne_zero hj h0
    have hfreq : ∑ i : Fin d, torusFreq k i ^ 2 = ‖torusFreq k‖ ^ 2 := by
      rw [norm_torusFreq_sq]; refine Finset.sum_congr rfl fun i _ => by rw [torusFreq_apply]
    rw [← Finset.sum_mul, hfreq, norm_torusFreq_eq]
    have hlo : ((2 * Real.pi) * (2 : ℝ) ^ j) ^ 2 ≤ (2 * Real.pi * ‖intFreq k‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by gcongr) 2
    have hstep := mul_le_mul_of_nonneg_right hlo
      (mul_nonneg (sq_nonneg (dyadicSymbol d j (intFreq k))) (sq_nonneg ‖f.coeff k‖))
    have hstep' := mul_le_mul_of_nonneg_left hstep
      (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s)
    rw [norm_torusFreq_eq] at hstep'
    linarith

/-- `L² → L^∞` Bernstein inequality on a dyadic block `Δ_j f` (`j ≥ -1`) with sharp frequency scaling
(constant from an enclosing cube cardinality bound):
`‖Δ_j f‖_{L^∞} ≤ 7^(d / 2) * 2^(max j 0 * d / 2) * ‖Δ_j f‖_{L²}`. -/
theorem norm_blockPoly_le_l2_bernstein {d : ℕ} {j : ℤ} (hj : -1 ≤ j)
    (c : (Fin d → ℤ) → ℂ) :
    ‖blockPoly d j c‖ ≤
      (7 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((max j 0 : ℝ) * (d : ℝ) / 2) *
        (eLpNorm (⇑(blockPoly d j c)) 2 volume).toReal := by
  have hcard : ((blockCube d j).card : ℝ) ≤ (7 : ℝ) ^ d * (2 : ℝ) ^ (j.toNat * d) := by
    have hc : (blockCube d j).card = (2 * (3 * 2 ^ j.toNat) + 1) ^ d := by
      unfold blockCube freqCube
      rw [Fintype.card_piFinset]
      refine (Finset.prod_congr rfl fun _ _ => Int.card_Icc _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    rw [hc]
    have hbase : 2 * (3 * 2 ^ j.toNat) + 1 ≤ 7 * 2 ^ j.toNat := by
      have h1 : 1 ≤ 2 ^ j.toNat := Nat.one_le_two_pow
      omega
    calc (((2 * (3 * 2 ^ j.toNat) + 1) ^ d : ℕ) : ℝ)
        ≤ (((7 * 2 ^ j.toNat) ^ d : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.pow_le_pow_left hbase d)
      _ = (7 : ℝ) ^ d * (2 : ℝ) ^ (j.toNat * d) := by
          push_cast; rw [mul_pow, ← pow_mul]
  have hpt : ∀ x : UnitAddTorus (Fin d),
      ‖blockPoly d j c x‖ ≤
        √((blockCube d j).card : ℝ) * (eLpNorm (⇑(blockPoly d j c)) 2 volume).toReal := by
    intro x
    calc ‖blockPoly d j c x‖
        ≤ ∑ k ∈ blockCube d j, ‖((dyadicSymbol d j (intFreq k) : ℂ) * c k) *
            UnitAddTorus.mFourier k x‖ := by
          simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply,
            ContinuousMap.smul_apply, smul_eq_mul]
          exact norm_sum_le _ _
      _ = ∑ k ∈ blockCube d j, 1 * (dyadicSymbol d j (intFreq k) * ‖c k‖) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (dyadicSymbol_nonneg j _),
              norm_mFourier_apply, mul_one, one_mul]
      _ ≤ √(∑ _k ∈ blockCube d j, (1 : ℝ) ^ 2) *
            √(∑ k ∈ blockCube d j, (dyadicSymbol d j (intFreq k) * ‖c k‖) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = √((blockCube d j).card : ℝ) * (eLpNorm (⇑(blockPoly d j c)) 2 volume).toReal := by
          simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow]
          rw [← eLpNorm_two_blockPoly_sq hj c, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hsqrt : √((blockCube d j).card : ℝ) ≤
      (7 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((max j 0 : ℝ) * (d : ℝ) / 2) := by
    have h1 := Real.sqrt_le_sqrt hcard
    have h2 : √((7 : ℝ) ^ d * (2 : ℝ) ^ (j.toNat * d)) =
        (7 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((max j 0 : ℝ) * (d : ℝ) / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (7 : ℝ) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7),
          ← Real.rpow_natCast (2 : ℝ) (j.toNat * d), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2
      · ring
      · have hto : (j.toNat : ℝ) = (max j 0 : ℝ) := by exact_mod_cast (by omega : (j.toNat : ℤ) = max j 0)
        push_cast; rw [hto]; ring
    exact h1.trans_eq h2
  refine ContinuousMap.norm_le _ (mul_nonneg (by positivity) ENNReal.toReal_nonneg) |>.mpr fun x => ?_
  exact (hpt x).trans (mul_le_mul_of_nonneg_right hsqrt ENNReal.toReal_nonneg)

end

end TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley
