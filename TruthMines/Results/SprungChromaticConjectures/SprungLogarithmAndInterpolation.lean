module


public import TruthMines.Results.SprungChromaticConjectures.Statement.SprungLogarithmAndInterpolation
public
import Mathlib.Analysis.Normed.Field.Ultra
public
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public
import Mathlib.Analysis.SpecificLimits.Normed
public
import Mathlib.Data.Nat.Choose.Dvd
public
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public
import Mathlib.RingTheory.PowerSeries.Basic
public
import Mathlib.Topology.Algebra.InfiniteSum.Ring
/-!
# Rigid-Analytic Sprung Uncompleted Logarithm Matrix on the Open `p`-adic Unit Disc

This module constructs Sprung's literal rigid-analytic `2 × 2` uncompleted logarithm matrix
`Log_{α,β}(1 + X) = H(X) [[1, 1], [-α⁻¹, -β⁻¹]]` (`H(X) = lim_{n → ∞} H_n(X) A^{-(n + c(p))}`)
on the open ultrametric unit disc (`OpenUnitDiscSeries K`), proves Ultrametric Gauss's Lemma,
Sprung's Convergence Lemma 4.4, and finite root stabilization
`evalDisc_sprungH0Matrix_of_pow_eq_one` ([Sprung 2012, Proposition 6.5 / Lemma 6.7](https://arxiv.org/pdf/0903.3419#page=15))
with zero `sorry`.
-/

@[expose] public section

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology
open Filter PowerSeries

namespace TruthMines.SprungChromaticConjectures
/-! ## Section 1: Rigid-Analytic Power Series on the Open Ultrametric Unit Disc -/

section OpenUnitDisc

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

variable {K}

@[simp]
lemma coe_discX : ((discX K : OpenUnitDiscSeries K) : K⟦X⟧) = X := rfl

@[simp]
lemma coe_discC (c : K) : ((discC c : OpenUnitDiscSeries K) : K⟦X⟧) = C c := rfl

/-! ## Section 2: Ultrametric Gauss's Lemma and Evaluation on `|z| < 1` -/

section CompleteEval

variable [CompleteSpace K]

@[simp]
lemma evalDiscHom_C {z : K} (hz : ‖z‖ < 1) (c : K) :
    evalDiscHom hz (discC c) = c := by
  change (∑' n : ℕ, coeff n (C c) * z ^ n) = c
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [coeff_C, hn]

@[simp]
lemma evalDiscHom_X {z : K} (hz : ‖z‖ < 1) :
    evalDiscHom hz (discX K) = z := by
  have h : (∑' n : ℕ, coeff n (X : K⟦X⟧) * z ^ n) = z := by
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp [coeff_X, hn]
  exact h

/-- Ultrametric Maximum Modulus Inequality: `‖f(z)‖ ≤ |f|_r` whenever `‖z‖ ≤ r < 1`. -/
theorem norm_evalDiscHom_le (f : OpenUnitDiscSeries K) {z : K} (hz : ‖z‖ < 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hzr : ‖z‖ ≤ r) :
    ‖evalDiscHom hz f‖ ≤ discNorm f r := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (discNorm_nonneg f hr0 hr1)
    fun n ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖coeff n f.1‖ * ‖z‖ ^ n
      ≤ ‖coeff n f.1‖ * r ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr n) (norm_nonneg _)
    _ ≤ discNorm f r := coeff_norm_mul_pow_le_discNorm f hr0 hr1 n

end CompleteEval

end OpenUnitDisc

/-! ## Section 2B: Sprung's Uncompleted Step Matrices `A`, `A⁻¹`, `Ỹ`, and `Φ_{i+1}(1 + X)` -/

section SprungMatrices

variable (K : Type*) [Field K]

/-- Cyclotomic series `Φ_{i+1}(1 + X) = ∑_{h=0}^{p-1} (1 + X)^{p^i h} ∈ K⟦X⟧` (`0`-indexed `i ≥ 0`). -/
def sprungPhiSeries (p i : ℕ) : K⟦X⟧ :=
  ∑ h ∈ Finset.range p, (1 + X : K⟦X⟧) ^ (p ^ i * h)

lemma matrix_map_ringHom_mul {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (φ : R₁ →+* R₂) (M N : Matrix (Fin 2) (Fin 2) R₁) :
    (M * N).map φ = M.map φ * N.map φ := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.mul_apply, Fin.sum_univ_two]

variable [CharZero K]

end SprungMatrices
/-! ## Section 3: Ultrametric Completeness, Convergence Lemma 4.4, and Root Stabilization -/

section SprungRigidLogarithm

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! ### Ultrametric Completeness of `OpenUnitDiscSeries K` -/

section DiscLimit

variable [CompleteSpace K]

lemma tendsto_coeff_discLimit (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    (d : ℕ) :
    Tendsto (fun m : ℕ ↦ coeff d (F m).1) atTop
      (nhds (coeff d (discLimitOfSummableDiff F hsum).1)) := by
  unfold discLimitOfSummableDiff
  rw [coeff_mk]
  have hhas := (summable_coeff_diff_of_summable_discNorm hsum d).hasSum.tendsto_sum_nat
  have htel : ∀ m : ℕ,
      coeff d (F 0).1 + (∑ n ∈ Finset.range m, (coeff d (F (n + 1)).1 - coeff d (F n).1)) =
        coeff d (F m).1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; abel
  simpa only [htel] using (tendsto_const_nhds (x := coeff d (F 0).1)).add hhas

lemma discNorm_discLimit_sub_le_tsum (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    discNorm (discLimitOfSummableDiff F hsum - F N) r ≤
      ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r := by
  have htail_sum : Summable fun k : ℕ ↦ discNorm (F (N + k + 1) - F (N + k)) r := by
    have heq : (fun k : ℕ ↦ discNorm (F (N + k + 1) - F (N + k)) r) =
        fun k : ℕ ↦ discNorm (F (k + N + 1) - F (k + N)) r := by
      ext k; rw [Nat.add_comm N k]
    rw [heq]
    exact (summable_nat_add_iff N).mpr (hsum r hr0 hr1)
  have hB0 : 0 ≤ ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r :=
    tsum_nonneg fun k ↦ discNorm_nonneg _ hr0 hr1
  refine (discNorm_le_iff _ hr0 hr1 hB0).mpr fun d ↦ ?_
  change ‖coeff d ((discLimitOfSummableDiff F hsum).1 - (F N).1)‖ * r ^ d ≤ _
  rw [map_sub]
  have hshift : Tendsto (fun m : ℕ ↦ coeff d (F (N + m)).1) atTop
      (nhds (coeff d (discLimitOfSummableDiff F hsum).1)) := by
    simpa only [Function.comp_def, Nat.add_comm _ N] using
      (tendsto_coeff_discLimit F hsum d).comp (tendsto_add_atTop_nat N)
  have htend : Tendsto (fun m : ℕ ↦ ‖coeff d (F (N + m)).1 - coeff d (F N).1‖ * r ^ d) atTop
      (nhds (‖coeff d (discLimitOfSummableDiff F hsum).1 - coeff d (F N).1‖ * r ^ d)) :=
    (hshift.sub (tendsto_const_nhds (x := coeff d (F N).1))).norm.mul_const (r ^ d)
  refine le_of_tendsto' htend fun m ↦ ?_
  have hsub_m : coeff d (F (N + m)).1 - coeff d (F N).1 = coeff d (F (N + m) - F N).1 := by
    change coeff d (F (N + m)).1 - coeff d (F N).1 = coeff d ((F (N + m)).1 - (F N).1)
    rw [map_sub]
  calc ‖coeff d (F (N + m)).1 - coeff d (F N).1‖ * r ^ d
      = ‖coeff d (F (N + m) - F N).1‖ * r ^ d := by rw [hsub_m]
    _ ≤ discNorm (F (N + m) - F N) r := coeff_norm_mul_pow_le_discNorm _ hr0 hr1 d
    _ ≤ ∑ k ∈ Finset.range m, discNorm (F (N + k + 1) - F (N + k)) r :=
        discNorm_telescoping_le F hr0 hr1 N m
    _ ≤ ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r :=
        htail_sum.sum_le_tsum (Finset.range m) fun k _ ↦ discNorm_nonneg _ hr0 hr1

lemma tendsto_discNorm_discLimit (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ ↦ discNorm (discLimitOfSummableDiff F hsum - F N) r) atTop (nhds 0) := by
  have htail_zero :
      Tendsto (fun N : ℕ ↦ ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r) atTop (nhds 0) := by
    have h1 := tendsto_sum_nat_add (fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    have h2 : ∀ N : ℕ,
        (∑' k : ℕ, discNorm (F (k + N + 1) - F (k + N)) r) =
          ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r := by
      intro N; congr 1; ext k; rw [Nat.add_comm k N]
    simpa only [h2] using h1
  exact squeeze_zero (fun N ↦ discNorm_nonneg _ hr0 hr1)
    (discNorm_discLimit_sub_le_tsum F hsum hr0 hr1) htail_zero

lemma tendsto_evalDisc_discLimit (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    {z : K} (hz : ‖z‖ < 1) :
    Tendsto (fun N : ℕ ↦ evalDiscHom hz (F N)) atTop
      (nhds (evalDiscHom hz (discLimitOfSummableDiff F hsum))) := by
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = (‖z‖ + 1) / 2 := ⟨(‖z‖ + 1) / 2, rfl⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hzr : ‖z‖ ≤ r := by linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_discNorm_discLimit F hsum hr0 hr1)
  rw [← norm_neg, neg_sub, ← map_sub]
  exact norm_evalDiscHom_le _ hz hr0 hr1 hzr

end DiscLimit

/-! ### Sprung's Rigid-Analytic Logarithm Matrix `Log_{α,β}(1 + X)` and Convergence Lemma 4.4 -/

@[simp]
lemma coe_sprungPhiDisc (p i : ℕ) :
    ((sprungPhiDisc (K := K) p i : OpenUnitDiscSeries K) : K⟦X⟧) = sprungPhiSeries K p i := by
  unfold sprungPhiDisc sprungPhiSeries
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp

section CompleteSprungMatrix

variable [CompleteSpace K] [CharZero K]

/-- **Finite Stabilization of `H_0(X)` at `p^m`-th Roots of Unity**
([Sprung 2012, Proposition 6.5 / Lemma 6.7](https://arxiv.org/pdf/0903.3419#page=15)):
whenever `ζ^(p^m) = 1` and `‖ζ - 1‖ < 1`, evaluating `H_0(X)` at `z = ζ - 1` stabilizes exactly at
level `m`: `H_0(ζ - 1) = H_m(ζ - 1) A^{-m}`. -/
theorem evalDisc_sprungH0Matrix_of_pow_eq_one {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a)
    {m : ℕ} {ζ : K} (hζ : ζ ^ (p ^ m) = 1) (hz : ‖ζ - 1‖ < 1) :
    (sprungH0Matrix K p a hp hp_norm ha).map (evalDiscHom hz) =
      (sprungHnDisc (K := K) p a m).map (evalDiscHom hz) *
        (sprungConstMatrixInv K p a) ^ m := by
  have hstep_eval : ∀ k : ℕ, m ≤ k →
      (sprungStepDisc (K := K) p a k).map (evalDiscHom hz) = sprungConstMatrix K p a := by
    intro k hmk
    have hζk : ζ ^ (p ^ k) = 1 := by
      have hk : k = m + (k - m) := (Nat.add_sub_of_le hmk).symm
      rw [hk, pow_add, pow_mul, hζ, one_pow]
    have hphi : evalDiscHom hz (sprungPhiDisc (K := K) p k) = (p : K) := by
      unfold sprungPhiDisc
      rw [map_sum]
      have h1x : evalDiscHom hz (1 + discX K) = ζ := by
        rw [map_add, map_one, evalDiscHom_X]; ring
      have hterm : ∀ h ∈ Finset.range p,
          evalDiscHom hz ((1 + discX K) ^ (p ^ k * h)) = (1 : K) := by
        intro h _
        rw [map_pow, h1x, pow_mul, hζk, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [sprungStepDisc, sprungConstMatrix, hphi]
  have hconst_from_m : ∀ k : ℕ, m ≤ k →
      (sprungH0Approx K p a k).map (evalDiscHom hz) =
        (sprungHnDisc (K := K) p a m).map (evalDiscHom hz) *
          (sprungConstMatrixInv K p a) ^ m := by
    have hmap_const : ∀ M : Matrix (Fin 2) (Fin 2) K,
        (M.map (discC (K := K))).map (evalDiscHom hz) = M := by
      intro M; ext r s; simp
    intro k hmk
    induction k, hmk using Nat.le_induction with
    | base =>
        unfold sprungH0Approx
        rw [matrix_map_ringHom_mul (evalDiscHom hz), hmap_const]
    | succ k hmk ih =>
        change ((sprungHnDisc p a k * sprungStepDisc p a k) *
          ((sprungConstMatrixInv K p a) ^ (k + 1)).map discC).map (evalDiscHom hz) = _
        rw [matrix_map_ringHom_mul (evalDiscHom hz), matrix_map_ringHom_mul (evalDiscHom hz),
          hstep_eval k hmk, hmap_const, pow_succ', ← Matrix.mul_assoc, Matrix.mul_assoc _ (sprungConstMatrix K p a),
          sprungConstMatrix_mul_inv K hp.ne_zero a, Matrix.mul_one]
        unfold sprungH0Approx at ih
        rw [matrix_map_ringHom_mul (evalDiscHom hz), hmap_const] at ih
        exact ih
  ext i j
  have htend := tendsto_evalDisc_discLimit
    (fun n ↦ sprungH0Approx K p a n i j)
    (summable_sprungH0Approx_diff hp hp_norm ha i j) hz
  have hev : Tendsto (fun n ↦ evalDiscHom hz (sprungH0Approx K p a n i j)) atTop
      (nhds (((sprungHnDisc (K := K) p a m).map (evalDiscHom hz) *
        (sprungConstMatrixInv K p a) ^ m) i j)) := by
    refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨m, fun k hmk ↦ ?_⟩)
    have hk := congrFun (congrFun (hconst_from_m k hmk) i) j
    simpa using hk
  unfold sprungH0Matrix
  exact tendsto_nhds_unique htend hev

end CompleteSprungMatrix

end SprungRigidLogarithm

end TruthMines.SprungChromaticConjectures
end
