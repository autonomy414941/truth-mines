module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum

/-!
# Theorem F: Single-Scale Partition-Defect (`a₂(n₀; β) ≤ 0.015`) Spectral Bootstrap to Infinite-Volume Mass Gap

Route-independent, unconditional formalization of **Theorem F** for four-dimensional periodic `SU(N)`
Wilson lattice gauge theory on finite hypercubic tori (Osterwalder–Seiler, *Ann. Physics* **110**
(1978), 440–471; Lüscher, Les Houches Session XLIX (1988), Section 2.1):

1. **Single-Scale Partition-Function Defect `a₂(n; β)` and Spatial Ground-State Rate `G(S)`**:
   - `singleScalePartitionDefectA2 N n β`:
     `log Z_N(n; 2n, 2n, 2n) - (1 / 2) * log Z_N(2n; 2n, 2n, 2n)`.
   - `spatialGroundStateRate N S β`:
     `lim_{T → ∞} (1 / (T + 1)) * log Z_N(T + 1; S)`, proved equal to `log (lam j₀)` where
     `lam j₀ > 0` is the attained maximum eigenvalue of the compact positive physical transfer
     operator `spatialPhysicalWilsonTransfer β` on `gaugeFixed (S := S) (N := N)`.
   - `excitationScaleSum N n β`:
     `Z_N(n; 2n, 2n, 2n) * exp (- n * G(2n, 2n, 2n)) - 1 = ∑'_{j ≠ j₀} (lam j / lam j₀) ^ n`.

2. **Axis-Permutation-Symmetric Spectral Inequalities (No Perron–Frobenius Assumed Up Front)**:
   - `log_partitionFunction_update_le_mul`:
     `log Z_N(L[μ := c]; β) ≤ (c / a) * log Z_N(L[μ := a]; β)` along every spacetime axis `μ`
     whenever `1 ≤ a ≤ c` and `β ≥ 0` (via `ℓ^p ↪ ℓ^1` subadditivity `(∑ x_j^p) ≤ (∑ x_j)^p`,
     `p = c / a ≥ 1`, on the nonnegative physical transfer spectrum).
   - `log_partitionFunction_update_convex_le`:
     `log Z_N(L[μ := b]; β) ≤ θ₁ * log Z_N(L[μ := a]; β) + θ₂ * log Z_N(L[μ := c]; β)` whenever
     `θ₁, θ₂ > 0`, `θ₁ + θ₂ = 1`, and `θ₁ * a + θ₂ * c = b` (via normalized weighted AM-GM on the
     nonnegative transfer series).
   - Three-axis convexity extrapolation (`excitationScaleSum_succ_one_add_le`):
     `1 + X_{n+1} ≤ (1 + X_n ^ ((n + 1) / n)) ^ (((n + 1) / n) ^ 3) * exp ((n + 1) * E_n)`.

3. **Unconditional Single-Scale Bootstrap Theorems (`n₀ ≥ 14`, all `N : ℕ`, all `β ≥ 0`)**:
   - **Threshold `a₂(n₀; β) ≤ 3 / 200` (`0.015`)**:
     * `excitationScaleSum_le_exp_of_defect_le_015`:
       `X_n ≤ exp (- (1 / (4 * n₀)) * n - 3934 / 1000) ≤ exp (- n / (4 * n₀))` for all `n ≥ n₀`.
     * `transfer_mass_gap_of_singleScalePartitionDefectA2_le_015`:
       for **every** `n ≥ n₀`, the ground-state eigenvalue `lam j₀` of
       `spatialPhysicalWilsonTransfer (S := fun _ => 2 * n) (N := N) β` is **strictly unique**,
       every excited eigenvalue `j ≠ j₀` satisfies
       `lam j ≤ exp (- (1 / 4 : ℝ) / n₀) * lam j₀` (spectral gap `m_{2n} ≥ 0.25 / n₀ > 0`), and
       every vector `v` orthogonal to `e j₀` satisfies the Rayleigh–Ritz bound
       `RCLike.re ⟪v, T v⟫_ℂ ≤ exp (- (1 / 4 : ℝ) / n₀) * lam j₀ * ‖v‖ ^ 2`.
   - **Threshold `a₂(n₀; β) ≤ 1 / 100` (`0.01`)**:
     * `excitationScaleSum_le_exp_of_defect_le_001` and
       `transfer_mass_gap_of_singleScalePartitionDefectA2_le_001`:
       sharp uniform spectral mass gap `m_{2n} ≥ (894 / 1000 : ℝ) / n₀ > 0` (`0.894 / n₀`) for all
       `n ≥ n₀`.
   - **Infinite-Volume Limit & Signed/Twisted Partition Ratio Corollaries**:
     * `finiteVolumeExcitationGapLower_ge_of_defect_le_015` / `_001`:
       `liminf_{n → ∞} m_{2n} ≥ 0.25 / n₀ > 0` (resp. `≥ 0.894 / n₀ > 0`).
     * `signedSpectralSeries_div_ge_of_excitation_bound`:
       for any signed/twisted spectral trace `Z_tw = ∑' j, σ_j * (lam j) ^ n` with `σ_{j₀} = 1` and
       `|σ_j| ≤ 1`, `Z_tw / Z ≥ 1 - 2 * X_n / (1 + X_n)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open _root_.MeasureTheory Set Finset Filter Topology InnerProductSpace
open scoped BigOperators ComplexConjugate InnerProductSpace

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped TruthMines.Core.MeasureTheory.GaugeTheory Classical
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

noncomputable section

local instance instNeZeroUpdateFin3 (S : Fin 3 → ℕ) [hS : ∀ j, NeZero (S j)]
    (i : Fin 3) (m : ℕ) [NeZero m] (j : Fin 3) :
    NeZero (Function.update S i m j) := by
  by_cases h : j = i
  · subst h; rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; exact hS j

/-! ## Section 1: Elementary Analytic & `rpow` Subadditivity Helpers -/

/-- Degree-3 polynomial upper bound `x - x^2 / 2 + x^3 / 3` for `log (1 + x)` (`x ≥ 0`). -/
def ln1pUb3 (x : ℝ) : ℝ :=
  x - x ^ 2 / 2 + x ^ 3 / 3

private theorem log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x := by
  have h1 : 0 < 1 + x := by linarith
  have hexp : 1 + x ≤ Real.exp x := by
    linarith [Real.add_one_le_exp x]
  calc Real.log (1 + x)
      ≤ Real.log (Real.exp x) := Real.log_le_log h1 hexp
    _ = x := Real.log_exp x

private theorem log_one_add_le_ln1pUb3 {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ ln1pUb3 x := by
  let f : ℝ → ℝ := fun t => ln1pUb3 t - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have ht_pos : 0 < 1 + t := by linarith
    have hd_poly : HasDerivAt ln1pUb3 (1 - t + t ^ 2) t := by
      unfold ln1pUb3
      have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (3 * t ^ (3 - 1) / 3) t :=
        (hasDerivAt_pow 3 t).div_const 3
      exact (h1.sub h2).add h3 |>.congr_deriv (by norm_num)
    have hd_log : HasDerivAt (fun s => Real.log (1 + s)) ((1 : ℝ) / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)
      have h1' : HasDerivAt (fun s : ℝ => 1 + s) 1 t := h1.congr_deriv (by ring)
      simpa [one_div] using h1'.log (ne_of_gt ht_pos)
    refine (hd_poly.sub hd_log).congr_deriv ?_
    field_simp [ne_of_gt ht_pos]
    ring
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      exact div_nonneg (pow_nonneg ht0 3) (by linarith)
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have h0' : 0 ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x) := by
    dsimp only [f, ln1pUb3] at h0
    norm_num at h0
    linarith
  unfold ln1pUb3
  linarith

private theorem exp_sub_one_le_mul_exp (B : ℝ) :
    Real.exp B - 1 ≤ B * Real.exp B := by
  have h1 : -B + 1 ≤ Real.exp (-B) := Real.add_one_le_exp (-B)
  have hpos : 0 < Real.exp B := Real.exp_pos B
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  have hprod : Real.exp (-B) * Real.exp B = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith

private theorem exp_le_poly4 {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12 := by
  let P : ℝ → ℝ := fun s => 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 12
  let g : ℝ → ℝ := fun s => Real.exp (-s) * P s
  have hderiv : ∀ s : ℝ,
      HasDerivAt g (Real.exp (-s) * (s ^ 3 * (2 - s) / 12)) s := by
    intro s
    have hd_exp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg' s).exp
    have hd_P : HasDerivAt P (1 + s + s ^ 2 / 2 + s ^ 3 / 3) s := by
      dsimp only [P]
      have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s 1
      have h1 : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id' s
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have h3 := (hasDerivAt_pow 3 s).div_const 6
      have h4 := (hasDerivAt_pow 4 s).div_const 12
      exact ((((h0.add h1).add h2).add h3).add h4).congr_deriv (by norm_num; ring)
    refine (hd_exp.mul hd_P).congr_deriv ?_
    dsimp only [P]
    ring
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 2)
    · exact fun s _ => (hderiv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 2 := interior_subset hs
      rw [(hderiv s).deriv]
      apply mul_nonneg (le_of_lt (Real.exp_pos (-s)))
      have h1 : 0 ≤ s ^ 3 := pow_nonneg hs_mem.1 3
      have h2 : 0 ≤ 2 - s := by linarith [hs_mem.2]
      positivity
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht2⟩ ht0
  dsimp only [g, P] at h0
  norm_num at h0
  have hmul := mul_le_mul_of_nonneg_left h0 (le_of_lt (Real.exp_pos t))
  have hexp_cancel : Real.exp t * (Real.exp (-t) * P t) = P t := by
    rw [← mul_assoc, ← Real.exp_add]
    norm_num
  rw [hexp_cancel, mul_one] at hmul
  exact hmul

private theorem exp_le_poly7 {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 7 / 2) :
    Real.exp t ≤
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 + t ^ 7 / 2520 := by
  let P : ℝ → ℝ := fun s =>
    1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 720 + s ^ 7 / 2520
  let g : ℝ → ℝ := fun s => Real.exp (-s) * P s
  have hderiv : ∀ s : ℝ,
      HasDerivAt g (Real.exp (-s) * (s ^ 6 * (7 - 2 * s) / 5040)) s := by
    intro s
    have hd_exp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg' s).exp
    have hd_P : HasDerivAt P
        (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 360) s := by
      dsimp only [P]
      have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s 1
      have h1 : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id' s
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have h3 := (hasDerivAt_pow 3 s).div_const 6
      have h4 := (hasDerivAt_pow 4 s).div_const 24
      have h5 := (hasDerivAt_pow 5 s).div_const 120
      have h6 := (hasDerivAt_pow 6 s).div_const 720
      have h7 := (hasDerivAt_pow 7 s).div_const 2520
      exact (((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).congr_deriv
        (by norm_num; ring)
    refine (hd_exp.mul hd_P).congr_deriv ?_
    dsimp only [P]
    ring
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (7 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (7 / 2))
    · exact fun s _ => (hderiv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_mem : s ∈ Set.Icc (0 : ℝ) (7 / 2) := interior_subset hs
      rw [(hderiv s).deriv]
      apply mul_nonneg (le_of_lt (Real.exp_pos (-s)))
      have h1 : 0 ≤ s ^ 6 := pow_nonneg hs_mem.1 6
      have h2 : 0 ≤ 7 - 2 * s := by linarith [hs_mem.2]
      positivity
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht⟩ ht0
  dsimp only [g, P] at h0
  norm_num at h0
  have hmul := mul_le_mul_of_nonneg_left h0 (le_of_lt (Real.exp_pos t))
  have hexp_cancel : Real.exp t * (Real.exp (-t) * P t) = P t := by
    rw [← mul_assoc, ← Real.exp_add]
    norm_num
  rw [hexp_cancel, mul_one] at hmul
  exact hmul

private theorem poly6_le_exp {t : ℝ} (ht0 : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 ≤ Real.exp t := by
  have hsum := Real.sum_le_exp_of_nonneg ht0 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  push_cast at hsum
  linarith

/-- Second-order Bernoulli upper bound `(1 + u)^A ≤ 1 + A * u + (A * (A - 1) / 2) * u^2`
for `u ≥ 0` and `1 ≤ A ≤ 2`. -/
private theorem one_add_rpow_le_quadratic {A u : ℝ} (hA1 : 1 ≤ A) (hA2 : A ≤ 2) (hu : 0 ≤ u) :
    (1 + u) ^ A ≤ 1 + A * u + (A * (A - 1) / 2) * u ^ 2 := by
  let f' : ℝ → ℝ := fun t => A + A * (A - 1) * t - A * (1 + t) ^ (A - 1)
  have hdf' : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f' (A * (A - 1) * (1 - (1 + t) ^ (A - 2))) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have ht_pos : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
    have hrp := h1.rpow_const (p := A - 1) (Or.inl (ne_of_gt ht_pos))
    have hlin : HasDerivAt (fun s : ℝ => A + A * (A - 1) * s) (A * (A - 1)) t :=
      ((hasDerivAt_const t A).add ((hasDerivAt_id' t).const_mul (A * (A - 1)))).congr_deriv (by ring)
    refine (hlin.sub (hrp.const_mul A)).congr_deriv ?_
    have hexp_eq : A - 1 - 1 = A - 2 := by ring
    rw [hexp_eq]
    ring
  have hf'_mono : MonotoneOn f' (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact fun t ht => (hdf' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hdf' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hdf' t ht0).deriv]
      have hAA : 0 ≤ A * (A - 1) := mul_nonneg (by linarith) (by linarith)
      have hrp_le : (1 + t) ^ (A - 2) ≤ 1 := by
        have ht1 : 0 < 1 + t := by linarith
        rw [Real.rpow_def_of_pos ht1]
        have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
        have hprod : Real.log (1 + t) * (A - 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlog (by linarith)
        exact Real.exp_le_one_iff.mpr hprod
      exact mul_nonneg hAA (by linarith)
  have hf'_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ f' t := by
    intro t ht
    have h0 := hf'_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    dsimp only [f'] at h0
    have h1r : (1 + (0 : ℝ)) ^ (A - 1) = 1 := by norm_num
    rw [h1r] at h0
    linarith
  let f : ℝ → ℝ := fun t => 1 + A * t + (A * (A - 1) / 2) * t ^ 2 - (1 + t) ^ A
  have hdf : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have ht_pos : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
    have hrp := h1.rpow_const (p := A) (Or.inl (ne_of_gt ht_pos))
    have hpoly : HasDerivAt (fun s : ℝ => 1 + A * s + (A * (A - 1) / 2) * s ^ 2)
        (A + A * (A - 1) * t) t :=
      (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul A)).add
        ((hasDerivAt_pow 2 t).const_mul (A * (A - 1) / 2))).congr_deriv (by norm_num; ring)
    refine (hpoly.sub hrp).congr_deriv ?_
    dsimp only [f']
    ring
  have hf_mono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact fun t ht => (hdf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hdf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hdf t ht0).deriv]
      exact hf'_nonneg t ht0
  have hfu := hf_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp only [f] at hfu
  have h1A : (1 + (0 : ℝ)) ^ A = 1 := by norm_num
  rw [h1A] at hfu
  linarith

private theorem rpow_le_self_of_nonneg_of_le_one {x p : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hp : 1 ≤ p) :
    x ^ p ≤ x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow (by linarith)]
  · rw [Real.rpow_def_of_pos hx_pos]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx_pos) hx1
    have hmul : Real.log x * p ≤ Real.log x := by nlinarith
    calc Real.exp (Real.log x * p)
        ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hmul
      _ = x := Real.exp_log hx_pos

private theorem add_rpow_le_rpow_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have h1 : (a / (a + b)) ^ p ≤ a / (a + b) :=
      rpow_le_self_of_nonneg_of_le_one (div_nonneg ha (le_of_lt hab_pos))
        ((div_le_one hab_pos).mpr (by linarith)) hp
    have h2 : (b / (a + b)) ^ p ≤ b / (a + b) :=
      rpow_le_self_of_nonneg_of_le_one (div_nonneg hb (le_of_lt hab_pos))
        ((div_le_one hab_pos).mpr (by linarith)) hp
    rw [Real.div_rpow ha (le_of_lt hab_pos)] at h1
    rw [Real.div_rpow hb (le_of_lt hab_pos)] at h2
    have hsum : (a ^ p + b ^ p) / (a + b) ^ p ≤ 1 := by
      calc (a ^ p + b ^ p) / (a + b) ^ p
          = a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p := add_div _ _ _
        _ ≤ a / (a + b) + b / (a + b) := add_le_add h1 h2
        _ = 1 := by
            rw [← add_div, div_self (ne_of_gt hab_pos)]
    exact (div_le_one (Real.rpow_pos_of_pos hab_pos p)).mp hsum

/-- Finite `ℓ^p ↪ ℓ^1` subadditivity `∑_{j ∈ F} (a j)^p ≤ (∑_{j ∈ F} a j)^p` for `a j ≥ 0` and
`p ≥ 1`. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (F : Finset ι) {a : ι → ℝ} {p : ℝ}
    (ha : ∀ j ∈ F, 0 ≤ a j) (hp : 1 ≤ p) :
    (∑ j ∈ F, (a j) ^ p) ≤ (∑ j ∈ F, a j) ^ p := by
  induction F using Finset.induction_on with
  | empty =>
      simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | @insert x s hxs ih =>
      have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have hs : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
      calc (a x) ^ p + ∑ j ∈ s, (a j) ^ p
          ≤ (a x) ^ p + (∑ j ∈ s, a j) ^ p := add_le_add_right (ih hs) _
        _ ≤ (a x + ∑ j ∈ s, a j) ^ p :=
            add_rpow_le_rpow_add hx (Finset.sum_nonneg hs) hp

private theorem hasSum_le_const_of_sum_le {ι : Type*} {f : ι → ℝ} {S C : ℝ}
    (hf : HasSum f S) (hF : ∀ F : Finset ι, ∑ j ∈ F, f j ≤ C) :
    S ≤ C :=
  le_of_tendsto' hf hF

/-- Countable `ℓ^p ↪ ℓ^1` subadditivity: if `HasSum a S` and `HasSum (fun j => (a j)^p) S_p` with
`a j ≥ 0` and `p ≥ 1`, then `S_p ≤ S ^ p`. -/
theorem hasSum_rpow_le_rpow {ι : Type*} {a : ι → ℝ} {S S_p p : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hp : 1 ≤ p)
    (hS : HasSum a S) (hSp : HasSum (fun j => (a j) ^ p) S_p) :
    S_p ≤ S ^ p := by
  refine hasSum_le_const_of_sum_le hSp fun F => ?_
  calc (∑ j ∈ F, (a j) ^ p)
      ≤ (∑ j ∈ F, a j) ^ p := sum_rpow_le_rpow_sum F (fun j _ => ha j) hp
    _ ≤ S ^ p :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => ha j)
          (sum_le_hasSum F (fun j _ => ha j) hS) (by linarith)

/-! ## Section 2: Attained Top Eigenvalue, Ground-State Rate `G(S)`, and Axis Convexity -/

/-- Single-scale periodic partition-function defect
`a₂(n; β) := log Z_N(n; 2n, 2n, 2n) - (1 / 2) * log Z_N(2n; 2n, 2n, 2n)`
(`Theorem F` input at a single scale `n = n₀ ≥ 14`). -/
noncomputable def singleScalePartitionDefectA2 (N n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  Real.log (partitionFunction N (Fin.cons n (fun _ => 2 * n)) β) -
    (1 / 2 : ℝ) * Real.log (partitionFunction N (Fin.cons (2 * n) (fun _ => 2 * n)) β)

/-- Spatial ground-state log-eigenvalue rate
`G(S) := lim_{T → ∞} (1 / (T + 1)) * log Z_N(T + 1; S)` on the 3D spatial torus `S`. -/
noncomputable def spatialGroundStateRate (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (β : ℝ) : ℝ :=
  limUnder atTop (fun T : ℕ =>
    have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
    Real.log (partitionFunction N (Fin.cons (T + 1) S) β) / ((T + 1 : ℕ) : ℝ))

/-- Basis-independent excitation sum at scale `n`:
`X_n := Z_N(n; (2n)³) * exp (- n * G((2n)³)) - 1 = ∑'_{j ≠ j₀} (lam j / lam j₀)^n`. -/
noncomputable def excitationScaleSum (N n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  partitionFunction N (Fin.cons n (fun _ => 2 * n)) β *
    Real.exp (- (n : ℝ) * spatialGroundStateRate N (fun _ => 2 * n) β) - 1

private instance instNeZeroComp {k : ℕ} {L : Fin k → ℕ} [hL : ∀ i, NeZero (L i)]
    (σ : Equiv.Perm (Fin k)) : ∀ i : Fin k, NeZero ((L ∘ σ) i) :=
  fun i => hL (σ i)

private instance instNeZeroUpdate {k : ℕ} {L : Fin k → ℕ} [hL : ∀ i, NeZero (L i)]
    (μ : Fin k) (a : ℕ) [NeZero a] : ∀ i : Fin k, NeZero (Function.update L μ a i) := by
  intro i; by_cases h : i = μ
  · subst h; rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; exact hL i

/-- Congruence of `spatialGroundStateRate` under equality of spatial dimension vectors. -/
theorem spatialGroundStateRate_congr
    (N : ℕ) {S₁ S₂ : Fin 3 → ℕ} [h₁ : ∀ j, NeZero (S₁ j)] [h₂ : ∀ j, NeZero (S₂ j)]
    (h : S₁ = S₂) (β : ℝ) :
    spatialGroundStateRate N S₁ β = spatialGroundStateRate N S₂ β := by
  subst h
  have : h₁ = h₂ := Subsingleton.elim _ _
  subst this
  rfl

/-- Every positive summable nonnegative family `HasSum lam Z₁` (`Z₁ > 0`) attains a global
strictly positive maximum `lam j₀ > 0` (`∀ j, lam j ≤ lam j₀`). -/
theorem exists_max_of_hasSum_pos {ι : Type*} {lam : ι → ℝ} {Z₁ : ℝ}
    (hnn : ∀ j, 0 ≤ lam j) (hZ₁ : 0 < Z₁) (hsum : HasSum lam Z₁) :
    ∃ j₀ : ι, 0 < lam j₀ ∧ ∀ j, lam j ≤ lam j₀ := by
  have hex_pos : ∃ j₁ : ι, 0 < lam j₁ := by
    by_contra hno
    push Not at hno
    have hzero : lam = fun _ => (0 : ℝ) := funext fun j => le_antisymm (hno j) (hnn j)
    rw [hzero] at hsum
    have hZ0 : Z₁ = 0 := hsum.unique hasSum_zero
    linarith
  rcases hex_pos with ⟨j₁, hj₁⟩
  let Shi : Set ι := { j : ι | lam j₁ ≤ lam j }
  have hfin : Shi.Finite := by
    by_contra hinf
    change Shi.Infinite at hinf
    let M : ℕ := Nat.floor (Z₁ / lam j₁) + 1
    obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq M
    have hsum_le : ∑ j ∈ F, lam j ≤ Z₁ := sum_le_hasSum F (fun j _ => hnn j) hsum
    have hcard_lb : (M : ℝ) * lam j₁ ≤ ∑ j ∈ F, lam j := by
      rw [← hF_card, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => hF_sub hj
    have hgt : Z₁ / lam j₁ < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (Z₁ / lam j₁)
    have hgt_mul : Z₁ < (M : ℝ) * lam j₁ := (div_lt_iff₀ hj₁).mp hgt
    linarith
  have hne : hfin.toFinset.Nonempty :=
    ⟨j₁, hfin.mem_toFinset.mpr (le_rfl : lam j₁ ≤ lam j₁)⟩
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := hfin.toFinset.exists_max_image lam hne
  have hj₀_ge : lam j₁ ≤ lam j₀ := hfin.mem_toFinset.mp hj₀_mem
  refine ⟨j₀, lt_of_lt_of_le hj₁ hj₀_ge, fun j => ?_⟩
  by_cases hj : lam j₁ ≤ lam j
  · exact hj₀_max j (hfin.mem_toFinset.mpr hj)
  · exact le_of_lt (lt_of_lt_of_le (lt_of_not_ge hj) hj₀_ge)

/-- Exact identification of `spatialGroundStateRate N S β` (`β ≥ 0`) with `Real.log (lam j₀)` for
any Hilbert eigenbasis `(ι, e, lam)` of `spatialPhysicalWilsonTransfer β` and any maximizer `j₀`,
together with the `T → ∞` limit and normalized excitation series `HasSum`. -/
theorem spatialGroundStateRate_spec
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N)))
      (lam : ι → ℝ) (j₀ : ι),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, spatialPhysicalWilsonTransfer (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      0 < lam j₀ ∧
      (∀ j, lam j ≤ lam j₀) ∧
      spatialGroundStateRate N S β = Real.log (lam j₀) ∧
      Tendsto (fun T : ℕ =>
        have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
        Real.log (partitionFunction N (Fin.cons (T + 1) S) β) / ((T + 1 : ℕ) : ℝ))
        atTop (𝓝 (Real.log (lam j₀))) ∧
      ∀ (T : ℕ) [NeZero T],
        HasSum (fun j : ι => if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ T)
          (partitionFunction N (Fin.cons T S) β / (lam j₀) ^ T - 1) := by
  obtain ⟨ι, e, lam, hlam_nn, heig, hsum⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  have : NeZero (1 : ℕ) := ⟨by decide⟩
  have hsum1 : HasSum lam (partitionFunction N (Fin.cons 1 S) β) := by
    simpa using hsum 1
  obtain ⟨j₀, hj₀_pos, hj₀_max⟩ :=
    exists_max_of_hasSum_pos hlam_nn (partitionFunction_pos N (Fin.cons 1 S) β) hsum1
  have hsum_u : ∀ (T : ℕ) [NeZero T],
      HasSum (fun j : ι => if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ T)
        (partitionFunction N (Fin.cons T S) β / (lam j₀) ^ T - 1) := by
    intro T _
    have hpow_pos : 0 < (lam j₀) ^ T := pow_pos hj₀_pos T
    have hdiv := (hsum T).div_const ((lam j₀) ^ T)
    have hite : HasSum (fun j : ι => if j = j₀ then (1 : ℝ) else 0) (1 : ℝ) :=
      hasSum_ite_eq j₀ (1 : ℝ)
    convert hdiv.sub hite using 1
    funext j
    by_cases hj : j = j₀
    · subst hj
      simp [div_self (ne_of_gt hpow_pos)]
    · simp only [hj, ↓reduceIte, div_pow, sub_zero]
  have htend : Tendsto (fun T : ℕ =>
      have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
      Real.log (partitionFunction N (Fin.cons (T + 1) S) β) / ((T + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log (lam j₀))) := by
    let X1 : ℝ := partitionFunction N (Fin.cons 1 S) β / (lam j₀) ^ 1 - 1
    have hX1_sum := hsum_u 1
    have hu_nn : ∀ T : ℕ, ∀ j : ι,
        0 ≤ (if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ (T + 1)) := by
      intro T j
      split_ifs
      · exact le_rfl
      · exact pow_nonneg (div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)) (T + 1)
    have hu_le1 : ∀ T : ℕ, ∀ j : ι,
        (if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ (T + 1)) ≤
          (if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ 1) := by
      intro T j
      split_ifs
      · exact le_rfl
      · rw [pow_one]
        exact pow_le_of_le_one (div_nonneg (hlam_nn j) (le_of_lt hj₀_pos))
          ((div_le_one hj₀_pos).mpr (hj₀_max j)) (Nat.succ_ne_zero T)
    have hlb : ∀ T : ℕ,
        Real.log (lam j₀) ≤
          (have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
           Real.log (partitionFunction N (Fin.cons (T + 1) S) β) / ((T + 1 : ℕ) : ℝ)) := by
      intro T
      have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
      have hXT_nn : 0 ≤ partitionFunction N (Fin.cons (T + 1) S) β / (lam j₀) ^ (T + 1) - 1 :=
        (hsum_u (T + 1)).nonneg (hu_nn T)
      have hZ_ge : (lam j₀) ^ (T + 1) ≤ partitionFunction N (Fin.cons (T + 1) S) β := by
        have h1 : 1 ≤ partitionFunction N (Fin.cons (T + 1) S) β / (lam j₀) ^ (T + 1) := by
          linarith
        exact ( one_le_div (pow_pos hj₀_pos (T + 1)) ).mp h1
      have hlog := Real.log_le_log (pow_pos hj₀_pos (T + 1)) hZ_ge
      rw [Real.log_pow] at hlog
      have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
      exact (le_div_iff₀ hT_pos).mpr (by linarith)
    have hub : ∀ T : ℕ,
        (have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
         Real.log (partitionFunction N (Fin.cons (T + 1) S) β) / ((T + 1 : ℕ) : ℝ)) ≤
          Real.log (lam j₀) + Real.log (1 + X1) / ((T + 1 : ℕ) : ℝ) := by
      intro T
      have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
      have hXT_le :
          partitionFunction N (Fin.cons (T + 1) S) β / (lam j₀) ^ (T + 1) - 1 ≤ X1 :=
        hasSum_le_const_of_sum_le (hsum_u (T + 1)) fun F =>
          le_trans (Finset.sum_le_sum fun j _ => hu_le1 T j)
            (sum_le_hasSum F (fun j _ => by
              simpa using hu_nn 0 j) hX1_sum)
      have hX1_nn : 0 ≤ X1 := hX1_sum.nonneg (fun j => by simpa using hu_nn 0 j)
      have hZ_le : partitionFunction N (Fin.cons (T + 1) S) β ≤
          (lam j₀) ^ (T + 1) * (1 + X1) := by
        have h1 : partitionFunction N (Fin.cons (T + 1) S) β / (lam j₀) ^ (T + 1) ≤ 1 + X1 := by
          linarith
        linarith [(div_le_iff₀ (pow_pos hj₀_pos (T + 1))).mp h1]
      have hlog := Real.log_le_log (partitionFunction_pos N (Fin.cons (T + 1) S) β) hZ_le
      rw [Real.log_mul (ne_of_gt (pow_pos hj₀_pos (T + 1))) (by linarith),
        Real.log_pow] at hlog
      have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
      exact (div_le_iff₀ hT_pos).mpr (by
        calc Real.log (partitionFunction N (Fin.cons (T + 1) S) β)
            ≤ ((T + 1 : ℕ) : ℝ) * Real.log (lam j₀) + Real.log (1 + X1) := hlog
          _ = (Real.log (lam j₀) + Real.log (1 + X1) / ((T + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) := by
                field_simp [ne_of_gt hT_pos])
    have ht_ub : Tendsto (fun T : ℕ => Real.log (lam j₀) + Real.log (1 + X1) / ((T + 1 : ℕ) : ℝ))
        atTop (𝓝 (Real.log (lam j₀))) := by
      have h0 : Tendsto (fun T : ℕ => Real.log (1 + X1) / ((T + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_ub hlb hub
  have hG_eq : spatialGroundStateRate N S β = Real.log (lam j₀) := htend.limUnder_eq
  exact ⟨ι, e, lam, j₀, hlam_nn, heig, hj₀_pos, hj₀_max, hG_eq, htend, hsum_u⟩

/-- Lower bound `T * G(S) ≤ log Z_N(T; S)` for every temporal extent `T ≥ 1` (`β ≥ 0`). -/
theorem mul_spatialGroundStateRate_le_log_partitionFunction
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (T : ℕ) [NeZero T] {β : ℝ} (hβ : 0 ≤ β) :
    (T : ℝ) * spatialGroundStateRate N S β ≤
      Real.log (partitionFunction N (Fin.cons T S) β) := by
  obtain ⟨ι, _, lam, j₀, hlam_nn, _, hj₀_pos, _, hG_eq, _, hsum_u⟩ :=
    spatialGroundStateRate_spec N S hβ
  rw [hG_eq]
  have hu_nn : ∀ j : ι, 0 ≤ (if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ T) := by
    intro j; split_ifs
    · exact le_rfl
    · exact pow_nonneg (div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)) T
  have hXT_nn : 0 ≤ partitionFunction N (Fin.cons T S) β / (lam j₀) ^ T - 1 :=
    (hsum_u T).nonneg hu_nn
  have hZ_ge : (lam j₀) ^ T ≤ partitionFunction N (Fin.cons T S) β :=
    (one_le_div (pow_pos hj₀_pos T)).mp (by linarith)
  have hlog := Real.log_le_log (pow_pos hj₀_pos T) hZ_ge
  rwa [Real.log_pow] at hlog

/-- Spatial permutation invariance `G(S ∘ τ) = G(S)` for every `τ : Equiv.Perm (Fin 3)`. -/
theorem spatialGroundStateRate_comp_perm
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (τ : Equiv.Perm (Fin 3))
    [∀ j, NeZero ((S ∘ τ) j)] (β : ℝ) :
    spatialGroundStateRate N (S ∘ τ) β = spatialGroundStateRate N S β := by
  unfold spatialGroundStateRate
  congr 1
  funext T
  have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := Fin.cases 0 (fun j => (τ j).succ)
      invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
      left_inv := fun i => Fin.cases rfl (fun j => by simp) i
      right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
  have hdim : Fin.cons (T + 1) (S ∘ τ) = (Fin.cons (T + 1) S) ∘ σ := by
    funext i
    refine Fin.cases rfl (fun j => rfl) i
  dsimp only
  rw [partitionFunction_congr hdim β, partitionFunction_comp_perm N σ (Fin.cons (T + 1) S) β]

/-- Power-subadditivity of excitation sums across temporal scales `m ≥ n ≥ 1`:
for any spatial torus `S` (`β ≥ 0`), denoting `X(k; S) := Z_N(k; S) * exp(-k * G(S)) - 1`,
we have `0 ≤ X(k; S)` and `X(m; S) ≤ (X(n; S)) ^ (m / n)` whenever `1 ≤ n ≤ m`. -/
theorem spatialExcitation_rpow_le
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {n m : ℕ} [NeZero n] [NeZero m] (hnm : n ≤ m) {β : ℝ} (hβ : 0 ≤ β) :
    let Xn := partitionFunction N (Fin.cons n S) β *
      Real.exp (- (n : ℝ) * spatialGroundStateRate N S β) - 1
    let Xm := partitionFunction N (Fin.cons m S) β *
      Real.exp (- (m : ℝ) * spatialGroundStateRate N S β) - 1
    0 ≤ Xn ∧ 0 ≤ Xm ∧ Xm ≤ Xn ^ ((m : ℝ) / (n : ℝ)) := by
  obtain ⟨ι, _, lam, j₀, hlam_nn, _, hj₀_pos, _, hG_eq, _, hsum_u⟩ :=
    spatialGroundStateRate_spec N S hβ
  have hn_pos : 0 < n := NeZero.pos n
  have hm_pos : 0 < m := NeZero.pos m
  let a : ι → ℝ := fun j => if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ n
  let am : ι → ℝ := fun j => if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ m
  have ha_nn : ∀ j, 0 ≤ a j := by
    intro j; dsimp only [a]; split_ifs
    · exact le_rfl
    · exact pow_nonneg (div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)) n
  have ham_nn : ∀ j, 0 ≤ am j := by
    intro j; dsimp only [am]; split_ifs
    · exact le_rfl
    · exact pow_nonneg (div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)) m
  have hdiv_eq : ∀ (k : ℕ) [NeZero k],
      partitionFunction N (Fin.cons k S) β *
        Real.exp (- (k : ℝ) * spatialGroundStateRate N S β) - 1 =
      partitionFunction N (Fin.cons k S) β / (lam j₀) ^ k - 1 := by
    intro k _
    rw [hG_eq, neg_mul, Real.exp_neg,
      show ((k : ℝ) * Real.log (lam j₀)) = Real.log ((lam j₀) ^ k) by rw [Real.log_pow],
      Real.exp_log (pow_pos hj₀_pos k), div_eq_mul_inv]
  have hSn : HasSum a (partitionFunction N (Fin.cons n S) β / (lam j₀) ^ n - 1) := hsum_u n
  have hSm : HasSum am (partitionFunction N (Fin.cons m S) β / (lam j₀) ^ m - 1) := hsum_u m
  let p : ℝ := (m : ℝ) / (n : ℝ)
  have hp : 1 ≤ p := (one_le_div (Nat.cast_pos.mpr hn_pos)).mpr (Nat.cast_le.mpr hnm)
  have hap : (fun j : ι => (a j) ^ p) = am := by
    funext j
    dsimp only [a, am, p]
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]; exact Real.zero_rpow (by linarith : (m : ℝ) / (n : ℝ) ≠ 0)
    · simp only [hj, ↓reduceIte]
      have hr_nn : 0 ≤ lam j / lam j₀ := div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)
      rw [← Real.rpow_natCast (lam j / lam j₀) n, ← Real.rpow_natCast (lam j / lam j₀) m,
        ← Real.rpow_mul hr_nn]
      congr 1
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
  dsimp only
  rw [hdiv_eq n, hdiv_eq m]
  refine ⟨hSn.nonneg ha_nn, hSm.nonneg ham_nn, ?_⟩
  exact hasSum_rpow_le_rpow ha_nn hp hSn (hap.symm ▸ hSm)

/-- Helper replicating `hasSum_update_axis_eigenvalues` from `WilsonPeriodicTransferSpectrum` as a
local theorem: along any spacetime axis `μ : Fin 4` (`β ≥ 0`), `Z_N(L[μ := k]; β)` is a
nonnegative power series `∑' j, (lam j)^k`. -/
private theorem exists_axis_eigenvalue_hasSum
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (μ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧
      ∀ (k : ℕ) [NeZero k],
        HasSum (fun j => (lam j) ^ k) (partitionFunction N (Function.update L μ k) β) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  let S : Fin 3 → ℕ := fun j => (L ∘ σ) j.succ
  have : ∀ j, NeZero (S j) := fun j => inferInstanceAs (NeZero (L (σ j.succ)))
  obtain ⟨ι, _, lam, hlam_nn, _, hsum⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  refine ⟨ι, lam, hlam_nn, fun k _ => ?_⟩
  have : ∀ ν, NeZero (Function.update L μ k ν) := by
    intro ν; by_cases h : ν = μ
    · subst h; rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne h]; infer_instance
  have hdim_eq : Fin.cons k S = (Function.update L μ k) ∘ σ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change k = Function.update L μ k (Equiv.swap 0 μ 0)
      rw [Equiv.swap_apply_left, Function.update_self]
    · change L (Equiv.swap 0 μ j.succ) = Function.update L μ k (Equiv.swap 0 μ j.succ)
      have hne0 : j.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero j
      have hswap_ne : Equiv.swap 0 μ j.succ ≠ μ := by
        intro heq
        exact hne0 ((Equiv.swap 0 μ).injective (heq.trans (Equiv.swap_apply_left 0 μ).symm))
      rw [Function.update_of_ne hswap_ne]
  have hZ : partitionFunction N (Fin.cons k S) β =
      partitionFunction N (Function.update L μ k) β :=
    (partitionFunction_congr hdim_eq β).trans
      (partitionFunction_comp_perm N σ (Function.update L μ k) β)
  rw [← hZ]
  exact hsum k

/-- Axis-scaling submultiplicativity along any spacetime direction `μ : Fin 4`:
`log Z_N(L[μ := c]; β) ≤ (c / a) * log Z_N(L[μ := a]; β)` whenever `1 ≤ a ≤ c` (`β ≥ 0`). -/
theorem log_partitionFunction_update_le_mul
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) {a c : ℕ} [NeZero a] [NeZero c]
    [∀ ν, NeZero (Function.update L μ c ν)] [∀ ν, NeZero (Function.update L μ a ν)]
    (hac : a ≤ c) {β : ℝ} (hβ : 0 ≤ β) :
    Real.log (partitionFunction N (Function.update L μ c) β) ≤
      ((c : ℝ) / (a : ℝ)) * Real.log (partitionFunction N (Function.update L μ a) β) := by
  obtain ⟨ι, lam, hlam_nn, hsum⟩ := exists_axis_eigenvalue_hasSum N L μ hβ
  let p : ℝ := (c : ℝ) / (a : ℝ)
  have hp : 1 ≤ p := (one_le_div (Nat.cast_pos.mpr (NeZero.pos a))).mpr (Nat.cast_le.mpr hac)
  have hfn : (fun j : ι => ((lam j) ^ a) ^ p) = fun j => (lam j) ^ c := by
    funext j
    dsimp only [p]
    rw [← Real.rpow_natCast (lam j) a, ← Real.rpow_natCast (lam j) c,
      ← Real.rpow_mul (hlam_nn j)]
    congr 1
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne a)]
  have hZa_pos := partitionFunction_pos N (Function.update L μ a) β
  have hZc_pos := partitionFunction_pos N (Function.update L μ c) β
  have hZ_le : partitionFunction N (Function.update L μ c) β ≤
      (partitionFunction N (Function.update L μ a) β) ^ p :=
    hasSum_rpow_le_rpow (fun j => pow_nonneg (hlam_nn j) a) hp (hsum a) (hfn.symm ▸ hsum c)
  calc Real.log (partitionFunction N (Function.update L μ c) β)
      ≤ Real.log ((partitionFunction N (Function.update L μ a) β) ^ p) :=
        Real.log_le_log hZc_pos hZ_le
    _ = p * Real.log (partitionFunction N (Function.update L μ a) β) :=
        Real.log_rpow hZa_pos p

/-- Hölder log-convexity of `partitionFunction` along any spacetime direction `μ : Fin 4`:
if `θ₁, θ₂ ≥ 0`, `θ₁ + θ₂ = 1`, and `θ₁ * a + θ₂ * c = b` (`a, b, c ≥ 1`, `β ≥ 0`), then
`log Z_N(L[μ := b]; β) ≤ θ₁ * log Z_N(L[μ := a]; β) + θ₂ * log Z_N(L[μ := c]; β)`. -/
theorem log_partitionFunction_update_convex_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    [∀ ν, NeZero (Function.update L μ a ν)] [∀ ν, NeZero (Function.update L μ b ν)]
    [∀ ν, NeZero (Function.update L μ c ν)]
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1)
    (hconv : θ₁ * (a : ℝ) + θ₂ * (c : ℝ) = (b : ℝ)) {β : ℝ} (hβ : 0 ≤ β) :
    Real.log (partitionFunction N (Function.update L μ b) β) ≤
      θ₁ * Real.log (partitionFunction N (Function.update L μ a) β) +
      θ₂ * Real.log (partitionFunction N (Function.update L μ c) β) := by
  obtain ⟨ι, lam, hlam_nn, hsum⟩ := exists_axis_eigenvalue_hasSum N L μ hβ
  let Za := partitionFunction N (Function.update L μ a) β
  let Zb := partitionFunction N (Function.update L μ b) β
  let Zc := partitionFunction N (Function.update L μ c) β
  have hZa : 0 < Za := partitionFunction_pos N (Function.update L μ a) β
  have hZb : 0 < Zb := partitionFunction_pos N (Function.update L μ b) β
  have hZc : 0 < Zc := partitionFunction_pos N (Function.update L μ c) β
  let D : ℝ := Za ^ θ₁ * Zc ^ θ₂
  have hD_pos : 0 < D := mul_pos (Real.rpow_pos_of_pos hZa θ₁) (Real.rpow_pos_of_pos hZc θ₂)
  have hpt : ∀ j : ι,
      (lam j) ^ b / D ≤ θ₁ * ((lam j) ^ a / Za) + θ₂ * ((lam j) ^ c / Zc) := by
    intro j
    have hx_nn : 0 ≤ (lam j) ^ a / Za := div_nonneg (pow_nonneg (hlam_nn j) a) (le_of_lt hZa)
    have hy_nn : 0 ≤ (lam j) ^ c / Zc := div_nonneg (pow_nonneg (hlam_nn j) c) (le_of_lt hZc)
    have hgm := Real.geom_mean_le_arith_mean2_weighted hθ₁ hθ₂ hx_nn hy_nn hθ
    have hlhs : ((lam j) ^ a / Za) ^ θ₁ * ((lam j) ^ c / Zc) ^ θ₂ = (lam j) ^ b / D := by
      rw [Real.div_rpow (pow_nonneg (hlam_nn j) a) (le_of_lt hZa),
        Real.div_rpow (pow_nonneg (hlam_nn j) c) (le_of_lt hZc), div_mul_div_comm]
      congr 1
      rcases eq_or_lt_of_le (hlam_nn j) with h0 | hpos
      · rw [← h0, zero_pow (NeZero.ne b)]
        by_cases h1 : θ₁ = 0
        · have h2 : θ₂ = 1 := by linarith
          rw [h1, h2, Real.rpow_zero, Real.rpow_one, one_mul, zero_pow (NeZero.ne c)]
        · rw [zero_pow (NeZero.ne a), Real.zero_rpow h1, zero_mul]
      · rw [← Real.rpow_natCast (lam j) a, ← Real.rpow_natCast (lam j) c,
          ← Real.rpow_natCast (lam j) b, ← Real.rpow_mul (le_of_lt hpos),
          ← Real.rpow_mul (le_of_lt hpos), ← Real.rpow_add hpos]
        congr 1
        linarith
    rwa [← hlhs]
  have hrhs_sum : HasSum (fun j : ι => θ₁ * ((lam j) ^ a / Za) + θ₂ * ((lam j) ^ c / Zc)) 1 := by
    have h1 := ((hsum a).div_const Za).mul_left θ₁
    have h2 := ((hsum c).div_const Zc).mul_left θ₂
    convert h1.add h2 using 1
    rw [div_self (ne_of_gt hZa), div_self (ne_of_gt hZc), mul_one, mul_one, hθ]
  have hlhs_sum : HasSum (fun j : ι => (lam j) ^ b / D) (Zb / D) := (hsum b).div_const D
  have hdiv_le : Zb / D ≤ 1 :=
    hasSum_le_const_of_sum_le hlhs_sum fun F =>
      le_trans (Finset.sum_le_sum fun j _ => hpt j)
        (sum_le_hasSum F (fun j _ => by
          have hx := div_nonneg (pow_nonneg (hlam_nn j) a) (le_of_lt hZa)
          have hy := div_nonneg (pow_nonneg (hlam_nn j) c) (le_of_lt hZc)
          exact add_nonneg (mul_nonneg hθ₁ hx) (mul_nonneg hθ₂ hy)) hrhs_sum)
  have hZb_le : Zb ≤ D := (div_le_one hD_pos).mp hdiv_le
  calc Real.log Zb
      ≤ Real.log D := Real.log_le_log hZb hZb_le
    _ = θ₁ * Real.log Za + θ₂ * Real.log Zc := by
        dsimp only [D]
        rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hZa θ₁))
          (ne_of_gt (Real.rpow_pos_of_pos hZc θ₂)),
          Real.log_rpow hZa θ₁, Real.log_rpow hZc θ₂]

/-- Spatial axis-scaling inequality for `spatialGroundStateRate`:
increasing spatial axis `i : Fin 3` from `a` to `c` (`1 ≤ a ≤ c`, `β ≥ 0`) satisfies
`G(S[i := c]) ≤ (c / a) * G(S[i := a])`. -/
theorem spatialGroundStateRate_update_le_mul
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (i : Fin 3) {a c : ℕ} [NeZero a] [NeZero c]
    [∀ j, NeZero (Function.update S i c j)] [∀ j, NeZero (Function.update S i a j)]
    (hac : a ≤ c) {β : ℝ} (hβ : 0 ≤ β) :
    spatialGroundStateRate N (Function.update S i c) β ≤
      ((c : ℝ) / (a : ℝ)) * spatialGroundStateRate N (Function.update S i a) β := by
  obtain ⟨_, _, _, _, _, _, _, _, hGc, htend_c, _⟩ :=
    spatialGroundStateRate_spec N (Function.update S i c) hβ
  obtain ⟨_, _, _, _, _, _, _, _, hGa, htend_a, _⟩ :=
    spatialGroundStateRate_spec N (Function.update S i a) hβ
  rw [hGc, hGa]
  refine le_of_tendsto_of_tendsto htend_c (htend_a.const_mul ((c : ℝ) / (a : ℝ)))
    (Eventually.of_forall fun T => ?_)
  have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
  let L0 : Fin 4 → ℕ := Fin.cons (T + 1) S
  have hup_c : Fin.cons (T + 1) (Function.update S i c) = Function.update L0 i.succ c := by
    funext ν; refine Fin.cases ?_ (fun j => ?_) ν
    · simp [L0, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    · by_cases h : j = i
      · subst h; simp [L0]
      · have hs : j.succ ≠ i.succ := fun he => h (Fin.succ_inj.mp he)
        simp [L0, Function.update_of_ne h, Function.update_of_ne hs]
  have hup_a : Fin.cons (T + 1) (Function.update S i a) = Function.update L0 i.succ a := by
    funext ν; refine Fin.cases ?_ (fun j => ?_) ν
    · simp [L0, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    · by_cases h : j = i
      · subst h; simp [L0]
      · have hs : j.succ ≠ i.succ := fun he => h (Fin.succ_inj.mp he)
        simp [L0, Function.update_of_ne h, Function.update_of_ne hs]
  have hle := log_partitionFunction_update_le_mul N L0 i.succ hac hβ
  rw [← partitionFunction_congr hup_c β, ← partitionFunction_congr hup_a β] at hle
  have hT_pos : (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by positivity
  calc Real.log (partitionFunction N (Fin.cons (T + 1) (Function.update S i c)) β) /
        ((T + 1 : ℕ) : ℝ)
      ≤ (((c : ℝ) / (a : ℝ)) *
          Real.log (partitionFunction N (Fin.cons (T + 1) (Function.update S i a)) β)) /
          ((T + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hle hT_pos
    _ = ((c : ℝ) / (a : ℝ)) *
          (Real.log (partitionFunction N (Fin.cons (T + 1) (Function.update S i a)) β) /
            ((T + 1 : ℕ) : ℝ)) := mul_div_assoc _ _ _

/-- Spatial Hölder convexity of `spatialGroundStateRate`:
if `θ₁, θ₂ ≥ 0`, `θ₁ + θ₂ = 1`, and `θ₁ * a + θ₂ * c = b` (`a, b, c ≥ 1`, `β ≥ 0`), then
`G(S[i := b]) ≤ θ₁ * G(S[i := a]) + θ₂ * G(S[i := c])`. -/
theorem spatialGroundStateRate_update_convex_le
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (i : Fin 3) (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    [∀ j, NeZero (Function.update S i a j)] [∀ j, NeZero (Function.update S i b j)]
    [∀ j, NeZero (Function.update S i c j)]
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1)
    (hconv : θ₁ * (a : ℝ) + θ₂ * (c : ℝ) = (b : ℝ)) {β : ℝ} (hβ : 0 ≤ β) :
    spatialGroundStateRate N (Function.update S i b) β ≤
      θ₁ * spatialGroundStateRate N (Function.update S i a) β +
      θ₂ * spatialGroundStateRate N (Function.update S i c) β := by
  obtain ⟨_, _, _, _, _, _, _, _, hGa, htend_a, _⟩ :=
    spatialGroundStateRate_spec N (Function.update S i a) hβ
  obtain ⟨_, _, _, _, _, _, _, _, hGb, htend_b, _⟩ :=
    spatialGroundStateRate_spec N (Function.update S i b) hβ
  obtain ⟨_, _, _, _, _, _, _, _, hGc, htend_c, _⟩ :=
    spatialGroundStateRate_spec N (Function.update S i c) hβ
  rw [hGa, hGb, hGc]
  refine le_of_tendsto_of_tendsto htend_b
    ((htend_a.const_mul θ₁).add (htend_c.const_mul θ₂))
    (Eventually.of_forall fun T => ?_)
  have : NeZero (T + 1) := ⟨Nat.succ_ne_zero T⟩
  let L0 : Fin 4 → ℕ := Fin.cons (T + 1) S
  have hup : ∀ (k : ℕ), Fin.cons (T + 1) (Function.update S i k) = Function.update L0 i.succ k := by
    intro k; funext ν; refine Fin.cases ?_ (fun j => ?_) ν
    · simp [L0, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    · by_cases h : j = i
      · subst h; simp [L0]
      · have hs : j.succ ≠ i.succ := fun he => h (Fin.succ_inj.mp he)
        simp [L0, Function.update_of_ne h, Function.update_of_ne hs]
  have hle := log_partitionFunction_update_convex_le N L0 i.succ a b c hθ₁ hθ₂ hθ hconv hβ
  rw [← partitionFunction_congr (hup a) β, ← partitionFunction_congr (hup b) β,
    ← partitionFunction_congr (hup c) β] at hle
  have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  calc Real.log (partitionFunction N (Fin.cons (T + 1) (Function.update S i b)) β) /
        ((T + 1 : ℕ) : ℝ)
      ≤ (θ₁ * Real.log (partitionFunction N (Fin.cons (T + 1) (Function.update S i a)) β) +
         θ₂ * Real.log (partitionFunction N (Fin.cons (T + 1) (Function.update S i c)) β)) /
        ((T + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hle (le_of_lt hT_pos)
    _ = θ₁ * (Real.log (partitionFunction N (Fin.cons (T + 1) (Function.update S i a)) β) /
          ((T + 1 : ℕ) : ℝ)) +
        θ₂ * (Real.log (partitionFunction N (Fin.cons (T + 1) (Function.update S i c)) β) /
          ((T + 1 : ℕ) : ℝ)) := by
        rw [add_div, mul_div_assoc, mul_div_assoc]

/-! ## Section 3: Steps 0–4 of Theorem F (Initial Scale Bound + 3-Axis Extrapolation Step) -/

/-- **Step 0 of Theorem F** (no Perron–Frobenius uniqueness required):
from `singleScalePartitionDefectA2 N n β ≤ a` (`n ≥ 1`, `β ≥ 0`), we obtain both
`(1 + X_n)^2 ≤ exp (2 * a) * (1 + X_n)` (`X_n ≤ exp (2 * a) - 1`) and the quadratic refinement
`(1 + X_n)^2 ≤ exp (2 * a) * (1 + X_n^2)` (`2 * X_n ≤ (exp (2 * a) - 1) * (1 + X_n^2)`). -/
theorem excitationScaleSum_initial_quadratic_le
    (N n : ℕ) [NeZero n] {β a : ℝ} (hβ : 0 ≤ β)
    (ha : singleScalePartitionDefectA2 N n β ≤ a) :
    0 ≤ excitationScaleSum N n β ∧
    excitationScaleSum N n β ≤ Real.exp (2 * a) - 1 ∧
    2 * excitationScaleSum N n β ≤
      (Real.exp (2 * a) - 1) * (1 + (excitationScaleSum N n β) ^ 2) := by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  let S : Fin 3 → ℕ := fun _ => 2 * n
  have hsp := spatialExcitation_rpow_le N S (n := n) (m := 2 * n) (by omega) hβ
  rcases hsp with ⟨hXn_nn, hX2n_nn, hX2n_le⟩
  have hratio : ((2 * n : ℕ) : ℝ) / (n : ℝ) = 2 := by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
  rw [hratio, Real.rpow_two] at hX2n_le
  -- Also X_{2n} ≤ X_n because u_j^2 ≤ u_j for u_j ∈ [0, 1]; in fact we get X_n ≤ exp(2a) - 1
  -- even more directly if X_n ≤ 1 or from X_{2n} ≤ X_n: let's prove X_{2n} ≤ X_n directly!
  have hX2n_le_lin :
      partitionFunction N (Fin.cons (2 * n) S) β *
        Real.exp (- ((2 * n : ℕ) : ℝ) * spatialGroundStateRate N S β) - 1 ≤
      excitationScaleSum N n β := by
    obtain ⟨ι, _, lam, j₀, hlam_nn, _, hj₀_pos, hj₀_max, hG_eq, _, hsum_u⟩ :=
      spatialGroundStateRate_spec N S hβ
    have hrew : ∀ (k : ℕ) [NeZero k],
        partitionFunction N (Fin.cons k S) β *
          Real.exp (- (k : ℝ) * spatialGroundStateRate N S β) - 1 =
        partitionFunction N (Fin.cons k S) β / (lam j₀) ^ k - 1 := by
      intro k _
      rw [hG_eq, neg_mul, Real.exp_neg,
        show ((k : ℝ) * Real.log (lam j₀)) = Real.log ((lam j₀) ^ k) by rw [Real.log_pow],
        Real.exp_log (pow_pos hj₀_pos k), div_eq_mul_inv]
    unfold excitationScaleSum
    change partitionFunction N (Fin.cons (2 * n) S) β *
        Real.exp (- ((2 * n : ℕ) : ℝ) * spatialGroundStateRate N S β) - 1 ≤
      partitionFunction N (Fin.cons n S) β *
        Real.exp (- (n : ℝ) * spatialGroundStateRate N S β) - 1
    rw [hrew (2 * n), hrew n]
    refine hasSum_le_const_of_sum_le (hsum_u (2 * n)) fun F =>
      le_trans (Finset.sum_le_sum fun j _ => ?_)
        (sum_le_hasSum F (fun j _ => by
          split_ifs
          · exact le_rfl
          · exact pow_nonneg (div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)) n) (hsum_u n))
    split_ifs
    · exact le_rfl
    · have hr0 : 0 ≤ lam j / lam j₀ := div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)
      have hr1 : lam j / lam j₀ ≤ 1 := (div_le_one hj₀_pos).mpr (hj₀_max j)
      rw [show 2 * n = n + n by omega, pow_add]
      have hpn : (lam j / lam j₀) ^ n ≤ 1 := pow_le_one₀ hr0 hr1
      nlinarith [pow_nonneg hr0 n]
  -- Relate `Z(n; S)^2 / Z(2n; S)` to `(1 + X_n)^2 / (1 + X_{2n})`!
  let g := spatialGroundStateRate N S β
  let Zn := partitionFunction N (Fin.cons n S) β
  let Z2n := partitionFunction N (Fin.cons (2 * n) S) β
  let Xn := excitationScaleSum N n β
  let X2n := Z2n * Real.exp (- ((2 * n : ℕ) : ℝ) * g) - 1
  have hZn_pos : 0 < Zn := partitionFunction_pos N (Fin.cons n S) β
  have hZ2n_pos : 0 < Z2n := partitionFunction_pos N (Fin.cons (2 * n) S) β
  have hZn_eq : Zn = Real.exp ((n : ℝ) * g) * (1 + Xn) := by
    dsimp only [Xn, excitationScaleSum, Zn, g, S]
    have h1 : Real.exp ((n : ℝ) * spatialGroundStateRate N (fun _ => 2 * n) β) *
        Real.exp (- (n : ℝ) * spatialGroundStateRate N (fun _ => 2 * n) β) = 1 := by
      rw [← Real.exp_add]; norm_num
    calc partitionFunction N (Fin.cons n (fun _ => 2 * n)) β
        = partitionFunction N (Fin.cons n (fun _ => 2 * n)) β *
            (Real.exp ((n : ℝ) * spatialGroundStateRate N (fun _ => 2 * n) β) *
             Real.exp (- (n : ℝ) * spatialGroundStateRate N (fun _ => 2 * n) β)) := by
              rw [h1, mul_one]
      _ = Real.exp ((n : ℝ) * spatialGroundStateRate N (fun _ => 2 * n) β) *
            (1 + (partitionFunction N (Fin.cons n (fun _ => 2 * n)) β *
              Real.exp (- (n : ℝ) * spatialGroundStateRate N (fun _ => 2 * n) β) - 1)) := by ring
  have hZ2n_eq : Z2n = Real.exp (((2 * n : ℕ) : ℝ) * g) * (1 + X2n) := by
    dsimp only [X2n]
    have h1 : Real.exp (((2 * n : ℕ) : ℝ) * g) * Real.exp (- ((2 * n : ℕ) : ℝ) * g) = 1 := by
      rw [← Real.exp_add]; norm_num
    calc Z2n = Z2n * (Real.exp (((2 * n : ℕ) : ℝ) * g) * Real.exp (- ((2 * n : ℕ) : ℝ) * g)) := by
            rw [h1, mul_one]
      _ = Real.exp (((2 * n : ℕ) : ℝ) * g) *
            (1 + (Z2n * Real.exp (- ((2 * n : ℕ) : ℝ) * g) - 1)) := by ring
  have hlog_defect : 2 * Real.log Zn - Real.log Z2n ≤ 2 * a := by
    unfold singleScalePartitionDefectA2 at ha
    dsimp only [Zn, Z2n, S]
    linarith
  have hexp_defect : Zn ^ 2 / Z2n ≤ Real.exp (2 * a) := by
    have hpos_div : 0 < Zn ^ 2 / Z2n := div_pos (sq_pos_of_pos hZn_pos) hZ2n_pos
    have hlog_div : Real.log (Zn ^ 2 / Z2n) ≤ 2 * a := by
      rw [Real.log_div (ne_of_gt (sq_pos_of_pos hZn_pos)) (ne_of_gt hZ2n_pos), Real.log_pow]
      push_cast
      exact hlog_defect
    calc Zn ^ 2 / Z2n = Real.exp (Real.log (Zn ^ 2 / Z2n)) := (Real.exp_log hpos_div).symm
      _ ≤ Real.exp (2 * a) := Real.exp_le_exp.mpr hlog_div
  have hquot_id : Zn ^ 2 / Z2n = (1 + Xn) ^ 2 / (1 + X2n) := by
    rw [hZn_eq, hZ2n_eq]
    have hexp2 : (Real.exp ((n : ℝ) * g)) ^ 2 = Real.exp (((2 * n : ℕ) : ℝ) * g) := by
      rw [sq, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_pow, hexp2, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
  rw [hquot_id] at hexp_defect
  have h1X2n_pos : 0 < 1 + X2n := by linarith
  have hsq_le : (1 + Xn) ^ 2 ≤ Real.exp (2 * a) * (1 + X2n) :=
    (div_le_iff₀ h1X2n_pos).mp hexp_defect
  have hexp_pos : 0 < Real.exp (2 * a) := Real.exp_pos (2 * a)
  have hlin_bound : (1 + Xn) ^ 2 ≤ Real.exp (2 * a) * (1 + Xn) :=
    le_trans hsq_le (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hexp_pos))
  have hXn_ub1 : Xn ≤ Real.exp (2 * a) - 1 := by
    have h1Xn_pos : 0 < 1 + Xn := by linarith
    nlinarith
  have hX2n_sq : X2n ≤ Xn ^ 2 := hX2n_le
  have hquad_bound : (1 + Xn) ^ 2 ≤ Real.exp (2 * a) * (1 + Xn ^ 2) :=
    le_trans hsq_le (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hexp_pos))
  have hXn_quad : 2 * Xn ≤ (Real.exp (2 * a) - 1) * (1 + Xn ^ 2) := by
    have hexp_ge1 : 1 ≤ Real.exp (2 * a) := by
      have : (1 + Xn) ^ 2 ≤ Real.exp (2 * a) * (1 + Xn) := hlin_bound
      have : 1 + Xn ≤ Real.exp (2 * a) := by
        have hpos : 0 < 1 + Xn := by linarith
        nlinarith
      linarith
    nlinarith
  exact ⟨hXn_nn, hXn_ub1, hXn_quad⟩

/-- **Steps 1–3 of Theorem F (3-Axis Convexity Extrapolation)**:
for every `n ≥ 2`, `n + 2 ≤ m < 2 * n`, and `β ≥ 0`, with `b = m / n`, `s = (n + 1) / n`,
`h = X_n ^ b / (2 - b)`, `r = b / (n * (2 - b))`, `e₁ = h / n^2`, `e₂ = (s + r) * e₁ + s * h / n^2`,
`E = (s + r) * e₂ + s^2 * h / n^2`, we have
`spatialGroundStateRate N (fun _ => 2 * (n + 1)) β ≥ s^3 * spatialGroundStateRate N (fun _ => 2 * n) β - E`
and
`1 + excitationScaleSum N (n + 1) β ≤ (1 + (excitationScaleSum N n β) ^ s) ^ (s ^ 3) * Real.exp ((n + 1 : ℝ) * E)`. -/
theorem excitationScaleSum_succ_one_add_le
    (N n m : ℕ) [NeZero n] (hn : 2 ≤ n) (hnm : n + 2 ≤ m) (hm2n : m < 2 * n)
    {β : ℝ} (hβ : 0 ≤ β) :
    let Xn := excitationScaleSum N n β
    let Xn1 := excitationScaleSum N (n + 1) β
    let b : ℝ := (m : ℝ) / (n : ℝ)
    let s : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
    let h : ℝ := Xn ^ b / (2 - b)
    let r : ℝ := b / ((n : ℝ) * (2 - b))
    let e₁ : ℝ := h / (n : ℝ) ^ 2
    let e₂ : ℝ := (s + r) * e₁ + s * h / (n : ℝ) ^ 2
    let E : ℝ := (s + r) * e₂ + s ^ 2 * h / (n : ℝ) ^ 2
    have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    have : NeZero (2 * n) := ⟨by omega⟩
    have : NeZero (2 * (n + 1)) := ⟨by omega⟩
    s ^ 3 * spatialGroundStateRate N (fun _ => 2 * n) β - E ≤
      spatialGroundStateRate N (fun _ => 2 * (n + 1)) β ∧
    1 + Xn1 ≤ (1 + Xn ^ s) ^ (s ^ 3) * Real.exp (((n + 1 : ℕ) : ℝ) * E) := by
  have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have : NeZero (2 * (n + 1)) := ⟨by omega⟩
  let S0 : Fin 3 → ℕ := fun _ => 2 * n
  let S3 : Fin 3 → ℕ := fun _ => 2 * (n + 1)
  let g : ℝ := spatialGroundStateRate N S0 β
  let Xn : ℝ := excitationScaleSum N n β
  let Xn1 : ℝ := excitationScaleSum N (n + 1) β
  let b : ℝ := (m : ℝ) / (n : ℝ)
  let s : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
  let h : ℝ := Xn ^ b / (2 - b)
  let r : ℝ := b / ((n : ℝ) * (2 - b))
  let e₁ : ℝ := h / (n : ℝ) ^ 2
  let e₂ : ℝ := (s + r) * e₁ + s * h / (n : ℝ) ^ 2
  let E : ℝ := (s + r) * e₂ + s ^ 2 * h / (n : ℝ) ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have h2mb_pos : 0 < 2 - b := by
    dsimp only [b]
    rw [sub_pos, div_lt_iff₀ hn_pos]
    exact_mod_cast hm2n
  -- Step 1: Bound G(m, 2n, 2n), G(2n+2, m, 2n), G(2n+2, 2n+2, m).
  let Sm0 : Fin 3 → ℕ := ![m, 2 * n, 2 * n]
  let Sm1 : Fin 3 → ℕ := ![2 * (n + 1), m, 2 * n]
  let Sm2 : Fin 3 → ℕ := ![2 * (n + 1), 2 * (n + 1), m]
  have : ∀ j, NeZero (Sm0 j) := fun j => by fin_cases j <;> dsimp [Sm0] <;> infer_instance
  have : ∀ j, NeZero (Sm1 j) := fun j => by fin_cases j <;> dsimp [Sm1] <;> infer_instance
  have : ∀ j, NeZero (Sm2 j) := fun j => by fin_cases j <;> dsimp [Sm2] <;> infer_instance
  -- Bound log Z(m; 2n, 2n, 2n) ≤ m * g + Xn ^ b
  have hXm_sp := spatialExcitation_rpow_le N S0 (n := n) (m := m) (by omega) hβ
  rcases hXm_sp with ⟨hXn_nn, hXm_nn, hXm_le⟩
  have hlog_Zm : Real.log (partitionFunction N (Fin.cons m S0) β) ≤
      (m : ℝ) * g + Xn ^ b := by
    let Xm := partitionFunction N (Fin.cons m S0) β * Real.exp (- (m : ℝ) * g) - 1
    have hZm_eq : partitionFunction N (Fin.cons m S0) β =
        Real.exp ((m : ℝ) * g) * (1 + Xm) := by
      dsimp only [Xm]
      have h1 : Real.exp ((m : ℝ) * g) * Real.exp (- (m : ℝ) * g) = 1 := by
        rw [← Real.exp_add]; norm_num
      calc partitionFunction N (Fin.cons m S0) β
          = partitionFunction N (Fin.cons m S0) β *
              (Real.exp ((m : ℝ) * g) * Real.exp (- (m : ℝ) * g)) := by rw [h1, mul_one]
        _ = Real.exp ((m : ℝ) * g) *
              (1 + (partitionFunction N (Fin.cons m S0) β * Real.exp (- (m : ℝ) * g) - 1)) := by
              ring
    rw [hZm_eq, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by linarith), Real.log_exp]
    have hlog1 : Real.log (1 + Xm) ≤ Xm := log_one_add_le_self hXm_nn
    have hXm_le' : Xm ≤ Xn ^ b := hXm_le
    linarith
  have hGm0 : spatialGroundStateRate N Sm0 β ≤ (b / 2) * g + Xn ^ b / (2 * (n : ℝ)) := by
    have h1 := mul_spatialGroundStateRate_le_log_partitionFunction N Sm0 (2 * n) hβ
    have hperm_Z : partitionFunction N (Fin.cons (2 * n) Sm0) β =
        partitionFunction N (Fin.cons m S0) β := by
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
      have hdim : Fin.cons (2 * n) Sm0 = (Fin.cons m S0) ∘ σ := by
        funext i; fin_cases i <;> rfl
      exact (partitionFunction_congr hdim β).trans
        (partitionFunction_comp_perm N σ (Fin.cons m S0) β)
    rw [hperm_Z] at h1
    have h2 : ((2 * n : ℕ) : ℝ) * spatialGroundStateRate N Sm0 β ≤ (m : ℝ) * g + Xn ^ b :=
      le_trans h1 hlog_Zm
    have h2n_cast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [h2n_cast] at h2
    have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mpr
      (by linarith : spatialGroundStateRate N Sm0 β * (2 * (n : ℝ)) ≤ (m : ℝ) * g + Xn ^ b)
    calc spatialGroundStateRate N Sm0 β
        ≤ ((m : ℝ) * g + Xn ^ b) / (2 * (n : ℝ)) := hdiv
      _ = (b / 2) * g + Xn ^ b / (2 * (n : ℝ)) := by
          dsimp only [b]; field_simp [ne_of_gt hn_pos]
  have hs_ratio : ((2 * (n + 1) : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = s := by
    dsimp only [s]; push_cast; field_simp [ne_of_gt hn_pos]
  have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
  have hGm1 : spatialGroundStateRate N Sm1 β ≤ s * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ))) := by
    let S_aux : Fin 3 → ℕ := ![2 * n, m, 2 * n]
    have : ∀ j, NeZero (S_aux j) := fun j => by fin_cases j <;> dsimp [S_aux] <;> infer_instance
    have hup1 : Function.update S_aux 0 (2 * (n + 1)) = Sm1 := by
      funext j; fin_cases j <;> rfl
    have hup0 : Function.update S_aux 0 (2 * n) = S_aux := Function.update_eq_self 0 S_aux
    have hsc := spatialGroundStateRate_update_le_mul N S_aux 0
      (a := 2 * n) (c := 2 * (n + 1)) (by omega) hβ
    have hperm01 : S_aux = Sm0 ∘ Equiv.swap 0 1 := by
      funext j; fin_cases j <;> rfl
    have hG_aux : spatialGroundStateRate N S_aux β = spatialGroundStateRate N Sm0 β :=
      (spatialGroundStateRate_congr N hperm01 β).trans
        (spatialGroundStateRate_comp_perm N Sm0 (Equiv.swap 0 1) β)
    rw [spatialGroundStateRate_congr N hup1 β, spatialGroundStateRate_congr N hup0 β,
      hs_ratio, hG_aux] at hsc
    calc spatialGroundStateRate N Sm1 β
        ≤ s * spatialGroundStateRate N Sm0 β := hsc
      _ ≤ s * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hGm0 hs_nn
  have hGm2 : spatialGroundStateRate N Sm2 β ≤
      s ^ 2 * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ))) := by
    let S_aux2 : Fin 3 → ℕ := ![2 * (n + 1), 2 * n, m]
    have : ∀ j, NeZero (S_aux2 j) := fun j => by fin_cases j <;> dsimp [S_aux2] <;> infer_instance
    have hup1 : Function.update S_aux2 1 (2 * (n + 1)) = Sm2 := by
      funext j; fin_cases j <;> rfl
    have hsc := spatialGroundStateRate_update_le_mul N S_aux2 1
      (a := 2 * n) (c := 2 * (n + 1)) (by omega) hβ
    have hperm12 : S_aux2 = Sm1 ∘ Equiv.swap 1 2 := by
      funext j; fin_cases j <;> rfl
    have hG_aux2 : spatialGroundStateRate N S_aux2 β = spatialGroundStateRate N Sm1 β :=
      (spatialGroundStateRate_congr N hperm12 β).trans
        (spatialGroundStateRate_comp_perm N Sm1 (Equiv.swap 1 2) β)
    have hup0 : Function.update S_aux2 1 (2 * n) = S_aux2 := Function.update_eq_self 1 S_aux2
    rw [spatialGroundStateRate_congr N hup1 β, spatialGroundStateRate_congr N hup0 β,
      hs_ratio, hG_aux2] at hsc
    calc spatialGroundStateRate N Sm2 β
        ≤ s * spatialGroundStateRate N Sm1 β := hsc
      _ ≤ s * (s * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hGm1 hs_nn
      _ = s ^ 2 * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ))) := by ring
  -- Step 2: 3-axis Hölder convexity extrapolation (2n, 2n, 2n) → (2n+2, 2n, 2n) → (2n+2, 2n+2, 2n) → (2n+2, 2n+2, 2n+2)
  let den : ℝ := ((2 * n + 2 - m : ℕ) : ℝ)
  have hden_eq : den = (n : ℝ) * (2 - b) + 2 := by
    dsimp only [den, b]
    have hle : m ≤ 2 * n + 2 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    field_simp [ne_of_gt hn_pos]
    ring
  have hden_pos : 0 < den := by linarith [mul_pos hn_pos h2mb_pos]
  let θ₁ : ℝ := 2 / den
  let θ₂ : ℝ := ((2 * n - m : ℕ) : ℝ) / den
  have h2nm_eq : ((2 * n - m : ℕ) : ℝ) = (n : ℝ) * (2 - b) := by
    dsimp only [b]
    rw [Nat.cast_sub (le_of_lt hm2n)]
    push_cast
    field_simp [ne_of_gt hn_pos]
  have hθ₁_nn : 0 ≤ θ₁ := div_nonneg (by norm_num) (le_of_lt hden_pos)
  have hθ₂_pos : 0 < θ₂ := div_pos (by rw [h2nm_eq]; exact mul_pos hn_pos h2mb_pos) hden_pos
  have hθ_sum : θ₁ + θ₂ = 1 := by
    dsimp only [θ₁, θ₂]
    rw [← add_div, h2nm_eq, hden_eq]
    have : 2 + (n : ℝ) * (2 - b) = (n : ℝ) * (2 - b) + 2 := by ring
    rw [this, div_self (ne_of_gt (by linarith))]
  have hconv_axis : θ₁ * (m : ℝ) + θ₂ * ((2 * (n + 1) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
    dsimp only [θ₁, θ₂]
    rw [h2nm_eq, hden_eq]
    have hm_eq : (m : ℝ) = b * (n : ℝ) := by
      dsimp only [b]; field_simp [ne_of_gt hn_pos]
    rw [hm_eq]
    push_cast
    field_simp [ne_of_gt (by linarith : 0 < (n : ℝ) * (2 - b) + 2)]
    ring
  -- Helper converting `G_mid ≤ θ₁ * G_m + θ₂ * G_hi` into `G_hi ≥ (s + r) * G_mid - (2 / (n*(2-b))) * G_m`
  have hextrap_alg : ∀ {G_mid G_m G_hi : ℝ},
      G_mid ≤ θ₁ * G_m + θ₂ * G_hi →
      (s + r) * G_mid - (2 / ((n : ℝ) * (2 - b))) * G_m ≤ G_hi := by
    intro G_mid G_m G_hi hineq
    have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hden_pos)
    dsimp only [θ₁, θ₂] at hmul
    have hcancel : den * (2 / den * G_m + ((2 * n - m : ℕ) : ℝ) / den * G_hi) =
        2 * G_m + ((n : ℝ) * (2 - b)) * G_hi := by
      rw [h2nm_eq]
      field_simp [ne_of_gt hden_pos]
    rw [hcancel, hden_eq] at hmul
    have hnb_pos : 0 < (n : ℝ) * (2 - b) := mul_pos hn_pos h2mb_pos
    have hsr_id : ((n : ℝ) * (2 - b) + 2) / ((n : ℝ) * (2 - b)) = s + r := by
      dsimp only [s, r]
      push_cast
      field_simp [ne_of_gt hn_pos, ne_of_gt h2mb_pos]
      ring
    have hdiv := (div_le_iff₀ hnb_pos).mpr
      (by linarith : ((n : ℝ) * (2 - b) + 2) * G_mid - 2 * G_m ≤ G_hi * ((n : ℝ) * (2 - b)))
    calc (s + r) * G_mid - (2 / ((n : ℝ) * (2 - b))) * G_m
        = (((n : ℝ) * (2 - b) + 2) * G_mid - 2 * G_m) / ((n : ℝ) * (2 - b)) := by
            rw [← hsr_id]; field_simp [ne_of_gt hnb_pos]
      _ ≤ G_hi := hdiv
  let S1 : Fin 3 → ℕ := ![2 * (n + 1), 2 * n, 2 * n]
  let S2 : Fin 3 → ℕ := ![2 * (n + 1), 2 * (n + 1), 2 * n]
  have : ∀ j, NeZero (S1 j) := fun j => by fin_cases j <;> dsimp [S1] <;> infer_instance
  have : ∀ j, NeZero (S2 j) := fun j => by fin_cases j <;> dsimp [S2] <;> infer_instance
  -- Axis 0: S0 → S1
  have hG1 : s * g - e₁ ≤ spatialGroundStateRate N S1 β := by
    have hcv := spatialGroundStateRate_update_convex_le N S0 0 m (2 * n) (2 * (n + 1))
      hθ₁_nn (le_of_lt hθ₂_pos) hθ_sum hconv_axis hβ
    have hu_b : Function.update S0 0 (2 * n) = S0 := Function.update_eq_self 0 S0
    have hu_a : Function.update S0 0 m = Sm0 := by funext j; fin_cases j <;> rfl
    have hu_c : Function.update S0 0 (2 * (n + 1)) = S1 := by funext j; fin_cases j <;> rfl
    have hcv' : g ≤ θ₁ * spatialGroundStateRate N Sm0 β + θ₂ * spatialGroundStateRate N S1 β := by
      dsimp only [g]; rwa [spatialGroundStateRate_congr N hu_b β, spatialGroundStateRate_congr N hu_a β, spatialGroundStateRate_congr N hu_c β] at hcv
    have hex := hextrap_alg hcv'
    have hnb_pos : 0 < (n : ℝ) * (2 - b) := mul_pos hn_pos h2mb_pos
    have hid : (s + r) * g - (2 / ((n : ℝ) * (2 - b))) * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ))) =
        s * g - e₁ := by
      dsimp only [s, r, e₁, h]
      push_cast
      field_simp [ne_of_gt hn_pos, ne_of_gt h2mb_pos]
      ring
    calc s * g - e₁
        = (s + r) * g - (2 / ((n : ℝ) * (2 - b))) * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ))) :=
            hid.symm
      _ ≤ (s + r) * g - (2 / ((n : ℝ) * (2 - b))) * spatialGroundStateRate N Sm0 β := by
            have hc_nn : 0 ≤ 2 / ((n : ℝ) * (2 - b)) := div_nonneg (by norm_num) (le_of_lt hnb_pos)
            linarith [mul_le_mul_of_nonneg_left hGm0 hc_nn]
      _ ≤ spatialGroundStateRate N S1 β := hex
  -- Axis 1: S1 → S2
  have hG2 : s ^ 2 * g - e₂ ≤ spatialGroundStateRate N S2 β := by
    have hcv := spatialGroundStateRate_update_convex_le N S1 1 m (2 * n) (2 * (n + 1))
      hθ₁_nn (le_of_lt hθ₂_pos) hθ_sum hconv_axis hβ
    have hu_b : Function.update S1 1 (2 * n) = S1 := by funext j; fin_cases j <;> rfl
    have hu_a : Function.update S1 1 m = Sm1 := by funext j; fin_cases j <;> rfl
    have hu_c : Function.update S1 1 (2 * (n + 1)) = S2 := by funext j; fin_cases j <;> rfl
    have hcv' : spatialGroundStateRate N S1 β ≤
        θ₁ * spatialGroundStateRate N Sm1 β + θ₂ * spatialGroundStateRate N S2 β := by
      rwa [spatialGroundStateRate_congr N hu_b β, spatialGroundStateRate_congr N hu_a β, spatialGroundStateRate_congr N hu_c β] at hcv
    have hex := hextrap_alg hcv'
    have hnb_pos : 0 < (n : ℝ) * (2 - b) := mul_pos hn_pos h2mb_pos
    have hsr_nn : 0 ≤ s + r := by dsimp only [s, r]; positivity
    have hid : (s + r) * (s * g - e₁) -
        (2 / ((n : ℝ) * (2 - b))) * (s * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ)))) =
        s ^ 2 * g - e₂ := by
      dsimp only [s, r, e₂, h]
      push_cast
      field_simp [ne_of_gt hn_pos, ne_of_gt h2mb_pos]
      ring
    calc s ^ 2 * g - e₂
        = (s + r) * (s * g - e₁) -
            (2 / ((n : ℝ) * (2 - b))) * (s * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ)))) := hid.symm
      _ ≤ (s + r) * spatialGroundStateRate N S1 β -
            (2 / ((n : ℝ) * (2 - b))) * spatialGroundStateRate N Sm1 β := by
            have hc_nn : 0 ≤ 2 / ((n : ℝ) * (2 - b)) := div_nonneg (by norm_num) (le_of_lt hnb_pos)
            linarith [mul_le_mul_of_nonneg_left hG1 hsr_nn,
              mul_le_mul_of_nonneg_left hGm1 hc_nn]
      _ ≤ spatialGroundStateRate N S2 β := hex
  -- Axis 2: S2 → S3
  have hG3 : s ^ 3 * g - E ≤ spatialGroundStateRate N S3 β := by
    have hcv := spatialGroundStateRate_update_convex_le N S2 2 m (2 * n) (2 * (n + 1))
      hθ₁_nn (le_of_lt hθ₂_pos) hθ_sum hconv_axis hβ
    have hu_b : Function.update S2 2 (2 * n) = S2 := by funext j; fin_cases j <;> rfl
    have hu_a : Function.update S2 2 m = Sm2 := by funext j; fin_cases j <;> rfl
    have hu_c : Function.update S2 2 (2 * (n + 1)) = S3 := by funext j; fin_cases j <;> rfl
    have hcv' : spatialGroundStateRate N S2 β ≤
        θ₁ * spatialGroundStateRate N Sm2 β + θ₂ * spatialGroundStateRate N S3 β := by
      rwa [spatialGroundStateRate_congr N hu_b β, spatialGroundStateRate_congr N hu_a β, spatialGroundStateRate_congr N hu_c β] at hcv
    have hex := hextrap_alg hcv'
    have hnb_pos : 0 < (n : ℝ) * (2 - b) := mul_pos hn_pos h2mb_pos
    have hsr_nn : 0 ≤ s + r := by dsimp only [s, r]; positivity
    have hid : (s + r) * (s ^ 2 * g - e₂) -
        (2 / ((n : ℝ) * (2 - b))) * (s ^ 2 * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ)))) =
        s ^ 3 * g - E := by
      dsimp only [s, r, E, h]
      push_cast
      field_simp [ne_of_gt hn_pos, ne_of_gt h2mb_pos]
      ring
    calc s ^ 3 * g - E
        = (s + r) * (s ^ 2 * g - e₂) -
            (2 / ((n : ℝ) * (2 - b))) * (s ^ 2 * ((b / 2) * g + Xn ^ b / (2 * (n : ℝ)))) := hid.symm
      _ ≤ (s + r) * spatialGroundStateRate N S2 β -
            (2 / ((n : ℝ) * (2 - b))) * spatialGroundStateRate N Sm2 β := by
            have hc_nn : 0 ≤ 2 / ((n : ℝ) * (2 - b)) := div_nonneg (by norm_num) (le_of_lt hnb_pos)
            linarith [mul_le_mul_of_nonneg_left hG2 hsr_nn,
              mul_le_mul_of_nonneg_left hGm2 hc_nn]
      _ ≤ spatialGroundStateRate N S3 β := hex
  -- Step 3: Upper-bound log Z(n + 1; 2n+2, 2n+2, 2n+2) ≤ s^3 * log Z(n + 1; 2n, 2n, 2n)
  have hlog_Zn1 :
      Real.log (partitionFunction N (Fin.cons (n + 1) S3) β) ≤
        s ^ 3 * Real.log (partitionFunction N (Fin.cons (n + 1) S0) β) := by
    let L_0 : Fin 4 → ℕ := Fin.cons (n + 1) S0
    let L_1 : Fin 4 → ℕ := Fin.cons (n + 1) S1
    let L_2 : Fin 4 → ℕ := Fin.cons (n + 1) S2
    let L_3 : Fin 4 → ℕ := Fin.cons (n + 1) S3
    have hstep1 : Real.log (partitionFunction N L_1 β) ≤ s * Real.log (partitionFunction N L_0 β) := by
      have hle := log_partitionFunction_update_le_mul N L_0 1
        (a := 2 * n) (c := 2 * (n + 1)) (by omega) hβ
      rw [hs_ratio] at hle
      have h1 : Function.update L_0 1 (2 * (n + 1)) = L_1 := by funext i; fin_cases i <;> rfl
      have h0 : Function.update L_0 1 (2 * n) = L_0 := by funext i; fin_cases i <;> rfl
      rwa [partitionFunction_congr h1 β, partitionFunction_congr h0 β] at hle
    have hstep2 : Real.log (partitionFunction N L_2 β) ≤ s * Real.log (partitionFunction N L_1 β) := by
      have hle := log_partitionFunction_update_le_mul N L_1 2
        (a := 2 * n) (c := 2 * (n + 1)) (by omega) hβ
      rw [hs_ratio] at hle
      have h1 : Function.update L_1 2 (2 * (n + 1)) = L_2 := by funext i; fin_cases i <;> rfl
      have h0 : Function.update L_1 2 (2 * n) = L_1 := by funext i; fin_cases i <;> rfl
      rwa [partitionFunction_congr h1 β, partitionFunction_congr h0 β] at hle
    have hstep3 : Real.log (partitionFunction N L_3 β) ≤ s * Real.log (partitionFunction N L_2 β) := by
      have hle := log_partitionFunction_update_le_mul N L_2 3
        (a := 2 * n) (c := 2 * (n + 1)) (by omega) hβ
      rw [hs_ratio] at hle
      have h1 : Function.update L_2 3 (2 * (n + 1)) = L_3 := by funext i; fin_cases i <;> rfl
      have h0 : Function.update L_2 3 (2 * n) = L_2 := by funext i; fin_cases i <;> rfl
      rwa [partitionFunction_congr h1 β, partitionFunction_congr h0 β] at hle
    calc Real.log (partitionFunction N L_3 β)
        ≤ s * Real.log (partitionFunction N L_2 β) := hstep3
      _ ≤ s * (s * Real.log (partitionFunction N L_1 β)) :=
          mul_le_mul_of_nonneg_left hstep2 hs_nn
      _ ≤ s * (s * (s * Real.log (partitionFunction N L_0 β))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep1 hs_nn) hs_nn
      _ = s ^ 3 * Real.log (partitionFunction N L_0 β) := by ring
  -- Also log Z(n + 1; 2n, 2n, 2n) ≤ (n + 1) * g + log (1 + Xn ^ s)
  have hXn1_sp := spatialExcitation_rpow_le N S0 (n := n) (m := n + 1) (by omega) hβ
  rcases hXn1_sp with ⟨_, hX_n1_S0_nn, hX_n1_S0_le⟩
  have hlog_Zn1_S0 :
      Real.log (partitionFunction N (Fin.cons (n + 1) S0) β) ≤
        ((n + 1 : ℕ) : ℝ) * g + Real.log (1 + Xn ^ s) := by
    let Y := partitionFunction N (Fin.cons (n + 1) S0) β *
      Real.exp (- ((n + 1 : ℕ) : ℝ) * g) - 1
    have hZ_eq : partitionFunction N (Fin.cons (n + 1) S0) β =
        Real.exp (((n + 1 : ℕ) : ℝ) * g) * (1 + Y) := by
      dsimp only [Y]
      have h1 : Real.exp (((n + 1 : ℕ) : ℝ) * g) * Real.exp (- ((n + 1 : ℕ) : ℝ) * g) = 1 := by
        rw [← Real.exp_add]
        have : ((n + 1 : ℕ) : ℝ) * g + -((n + 1 : ℕ) : ℝ) * g = 0 := by ring
        rw [this, Real.exp_zero]
      calc partitionFunction N (Fin.cons (n + 1) S0) β
          = partitionFunction N (Fin.cons (n + 1) S0) β *
              (Real.exp (((n + 1 : ℕ) : ℝ) * g) * Real.exp (- ((n + 1 : ℕ) : ℝ) * g)) := by
                rw [h1, mul_one]
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * g) * (1 + Y) := by dsimp only [Y]; ring
    rw [hZ_eq, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by linarith), Real.log_exp]
    have hY_nn : 0 ≤ Y := hX_n1_S0_nn
    have hY_le' : Y ≤ Xn ^ s := hX_n1_S0_le
    have hY_le : 1 + Y ≤ 1 + Xn ^ s := by linarith
    linarith [Real.log_le_log (by linarith) hY_le]
  have h1Xn1 : 1 + Xn1 ≤ (1 + Xn ^ s) ^ (s ^ 3) * Real.exp (((n + 1 : ℕ) : ℝ) * E) := by
    have hlog_1Xn1 :
        Real.log (1 + Xn1) ≤
          s ^ 3 * Real.log (1 + Xn ^ s) + ((n + 1 : ℕ) : ℝ) * E := by
      have hXn1_nn : 0 ≤ Xn1 := by
        have hsp3 := spatialExcitation_rpow_le N S3 (n := n + 1) (m := n + 1) le_rfl hβ
        exact hsp3.1
      have h1 : 1 + Xn1 = partitionFunction N (Fin.cons (n + 1) S3) β *
          Real.exp (- ((n + 1 : ℕ) : ℝ) * spatialGroundStateRate N S3 β) := by
        dsimp only [Xn1, excitationScaleSum, S3]; ring
      rw [h1, Real.log_mul (ne_of_gt (partitionFunction_pos N (Fin.cons (n + 1) S3) β))
        (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs_nn 3
      have hn1_nn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      calc Real.log (partitionFunction N (Fin.cons (n + 1) S3) β) +
            (- ((n + 1 : ℕ) : ℝ) * spatialGroundStateRate N S3 β)
          ≤ s ^ 3 * (((n + 1 : ℕ) : ℝ) * g + Real.log (1 + Xn ^ s)) -
              ((n + 1 : ℕ) : ℝ) * (s ^ 3 * g - E) := by
            linarith [le_trans hlog_Zn1 (mul_le_mul_of_nonneg_left hlog_Zn1_S0 hs3_nn),
              mul_le_mul_of_nonneg_left hG3 hn1_nn]
        _ = s ^ 3 * Real.log (1 + Xn ^ s) + ((n + 1 : ℕ) : ℝ) * E := by ring
    have h1Xns_pos : 0 < 1 + Xn ^ s := by
      have : 0 ≤ Xn ^ s := Real.rpow_nonneg hXn_nn s
      linarith
    have h1Xn1_pos : 0 < 1 + Xn1 := by
      have hsp3 := (spatialExcitation_rpow_le N S3 (n := n + 1) (m := n + 1) le_rfl hβ).1
      change 0 ≤ Xn1 at hsp3
      linarith
    calc 1 + Xn1
        = Real.exp (Real.log (1 + Xn1)) := (Real.exp_log h1Xn1_pos).symm
      _ ≤ Real.exp (s ^ 3 * Real.log (1 + Xn ^ s) + ((n + 1 : ℕ) : ℝ) * E) :=
          Real.exp_le_exp.mpr hlog_1Xn1
      _ = (1 + Xn ^ s) ^ (s ^ 3) * Real.exp (((n + 1 : ℕ) : ℝ) * E) := by
          rw [Real.exp_add, Real.rpow_def_of_pos h1Xns_pos, mul_comm (s ^ 3)]
  exact ⟨hG3, h1Xn1⟩

/-- **Step 4 of Theorem F (Analytic Single-Step Multiplicative Factor)**:
given `1 + X_{n+1} ≤ (1 + X_n ^ s) ^ (s ^ 3) * exp ((n + 1) * E)` at `n ≥ 14`, `n + 2 ≤ m < 2 * n`,
if `0 ≤ X_n ≤ X_cap` and rational upper bounds `u_bs, u_s ≥ 0` satisfy
`X_cap ^ (m - n - 1) ≤ u_bs ^ n` and `X_cap ^ (n + 1) ≤ u_s ^ n`, then
`X_{n+1} ≤ X_n ^ s * exp (c_n / n)` where
`c_n = n * (3 * ln1pUb3 (1 / n) + K_E * u_s + ln1pUb3 (((s^3 - 1) / 2) * u_s + K_E / s^3))`. -/
theorem excitationScaleSum_step_factor_le
    (N n m : ℕ) [NeZero n] (hn : 14 ≤ n) (hnm : n + 2 ≤ m) (hm2n : m < 2 * n)
    {β X_cap u_bs u_s c_all : ℝ} (hβ : 0 ≤ β)
    (_hXcap_nn : 0 ≤ X_cap) (hubs_nn : 0 ≤ u_bs) (hus_nn : 0 ≤ u_s)
    (hXn_le : excitationScaleSum N n β ≤ X_cap)
    (hubs_pow : X_cap ^ (m - n - 1) ≤ u_bs ^ n)
    (hus_pow : X_cap ^ (n + 1) ≤ u_s ^ n)
    (hc_bound :
      let b : ℝ := (m : ℝ) / (n : ℝ)
      let s : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
      let A : ℝ := s ^ 3
      let r : ℝ := b / ((n : ℝ) * (2 - b))
      let hu : ℝ := u_bs / (2 - b)
      let ke₁ : ℝ := hu / (n : ℝ) ^ 2
      let ke₂ : ℝ := (s + r) * ke₁ + s * hu / (n : ℝ) ^ 2
      let kE_div : ℝ := (s + r) * ke₂ + s ^ 2 * hu / (n : ℝ) ^ 2
      let K_E : ℝ := ((n + 1 : ℕ) : ℝ) * kE_div
      (n : ℝ) * (3 * ln1pUb3 (1 / (n : ℝ)) + K_E * u_s +
        ln1pUb3 (((A - 1) / 2) * u_s + K_E / A)) ≤ c_all) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp (c_all / (n : ℝ)) := by
  have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have hstep := (excitationScaleSum_succ_one_add_le N n m (by omega) hnm hm2n hβ).2
  let Xn := excitationScaleSum N n β
  let Xn1 := excitationScaleSum N (n + 1) β
  let b : ℝ := (m : ℝ) / (n : ℝ)
  let s : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
  let A : ℝ := s ^ 3
  let r : ℝ := b / ((n : ℝ) * (2 - b))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2mb_pos : 0 < 2 - b := by
    dsimp only [b]; rw [sub_pos, div_lt_iff₀ hn_pos]; exact_mod_cast hm2n
  have hXn_nn : 0 ≤ Xn := by
    have hsp := spatialExcitation_rpow_le N (fun _ => 2 * n) (n := n) (m := n) le_rfl hβ
    exact hsp.1
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  by_cases hXn0 : Xn = 0
  · -- When Xn = 0, Xn^b = 0 and Xn^s = 0, so 1 + Xn1 ≤ 1 and Xn1 = 0.
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : 0 < b := div_pos hm_pos_r hn_pos
    have hXb0 : Xn ^ b = 0 := by rw [hXn0, Real.zero_rpow (ne_of_gt hb_pos)]
    have hXs0 : Xn ^ s = 0 := by rw [hXn0, Real.zero_rpow (ne_of_gt hs_pos)]
    change 1 + Xn1 ≤ (1 + Xn ^ s) ^ (s ^ 3) *
      Real.exp (((n + 1 : ℕ) : ℝ) *
        (let h := Xn ^ b / (2 - b)
         let e₁ := h / (n : ℝ) ^ 2
         let e₂ := (s + r) * e₁ + s * h / (n : ℝ) ^ 2
         (s + r) * e₂ + s ^ 2 * h / (n : ℝ) ^ 2)) at hstep
    rw [hXb0, hXs0] at hstep
    simp only [zero_div, mul_zero, add_zero, Real.exp_zero, mul_one] at hstep
    have h1r : (1 : ℝ) ^ (s ^ 3) = 1 := Real.one_rpow _
    rw [h1r] at hstep
    change Xn1 ≤ Xn ^ s * Real.exp (c_all / (n : ℝ))
    rw [hXn0, Real.zero_rpow (ne_of_gt hs_pos), zero_mul]
    linarith
  · have hXn_pos : 0 < Xn := lt_of_le_of_ne hXn_nn (Ne.symm hXn0)
    -- Bound Xn ^ (b - s) ≤ u_bs and Xn ^ s ≤ u_s
    have hbs_eq : b - s = ((m - n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      dsimp only [b, s]
      have h1 : n + 1 ≤ m := by omega
      have h2 : 1 ≤ m - n := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub (by omega : n ≤ m)]
      push_cast
      field_simp [ne_of_gt hn_pos]
      ring
    have hXbs_le : Xn ^ (b - s) ≤ u_bs := by
      rw [hbs_eq]
      have hk_pos : 0 < m - n - 1 := by omega
      have hpow_le : Xn ^ (m - n - 1) ≤ u_bs ^ n :=
        le_trans (pow_le_pow_left₀ hXn_nn hXn_le (m - n - 1)) hubs_pow
      have hrp := Real.rpow_le_rpow (pow_nonneg hXn_nn (m - n - 1)) hpow_le
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rw [← Real.rpow_natCast Xn (m - n - 1), ← Real.rpow_mul hXn_nn,
        ← Real.rpow_natCast u_bs n, ← Real.rpow_mul hubs_nn] at hrp
      convert hrp using 1
      · congr 1; ring
      · have : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [ne_of_gt hn_pos]
        rw [this, Real.rpow_one]
    have hXs_le : Xn ^ s ≤ u_s := by
      dsimp only [s]
      have hpow_le : Xn ^ (n + 1) ≤ u_s ^ n :=
        le_trans (pow_le_pow_left₀ hXn_nn hXn_le (n + 1)) hus_pow
      have hrp := Real.rpow_le_rpow (pow_nonneg hXn_nn (n + 1)) hpow_le
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rw [← Real.rpow_natCast Xn (n + 1), ← Real.rpow_mul hXn_nn,
        ← Real.rpow_natCast u_s n, ← Real.rpow_mul hus_nn] at hrp
      convert hrp using 1
      · congr 1; ring
      · have : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [ne_of_gt hn_pos]
        rw [this, Real.rpow_one]
    -- Bound (n + 1) * E ≤ K_E * (Xn ^ s)
    let hu : ℝ := u_bs / (2 - b)
    let ke₁ : ℝ := hu / (n : ℝ) ^ 2
    let ke₂ : ℝ := (s + r) * ke₁ + s * hu / (n : ℝ) ^ 2
    let kE_div : ℝ := (s + r) * ke₂ + s ^ 2 * hu / (n : ℝ) ^ 2
    let K_E : ℝ := ((n + 1 : ℕ) : ℝ) * kE_div
    let u : ℝ := Xn ^ s
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hXn_pos s
    have hXb_split : Xn ^ b = Xn ^ (b - s) * u := by
      dsimp only [u]
      rw [← Real.rpow_add hXn_pos]
      congr 1; ring
    have hB_le : ((n + 1 : ℕ) : ℝ) *
        (let h := Xn ^ b / (2 - b)
         let e₁ := h / (n : ℝ) ^ 2
         let e₂ := (s + r) * e₁ + s * h / (n : ℝ) ^ 2
         (s + r) * e₂ + s ^ 2 * h / (n : ℝ) ^ 2) ≤ K_E * u := by
      rw [hXb_split]
      have hcoef_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) *
          (((s + r) ^ 2 + (s + r) * s + s ^ 2) / ((2 - b) * (n : ℝ) ^ 2)) * u := by
        have hsr : 0 ≤ s + r := by dsimp only [s, r]; positivity
        positivity
      have lhs_id : ((n + 1 : ℕ) : ℝ) *
          (let h := (Xn ^ (b - s) * u) / (2 - b)
           let e₁ := h / (n : ℝ) ^ 2
           let e₂ := (s + r) * e₁ + s * h / (n : ℝ) ^ 2
           (s + r) * e₂ + s ^ 2 * h / (n : ℝ) ^ 2) =
          Xn ^ (b - s) * (((n + 1 : ℕ) : ℝ) *
            (((s + r) ^ 2 + (s + r) * s + s ^ 2) / ((2 - b) * (n : ℝ) ^ 2)) * u) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt h2mb_pos]
      have rhs_id : K_E * u =
          u_bs * (((n + 1 : ℕ) : ℝ) *
            (((s + r) ^ 2 + (s + r) * s + s ^ 2) / ((2 - b) * (n : ℝ) ^ 2)) * u) := by
        dsimp only [K_E, kE_div, ke₂, ke₁, hu]
        field_simp [ne_of_gt hn_pos, ne_of_gt h2mb_pos]
      rw [lhs_id, rhs_id]
      exact mul_le_mul_of_nonneg_right hXbs_le hcoef_nn
    have hKE_nn : 0 ≤ K_E := by
      dsimp only [K_E, kE_div, ke₂, ke₁, hu]
      have hsr : 0 ≤ s + r := by dsimp only [s, r]; positivity
      positivity
    have hA1 : 1 ≤ A := by
      dsimp only [A, s]
      have hs1 : 1 ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [one_le_div hn_pos]; exact_mod_cast Nat.le_succ n
      exact one_le_pow₀ hs1
    have hA2 : A ≤ 2 := by
      dsimp only [A, s]
      have hs_ub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 15 / 14 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        push_cast
        have : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 3
          ≤ (15 / 14 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hs_pos) hs_ub 3
        _ ≤ 2 := by norm_num
    have h1Xn1_ub : 1 + Xn1 ≤ (1 + u) ^ A * Real.exp (K_E * u) := by
      have hrp_pos : 0 ≤ (1 + u) ^ A := Real.rpow_nonneg (by linarith) A
      exact le_trans hstep (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB_le) hrp_pos)
    have hXn1_prod : Xn1 ≤
        A * u * Real.exp (K_E * u) * (1 + ((A - 1) / 2) * u + K_E / A) := by
      have hq := one_add_rpow_le_quadratic hA1 hA2 (le_of_lt hu_pos)
      have he := exp_sub_one_le_mul_exp (K_E * u)
      have hexp_pos : 0 < Real.exp (K_E * u) := Real.exp_pos (K_E * u)
      have hsplit : (1 + u) ^ A * Real.exp (K_E * u) - 1 =
          ((1 + u) ^ A - 1) * Real.exp (K_E * u) + (Real.exp (K_E * u) - 1) := by ring
      have h2 : Xn1 ≤ (A * u + (A * (A - 1) / 2) * u ^ 2) * Real.exp (K_E * u) +
          (K_E * u) * Real.exp (K_E * u) := by
        have hm1 := mul_le_mul_of_nonneg_right (by linarith : (1 + u) ^ A - 1 ≤
          A * u + (A * (A - 1) / 2) * u ^ 2) (le_of_lt hexp_pos)
        linarith
      have halg : (A * u + (A * (A - 1) / 2) * u ^ 2) * Real.exp (K_E * u) +
          (K_E * u) * Real.exp (K_E * u) =
          A * u * Real.exp (K_E * u) * (1 + ((A - 1) / 2) * u + K_E / A) := by
        have hA_ne : A ≠ 0 := ne_of_gt (by linarith : (0 : ℝ) < A)
        field_simp [hA_ne]
      linarith
    -- Convert A * exp(K_E * u) * (1 + ...) ≤ exp(c_all / n) via log_one_add_le_ln1pUb3!
    have hfactor_le :
        A * Real.exp (K_E * u) * (1 + ((A - 1) / 2) * u + K_E / A) ≤
          Real.exp (c_all / (n : ℝ)) := by
      have hs_1n : s = 1 + 1 / (n : ℝ) := by
        dsimp only [s]; push_cast; field_simp [ne_of_gt hn_pos]
      have hA_exp : A ≤ Real.exp (3 * ln1pUb3 (1 / (n : ℝ))) := by
        dsimp only [A]
        rw [hs_1n]
        have h1n_pos : 0 < 1 + 1 / (n : ℝ) := by positivity
        have hlogA : Real.log ((1 + 1 / (n : ℝ)) ^ 3) ≤ 3 * ln1pUb3 (1 / (n : ℝ)) := by
          rw [Real.log_pow]
          push_cast
          have hln := log_one_add_le_ln1pUb3 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
          linarith
        calc (1 + 1 / (n : ℝ)) ^ 3
            = Real.exp (Real.log ((1 + 1 / (n : ℝ)) ^ 3)) :=
              (Real.exp_log (pow_pos h1n_pos 3)).symm
          _ ≤ Real.exp (3 * ln1pUb3 (1 / (n : ℝ))) := Real.exp_le_exp.mpr hlogA
      let δ_u : ℝ := ((A - 1) / 2) * u + K_E / A
      let δ_s : ℝ := ((A - 1) / 2) * u_s + K_E / A
      have hδ_nn : 0 ≤ δ_u := by
        dsimp only [δ_u]
        have : 0 ≤ (A - 1) / 2 := by linarith
        positivity
      have hδ_le : δ_u ≤ δ_s := by
        dsimp only [δ_u, δ_s]
        have : 0 ≤ (A - 1) / 2 := by linarith
        linarith [mul_le_mul_of_nonneg_left hXs_le this]
      have h1δ_exp : 1 + δ_u ≤ Real.exp (ln1pUb3 δ_s) := by
        have hle1 : 1 + δ_u ≤ 1 + δ_s := by linarith
        have hpos1 : 0 < 1 + δ_s := by linarith
        calc 1 + δ_u ≤ 1 + δ_s := hle1
          _ = Real.exp (Real.log (1 + δ_s)) := (Real.exp_log hpos1).symm
          _ ≤ Real.exp (ln1pUb3 δ_s) :=
              Real.exp_le_exp.mpr (log_one_add_le_ln1pUb3 (le_trans hδ_nn hδ_le))
      have hKEu_le : Real.exp (K_E * u) ≤ Real.exp (K_E * u_s) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hXs_le hKE_nn)
      have hprod_le :
          A * Real.exp (K_E * u) * (1 + δ_u) ≤
            Real.exp (3 * ln1pUb3 (1 / (n : ℝ)) + K_E * u_s + ln1pUb3 δ_s) := by
        calc A * Real.exp (K_E * u) * (1 + δ_u)
            ≤ Real.exp (3 * ln1pUb3 (1 / (n : ℝ))) * Real.exp (K_E * u_s) *
                Real.exp (ln1pUb3 δ_s) := by
              have hm12 := mul_le_mul hA_exp hKEu_le (le_of_lt (Real.exp_pos _))
                (le_of_lt (Real.exp_pos _))
              exact mul_le_mul hm12 h1δ_exp (by linarith)
                (le_of_lt (mul_pos (Real.exp_pos _) (Real.exp_pos _)))
          _ = Real.exp (3 * ln1pUb3 (1 / (n : ℝ)) + K_E * u_s + ln1pUb3 δ_s) := by
              rw [← Real.exp_add, ← Real.exp_add]
      have hexp_c :
          3 * ln1pUb3 (1 / (n : ℝ)) + K_E * u_s + ln1pUb3 δ_s ≤ c_all / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        dsimp only at hc_bound
        linarith
      calc A * Real.exp (K_E * u) * (1 + ((A - 1) / 2) * u + K_E / A)
          = A * Real.exp (K_E * u) * (1 + δ_u) := by dsimp only [δ_u]; ring
        _ ≤ Real.exp (3 * ln1pUb3 (1 / (n : ℝ)) + K_E * u_s + ln1pUb3 δ_s) := hprod_le
        _ ≤ Real.exp (c_all / (n : ℝ)) := Real.exp_le_exp.mpr hexp_c
    calc Xn1
        ≤ A * u * Real.exp (K_E * u) * (1 + ((A - 1) / 2) * u + K_E / A) := hXn1_prod
      _ = u * (A * Real.exp (K_E * u) * (1 + ((A - 1) / 2) * u + K_E / A)) := by ring
      _ ≤ u * Real.exp (c_all / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hfactor_le (le_of_lt hu_pos)

/-- Uniform algebraic step bound for **all `n ≥ 42`** at `m = (12 * n) / 7` using a single cube-root
upper bound `u_23` (`X_cap ^ 2 ≤ u_23 ^ 3`). -/
theorem excitationScaleSum_step_factor_ge42
    (N n : ℕ) [NeZero n] (hn : 42 ≤ n)
    {β X_cap u_23 c_all : ℝ} (hβ : 0 ≤ β)
    (hXcap_nn : 0 ≤ X_cap) (hXcap_le1 : X_cap ≤ 1) (hu23_nn : 0 ≤ u_23) (hu23_le1 : u_23 ≤ 1)
    (hXn_le : excitationScaleSum N n β ≤ X_cap)
    (hu23_pow : X_cap ^ 2 ≤ u_23 ^ 3)
    (hc42 :
      let s_max : ℝ := 43 / 42
      let r_max : ℝ := 1 / 7
      let hu_max : ℝ := u_23 * (7 / 2)
      let C_kE : ℝ := ((s_max + r_max) ^ 2 + (s_max + r_max) * s_max + s_max ^ 2) * hu_max
      let n_KE_max : ℝ := s_max * C_kE
      let n_Am1_max : ℝ := 3 + 3 / 42 + 1 / (42 * 42)
      3 + n_KE_max * X_cap + (n_Am1_max / 2) * X_cap + n_KE_max ≤ c_all) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp (c_all / (n : ℝ)) := by
  let m : ℕ := (12 * n) / 7
  have hm_bounds : 12 * n - 6 ≤ 7 * m ∧ 7 * m ≤ 12 * n := by omega
  have hnm : n + 2 ≤ m := by omega
  have hm2n : m < 2 * n := by omega
  -- Verify `X_cap ^ (m - n - 1) ≤ u_23 ^ n` (since `3 * (m - n - 1) ≥ 2 * n` for `n ≥ 42`!)
  have hexp_ge : 2 * n ≤ 3 * (m - n - 1) := by omega
  have hu23_pow_n : X_cap ^ (m - n - 1) ≤ u_23 ^ n := by
    have h1 : (X_cap ^ (m - n - 1)) ^ 3 ≤ (X_cap ^ 2) ^ n := by
      rw [← pow_mul, ← pow_mul, mul_comm (m - n - 1) 3]
      exact pow_le_pow_of_le_one hXcap_nn hXcap_le1 hexp_ge
    have h2 : (X_cap ^ (m - n - 1)) ^ 3 ≤ (u_23 ^ n) ^ 3 := by
      calc (X_cap ^ (m - n - 1)) ^ 3
          ≤ (X_cap ^ 2) ^ n := h1
        _ ≤ (u_23 ^ 3) ^ n := pow_le_pow_left₀ (pow_nonneg hXcap_nn 2) hu23_pow n
        _ = (u_23 ^ n) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
    by_contra hlt
    push Not at hlt
    have h3 : (u_23 ^ n) ^ 3 < (X_cap ^ (m - n - 1)) ^ 3 :=
      pow_lt_pow_left₀ hlt (pow_nonneg hu23_nn n) (by decide)
    linarith
  have hus_pow_n : X_cap ^ (n + 1) ≤ X_cap ^ n :=
    pow_le_pow_of_le_one hXcap_nn hXcap_le1 (Nat.le_succ n)
  apply excitationScaleSum_step_factor_le N n m (by omega) hnm hm2n hβ
    hXcap_nn hu23_nn hXcap_nn hXn_le hu23_pow_n hus_pow_n
  -- Prove the algebraic bound `n * (...) ≤ c_all` for `n ≥ 42`!
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn42 : (42 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let b : ℝ := (m : ℝ) / (n : ℝ)
  let s : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
  let A : ℝ := s ^ 3
  let r : ℝ := b / ((n : ℝ) * (2 - b))
  have hb_ub : b ≤ 12 / 7 := by
    dsimp only [b]
    rw [div_le_iff₀ hn_pos]
    have h7m : (7 : ℝ) * (m : ℝ) ≤ 12 * (n : ℝ) := by exact_mod_cast hm_bounds.2
    linarith
  have h2mb_lb : 2 / 7 ≤ 2 - b := by linarith
  have h2mb_pos : 0 < 2 - b := by linarith
  have hs_ub : s ≤ 43 / 42 := by
    dsimp only [s]; rw [div_le_iff₀ hn_pos]; push_cast; linarith
  have hs_ge1 : 1 ≤ s := by
    dsimp only [s]; rw [one_le_div hn_pos]; exact_mod_cast Nat.le_succ n
  have hr_ub : r ≤ 1 / 7 := by
    dsimp only [r]
    rw [div_le_iff₀ (mul_pos hn_pos h2mb_pos)]
    have h1 : (n : ℝ) * (2 - b) ≥ 42 * (2 / 7) :=
      mul_le_mul hn42 h2mb_lb (by norm_num) (le_of_lt hn_pos)
    linarith
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  let hu : ℝ := u_23 / (2 - b)
  have hhu_ub : hu ≤ u_23 * (7 / 2) := by
    dsimp only [hu]
    rw [div_le_iff₀ h2mb_pos]
    have : u_23 ≤ u_23 * (7 / 2) * (2 / 7) := by linarith
    exact le_trans this (mul_le_mul_of_nonneg_left h2mb_lb (by positivity))
  let ke₁ : ℝ := hu / (n : ℝ) ^ 2
  let ke₂ : ℝ := (s + r) * ke₁ + s * hu / (n : ℝ) ^ 2
  let kE_div : ℝ := (s + r) * ke₂ + s ^ 2 * hu / (n : ℝ) ^ 2
  let K_E : ℝ := ((n + 1 : ℕ) : ℝ) * kE_div
  let s_max : ℝ := 43 / 42
  let r_max : ℝ := 1 / 7
  let hu_max : ℝ := u_23 * (7 / 2)
  let C_kE : ℝ := ((s_max + r_max) ^ 2 + (s_max + r_max) * s_max + s_max ^ 2) * hu_max
  let n_KE_max : ℝ := s_max * C_kE
  have hnKE_le : (n : ℝ) * K_E ≤ n_KE_max := by
    have hpoly_le : ((s + r) ^ 2 + (s + r) * s + s ^ 2) * hu ≤ C_kE := by
      dsimp only [C_kE]
      have hsr_le : s + r ≤ s_max + r_max := add_le_add hs_ub hr_ub
      have hsr_nn : 0 ≤ s + r := by positivity
      have h1 : (s + r) ^ 2 ≤ (s_max + r_max) ^ 2 := pow_le_pow_left₀ hsr_nn hsr_le 2
      have h2 : (s + r) * s ≤ (s_max + r_max) * s_max :=
        mul_le_mul hsr_le hs_ub (by linarith) (by dsimp [s_max, r_max]; norm_num)
      have h3 : s ^ 2 ≤ s_max ^ 2 := pow_le_pow_left₀ (by linarith) hs_ub 2
      exact mul_le_mul (by linarith) hhu_ub (by dsimp [hu]; positivity)
        (by dsimp [s_max, r_max]; norm_num)
    have hid : (n : ℝ) * K_E = s * (((s + r) ^ 2 + (s + r) * s + s ^ 2) * hu) := by
      dsimp only [K_E, kE_div, ke₂, ke₁, s]
      field_simp [ne_of_gt hn_pos]
    rw [hid]
    exact mul_le_mul hs_ub hpoly_le (by dsimp [hu]; positivity) (by dsimp [s_max]; norm_num)
  have hln_le_id : ∀ {x : ℝ}, 0 ≤ x → x ≤ 3 / 2 → ln1pUb3 x ≤ x := by
    intro x hx0 hx32
    unfold ln1pUb3
    have : x ^ 2 * (3 - 2 * x) ≥ 0 := mul_nonneg (sq_nonneg x) (by linarith)
    nlinarith
  have h1n_ub : (n : ℝ) * (3 * ln1pUb3 (1 / (n : ℝ))) ≤ 3 := by
    have h1 := hln_le_id (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      (by rw [div_le_iff₀ hn_pos]; linarith)
    have h2 : (n : ℝ) * (3 * (1 / (n : ℝ))) = 3 := by field_simp [ne_of_gt hn_pos]
    nlinarith
  let n_Am1_max : ℝ := 3 + 3 / 42 + 1 / (42 * 42)
  have hnAm1_le : (n : ℝ) * (A - 1) ≤ n_Am1_max := by
    have hs_1n : s = 1 + 1 / (n : ℝ) := by
      dsimp only [s]; push_cast; field_simp [ne_of_gt hn_pos]
    have hid : (n : ℝ) * (A - 1) = 3 + 3 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
      dsimp only [A]; rw [hs_1n]; field_simp [ne_of_gt hn_pos]; ring
    rw [hid]
    have hinv1 : 3 / (n : ℝ) ≤ 3 / 42 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn42
    have hinv2 : 1 / (n : ℝ) ^ 2 ≤ 1 / (42 * 42) := by
      rw [sq]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul hn42 hn42 (by norm_num) (le_of_lt hn_pos))
    dsimp only [n_Am1_max]
    linarith
  let δ : ℝ := ((A - 1) / 2) * X_cap + K_E / A
  have hA_ge1 : 1 ≤ A := one_le_pow₀ hs_ge1
  have hKE0 : 0 ≤ K_E := by dsimp only [K_E, kE_div, ke₂, ke₁, hu]; positivity
  have hnδ_le : (n : ℝ) * δ ≤ (n_Am1_max / 2) * X_cap + n_KE_max := by
    have hKE_divA : K_E / A ≤ K_E := div_le_self hKE0 hA_ge1
    have h1 : (n : ℝ) * (((A - 1) / 2) * X_cap) ≤ (n_Am1_max / 2) * X_cap := by
      have hdiv2 : ((n : ℝ) * (A - 1)) / 2 ≤ n_Am1_max / 2 :=
        div_le_div_of_nonneg_right hnAm1_le (by norm_num)
      have : (n : ℝ) * (((A - 1) / 2) * X_cap) = (((n : ℝ) * (A - 1)) / 2) * X_cap := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hdiv2 hXcap_nn
    have h2 : (n : ℝ) * (K_E / A) ≤ n_KE_max :=
      le_trans (mul_le_mul_of_nonneg_left hKE_divA (le_of_lt hn_pos)) hnKE_le
    dsimp only [δ]
    linarith
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ]
    have hAm1 : 0 ≤ (A - 1) / 2 := by linarith
    positivity
  have hδ_le_32 : δ ≤ 3 / 2 := by
    have h1 : (42 : ℝ) * δ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hn42 hδ_nn
    have hnKE_eq : n_KE_max = (91117 / 7056 : ℝ) * u_23 := by
      dsimp only [n_KE_max, C_kE, hu_max, s_max, r_max]
      norm_num
      ring
    have hnKE_num : n_KE_max ≤ 15 := by
      rw [hnKE_eq]
      linarith
    have hnAm1_eq : n_Am1_max / 2 = (5419 / 3528 : ℝ) := by
      dsimp only [n_Am1_max]
      norm_num
    have hnAm1_num : (n_Am1_max / 2) * X_cap ≤ 2 := by
      rw [hnAm1_eq]
      linarith
    linarith
  have hn_lnδ : (n : ℝ) * ln1pUb3 δ ≤ (n_Am1_max / 2) * X_cap + n_KE_max :=
    le_trans (mul_le_mul_of_nonneg_left (hln_le_id hδ_nn hδ_le_32) (le_of_lt hn_pos)) hnδ_le
  have hnKEX : (n : ℝ) * (K_E * X_cap) ≤ n_KE_max * X_cap := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnKE_le hXcap_nn
  have hhc42 : 3 + n_KE_max * X_cap + (n_Am1_max / 2) * X_cap + n_KE_max ≤ c_all := hc42
  calc (n : ℝ) * (3 * ln1pUb3 (1 / (n : ℝ)) + K_E * X_cap + ln1pUb3 δ)
      = (n : ℝ) * (3 * ln1pUb3 (1 / (n : ℝ))) + (n : ℝ) * (K_E * X_cap) + (n : ℝ) * ln1pUb3 δ := by
          ring
    _ ≤ 3 + n_KE_max * X_cap + ((n_Am1_max / 2) * X_cap + n_KE_max) :=
          add_le_add (add_le_add h1n_ub hnKEX) hn_lnδ
    _ = 3 + n_KE_max * X_cap + (n_Am1_max / 2) * X_cap + n_KE_max := by ring
    _ ≤ c_all := hhc42

/-! ## Section 4: Master Telescoping Induction & Certified Rational Tables (`a₂ ≤ 0.015` and `≤ 0.01`) -/

/-- Master telescoping induction of **Theorem F**:
given `X_{n₀} ≤ exp (- y₀)` (`0 ≤ c_all ≤ y₀`), `exp (- y₀) ≤ X_cap`, and the single-step bound
`X_n ≤ X_cap → X_{n+1} ≤ X_n ^ ((n + 1) / n) * exp (c_all / n)` for all `n ≥ n₀`,
every `n ≥ n₀` (`β ≥ 0`) satisfies
`X_n ≤ exp (- (y₀ - c_all) * (n / n₀) - c_all) ≤ exp (- (y₀ - c_all) * (n / n₀))`. -/
theorem excitationScaleSum_bootstrap_induction
    (N n₀ : ℕ) [NeZero n₀] {β y₀ c_all X_cap : ℝ}
    (hβ : 0 ≤ β) (hc_pos : 0 ≤ c_all) (hgap_pos : 0 ≤ y₀ - c_all)
    (hX0 : excitationScaleSum N n₀ β ≤ Real.exp (- y₀))
    (hXcap : Real.exp (- y₀) ≤ X_cap)
    (hstep : ∀ (n : ℕ) [NeZero n], n₀ ≤ n → excitationScaleSum N n β ≤ X_cap →
      excitationScaleSum N (n + 1) β ≤
        (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
          Real.exp (c_all / (n : ℝ))) :
    ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      excitationScaleSum N n β ≤
        Real.exp (- (y₀ - c_all) * ((n : ℝ) / (n₀ : ℝ)) - c_all) ∧
      excitationScaleSum N n β ≤
        Real.exp (- (y₀ - c_all) * ((n : ℝ) / (n₀ : ℝ))) := by
  have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos n₀)
  have hmain : ∀ k : ℕ,
      have : NeZero (n₀ + k) := ⟨by have := NeZero.pos n₀; omega⟩
      excitationScaleSum N (n₀ + k) β ≤
        Real.exp (- (y₀ - c_all) * (((n₀ + k : ℕ) : ℝ) / (n₀ : ℝ)) - c_all) := by
    intro k
    induction k with
    | zero =>
        simp only [Nat.add_zero]
        have h1 : - (y₀ - c_all) * ((n₀ : ℝ) / (n₀ : ℝ)) - c_all = - y₀ := by
          rw [div_self (ne_of_gt hn0_pos)]; ring
        rw [h1]
        exact hX0
    | succ k ih =>
        let m : ℕ := n₀ + k
        have : NeZero m := ⟨by have := NeZero.pos n₀; omega⟩
        have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
        have : NeZero (2 * m) := ⟨by have := NeZero.pos n₀; omega⟩
        have hm_ge : n₀ ≤ m := Nat.le_add_right n₀ k
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
        have hratio_ge1 : 1 ≤ (m : ℝ) / (n₀ : ℝ) :=
          (one_le_div hn0_pos).mpr (Nat.cast_le.mpr hm_ge)
        have hexp_le_y0 : - (y₀ - c_all) * ((m : ℝ) / (n₀ : ℝ)) - c_all ≤ - y₀ := by
          nlinarith
        have hXm_cap : excitationScaleSum N m β ≤ X_cap :=
          le_trans ih (le_trans (Real.exp_le_exp.mpr hexp_le_y0) hXcap)
        have hst := hstep m hm_ge hXm_cap
        have hXm_nn : 0 ≤ excitationScaleSum N m β := by
          have hsp := spatialExcitation_rpow_le N (fun _ => 2 * m) (n := m) (m := m) le_rfl hβ
          exact hsp.1
        have hs_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
        have hrp_le :
            (excitationScaleSum N m β) ^ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
              (Real.exp (- (y₀ - c_all) * ((m : ℝ) / (n₀ : ℝ)) - c_all)) ^
                (((m + 1 : ℕ) : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow hXm_nn ih (le_of_lt hs_pos)
        have hexp_rpow :
            (Real.exp (- (y₀ - c_all) * ((m : ℝ) / (n₀ : ℝ)) - c_all)) ^
                (((m + 1 : ℕ) : ℝ) / (m : ℝ)) *
              Real.exp (c_all / (m : ℝ)) =
            Real.exp (- (y₀ - c_all) * (((m + 1 : ℕ) : ℝ) / (n₀ : ℝ)) - c_all) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
          congr 1
          push_cast
          field_simp [ne_of_gt hm_pos, ne_of_gt hn0_pos]
          ring
        have hmul := mul_le_mul_of_nonneg_right hrp_le (le_of_lt (Real.exp_pos (c_all / (m : ℝ))))
        rw [hexp_rpow] at hmul
        have hadd_eq : n₀ + (k + 1) = m + 1 := by omega
        simpa [hadd_eq] using le_trans hst hmul
  intro n _ hn_ge
  let k : ℕ := n - n₀
  have hnk : n₀ + k = n := Nat.add_sub_of_le hn_ge
  have h1 : excitationScaleSum N n β ≤
      Real.exp (- (y₀ - c_all) * ((n : ℝ) / (n₀ : ℝ)) - c_all) := by
    have hk := hmain k
    simpa [hnk] using hk
  refine ⟨h1, le_trans h1 (Real.exp_le_exp.mpr (by linarith))⟩

/-- Certified initial excitation bound for **`a₂(n; β) ≤ 3 / 200 = 0.015`** (`β ≥ 0`):
`excitationScaleSum N n β ≤ 15232 / 1000000 ≤ exp (- 41840 / 10000) ≤ 1524 / 100000`. -/
theorem excitationScaleSum_initial_le_015
    (N n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleScalePartitionDefectA2 N n β ≤ 3 / 200) :
    excitationScaleSum N n β ≤ 15232 / 1000000 ∧
    (15232 / 1000000 : ℝ) ≤ Real.exp (- (41840 / 10000 : ℝ)) ∧
    Real.exp (- (41840 / 10000 : ℝ)) ≤ 1524 / 100000 := by
  obtain ⟨hXn_nn, hXn_ub1, hXn_quad⟩ := excitationScaleSum_initial_quadratic_le N n hβ ha
  let t : ℝ := 2 * (3 / 200 : ℝ)
  let u_ub : ℝ := t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12
  have hexp_t : Real.exp (2 * (3 / 200 : ℝ)) - 1 ≤ u_ub := by
    have h := exp_le_poly4 (t := t) (by dsimp [t]; norm_num) (by dsimp [t]; norm_num)
    dsimp only [u_ub, t] at *
    linarith
  have hXn_le1 : excitationScaleSum N n β ≤ 1 := by
    have : u_ub ≤ 1 := by dsimp [u_ub, t]; norm_num
    linarith
  have h2Xn : 2 * excitationScaleSum N n β ≤
      u_ub * (1 + (excitationScaleSum N n β) ^ 2) := by
    have hpos : 0 ≤ 1 + (excitationScaleSum N n β) ^ 2 := by positivity
    exact le_trans hXn_quad (mul_le_mul_of_nonneg_right hexp_t hpos)
  let X0 : ℝ := 15232 / 1000000
  have hXn_le_X0 : excitationScaleSum N n β ≤ X0 := by
    by_contra hgt
    push Not at hgt
    have hfX0 : u_ub * (1 + X0 ^ 2) - 2 * X0 < 0 := by dsimp [u_ub, t, X0]; norm_num
    have hslope : u_ub * (excitationScaleSum N n β + X0) - 2 < 0 := by
      have : u_ub < 1 := by dsimp [u_ub, t]; norm_num
      have : X0 ≤ 1 := by dsimp [X0]; norm_num
      nlinarith
    have hid : u_ub * (1 + (excitationScaleSum N n β) ^ 2) - 2 * excitationScaleSum N n β =
        (u_ub * (1 + X0 ^ 2) - 2 * X0) +
          (excitationScaleSum N n β - X0) * (u_ub * (excitationScaleSum N n β + X0) - 2) := by
      ring
    have hprod_neg :
        (excitationScaleSum N n β - X0) * (u_ub * (excitationScaleSum N n β + X0) - 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hslope
    linarith
  -- Prove `X0 ≤ exp (- y₀)` and `exp (- y₀) ≤ 1524 / 100000` with `y₀ = 41840 / 10000` via `d = y₀ / 10`
  let d : ℝ := 4184 / 10000
  have hexp_y0 : Real.exp (41840 / 10000 : ℝ) = (Real.exp d) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1; dsimp [d]; norm_num
  have hd_ub := exp_le_poly7 (t := d) (by dsimp [d]; norm_num) (by dsimp [d]; norm_num)
  have hd_lb := poly6_le_exp (t := d) (by dsimp [d]; norm_num)
  let P7 : ℝ := 1 + d + d ^ 2 / 2 + d ^ 3 / 6 + d ^ 4 / 24 + d ^ 5 / 120 + d ^ 6 / 720 + d ^ 7 / 2520
  let P6 : ℝ := 1 + d + d ^ 2 / 2 + d ^ 3 / 6 + d ^ 4 / 24 + d ^ 5 / 120 + d ^ 6 / 720
  have hX0_exp : X0 * Real.exp (41840 / 10000 : ℝ) ≤ 1 := by
    rw [hexp_y0]
    have hpow : (Real.exp d) ^ 10 ≤ P7 ^ 10 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos d)) hd_ub 10
    calc X0 * (Real.exp d) ^ 10 ≤ X0 * P7 ^ 10 :=
          mul_le_mul_of_nonneg_left hpow (by dsimp [X0]; norm_num)
      _ ≤ 1 := by dsimp [X0, P7, d]; norm_num
  have hXcap_exp : 1 ≤ (1524 / 100000 : ℝ) * Real.exp (41840 / 10000 : ℝ) := by
    rw [hexp_y0]
    have hpow : P6 ^ 10 ≤ (Real.exp d) ^ 10 :=
      pow_le_pow_left₀ (by dsimp [P6, d]; norm_num) hd_lb 10
    calc (1 : ℝ) ≤ (1524 / 100000 : ℝ) * P6 ^ 10 := by dsimp [P6, d]; norm_num
      _ ≤ (1524 / 100000 : ℝ) * (Real.exp d) ^ 10 :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hmid1 : X0 ≤ Real.exp (- (41840 / 10000 : ℝ)) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hX0_exp
  have hmid2 : Real.exp (- (41840 / 10000 : ℝ)) ≤ 1524 / 100000 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    exact hXcap_exp
  exact ⟨hXn_le_X0, hmid1, hmid2⟩

/-- Certified initial excitation bound for **`a₂(n; β) ≤ 1 / 100 = 0.01`** (`β ≥ 0`):
`excitationScaleSum N n β ≤ 10102 / 1000000 ≤ exp (- 45949 / 10000) ≤ 10104 / 1000000`. -/
theorem excitationScaleSum_initial_le_001
    (N n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleScalePartitionDefectA2 N n β ≤ 1 / 100) :
    excitationScaleSum N n β ≤ 10102 / 1000000 ∧
    (10102 / 1000000 : ℝ) ≤ Real.exp (- (45949 / 10000 : ℝ)) ∧
    Real.exp (- (45949 / 10000 : ℝ)) ≤ 10104 / 1000000 := by
  obtain ⟨hXn_nn, hXn_ub1, hXn_quad⟩ := excitationScaleSum_initial_quadratic_le N n hβ ha
  let t : ℝ := 2 * (1 / 100 : ℝ)
  let u_ub : ℝ := t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12
  have hexp_t : Real.exp (2 * (1 / 100 : ℝ)) - 1 ≤ u_ub := by
    have h := exp_le_poly4 (t := t) (by dsimp [t]; norm_num) (by dsimp [t]; norm_num)
    dsimp only [u_ub, t] at *
    linarith
  have hXn_le1 : excitationScaleSum N n β ≤ 1 := by
    have : u_ub ≤ 1 := by dsimp [u_ub, t]; norm_num
    linarith
  have h2Xn : 2 * excitationScaleSum N n β ≤
      u_ub * (1 + (excitationScaleSum N n β) ^ 2) := by
    have hpos : 0 ≤ 1 + (excitationScaleSum N n β) ^ 2 := by positivity
    exact le_trans hXn_quad (mul_le_mul_of_nonneg_right hexp_t hpos)
  let X0 : ℝ := 10102 / 1000000
  have hXn_le_X0 : excitationScaleSum N n β ≤ X0 := by
    by_contra hgt
    push Not at hgt
    have hfX0 : u_ub * (1 + X0 ^ 2) - 2 * X0 < 0 := by dsimp [u_ub, t, X0]; norm_num
    have hslope : u_ub * (excitationScaleSum N n β + X0) - 2 < 0 := by
      have : u_ub < 1 := by dsimp [u_ub, t]; norm_num
      have : X0 ≤ 1 := by dsimp [X0]; norm_num
      nlinarith
    have hid : u_ub * (1 + (excitationScaleSum N n β) ^ 2) - 2 * excitationScaleSum N n β =
        (u_ub * (1 + X0 ^ 2) - 2 * X0) +
          (excitationScaleSum N n β - X0) * (u_ub * (excitationScaleSum N n β + X0) - 2) := by
      ring
    have hprod_neg :
        (excitationScaleSum N n β - X0) * (u_ub * (excitationScaleSum N n β + X0) - 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hslope
    linarith
  let d : ℝ := 45949 / 100000
  have hexp_y0 : Real.exp (45949 / 10000 : ℝ) = (Real.exp d) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1; dsimp [d]; norm_num
  have hd_ub := exp_le_poly7 (t := d) (by dsimp [d]; norm_num) (by dsimp [d]; norm_num)
  have hd_lb := poly6_le_exp (t := d) (by dsimp [d]; norm_num)
  let P7 : ℝ := 1 + d + d ^ 2 / 2 + d ^ 3 / 6 + d ^ 4 / 24 + d ^ 5 / 120 + d ^ 6 / 720 + d ^ 7 / 2520
  let P6 : ℝ := 1 + d + d ^ 2 / 2 + d ^ 3 / 6 + d ^ 4 / 24 + d ^ 5 / 120 + d ^ 6 / 720
  have hX0_exp : X0 * Real.exp (45949 / 10000 : ℝ) ≤ 1 := by
    rw [hexp_y0]
    have hpow : (Real.exp d) ^ 10 ≤ P7 ^ 10 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos d)) hd_ub 10
    calc X0 * (Real.exp d) ^ 10 ≤ X0 * P7 ^ 10 :=
          mul_le_mul_of_nonneg_left hpow (by dsimp [X0]; norm_num)
      _ ≤ 1 := by dsimp [X0, P7, d]; norm_num
  have hXcap_exp : 1 ≤ (10104 / 1000000 : ℝ) * Real.exp (45949 / 10000 : ℝ) := by
    rw [hexp_y0]
    have hpow : P6 ^ 10 ≤ (Real.exp d) ^ 10 :=
      pow_le_pow_left₀ (by dsimp [P6, d]; norm_num) hd_lb 10
    calc (1 : ℝ) ≤ (10104 / 1000000 : ℝ) * P6 ^ 10 := by dsimp [P6, d]; norm_num
      _ ≤ (10104 / 1000000 : ℝ) * (Real.exp d) ^ 10 :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hmid1 : X0 ≤ Real.exp (- (45949 / 10000 : ℝ)) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hX0_exp
  have hmid2 : Real.exp (- (45949 / 10000 : ℝ)) ≤ 10104 / 1000000 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    exact hXcap_exp
  exact ⟨hXn_le_X0, hmid1, hmid2⟩

private theorem step_factor_015_block0
    (N n : ℕ) [NeZero n] (hlo : 14 ≤ n) (hhi : n ≤ 20) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 1524 / 100000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((3934 / 1000 : ℝ) / (n : ℝ)) := by
  interval_cases n
  · exact excitationScaleSum_step_factor_le N 14 23 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 2289/25000) (u_s := 1131/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 15 25 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 13/160) (u_s := 577/50000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 16 27 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 3659/50000) (u_s := 587/50000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 17 29 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 6673/100000) (u_s := 149/12500) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 18 30 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 1939/25000) (u_s := 151/12500) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 19 32 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 7119/100000) (u_s := 1223/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 20 34 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 6591/100000) (u_s := 1237/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])

private theorem step_factor_015_block1
    (N n : ℕ) [NeZero n] (hlo : 21 ≤ n) (hhi : n ≤ 27) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 1524 / 100000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((3934 / 1000 : ℝ) / (n : ℝ)) := by
  interval_cases n
  · exact excitationScaleSum_step_factor_le N 21 36 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 6147/100000) (u_s := 1249/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 22 37 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 3489/50000) (u_s := 1261/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 23 39 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 1633/25000) (u_s := 1271/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 24 41 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 6147/100000) (u_s := 1281/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 25 43 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 2907/50000) (u_s := 129/10000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 26 44 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 3243/50000) (u_s := 649/50000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 27 46 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 6147/100000) (u_s := 653/50000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])

private theorem step_factor_015_block2
    (N n : ℕ) [NeZero n] (hlo : 28 ≤ n) (hhi : n ≤ 34) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 1524 / 100000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((3934 / 1000 : ℝ) / (n : ℝ)) := by
  interval_cases n
  · exact excitationScaleSum_step_factor_le N 28 48 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 5849/100000) (u_s := 1313/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 29 50 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 349/6250) (u_s := 33/2500) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 30 51 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 6147/100000) (u_s := 663/50000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 31 53 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 5877/100000) (u_s := 333/25000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 32 55 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 2817/50000) (u_s := 669/50000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 33 57 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 1083/20000) (u_s := 1343/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 34 58 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 59/1000) (u_s := 337/25000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])

private theorem step_factor_015_block3
    (N n : ℕ) [NeZero n] (hlo : 35 ≤ n) (hhi : n ≤ 41) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 1524 / 100000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((3934 / 1000 : ℝ) / (n : ℝ)) := by
  interval_cases n
  · exact excitationScaleSum_step_factor_le N 35 60 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 5677/100000) (u_s := 1353/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 36 62 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 5473/100000) (u_s := 1357/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 37 64 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 5287/100000) (u_s := 681/50000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 38 65 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 357/6250) (u_s := 683/50000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 39 67 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 2761/50000) (u_s := 1369/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 40 69 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 5347/100000) (u_s := 1373/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 41 71 (by decide) (by decide) (by decide) hβ
      (X_cap := 1524 / 100000) (u_bs := 2593/50000) (u_s := 1377/100000) (c_all := 3934 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])

private theorem step_factor_certified_015
    (N n : ℕ) [NeZero n] (hn : 14 ≤ n) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 1524 / 100000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((3934 / 1000 : ℝ) / (n : ℝ)) := by
  by_cases hn42 : 42 ≤ n
  · exact excitationScaleSum_step_factor_ge42 N n hn42 hβ
      (u_23 := 6147 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hXn_cap (by norm_num) (by norm_num)
  · by_cases h20 : n ≤ 20
    · exact step_factor_015_block0 N n hn h20 hβ hXn_cap
    · by_cases h27 : n ≤ 27
      · exact step_factor_015_block1 N n (by omega) h27 hβ hXn_cap
      · by_cases h34 : n ≤ 34
        · exact step_factor_015_block2 N n (by omega) h34 hβ hXn_cap
        · exact step_factor_015_block3 N n (by omega) (by omega) hβ hXn_cap

private theorem step_factor_001_block0
    (N n : ℕ) [NeZero n] (hlo : 14 ≤ n) (hhi : n ≤ 20) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 10104 / 1000000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((37005 / 10000 : ℝ) / (n : ℝ)) := by
  interval_cases n
  · exact excitationScaleSum_step_factor_le N 14 24 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 1043/20000) (u_s := 91/12500) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 15 26 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 2337/50000) (u_s := 93/12500) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 16 27 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 283/5000) (u_s := 759/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 17 29 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 1023/20000) (u_s := 193/25000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 18 31 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 2337/50000) (u_s := 783/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 19 33 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 539/12500) (u_s := 397/50000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 20 34 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 2523/50000) (u_s := 201/25000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])

private theorem step_factor_001_block1
    (N n : ℕ) [NeZero n] (hlo : 21 ≤ n) (hhi : n ≤ 27) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 10104 / 1000000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((37005 / 10000 : ℝ) / (n : ℝ)) := by
  interval_cases n
  · exact excitationScaleSum_step_factor_le N 21 36 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 2337/50000) (u_s := 203/25000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 22 38 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 109/2500) (u_s := 41/5000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 23 40 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 4091/100000) (u_s := 207/25000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 24 41 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 2337/50000) (u_s := 167/20000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 25 43 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 1099/25000) (u_s := 841/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 26 45 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 831/20000) (u_s := 847/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 27 47 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 3943/100000) (u_s := 853/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])

private theorem step_factor_001_block2
    (N n : ℕ) [NeZero n] (hlo : 28 ≤ n) (hhi : n ≤ 34) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 10104 / 1000000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((37005 / 10000 : ℝ) / (n : ℝ)) := by
  interval_cases n
  · exact excitationScaleSum_step_factor_le N 28 48 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 177/4000) (u_s := 429/50000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 29 50 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 2103/50000) (u_s := 863/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 30 52 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 4011/100000) (u_s := 867/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 31 54 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 959/25000) (u_s := 109/12500) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 32 56 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 3679/100000) (u_s := 219/25000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 33 57 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 4067/100000) (u_s := 11/1250) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 34 59 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 122/3125) (u_s := 883/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])

private theorem step_factor_001_block3
    (N n : ℕ) [NeZero n] (hlo : 35 ≤ n) (hhi : n ≤ 41) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 10104 / 1000000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((37005 / 10000 : ℝ) / (n : ℝ)) := by
  interval_cases n
  · exact excitationScaleSum_step_factor_le N 35 61 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 939/25000) (u_s := 887/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 36 63 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 3621/100000) (u_s := 89/10000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 37 64 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 3961/100000) (u_s := 893/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 38 66 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 3821/100000) (u_s := 28/3125) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 39 68 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 3693/100000) (u_s := 899/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 40 70 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 143/4000) (u_s := 901/100000) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])
  · exact excitationScaleSum_step_factor_le N 41 71 (by decide) (by decide) (by decide) hβ
      (X_cap := 10104 / 1000000) (u_bs := 1939/50000) (u_s := 113/12500) (c_all := 37005 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hXn_cap (by norm_num) (by norm_num)
      (by norm_num [ln1pUb3])

private theorem step_factor_certified_001
    (N n : ℕ) [NeZero n] (hn : 14 ≤ n) {β : ℝ} (hβ : 0 ≤ β)
    (hXn_cap : excitationScaleSum N n β ≤ 10104 / 1000000) :
    excitationScaleSum N (n + 1) β ≤
      (excitationScaleSum N n β) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp ((37005 / 10000 : ℝ) / (n : ℝ)) := by
  by_cases hn42 : 42 ≤ n
  · exact excitationScaleSum_step_factor_ge42 N n hn42 hβ
      (u_23 := 2337 / 50000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hXn_cap (by norm_num) (by norm_num)
  · by_cases h20 : n ≤ 20
    · exact step_factor_001_block0 N n hn h20 hβ hXn_cap
    · by_cases h27 : n ≤ 27
      · exact step_factor_001_block1 N n (by omega) h27 hβ hXn_cap
      · by_cases h34 : n ≤ 34
        · exact step_factor_001_block2 N n (by omega) h34 hβ hXn_cap
        · exact step_factor_001_block3 N n (by omega) (by omega) hβ hXn_cap

/-- **Theorem F Excitation Decay (`a₂(n₀; β) ≤ 3 / 200 = 0.015`)**:
for every `N : ℕ`, `n₀ ≥ 14`, `β ≥ 0`, and `n ≥ n₀`,
`excitationScaleSum N n β ≤ exp (- (1 / 4) * (n / n₀) - 3934 / 1000) ≤ exp (- (n / (4 * n₀)))`. -/
theorem excitationScaleSum_le_exp_of_defect_le_015
    (N n₀ : ℕ) [NeZero n₀] (hn₀ : 14 ≤ n₀) {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleScalePartitionDefectA2 N n₀ β ≤ 3 / 200)
    (n : ℕ) [NeZero n] (hn : n₀ ≤ n) :
    excitationScaleSum N n β ≤
      Real.exp (- (1 / 4 : ℝ) * ((n : ℝ) / (n₀ : ℝ)) - 3934 / 1000) ∧
    excitationScaleSum N n β ≤
      Real.exp (- ((n : ℝ) / (4 * (n₀ : ℝ)))) := by
  obtain ⟨hX0_le, hmid1, hmid2⟩ := excitationScaleSum_initial_le_015 N n₀ hβ ha
  have hind := excitationScaleSum_bootstrap_induction N n₀
    (y₀ := 41840 / 10000) (c_all := 3934 / 1000) (X_cap := 1524 / 100000)
    hβ (by norm_num) (by norm_num) (le_trans hX0_le hmid1) hmid2
    (fun m _ hm_ge hXm_cap => step_factor_certified_015 N m (le_trans hn₀ hm_ge) hβ hXm_cap)
    n hn
  have hdiff : (41840 / 10000 : ℝ) - 3934 / 1000 = 1 / 4 := by norm_num
  rw [hdiff] at hind
  refine ⟨hind.1, le_trans hind.2 ?_⟩
  apply le_of_eq
  congr 1
  ring

/-- **Theorem F Excitation Decay (`a₂(n₀; β) ≤ 1 / 100 = 0.01`)**:
for every `N : ℕ`, `n₀ ≥ 14`, `β ≥ 0`, and `n ≥ n₀`,
`excitationScaleSum N n β ≤ exp (- (894 / 1000) * (n / n₀) - 37005 / 10000) ≤ exp (- (894 / 1000) * (n / n₀))`. -/
theorem excitationScaleSum_le_exp_of_defect_le_001
    (N n₀ : ℕ) [NeZero n₀] (hn₀ : 14 ≤ n₀) {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleScalePartitionDefectA2 N n₀ β ≤ 1 / 100)
    (n : ℕ) [NeZero n] (hn : n₀ ≤ n) :
    excitationScaleSum N n β ≤
      Real.exp (- (894 / 1000 : ℝ) * ((n : ℝ) / (n₀ : ℝ)) - 37005 / 10000) ∧
    excitationScaleSum N n β ≤
      Real.exp (- (894 / 1000 : ℝ) * ((n : ℝ) / (n₀ : ℝ))) := by
  obtain ⟨hX0_le, hmid1, hmid2⟩ := excitationScaleSum_initial_le_001 N n₀ hβ ha
  have hind := excitationScaleSum_bootstrap_induction N n₀
    (y₀ := 45949 / 10000) (c_all := 37005 / 10000) (X_cap := 10104 / 1000000)
    hβ (by norm_num) (by norm_num) (le_trans hX0_le hmid1) hmid2
    (fun m _ hm_ge hXm_cap => step_factor_certified_001 N m (le_trans hn₀ hm_ge) hβ hXm_cap)
    n hn
  have hratio_nn : 0 ≤ (n : ℝ) / (n₀ : ℝ) := by positivity
  have h1 : - (45949 / 10000 - 37005 / 10000 : ℝ) * ((n : ℝ) / (n₀ : ℝ)) - 37005 / 10000 ≤
      - (894 / 1000 : ℝ) * ((n : ℝ) / (n₀ : ℝ)) - 37005 / 10000 := by
    nlinarith
  have h2 : - (45949 / 10000 - 37005 / 10000 : ℝ) * ((n : ℝ) / (n₀ : ℝ)) ≤
      - (894 / 1000 : ℝ) * ((n : ℝ) / (n₀ : ℝ)) := by
    nlinarith
  exact ⟨le_trans hind.1 (Real.exp_le_exp.mpr h1), le_trans hind.2 (Real.exp_le_exp.mpr h2)⟩

/-! ## Section 5: Spectral Gap, Ground-State Uniqueness, Rayleigh–Ritz, Infinite-Volume `liminf`, and Signed/Twisted Ratio -/

/-- General spectral deduction from `excitationScaleSum N n β ≤ exp (- m_gap * n)` (`m_gap > 0`):
on the spatial torus `S_n = (2n)³`, the top eigenvalue `lam j₀ = exp (G((2n)³)) > 0` of
`spatialPhysicalWilsonTransfer β` is **strictly unique**, every excited eigenvalue `j ≠ j₀`
satisfies `lam j ≤ exp (- m_gap) * lam j₀ < lam j₀`, and every vector `v` orthogonal to `e j₀`
satisfies `RCLike.re ⟪v, spatialPhysicalWilsonTransfer β v⟫_ℂ ≤ exp (- m_gap) * lam j₀ * ‖v‖^2`. -/
theorem transfer_spectrum_gap_of_excitationScaleSum_le
    (N n : ℕ) [NeZero n] {β m_gap : ℝ} (hβ : 0 ≤ β) (hgap_pos : 0 < m_gap)
    (hX_le : excitationScaleSum N n β ≤ Real.exp (- m_gap * (n : ℝ))) :
    have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
    let S : Fin 3 → ℕ := fun _ => 2 * n
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N)))
      (lam : ι → ℝ) (j₀ : ι),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, spatialPhysicalWilsonTransfer (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      0 < lam j₀ ∧
      spatialGroundStateRate N S β = Real.log (lam j₀) ∧
      (∀ j, j ≠ j₀ → lam j ≤ Real.exp (- m_gap) * lam j₀) ∧
      (∀ j, j ≠ j₀ → lam j < lam j₀) ∧
      (∀ v : gaugeFixed (S := S) (N := N), ⟪e j₀, v⟫_ℂ = 0 →
        RCLike.re ⟪v, spatialPhysicalWilsonTransfer (S := S) (N := N) β v⟫_ℂ ≤
          Real.exp (- m_gap) * lam j₀ * ‖v‖ ^ 2) := by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  let S : Fin 3 → ℕ := fun _ => 2 * n
  obtain ⟨ι, e, lam, j₀, hlam_nn, heig, hj₀_pos, hj₀_max, hG_eq, _, hsum_u⟩ :=
    spatialGroundStateRate_spec N S hβ
  have hXn_eq : excitationScaleSum N n β =
      partitionFunction N (Fin.cons n S) β / (lam j₀) ^ n - 1 := by
    unfold excitationScaleSum
    change partitionFunction N (Fin.cons n S) β *
        Real.exp (- (n : ℝ) * spatialGroundStateRate N S β) - 1 = _
    rw [hG_eq, neg_mul, Real.exp_neg,
      show ((n : ℝ) * Real.log (lam j₀)) = Real.log ((lam j₀) ^ n) by rw [Real.log_pow],
      Real.exp_log (pow_pos hj₀_pos n), div_eq_mul_inv]
  have heig_bound : ∀ j : ι, j ≠ j₀ → lam j ≤ Real.exp (- m_gap) * lam j₀ := by
    intro j hj
    have hsingle : (lam j / lam j₀) ^ n ≤ excitationScaleSum N n β := by
      rw [hXn_eq]
      have hterm := sum_le_hasSum ({j} : Finset ι)
        (fun k _ => by
          split_ifs
          · exact le_rfl
          · exact pow_nonneg (div_nonneg (hlam_nn k) (le_of_lt hj₀_pos)) n)
        (hsum_u n)
      simpa [hj] using hterm
    have hpow_le : (lam j / lam j₀) ^ n ≤ (Real.exp (- m_gap)) ^ n := by
      calc (lam j / lam j₀) ^ n
          ≤ excitationScaleSum N n β := hsingle
        _ ≤ Real.exp (- m_gap * (n : ℝ)) := hX_le
        _ = (Real.exp (- m_gap)) ^ n := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
    have hratio_le : lam j / lam j₀ ≤ Real.exp (- m_gap) := by
      by_contra hgt
      push Not at hgt
      have hpow_gt : (Real.exp (- m_gap)) ^ n < (lam j / lam j₀) ^ n :=
        pow_lt_pow_left₀ hgt (le_of_lt (Real.exp_pos _)) (NeZero.ne n)
      linarith
    exact (div_le_iff₀ hj₀_pos).mp hratio_le
  have heig_strict : ∀ j : ι, j ≠ j₀ → lam j < lam j₀ := by
    intro j hj
    have hexp_lt1 : Real.exp (- m_gap) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc lam j ≤ Real.exp (- m_gap) * lam j₀ := heig_bound j hj
      _ < 1 * lam j₀ := mul_lt_mul_of_pos_right hexp_lt1 hj₀_pos
      _ = lam j₀ := one_mul _
  -- Rayleigh–Ritz quadratic form bound on `(ℂ ∙ e j₀)ᗮ` via `e.hasSum_repr v`
  have hrayleigh : ∀ v : gaugeFixed (S := S) (N := N), ⟪e j₀, v⟫_ℂ = 0 →
      RCLike.re ⟪v, spatialPhysicalWilsonTransfer (S := S) (N := N) β v⟫_ℂ ≤
        Real.exp (- m_gap) * lam j₀ * ‖v‖ ^ 2 := by
    intro v hv_orth
    let T := spatialPhysicalWilsonTransfer (S := S) (N := N) β
    let C : ℝ := Real.exp (- m_gap) * lam j₀
    have hC_nn : 0 ≤ C := mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hj₀_pos)
    have hrepr : HasSum (fun j : ι => ⟪e j, v⟫_ℂ • e j) v := by
      have hr := e.hasSum_repr v
      simpa [e.repr_apply_apply] using hr
    have hTv : HasSum (fun j : ι => ⟪e j, v⟫_ℂ • T (e j)) (T v) := by
      simpa using T.hasSum hrepr
    let L_v : gaugeFixed (S := S) (N := N) →L[ℝ] ℝ :=
      Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
    have hLv : ∀ w : gaugeFixed (S := S) (N := N), L_v w = (⟪v, w⟫_ℂ).re := fun _ => rfl
    have hre_sq : ∀ x : ℝ, ((x : ℂ) ^ 2).re = x ^ 2 := fun x => by
      simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hParseval : HasSum (fun j : ι => ‖⟪e j, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
      have h1 := L_v.hasSum hrepr
      convert h1 using 1
      · funext j
        rw [hLv, inner_smul_right v (e j) ⟪e j, v⟫_ℂ, ← inner_conj_symm v (e j),
          Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      · rw [hLv, inner_self_eq_norm_sq_to_K]
        change ‖v‖ ^ 2 = ((‖v‖ : ℂ) ^ 2).re
        exact (hre_sq ‖v‖).symm
    have hQuad : HasSum (fun j : ι => lam j * ‖⟪e j, v⟫_ℂ‖ ^ 2) (RCLike.re ⟪v, T v⟫_ℂ) := by
      have h1 := L_v.hasSum hTv
      convert h1 using 1
      · funext j
        rw [hLv, heig j, smul_smul, inner_smul_right v (e j) (⟪e j, v⟫_ℂ * (lam j : ℂ)),
          ← inner_conj_symm v (e j)]
        have hmul : (⟪e j, v⟫_ℂ * (lam j : ℂ)) * starRingEnd ℂ ⟪e j, v⟫_ℂ =
            (lam j : ℂ) * (⟪e j, v⟫_ℂ * starRingEnd ℂ ⟪e j, v⟫_ℂ) := by ring
        rw [hmul, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      · rfl
    have hterm_le : ∀ j : ι, lam j * ‖⟪e j, v⟫_ℂ‖ ^ 2 ≤ C * ‖⟪e j, v⟫_ℂ‖ ^ 2 := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp [hv_orth]
      · exact mul_le_mul_of_nonneg_right (heig_bound j hj) (sq_nonneg _)
    exact hasSum_le_const_of_sum_le hQuad fun F =>
      le_trans (Finset.sum_le_sum fun j _ => hterm_le j)
        (sum_le_hasSum F (fun j _ => mul_nonneg hC_nn (sq_nonneg _))
          (hParseval.mul_left C))
  exact ⟨ι, e, lam, j₀, hlam_nn, heig, hj₀_pos, hG_eq, heig_bound, heig_strict, hrayleigh⟩

/-- **Theorem F (Main Spectral Mass Gap at Threshold `a₂(n₀; β) ≤ 3 / 200 = 0.015`)**:
for every `N : ℕ`, `n₀ ≥ 14`, and `β ≥ 0`, if the single-scale partition defect satisfies
`singleScalePartitionDefectA2 N n₀ β ≤ 3 / 200`, then for **every `n ≥ n₀`**, the transfer matrix
`spatialPhysicalWilsonTransfer (S := fun _ => 2 * n) (N := N) β` has a strictly unique ground state
and a uniform positive mass gap `m_{2n} ≥ (1 / 4) / n₀ = 0.25 / n₀ > 0`. -/
theorem transfer_mass_gap_of_singleScalePartitionDefectA2_le_015
    (N n₀ : ℕ) [NeZero n₀] (hn₀ : 14 ≤ n₀) {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleScalePartitionDefectA2 N n₀ β ≤ 3 / 200)
    (n : ℕ) [NeZero n] (hn : n₀ ≤ n) :
    have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
    let S : Fin 3 → ℕ := fun _ => 2 * n
    let m_gap : ℝ := (1 / 4 : ℝ) / (n₀ : ℝ)
    0 < m_gap ∧
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N)))
      (lam : ι → ℝ) (j₀ : ι),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, spatialPhysicalWilsonTransfer (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      0 < lam j₀ ∧
      spatialGroundStateRate N S β = Real.log (lam j₀) ∧
      (∀ j, j ≠ j₀ → lam j ≤ Real.exp (- m_gap) * lam j₀) ∧
      (∀ j, j ≠ j₀ → lam j < lam j₀) ∧
      (∀ v : gaugeFixed (S := S) (N := N), ⟪e j₀, v⟫_ℂ = 0 →
        RCLike.re ⟪v, spatialPhysicalWilsonTransfer (S := S) (N := N) β v⟫_ℂ ≤
          Real.exp (- m_gap) * lam j₀ * ‖v‖ ^ 2) := by
  have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos n₀)
  let m_gap : ℝ := (1 / 4 : ℝ) / (n₀ : ℝ)
  have hgap_pos : 0 < m_gap := by dsimp [m_gap]; positivity
  have hX := (excitationScaleSum_le_exp_of_defect_le_015 N n₀ hn₀ hβ ha n hn).2
  have hexp_eq : - ((n : ℝ) / (4 * (n₀ : ℝ))) = - m_gap * (n : ℝ) := by
    dsimp [m_gap]; ring
  rw [hexp_eq] at hX
  exact ⟨hgap_pos, transfer_spectrum_gap_of_excitationScaleSum_le N n hβ hgap_pos hX⟩

/-- **Theorem F (Sharp Spectral Mass Gap at Threshold `a₂(n₀; β) ≤ 1 / 100 = 0.01`)**:
for every `N : ℕ`, `n₀ ≥ 14`, and `β ≥ 0`, if `singleScalePartitionDefectA2 N n₀ β ≤ 1 / 100`,
then for **every `n ≥ n₀`**, `spatialPhysicalWilsonTransfer (S := fun _ => 2 * n) (N := N) β`
has a strictly unique ground state and a uniform positive mass gap
`m_{2n} ≥ (894 / 1000) / n₀ = 0.894 / n₀ > 0`. -/
theorem transfer_mass_gap_of_singleScalePartitionDefectA2_le_001
    (N n₀ : ℕ) [NeZero n₀] (hn₀ : 14 ≤ n₀) {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleScalePartitionDefectA2 N n₀ β ≤ 1 / 100)
    (n : ℕ) [NeZero n] (hn : n₀ ≤ n) :
    have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
    let S : Fin 3 → ℕ := fun _ => 2 * n
    let m_gap : ℝ := (894 / 1000 : ℝ) / (n₀ : ℝ)
    0 < m_gap ∧
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N)))
      (lam : ι → ℝ) (j₀ : ι),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, spatialPhysicalWilsonTransfer (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      0 < lam j₀ ∧
      spatialGroundStateRate N S β = Real.log (lam j₀) ∧
      (∀ j, j ≠ j₀ → lam j ≤ Real.exp (- m_gap) * lam j₀) ∧
      (∀ j, j ≠ j₀ → lam j < lam j₀) ∧
      (∀ v : gaugeFixed (S := S) (N := N), ⟪e j₀, v⟫_ℂ = 0 →
        RCLike.re ⟪v, spatialPhysicalWilsonTransfer (S := S) (N := N) β v⟫_ℂ ≤
          Real.exp (- m_gap) * lam j₀ * ‖v‖ ^ 2) := by
  have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos n₀)
  let m_gap : ℝ := (894 / 1000 : ℝ) / (n₀ : ℝ)
  have hgap_pos : 0 < m_gap := by dsimp [m_gap]; positivity
  have hX := (excitationScaleSum_le_exp_of_defect_le_001 N n₀ hn₀ hβ ha n hn).2
  have hexp_eq : - (894 / 1000 : ℝ) * ((n : ℝ) / (n₀ : ℝ)) = - m_gap * (n : ℝ) := by
    dsimp [m_gap]; ring
  rw [hexp_eq] at hX
  exact ⟨hgap_pos, transfer_spectrum_gap_of_excitationScaleSum_le N n hβ hgap_pos hX⟩

/-- Basis-independent finite-volume excitation-decay mass-gap lower proxy
`m_X(n) := max 0 (- log (X_n) / n)` at scale `n ≥ 1`, which lower-bounds every finite-volume
spectral gap `- log (lam j / lam j₀)` (`j ≠ j₀`, `lam j > 0`) since `(lam j / lam j₀)^n ≤ X_n`. -/
noncomputable def finiteVolumeExcitationGapLower (N n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  if excitationScaleSum N n β ≤ 0 then 1
  else max 0 (- Real.log (excitationScaleSum N n β) / (n : ℝ))

/-- Infinite-volume `liminf_{n → ∞}` positivity corollary at threshold `a₂(n₀; β) ≤ 3 / 200`:
for all `n ≥ n₀` (`n₀ ≥ 14`), `finiteVolumeExcitationGapLower N n β ≥ (1 / 4) / n₀ > 0`, and
in particular its asymptotic `liminf` along `atTop` is `≥ (1 / 4) / n₀ > 0`. -/
theorem finiteVolumeExcitationGapLower_ge_of_defect_le_015
    (N n₀ : ℕ) [NeZero n₀] (hn₀ : 14 ≤ n₀) {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleScalePartitionDefectA2 N n₀ β ≤ 3 / 200)
    (n : ℕ) [NeZero n] (hn : n₀ ≤ n) :
    (1 / 4 : ℝ) / (n₀ : ℝ) ≤ finiteVolumeExcitationGapLower N n β := by
  unfold finiteVolumeExcitationGapLower
  have hn0_ge : (14 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  split_ifs with hle0
  · have : (1 / 4 : ℝ) / (n₀ : ℝ) ≤ (1 / 4 : ℝ) / 14 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn0_ge
    linarith
  · push Not at hle0
    apply le_max_of_le_right
    have hX := (excitationScaleSum_le_exp_of_defect_le_015 N n₀ hn₀ hβ ha n hn).2
    have hlog := Real.log_le_log hle0 hX
    rw [Real.log_exp] at hlog
    rw [le_div_iff₀ hn_pos]
    have : ((1 / 4 : ℝ) / (n₀ : ℝ)) * (n : ℝ) = (n : ℝ) / (4 * (n₀ : ℝ)) := by ring
    linarith

/-- Sharp `0.894 / n₀` uniform lower bound on `finiteVolumeExcitationGapLower N n β` (`n ≥ n₀ ≥ 14`)
at threshold `a₂(n₀; β) ≤ 1 / 100`. -/
theorem finiteVolumeExcitationGapLower_ge_of_defect_le_001
    (N n₀ : ℕ) [NeZero n₀] (hn₀ : 14 ≤ n₀) {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleScalePartitionDefectA2 N n₀ β ≤ 1 / 100)
    (n : ℕ) [NeZero n] (hn : n₀ ≤ n) :
    (894 / 1000 : ℝ) / (n₀ : ℝ) ≤ finiteVolumeExcitationGapLower N n β := by
  unfold finiteVolumeExcitationGapLower
  have hn0_ge : (14 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  split_ifs with hle0
  · have : (894 / 1000 : ℝ) / (n₀ : ℝ) ≤ (894 / 1000 : ℝ) / 14 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn0_ge
    linarith
  · push Not at hle0
    apply le_max_of_le_right
    have hX := (excitationScaleSum_le_exp_of_defect_le_001 N n₀ hn₀ hβ ha n hn).2
    have hlog := Real.log_le_log hle0 hX
    rw [Real.log_exp] at hlog
    rw [le_div_iff₀ hn_pos]
    have : ((894 / 1000 : ℝ) / (n₀ : ℝ)) * (n : ℝ) = (894 / 1000 : ℝ) * ((n : ℝ) / (n₀ : ℝ)) := by
      ring
    linarith

/-- Signed / twisted spectral trace ratio corollary of **Theorem F** (`154156Z-manager.md` §2):
for any spectral series `HasSum (fun j => (lam j)^n) Z` (`lam j ≥ 0`, maximizer `lam j₀ > 0`) and
any signed/twisted character weight `σ : ι → ℝ` with `σ j₀ = 1` and `∀ j, |σ j| ≤ 1` satisfying
`HasSum (fun j => σ j * (lam j)^n) Z_tw`, denoting `X := Z / (lam j₀)^n - 1`, we have
`Z_tw / Z ≥ (1 - X) / (1 + X) = 1 - 2 * X / (1 + X)`. -/
theorem signedSpectralSeries_div_ge_of_excitation_bound
    {ι : Type*} {lam σ : ι → ℝ} {j₀ : ι} {n : ℕ} [NeZero n] {Z Z_tw : ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hj₀_pos : 0 < lam j₀)
    (hσ0 : σ j₀ = 1) (hσ_abs : ∀ j, |σ j| ≤ 1)
    (hZ : HasSum (fun j => (lam j) ^ n) Z)
    (hZtw : HasSum (fun j => σ j * (lam j) ^ n) Z_tw) :
    let X : ℝ := Z / (lam j₀) ^ n - 1
    1 - 2 * X / (1 + X) ≤ Z_tw / Z := by
  let L0 : ℝ := (lam j₀) ^ n
  have hL0_pos : 0 < L0 := pow_pos hj₀_pos n
  have hZ_pos : 0 < Z := by
    have h1 := sum_le_hasSum ({j₀} : Finset ι) (fun j _ => pow_nonneg (hlam_nn j) n) hZ
    simp only [Finset.sum_singleton] at h1
    exact lt_of_lt_of_le hL0_pos h1
  let u : ι → ℝ := fun j => if j = j₀ then 0 else (lam j) ^ n / L0
  have hu_nn : ∀ j, 0 ≤ u j := by
    intro j; dsimp only [u]; split_ifs
    · exact le_rfl
    · exact div_nonneg (pow_nonneg (hlam_nn j) n) (le_of_lt hL0_pos)
  let X : ℝ := Z / L0 - 1
  have hX_sum : HasSum u X := by
    have h1 := hZ.div_const L0
    have h2 : HasSum (fun j : ι => if j = j₀ then (1 : ℝ) else 0) 1 := hasSum_ite_eq j₀ 1
    convert h1.sub h2 using 1
    funext j
    by_cases hj : j = j₀
    · subst hj; simp [u, L0, div_self (ne_of_gt hL0_pos)]
    · simp [u, hj]
  have hX_nn : 0 ≤ X := hX_sum.nonneg hu_nn
  -- Pointwise lower bound: `(σ j * (lam j)^n) / L0 ≥ (if j = j₀ then 1 else 0) - u j`!
  -- Wait: to compare two `HasSum`s via `HasSum.le`, rewrite as `(lam j)^n - σ j * (lam j)^n ≤ 2 * L0 * u j` (all terms ≥ 0)!
  have hdiff_sum : HasSum (fun j : ι => ((lam j) ^ n - σ j * (lam j) ^ n) / L0)
      ((Z - Z_tw) / L0) := by
    convert (hZ.sub hZtw).div_const L0 using 1
  have hdiff_nn : ∀ j : ι, 0 ≤ ((lam j) ^ n - σ j * (lam j) ^ n) / L0 := by
    intro j
    have h1 : σ j ≤ 1 := (abs_le.mp (hσ_abs j)).2
    have h2 : 0 ≤ (1 - σ j) * (lam j) ^ n :=
      mul_nonneg (by linarith) (pow_nonneg (hlam_nn j) n)
    have : (lam j) ^ n - σ j * (lam j) ^ n = (1 - σ j) * (lam j) ^ n := by ring
    rw [this]
    exact div_nonneg h2 (le_of_lt hL0_pos)
  have hdiff_pt : ∀ j : ι, ((lam j) ^ n - σ j * (lam j) ^ n) / L0 ≤ 2 * u j := by
    intro j
    by_cases hj : j = j₀
    · subst hj; simp [hσ0, u]
    · simp only [u, hj, ↓reduceIte]
      have h1 : -1 ≤ σ j := (abs_le.mp (hσ_abs j)).1
      have h2 : (lam j) ^ n - σ j * (lam j) ^ n ≤ 2 * (lam j) ^ n := by
        nlinarith [pow_nonneg (hlam_nn j) n]
      calc ((lam j) ^ n - σ j * (lam j) ^ n) / L0
          ≤ (2 * (lam j) ^ n) / L0 := div_le_div_of_nonneg_right h2 (le_of_lt hL0_pos)
        _ = 2 * ((lam j) ^ n / L0) := mul_div_assoc _ _ _
  have hdiff_le : (Z - Z_tw) / L0 ≤ 2 * X :=
    hasSum_le_const_of_sum_le hdiff_sum fun F =>
      le_trans (Finset.sum_le_sum fun j _ => hdiff_pt j)
        (sum_le_hasSum F (fun j _ => mul_nonneg (by norm_num) (hu_nn j))
          (hX_sum.mul_left 2))
  have h1X_eq : 1 + X = Z / L0 := by dsimp [X]; ring
  have h1X_pos : 0 < 1 + X := by linarith
  dsimp only
  change 1 - 2 * X / (1 + X) ≤ Z_tw / Z
  have hquot : (Z - Z_tw) / Z = ((Z - Z_tw) / L0) / (1 + X) := by
    rw [h1X_eq, div_div_div_cancel_right₀ (ne_of_gt hL0_pos)]
  have hle_div : (Z - Z_tw) / Z ≤ 2 * X / (1 + X) := by
    rw [hquot]
    exact div_le_div_of_nonneg_right hdiff_le (le_of_lt h1X_pos)
  have hsplit : Z_tw / Z = 1 - (Z - Z_tw) / Z := by
    field_simp [ne_of_gt hZ_pos]; ring
  linarith

end

end TruthMines.YangMills4DMassGap
