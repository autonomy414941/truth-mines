module

public import TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley.Besov

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bony Paraproduct Decomposition and Kato–Ponce / Moser Tame Product Estimates

For arbitrary dimension `d : ℕ` and exponents `1 ≤ p, q ≤ ∞`, this module develops the periodic
Bony paraproduct calculus on `UnitAddTorus (Fin d)`:

1. **Paraproduct and remainder operators**:
   * `paraproductTerm d j u v = S_{j-1} u · Δ_j v` (`j ≥ 1`) and
     `remainderTerm d j k u v = Δ_j u · Δ_k v` (`j, k ≥ -1`, `|j - k| ≤ 1`).
   * Coefficient-level definitions `bonyParaproductCoeff` and `bonyRemainderCoeff` (indexing
     `k = j + δ` with `δ ∈ {-1, 0, 1}` and `-1 ≤ j + δ` so every pair is counted exactly once).
2. **Exact spectral support localization**:
   * `mFourierCoeff_paraproductTerm_eq_zero` and `blockPoly_paraproductTerm_eq_zero`:
     `Δ_ℓ (S_{j-1} u · Δ_j v) = 0` unless `j - 3 ≤ ℓ ≤ j + 1`.
   * `mFourierCoeff_remainderTerm_eq_zero` and `blockPoly_remainderTerm_eq_zero`:
     `Δ_ℓ (Δ_j u · Δ_k v) = 0` whenever `max j k + 3 ≤ ℓ`.
3. **Exact Bony decomposition**:
   `mFourierCoeff_mul_eq_bony` for `u, v ∈ L²(𝕋^d)` (lifting to `B^s_{p,q}` and `H^s`):
   `u v = T_u v + T_v u + R(u, v)` identically on every Fourier mode.
4. **Paraproduct and remainder continuity (Bahouri–Chemin–Danchin Thms. 2.82 & 2.85)**:
   * `bonyParaproductLinfCLM : L^∞(𝕋^d) →L[ℂ] B^s_{p,q}(𝕋^d) →L[ℂ] B^s_{p,q}(𝕋^d)` (all `s : ℝ`).
   * `bonyParaproductNegCLM : B^t_{∞,∞}(𝕋^d) →L[ℂ] B^s_{p,q}(𝕋^d) →L[ℂ] B^{s+t}_{p,q}(𝕋^d)`
     (all `t < 0`, `s : ℝ`).
   * `bonyRemainderCLM : B^{s₁}_{∞,∞}(𝕋^d) →L[ℂ] B^{s₂}_{p,q}(𝕋^d) →L[ℂ] B^{s₁+s₂}_{p,q}(𝕋^d)`
     (all `s₁ + s₂ > 0`).
5. **Kato–Ponce / Moser tame product estimates**:
   * `norm_mul_besov_tame` in `B^s_{p,q}(𝕋^d)` (`s > 0`, `1 ≤ p, q ≤ ∞`).
   * `norm_mul_sobolev_tame_of_memLinf` in `H^s(𝕋^d)` (`s > 0`, `u, v ∈ H^s ∩ L^∞`).
   * `norm_mul_sobolev_tame` in `H^s(𝕋^d)` (`s > d / 2`, directly on `FluidKinetic.mul`).
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace TruthMines.Core.EuclideanPeriodization
open Filter Topology MeasureTheory
open TruthMines.Core.EuclideanPeriodization TruthMines.Core.Analysis.FluidKinetic

/-! ## Bony Paraproduct and Remainder Terms and Spectral Support -/

/-- Single Bony paraproduct term `S_{j-1} u · Δ_j v` (used for `j ≥ 1`). -/
def paraproductTerm (d : ℕ) (j : ℤ) (u v : (Fin d → ℤ) → ℂ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  lowPoly d (j - 1) u * blockPoly d j v

/-- Single Bony remainder term `Δ_j u · Δ_k v` (used for `j, k ≥ -1`, `|j - k| ≤ 1`). -/
def remainderTerm (d : ℕ) (j k : ℤ) (u v : (Fin d → ℤ) → ℂ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  blockPoly d j u * blockPoly d k v

/-- Exact Fourier coefficient convolution formula for the product of two finite trigonometric
polynomials. -/
theorem mFourierCoeff_mul_finset_sum_mFourier {d : ℕ}
    (S₁ S₂ : Finset (Fin d → ℤ)) (a b : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (⇑((∑ m ∈ S₁, a m • UnitAddTorus.mFourier m : C(UnitAddTorus (Fin d), ℂ)) *
           (∑ r ∈ S₂, b r • UnitAddTorus.mFourier r : C(UnitAddTorus (Fin d), ℂ)))) ξ =
      ∑ m ∈ S₁, a m * (if ξ - m ∈ S₂ then b (ξ - m) else 0) := by
  have heq : (⇑((∑ m ∈ S₁, a m • UnitAddTorus.mFourier m : C(UnitAddTorus (Fin d), ℂ)) *
      (∑ r ∈ S₂, b r • UnitAddTorus.mFourier r : C(UnitAddTorus (Fin d), ℂ)))) =
      fun x => ∑ m ∈ S₁, ∑ r ∈ S₂, (a m * b r) * UnitAddTorus.mFourier (m + r) x := by
    ext x
    simp only [ContinuousMap.coe_mul, Pi.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hm : UnitAddTorus.mFourier (m + r) x =
        UnitAddTorus.mFourier m x * UnitAddTorus.mFourier r x := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by
        simp [fourier_apply, add_zsmul, AddCircle.toCircle_add]
    rw [hm]; ring
  rw [heq]
  unfold UnitAddTorus.mFourierCoeff
  simp_rw [smul_eq_mul, Finset.mul_sum]
  have hint_r : ∀ (m r : Fin d → ℤ),
      Integrable (fun x : UnitAddTorus (Fin d) =>
        UnitAddTorus.mFourier (-ξ) x * (a m * b r * UnitAddTorus.mFourier (m + r) x)) volume :=
    fun m r =>
      ((UnitAddTorus.mFourier (-ξ)).continuous.mul
        (continuous_const.mul (UnitAddTorus.mFourier (m + r)).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum S₁ fun m _ =>
        integrable_finsetSum S₂ fun r _ => hint_r m r]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MeasureTheory.integral_finsetSum S₂ fun r _ => hint_r m r]
  have horth : ∀ r : Fin d → ℤ,
      ∫ x : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier (-ξ) x * (a m * b r * UnitAddTorus.mFourier (m + r) x) =
      if r = ξ - m then a m * b (ξ - m) else 0 := by
    intro r
    have hre : (fun x : UnitAddTorus (Fin d) =>
        UnitAddTorus.mFourier (-ξ) x * (a m * b r * UnitAddTorus.mFourier (m + r) x)) =
        fun x => a m * b r * (conj (UnitAddTorus.mFourier ξ x) * UnitAddTorus.mFourier (m + r) x) := by
      ext x; rw [UnitAddTorus.mFourier_neg]; ring
    rw [hre, MeasureTheory.integral_const_mul]
    have hin := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) ξ (m + r)
    have hinner_eq : ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 ξ,
        UnitAddTorus.mFourierLp (d := Fin d) 2 (m + r)⟫_ℂ =
        ∫ x : UnitAddTorus (Fin d),
          conj (UnitAddTorus.mFourier ξ x) * UnitAddTorus.mFourier (m + r) x := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 ξ,
        UnitAddTorus.coeFn_mFourierLp 2 (m + r)] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [← hinner_eq, hin]
    by_cases hr : r = ξ - m
    · subst hr; simp
    · have hne : ξ ≠ m + r := fun h => hr (by
        ext i; have hi := congr_fun h i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; omega)
      simp [hr, hne]
  simp_rw [horth]
  by_cases hmem : ξ - m ∈ S₂ <;> simp [hmem]

theorem mFourierCoeff_paraproductTerm {d : ℕ} (j : ℤ) (u v : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d j u v)) ξ =
      ∑ m ∈ blockCube d (j - 1),
        (lowSymbol d (j - 1) (intFreq m) : ℂ) * u m *
          ((dyadicSymbol d j (intFreq (ξ - m)) : ℂ) * v (ξ - m)) := by
  unfold paraproductTerm lowPoly blockPoly
  rw [mFourierCoeff_mul_finset_sum_mFourier]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rfl
  · by_cases hj : j < -1
    · simp [dyadicSymbol_of_lt hj]
    · have hz : dyadicSymbol d j (intFreq (ξ - m)) = 0 := by
        by_contra hne; exact hm (mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hne)
      simp [hz]

theorem mFourierCoeff_remainderTerm {d : ℕ} (j k : ℤ) (u v : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(remainderTerm d j k u v)) ξ =
      ∑ m ∈ blockCube d j,
        (dyadicSymbol d j (intFreq m) : ℂ) * u m *
          ((dyadicSymbol d k (intFreq (ξ - m)) : ℂ) * v (ξ - m)) := by
  unfold remainderTerm blockPoly
  rw [mFourierCoeff_mul_finset_sum_mFourier]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rfl
  · by_cases hk : k < -1
    · simp [dyadicSymbol_of_lt hk]
    · have hz : dyadicSymbol d k (intFreq (ξ - m)) = 0 := by
        by_contra hne; exact hm (mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hne)
      simp [hz]

/-- Exact annulus support of `paraproductTerm d j u v` (`j ≥ 1`). -/
theorem mFourierCoeff_paraproductTerm_eq_zero {d : ℕ} {j : ℤ} (hj : 1 ≤ j)
    (u v : (Fin d → ℤ) → ℂ) {ξ : Fin d → ℤ}
    (hξ : ‖intFreq ξ‖ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ j ∨ (15 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖intFreq ξ‖) :
    UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d j u v)) ξ = 0 := by
  rw [mFourierCoeff_paraproductTerm]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hz : lowSymbol d (j - 1) (intFreq m) * dyadicSymbol d j (intFreq (ξ - m)) = 0
  · have hzc : (lowSymbol d (j - 1) (intFreq m) : ℂ) *
        (dyadicSymbol d j (intFreq (ξ - m)) : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, hz, Complex.ofReal_zero]
    calc (lowSymbol d (j - 1) (intFreq m) : ℂ) * u m *
            ((dyadicSymbol d j (intFreq (ξ - m)) : ℂ) * v (ξ - m))
        = ((lowSymbol d (j - 1) (intFreq m) : ℂ) *
            (dyadicSymbol d j (intFreq (ξ - m)) : ℂ)) * (u m * v (ξ - m)) := by ring
      _ = 0 := by rw [hzc, zero_mul]
  · obtain ⟨hlo, hhi⟩ := lowSymbol_mul_dyadicSymbol_support hj hz
    have hadd : intFreq m + intFreq (ξ - m) = intFreq ξ := by
      rw [← intFreq_add, add_sub_cancel]
    rw [hadd] at hlo hhi
    rcases hξ with h1 | h2 <;> linarith

/-- Spectral overlap bound: `Δ_ℓ (S_{j-1} u · Δ_j v) = 0` unless `j - 3 ≤ ℓ ≤ j + 1`. -/
theorem blockPoly_paraproductTerm_eq_zero {d : ℕ} {ℓ j : ℤ} (hℓ : -1 ≤ ℓ) (hj : 1 ≤ j)
    (hsep : ℓ < j - 3 ∨ j + 1 < ℓ) (u v : (Fin d → ℤ) → ℂ) :
    blockPoly d ℓ (UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d j u v))) = 0 := by
  ext x
  change (∑ ξ ∈ blockCube d ℓ,
      ((dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
        UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d j u v)) ξ) • UnitAddTorus.mFourier ξ) x = 0
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun ξ _ => ?_
  rw [mFourierCoeff_paraproductTerm, Finset.mul_sum]
  have hz : ∑ m ∈ blockCube d (j - 1),
      (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
        ((lowSymbol d (j - 1) (intFreq m) : ℂ) * u m *
          ((dyadicSymbol d j (intFreq (ξ - m)) : ℂ) * v (ξ - m))) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    have h0 := dyadicSymbol_mul_low_mul_dyadic_eq_zero hℓ hj hsep (intFreq m) (intFreq (ξ - m))
    rw [← intFreq_add, add_sub_cancel] at h0
    have h0c : (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
        ((lowSymbol d (j - 1) (intFreq m) : ℂ) * (dyadicSymbol d j (intFreq (ξ - m)) : ℂ)) = 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h0, Complex.ofReal_zero]
    calc (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
            ((lowSymbol d (j - 1) (intFreq m) : ℂ) * u m *
              ((dyadicSymbol d j (intFreq (ξ - m)) : ℂ) * v (ξ - m)))
        = ((dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
            ((lowSymbol d (j - 1) (intFreq m) : ℂ) * (dyadicSymbol d j (intFreq (ξ - m)) : ℂ))) *
            (u m * v (ξ - m)) := by ring
      _ = 0 := by rw [h0c, zero_mul]
  rw [hz, zero_mul]

/-- Exact ball support of `remainderTerm d j k u v` (`j, k ≥ -1`). -/
theorem mFourierCoeff_remainderTerm_eq_zero {d : ℕ} {j k : ℤ} (hj : -1 ≤ j) (hk : -1 ≤ k)
    (u v : (Fin d → ℤ) → ℂ) {ξ : Fin d → ℤ} (hξ : 6 * (2 : ℝ) ^ (max j k) ≤ ‖intFreq ξ‖) :
    UnitAddTorus.mFourierCoeff (⇑(remainderTerm d j k u v)) ξ = 0 := by
  rw [mFourierCoeff_remainderTerm]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hz : dyadicSymbol d j (intFreq m) * dyadicSymbol d k (intFreq (ξ - m)) = 0
  · have hzc : (dyadicSymbol d j (intFreq m) : ℂ) *
        (dyadicSymbol d k (intFreq (ξ - m)) : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, hz, Complex.ofReal_zero]
    calc (dyadicSymbol d j (intFreq m) : ℂ) * u m *
            ((dyadicSymbol d k (intFreq (ξ - m)) : ℂ) * v (ξ - m))
        = ((dyadicSymbol d j (intFreq m) : ℂ) *
            (dyadicSymbol d k (intFreq (ξ - m)) : ℂ)) * (u m * v (ξ - m)) := by ring
      _ = 0 := by rw [hzc, zero_mul]
  · have hsum := dyadicSymbol_pair_sum_support hj hk hz
    rw [← intFreq_add, add_sub_cancel] at hsum
    linarith

/-- Spectral overlap bound: `Δ_ℓ (Δ_j u · Δ_k v) = 0` whenever `max j k + 3 ≤ ℓ`. -/
theorem blockPoly_remainderTerm_eq_zero {d : ℕ} {ℓ j k : ℤ} (hj : -1 ≤ j) (hk : -1 ≤ k)
    (hsep : max j k + 3 ≤ ℓ) (u v : (Fin d → ℤ) → ℂ) :
    blockPoly d ℓ (UnitAddTorus.mFourierCoeff (⇑(remainderTerm d j k u v))) = 0 := by
  ext x
  change (∑ ξ ∈ blockCube d ℓ,
      ((dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
        UnitAddTorus.mFourierCoeff (⇑(remainderTerm d j k u v)) ξ) • UnitAddTorus.mFourier ξ) x = 0
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun ξ _ => ?_
  rw [mFourierCoeff_remainderTerm, Finset.mul_sum]
  have hz : ∑ m ∈ blockCube d j,
      (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
        ((dyadicSymbol d j (intFreq m) : ℂ) * u m *
          ((dyadicSymbol d k (intFreq (ξ - m)) : ℂ) * v (ξ - m))) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    have h0 := dyadicSymbol_remainder_eq_zero hj hk hsep (intFreq m) (intFreq (ξ - m))
    rw [← intFreq_add, add_sub_cancel] at h0
    have h0c : (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
        ((dyadicSymbol d j (intFreq m) : ℂ) * (dyadicSymbol d k (intFreq (ξ - m)) : ℂ)) = 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h0, Complex.ofReal_zero]
    calc (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
            ((dyadicSymbol d j (intFreq m) : ℂ) * u m *
              ((dyadicSymbol d k (intFreq (ξ - m)) : ℂ) * v (ξ - m)))
        = ((dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
            ((dyadicSymbol d j (intFreq m) : ℂ) * (dyadicSymbol d k (intFreq (ξ - m)) : ℂ))) *
            (u m * v (ξ - m)) := by ring
      _ = 0 := by rw [h0c, zero_mul]
  rw [hz, zero_mul]

/-! ## Coefficient-Level Bony Paraproduct, Remainder, and Exact Decomposition -/

/-- Fourier coefficient sequence of the Bony paraproduct `T_u v = ∑_{j ≥ 1} S_{j-1} u · Δ_j v`. -/
def bonyParaproductCoeff (d : ℕ) (u v : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ) : ℂ :=
  ∑' r : ℕ, UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v)) ξ

/-- The index offsets `{-1, 0, 1}` defining the Bony remainder diagonal band `|j - k| ≤ 1`. -/
def remainderOffsets : Finset ℤ := {-1, 0, 1}

/-- The `n`-th diagonal slice of the Bony remainder `R(u, v)`, summing `Δ_{n-1} u · Δ_{n-1+δ} v`
over `δ ∈ {-1, 0, 1}` with `n - 1 + δ ≥ -1` (each pair `(j, k)` with `|j - k| ≤ 1` occurs
uniquely). -/
def remainderSlice (d : ℕ) (n : ℕ) (u v : (Fin d → ℤ) → ℂ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ∑ δ ∈ remainderOffsets,
    if -1 ≤ ((n : ℤ) - 1) + δ then remainderTerm d ((n : ℤ) - 1) (((n : ℤ) - 1) + δ) u v
    else 0

/-- Fourier coefficient sequence of the Bony remainder
`R(u, v) = ∑_{j, k ≥ -1, |j - k| ≤ 1} Δ_j u · Δ_k v`. -/
def bonyRemainderCoeff (d : ℕ) (u v : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ) : ℂ :=
  ∑' n : ℕ, UnitAddTorus.mFourierCoeff (⇑(remainderSlice d n u v)) ξ

private theorem blockPoly_bonyParaproductCoeff {d : ℕ} (n : ℕ) (u v : (Fin d → ℤ) → ℂ) :
    let ℓ : ℤ := (n : ℤ) - 1
    let idx : Finset ℕ := (Finset.Icc (max 1 (ℓ - 1)) (ℓ + 3)).image fun j => (j - 1).toNat
    blockPoly d ℓ (bonyParaproductCoeff d u v) =
      ∑ r ∈ idx, blockPoly d ℓ (UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v))) := by
  intro ℓ idx
  ext x
  have hfin : ∀ ξ ∈ blockCube d ℓ,
      (dyadicSymbol d ℓ (intFreq ξ) : ℂ) * bonyParaproductCoeff d u v ξ =
        ∑ r ∈ idx, (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
          UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v)) ξ := by
    intro ξ _
    unfold bonyParaproductCoeff
    have hzero : ∀ r : ℕ, r ∉ idx →
        (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
          UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v)) ξ = 0 := by
      intro r hr
      have hsep : ℓ < ((r : ℤ) + 1) - 3 ∨ ((r : ℤ) + 1) + 1 < ℓ := by
        by_contra hnot; push Not at hnot
        have hmem : (r : ℤ) + 1 ∈ Finset.Icc (max 1 (ℓ - 1)) (ℓ + 3) := by
          simp only [Finset.mem_Icc]; omega
        exact hr (Finset.mem_image.mpr ⟨(r : ℤ) + 1, hmem, by omega⟩)
      have hb := blockPoly_paraproductTerm_eq_zero (by omega : -1 ≤ ℓ) (by omega : 1 ≤ (r : ℤ) + 1)
        hsep u v
      have hc := congr_arg (fun g : C(UnitAddTorus (Fin d), ℂ) =>
        UnitAddTorus.mFourierCoeff (⇑g) ξ) hb
      rw [mFourierCoeff_blockPoly] at hc
      simpa [UnitAddTorus.mFourierCoeff] using hc
    have hts : ∑' r : ℕ, (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
        UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v)) ξ =
        ∑ r ∈ idx, (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
          UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v)) ξ :=
      tsum_eq_sum hzero
    rw [← hts, ← tsum_mul_left]
  change (∑ ξ ∈ blockCube d ℓ,
      ((dyadicSymbol d ℓ (intFreq ξ) : ℂ) * bonyParaproductCoeff d u v ξ) •
        UnitAddTorus.mFourier ξ) x =
    (∑ r ∈ idx, ∑ ξ ∈ blockCube d ℓ,
      ((dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
        UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v)) ξ) •
        UnitAddTorus.mFourier ξ) x
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  calc ∑ ξ ∈ blockCube d ℓ, (dyadicSymbol d ℓ (intFreq ξ) : ℂ) * bonyParaproductCoeff d u v ξ *
          UnitAddTorus.mFourier ξ x
      = ∑ ξ ∈ blockCube d ℓ, (∑ r ∈ idx, (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
          UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v)) ξ) *
          UnitAddTorus.mFourier ξ x :=
        Finset.sum_congr rfl fun ξ hξ => by rw [hfin ξ hξ]
    _ = ∑ ξ ∈ blockCube d ℓ, ∑ r ∈ idx, (dyadicSymbol d ℓ (intFreq ξ) : ℂ) *
          UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v)) ξ *
          UnitAddTorus.mFourier ξ x :=
        Finset.sum_congr rfl fun ξ _ => Finset.sum_mul _ _ _
    _ = _ := Finset.sum_comm

private theorem mFourierCoeff_remainderSlice {d : ℕ} (n : ℕ) (u v : (Fin d → ℤ) → ℂ)
    (ξ : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(remainderSlice d n u v)) ξ =
      ∑ δ ∈ remainderOffsets,
        if -1 ≤ ((n : ℤ) - 1) + δ then
          UnitAddTorus.mFourierCoeff (⇑(remainderTerm d ((n : ℤ) - 1) (((n : ℤ) - 1) + δ) u v)) ξ
        else 0 := by
  unfold remainderSlice UnitAddTorus.mFourierCoeff
  simp_rw [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum
        (f := fun δ x => UnitAddTorus.mFourier (-ξ) x *
          (if -1 ≤ ((n : ℤ) - 1) + δ then
            remainderTerm d ((n : ℤ) - 1) (((n : ℤ) - 1) + δ) u v else 0) x) remainderOffsets
        fun δ _ => ((UnitAddTorus.mFourier (-ξ)).continuous.mul
          (if -1 ≤ ((n : ℤ) - 1) + δ then
            remainderTerm d ((n : ℤ) - 1) (((n : ℤ) - 1) + δ) u v else 0).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun δ _ => ?_
  split_ifs <;> simp

private theorem blockPoly_remainderSlice_eq_zero {d : ℕ} {n m : ℕ}
    (hsep : m + 4 ≤ n) (u v : (Fin d → ℤ) → ℂ) :
    blockPoly d ((n : ℤ) - 1) (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m u v))) = 0 := by
  ext x
  change (∑ ξ ∈ blockCube d ((n : ℤ) - 1),
      ((dyadicSymbol d ((n : ℤ) - 1) (intFreq ξ) : ℂ) *
        UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m u v)) ξ) •
        UnitAddTorus.mFourier ξ) x = 0
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun ξ _ => ?_
  rw [mFourierCoeff_remainderSlice, Finset.mul_sum]
  have hz : ∑ δ ∈ remainderOffsets,
      (dyadicSymbol d ((n : ℤ) - 1) (intFreq ξ) : ℂ) *
        (if -1 ≤ ((m : ℤ) - 1) + δ then
          UnitAddTorus.mFourierCoeff (⇑(remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) u v)) ξ
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun δ hδ => ?_
    split_ifs with hge
    · have hδ_le : δ ≤ 1 := by
        simp only [remainderOffsets, Finset.mem_insert, Finset.mem_singleton] at hδ; omega
      have hb := blockPoly_remainderTerm_eq_zero (ℓ := (n : ℤ) - 1) (j := (m : ℤ) - 1)
        (k := ((m : ℤ) - 1) + δ) (by omega) hge (by omega) u v
      have hc := congr_arg (fun g : C(UnitAddTorus (Fin d), ℂ) =>
        UnitAddTorus.mFourierCoeff (⇑g) ξ) hb
      rw [mFourierCoeff_blockPoly] at hc
      simpa [UnitAddTorus.mFourierCoeff] using hc
    · simp
  rw [hz, zero_mul]

/-- Exact Bony decomposition on Fourier coefficients for any `u, v` with summable product
`∑' m, u m * v (ξ - m)` (in particular for all `u, v ∈ L²(𝕋^d)` or `H^s(𝕋^d)`). -/
theorem tsum_mul_eq_bony {d : ℕ} {u v : (Fin d → ℤ) → ℂ} {ξ : Fin d → ℤ}
    (huv : Summable (fun m : Fin d → ℤ => ‖u m‖ * ‖v (ξ - m)‖)) :
    (∑' m : Fin d → ℤ, u m * v (ξ - m)) =
      bonyParaproductCoeff d u v ξ + bonyParaproductCoeff d v u ξ + bonyRemainderCoeff d u v ξ := by
  have huv_c : Summable (fun m : Fin d → ℤ => u m * v (ξ - m)) :=
    Summable.of_norm_bounded huv fun m => by rw [norm_mul]
  let P : ℕ → (Fin d → ℤ) → ℂ := fun r m =>
    (lowSymbol d (r : ℤ) (intFreq m) : ℂ) * u m *
      ((dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) : ℂ) * v (ξ - m))
  let Q : ℕ → (Fin d → ℤ) → ℂ := fun r m =>
    (lowSymbol d (r : ℤ) (intFreq (ξ - m)) : ℂ) * v (ξ - m) *
      ((dyadicSymbol d ((r : ℤ) + 1) (intFreq m) : ℂ) * u m)
  let R : ℕ → (Fin d → ℤ) → ℂ := fun n m =>
    ∑ δ ∈ remainderOffsets,
      if -1 ≤ ((n : ℤ) - 1) + δ then
        (dyadicSymbol d ((n : ℤ) - 1) (intFreq m) : ℂ) * u m *
          ((dyadicSymbol d (((n : ℤ) - 1) + δ) (intFreq (ξ - m)) : ℂ) * v (ξ - m))
      else 0
  -- Pointwise identity: for each fixed `m`, `∑_r (P r m + Q r m + R r m) = u m * v (ξ - m)`.
  have hpt : ∀ m : Fin d → ℤ,
      (∑' r : ℕ, P r m) + (∑' r : ℕ, Q r m) + (∑' n : ℕ, R n m) = u m * v (ξ - m) := by
    intro m
    let a : ℕ → ℝ := fun i => dyadicSymbol d ((i : ℤ) - 1) (intFreq m)
    let b : ℕ → ℝ := fun j => dyadicSymbol d ((j : ℤ) - 1) (intFreq (ξ - m))
    have ha_sum := hasSum_dyadicSymbol (intFreq m)
    have hb_sum := hasSum_dyadicSymbol (intFreq (ξ - m))
    obtain ⟨Na, hNa⟩ : ∃ N : ℕ, ∀ i ≥ N, a i = 0 := by
      refine ⟨⌈‖intFreq m‖⌉₊ + 2, fun i hi => dyadicSymbol_eq_zero_of_norm_le (by omega) ?_⟩
      calc ‖intFreq m‖ ≤ (⌈‖intFreq m‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (i : ℝ) - 1 := by
            have : ((⌈‖intFreq m‖⌉₊ + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at this; linarith
        _ ≤ (2 : ℝ) ^ ((i : ℤ) - 1) := by
            have hm0 : 0 ≤ (i : ℤ) - 1 := by omega
            have hmeq : (((i : ℤ) - 1).toNat : ℤ) = (i : ℤ) - 1 := Int.toNat_of_nonneg hm0
            rw [← hmeq, zpow_natCast]
            have h1 : (((i : ℤ) - 1).toNat : ℝ) ≤ (2 : ℝ) ^ (((i : ℤ) - 1).toNat) := by
              exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
            have h2 : (((i : ℤ) - 1).toNat : ℝ) = (i : ℝ) - 1 := by exact_mod_cast hmeq
            linarith
    obtain ⟨Nb, hNb⟩ : ∃ N : ℕ, ∀ j ≥ N, b j = 0 := by
      refine ⟨⌈‖intFreq (ξ - m)‖⌉₊ + 2, fun j hj => dyadicSymbol_eq_zero_of_norm_le (by omega) ?_⟩
      calc ‖intFreq (ξ - m)‖ ≤ (⌈‖intFreq (ξ - m)‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (j : ℝ) - 1 := by
            have : ((⌈‖intFreq (ξ - m)‖⌉₊ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at this; linarith
        _ ≤ (2 : ℝ) ^ ((j : ℤ) - 1) := by
            have hm0 : 0 ≤ (j : ℤ) - 1 := by omega
            have hmeq : (((j : ℤ) - 1).toNat : ℤ) = (j : ℤ) - 1 := Int.toNat_of_nonneg hm0
            rw [← hmeq, zpow_natCast]
            have h1 : (((j : ℤ) - 1).toNat : ℝ) ≤ (2 : ℝ) ^ (((j : ℤ) - 1).toNat) := by
              exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
            have h2 : (((j : ℤ) - 1).toNat : ℝ) = (j : ℝ) - 1 := by exact_mod_cast hmeq
            linarith
    let N : ℕ := max Na Nb + 3
    have hlow_a : ∀ r : ℕ, lowSymbol d (r : ℤ) (intFreq m) =
        ∑ i ∈ Finset.range (r + 1), a i := fun r => by
      rw [← sum_dyadicSymbol_Ico]
      refine Finset.sum_bij (fun k _ => (k + 1).toNat) ?_ ?_ ?_ fun k hk => ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        exact ⟨(i : ℤ) - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · simp only [Finset.mem_Ico] at hk; dsimp only [a]; congr 1; omega
    have hlow_b : ∀ r : ℕ, lowSymbol d (r : ℤ) (intFreq (ξ - m)) =
        ∑ j ∈ Finset.range (r + 1), b j := fun r => by
      rw [← sum_dyadicSymbol_Ico]
      refine Finset.sum_bij (fun k _ => (k + 1).toNat) ?_ ?_ ?_ fun k hk => ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨(j : ℤ) - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · simp only [Finset.mem_Ico] at hk; dsimp only [b]; congr 1; omega
    have hP_sum : ∑' r : ℕ, P r m =
        ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i + 2 ≤ j then a i * b j else 0 : ℝ) : ℂ) *
          (u m * v (ξ - m)) := by
      have hz : ∀ r : ℕ, r ∉ Finset.range N → P r m = 0 := fun r hr => by
        simp only [Finset.mem_range, not_lt] at hr
        have hb0 : dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) = 0 := by
          have := hNb (r + 2) (by omega)
          dsimp only [b] at this; convert this using 2; omega
        simp [P, hb0]
      rw [tsum_eq_sum hz]
      have hr : ∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq m) *
          dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i + 2 ≤ j then a i * b j else 0 := by
        have hstep0 : ∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq m) *
            dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) =
            ∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq m) * b (r + 2) :=
          Finset.sum_congr rfl fun r _ => by
            congr 1; dsimp only [b]; congr 1; omega
        rw [hstep0]
        calc ∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq m) * b (r + 2)
            = ∑ r ∈ Finset.range N, ∑ i ∈ Finset.range (r + 1), a i * b (r + 2) :=
              Finset.sum_congr rfl fun r _ => by rw [hlow_a r, Finset.sum_mul]
          _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, if i + 2 ≤ j then a i * b j else 0 := by
              rw [show (∑ r ∈ Finset.range N, ∑ i ∈ Finset.range (r + 1), a i * b (r + 2)) =
                    ∑ r ∈ Finset.range N, ∑ i ∈ Finset.range N,
                      if i + 2 ≤ r + 2 then a i * b (r + 2) else 0 from
                Finset.sum_congr rfl fun r hr => by
                  rw [← Finset.sum_filter]
                  congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter] at hr ⊢; omega]
              rw [Finset.sum_comm]
              symm; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              symm
              refine Finset.sum_bij_ne_zero (fun r _ _ => r + 2) ?_ ?_ ?_ fun _ _ _ => rfl
              · intro r _ hne
                simp only [ite_ne_right_iff] at hne
                have hgt : b (r + 2) ≠ 0 := right_ne_zero_of_mul hne.2
                have hlt : r + 2 < Nb := by by_contra hc; exact hgt (hNb (r + 2) (by omega))
                simp only [Finset.mem_range]; omega
              · intro _ _ _ _ _ _ h; omega
              · intro j hj hne
                simp only [Finset.mem_range, ite_ne_right_iff] at hj hne
                exact ⟨j - 2, Finset.mem_range.mpr (by omega),
                  by simp [show j - 2 + 2 = j by omega, hne.1, hne.2], by omega⟩
          _ = _ := Finset.sum_comm
      rw [show (∑ r ∈ Finset.range N, P r m) =
            ((∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq m) *
              dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) : ℝ) : ℂ) * (u m * v (ξ - m)) by
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by dsimp [P]; push_cast; ring]
      congr 2
    have hQ_sum : ∑' r : ℕ, Q r m =
        ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if j + 2 ≤ i then a i * b j else 0 : ℝ) : ℂ) *
          (u m * v (ξ - m)) := by
      have hz : ∀ r : ℕ, r ∉ Finset.range N → Q r m = 0 := fun r hr => by
        simp only [Finset.mem_range, not_lt] at hr
        have ha0 : dyadicSymbol d ((r : ℤ) + 1) (intFreq m) = 0 := by
          have := hNa (r + 2) (by omega)
          dsimp only [a] at this; convert this using 2; omega
        simp [Q, ha0]
      rw [tsum_eq_sum hz]
      have hr : ∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq (ξ - m)) *
          dyadicSymbol d ((r : ℤ) + 1) (intFreq m) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if j + 2 ≤ i then a i * b j else 0 := by
        have hstep0 : ∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq (ξ - m)) *
            dyadicSymbol d ((r : ℤ) + 1) (intFreq m) =
            ∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq (ξ - m)) * a (r + 2) :=
          Finset.sum_congr rfl fun r _ => by
            congr 1; dsimp only [a]; congr 1; omega
        rw [hstep0]
        calc ∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq (ξ - m)) * a (r + 2)
            = ∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (r + 1), a (r + 2) * b j :=
              Finset.sum_congr rfl fun r _ => by
                rw [hlow_b r, Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if j + 2 ≤ i then a i * b j else 0 := by
              rw [show (∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (r + 1), a (r + 2) * b j) =
                    ∑ r ∈ Finset.range N, ∑ j ∈ Finset.range N,
                      if j + 2 ≤ r + 2 then a (r + 2) * b j else 0 from
                Finset.sum_congr rfl fun r hr => by
                  rw [← Finset.sum_filter]
                  congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter] at hr ⊢; omega]
              refine Finset.sum_bij_ne_zero (fun r _ _ => r + 2) ?_ ?_ ?_ fun _ _ _ => rfl
              · intro r _ hne
                have hnz : ∃ j ∈ Finset.range N, j + 2 ≤ r + 2 ∧ a (r + 2) * b j ≠ 0 := by
                  by_contra hall; push Not at hall
                  refine hne (Finset.sum_eq_zero fun j hj => ?_)
                  exact if h : j + 2 ≤ r + 2 then by rw [ite_eq_left h]; exact hall j hj h
                    else by rw [ite_eq_right h]
                obtain ⟨j, _, _, hab⟩ := hnz
                have ha_ne : a (r + 2) ≠ 0 := left_ne_zero_of_mul hab
                have hlt : r + 2 < Na := by by_contra hc; exact ha_ne (hNa (r + 2) (by omega))
                exact Finset.mem_range.mpr (by omega)
              · intro _ _ _ _ _ _ h; omega
              · intro i hi hne
                have hnz : ∃ j ∈ Finset.range N, j + 2 ≤ i ∧ a i * b j ≠ 0 := by
                  by_contra hall; push Not at hall
                  refine hne (Finset.sum_eq_zero fun j hj => ?_)
                  exact if h : j + 2 ≤ i then by rw [ite_eq_left h]; exact hall j hj h
                    else by rw [ite_eq_right h]
                obtain ⟨j, _, hji, _⟩ := hnz
                exact ⟨i - 2, Finset.mem_range.mpr (by simp only [Finset.mem_range] at hi; omega),
                  by simpa [show i - 2 + 2 = i by omega] using hne, by omega⟩
      rw [show (∑ r ∈ Finset.range N, Q r m) =
            ((∑ r ∈ Finset.range N, lowSymbol d (r : ℤ) (intFreq (ξ - m)) *
              dyadicSymbol d ((r : ℤ) + 1) (intFreq m) : ℝ) : ℂ) * (u m * v (ξ - m)) by
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by dsimp [Q]; push_cast; ring]
      congr 2
    have hR_sum : ∑' n : ℕ, R n m =
        ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          if |(i : ℤ) - (j : ℤ)| ≤ 1 then a i * b j else 0 : ℝ) : ℂ) * (u m * v (ξ - m)) := by
      have hz : ∀ n : ℕ, n ∉ Finset.range N → R n m = 0 := fun n hn => by
        simp only [Finset.mem_range, not_lt] at hn
        refine Finset.sum_eq_zero fun δ _ => ?_
        split_ifs with hge
        · have ha0 : dyadicSymbol d ((n : ℤ) - 1) (intFreq m) = 0 := hNa n (by omega)
          simp [ha0]
        · rfl
      rw [tsum_eq_sum hz]
      have hr : ∑ n ∈ Finset.range N, ∑ δ ∈ remainderOffsets,
          (if -1 ≤ ((n : ℤ) - 1) + δ then a n * dyadicSymbol d (((n : ℤ) - 1) + δ) (intFreq (ξ - m)) else 0) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            if |(i : ℤ) - (j : ℤ)| ≤ 1 then a i * b j else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        symm
        calc ∑ j ∈ Finset.range N, (if |(i : ℤ) - (j : ℤ)| ≤ 1 then a i * b j else 0)
            = ∑ δ ∈ remainderOffsets,
                if -1 ≤ ((i : ℤ) - 1) + δ ∧ ((i : ℤ) - 1) + δ < (N : ℤ) - 1 then
                  a i * b ((((i : ℤ) - 1) + δ + 1).toNat)
                else 0 := by
              refine Finset.sum_bij_ne_zero (fun j _ _ => (j : ℤ) - (i : ℤ)) ?_ ?_ ?_ fun j _ hne => ?_
              · intro j _ hne
                simp only [ite_ne_right_iff] at hne
                have habs : |(i : ℤ) - (j : ℤ)| ≤ 1 := hne.1
                rw [abs_le] at habs
                simp only [remainderOffsets, Finset.mem_insert, Finset.mem_singleton]; omega
              · intro _ _ _ _ _ _ h; omega
              · intro δ hδ hne
                simp only [ite_ne_right_iff] at hne
                have hnn : 0 ≤ (i : ℤ) + δ := by omega
                refine ⟨((i : ℤ) + δ).toNat, Finset.mem_range.mpr (by omega), ?_,
                  by rw [Int.toNat_of_nonneg hnn]; ring⟩
                have habs : |(i : ℤ) - ((((i : ℤ) + δ).toNat : ℕ) : ℤ)| ≤ 1 := by
                  simp only [remainderOffsets, Finset.mem_insert, Finset.mem_singleton] at hδ
                  rw [Int.toNat_of_nonneg hnn, abs_le]; omega
                simp only [habs, ↓reduceIte]
                convert hne.2 using 2
                rw [show (i : ℤ) + δ = ((i : ℤ) - 1) + δ + 1 by ring]
              · simp only [ite_ne_right_iff] at hne
                have hj := Finset.mem_range.mp ‹j ∈ Finset.range N›
                simp only [show -1 ≤ ((i : ℤ) - 1) + ((j : ℤ) - (i : ℤ)) ∧
                    ((i : ℤ) - 1) + ((j : ℤ) - (i : ℤ)) < (N : ℤ) - 1 by omega,
                  and_self, ↓reduceIte, hne.1]
                congr 2; omega
          _ = ∑ δ ∈ remainderOffsets,
                if -1 ≤ ((i : ℤ) - 1) + δ then
                  a i * dyadicSymbol d (((i : ℤ) - 1) + δ) (intFreq (ξ - m))
                else 0 := by
              refine Finset.sum_congr rfl fun δ hδ => ?_
              by_cases h1 : -1 ≤ ((i : ℤ) - 1) + δ
              · by_cases h2 : ((i : ℤ) - 1) + δ < (N : ℤ) - 1
                · simp only [h1, h2, and_self, ↓reduceIte]; dsimp [b]; congr 2; omega
                · simp only [h1, h2, and_false, ↓reduceIte]
                  have hb0 : dyadicSymbol d (((i : ℤ) - 1) + δ) (intFreq (ξ - m)) = 0 := by
                    have hge := hNb ((((i : ℤ) - 1) + δ + 1).toNat) (by omega)
                    dsimp [b] at hge; convert hge using 2; omega
                  simp [hb0]
              · simp [h1]
      rw [show (∑ n ∈ Finset.range N, R n m) =
            ((∑ n ∈ Finset.range N, ∑ δ ∈ remainderOffsets,
              if -1 ≤ ((n : ℤ) - 1) + δ then
                a n * dyadicSymbol d (((n : ℤ) - 1) + δ) (intFreq (ξ - m))
              else 0 : ℝ) : ℂ) * (u m * v (ξ - m)) by
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by
            rw [Complex.ofReal_sum, Finset.sum_mul]; dsimp [R]
            refine Finset.sum_congr rfl fun δ _ => by
              split_ifs
              · dsimp [a]; push_cast; ring
              · simp]
      rw [hr]
    rw [hP_sum, hQ_sum, hR_sum, ← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    have hcomb :
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i + 2 ≤ j then a i * b j else 0) +
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if j + 2 ≤ i then a i * b j else 0) +
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          if |(i : ℤ) - (j : ℤ)| ≤ 1 then a i * b j else 0) =
        (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, b j) := by
      simp_rw [← Finset.sum_add_distrib]
      calc ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              ((if i + 2 ≤ j then a i * b j else 0) +
               (if j + 2 ≤ i then a i * b j else 0) +
               (if |(i : ℤ) - (j : ℤ)| ≤ 1 then a i * b j else 0))
          = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, a i * b j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h1 : i + 2 ≤ j
            · have h2 : ¬ j + 2 ≤ i := by omega
              have h3 : ¬ |(i : ℤ) - (j : ℤ)| ≤ 1 := by rw [abs_le]; omega
              simp [h1, h2, h3]
            · by_cases h2 : j + 2 ≤ i
              · have h3 : ¬ |(i : ℤ) - (j : ℤ)| ≤ 1 := by rw [abs_le]; omega
                simp [h1, h2, h3]
              · have h3 : |(i : ℤ) - (j : ℤ)| ≤ 1 := by rw [abs_le]; omega
                simp [h1, h2, h3]
        _ = (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, b j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have h1a : ∑ i ∈ Finset.range N, a i = 1 :=
      (hasSum_sum_of_ne_finset_zero fun i hi => hNa i (by simp only [Finset.mem_range, not_lt] at hi; omega)).unique ha_sum
    have h1b : ∑ j ∈ Finset.range N, b j = 1 :=
      (hasSum_sum_of_ne_finset_zero fun j hj => hNb j (by simp only [Finset.mem_range, not_lt] at hj; omega)).unique hb_sum
    rw [hcomb, h1a, h1b, mul_one, Complex.ofReal_one, one_mul]
  -- Cleanly swap using `summable_prod_of_nonneg` in the `(m, r)` order!
  have hswap : ∀ (F : ℕ → (Fin d → ℤ) → ℂ),
      (∀ m, Summable (fun r => ‖F r m‖)) →
      (∀ m, ∑' r, ‖F r m‖ ≤ ‖u m‖ * ‖v (ξ - m)‖) →
      (∀ r, Summable (fun m => F r m)) →
      ∑' r, ∑' m, F r m = ∑' m, ∑' r, F r m := by
    intro F hFm hFbd _
    have hprod : Summable (Function.uncurry fun m r => F r m) :=
      Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨hFm, huv.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hFbd⟩)
    exact hprod.tsum_comm
  have hP_bd : ∀ m, Summable (fun r => ‖P r m‖) ∧ ∑' r, ‖P r m‖ ≤ ‖u m‖ * ‖v (ξ - m)‖ := fun m => by
    have hinj : Function.Injective (fun r : ℕ => r + 2) := fun _ _ h => Nat.add_right_cancel h
    have hnn_uv : 0 ≤ ‖u m‖ * ‖v (ξ - m)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hs_dom : Summable (fun r : ℕ =>
        dyadicSymbol d (((r + 2 : ℕ) : ℤ) - 1) (intFreq (ξ - m)) * (‖u m‖ * ‖v (ξ - m)‖)) :=
      ((hasSum_dyadicSymbol (intFreq (ξ - m))).summable.comp_injective hinj).mul_right _
    have hpt_P : ∀ r : ℕ, ‖P r m‖ ≤
        dyadicSymbol d (((r + 2 : ℕ) : ℤ) - 1) (intFreq (ξ - m)) * (‖u m‖ * ‖v (ξ - m)‖) := fun r => by
      simp only [P, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lowSymbol_nonneg _ _),
        Real.norm_of_nonneg (dyadicSymbol_nonneg _ _)]
      have h1 : lowSymbol d (r : ℤ) (intFreq m) ≤ 1 := lowSymbol_le_one (r : ℤ) (intFreq m)
      have h2 : (((r + 2 : ℕ) : ℤ) - 1) = (r : ℤ) + 1 := by omega
      rw [h2]
      calc lowSymbol d (r : ℤ) (intFreq m) * ‖u m‖ *
              (dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) * ‖v (ξ - m)‖)
          = lowSymbol d (r : ℤ) (intFreq m) *
              (dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) * (‖u m‖ * ‖v (ξ - m)‖)) := by ring
        _ ≤ 1 * (dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) * (‖u m‖ * ‖v (ξ - m)‖)) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg (dyadicSymbol_nonneg _ _) hnn_uv)
        _ = _ := one_mul _
    have hs : Summable (fun r : ℕ => ‖P r m‖) :=
      hs_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_P
    refine ⟨hs, ?_⟩
    calc ∑' r : ℕ, ‖P r m‖
        ≤ ∑' r : ℕ, dyadicSymbol d (((r + 2 : ℕ) : ℤ) - 1) (intFreq (ξ - m)) *
            (‖u m‖ * ‖v (ξ - m)‖) := hs.tsum_le_tsum hpt_P hs_dom
      _ = (∑' r : ℕ, dyadicSymbol d (((r + 2 : ℕ) : ℤ) - 1) (intFreq (ξ - m))) *
            (‖u m‖ * ‖v (ξ - m)‖) := tsum_mul_right
      _ ≤ 1 * (‖u m‖ * ‖v (ξ - m)‖) :=
          mul_le_mul_of_nonneg_right
            ((tsum_comp_le_tsum_of_inj (hasSum_dyadicSymbol (intFreq (ξ - m))).summable
              (fun _ => dyadicSymbol_nonneg _ _) hinj).trans_eq (tsum_dyadicSymbol _)) hnn_uv
      _ = _ := one_mul _
  have hQ_bd : ∀ m, Summable (fun r => ‖Q r m‖) ∧ ∑' r, ‖Q r m‖ ≤ ‖u m‖ * ‖v (ξ - m)‖ := fun m => by
    have hinj : Function.Injective (fun r : ℕ => r + 2) := fun _ _ h => Nat.add_right_cancel h
    have hnn_uv : 0 ≤ ‖u m‖ * ‖v (ξ - m)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hs_dom : Summable (fun r : ℕ =>
        dyadicSymbol d (((r + 2 : ℕ) : ℤ) - 1) (intFreq m) * (‖u m‖ * ‖v (ξ - m)‖)) :=
      ((hasSum_dyadicSymbol (intFreq m)).summable.comp_injective hinj).mul_right _
    have hpt_Q : ∀ r : ℕ, ‖Q r m‖ ≤
        dyadicSymbol d (((r + 2 : ℕ) : ℤ) - 1) (intFreq m) * (‖u m‖ * ‖v (ξ - m)‖) := fun r => by
      simp only [Q, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lowSymbol_nonneg _ _),
        Real.norm_of_nonneg (dyadicSymbol_nonneg _ _)]
      have h1 : lowSymbol d (r : ℤ) (intFreq (ξ - m)) ≤ 1 := lowSymbol_le_one (r : ℤ) (intFreq (ξ - m))
      have h2 : (((r + 2 : ℕ) : ℤ) - 1) = (r : ℤ) + 1 := by omega
      rw [h2]
      calc lowSymbol d (r : ℤ) (intFreq (ξ - m)) * ‖v (ξ - m)‖ *
              (dyadicSymbol d ((r : ℤ) + 1) (intFreq m) * ‖u m‖)
          = lowSymbol d (r : ℤ) (intFreq (ξ - m)) *
              (dyadicSymbol d ((r : ℤ) + 1) (intFreq m) * (‖u m‖ * ‖v (ξ - m)‖)) := by ring
        _ ≤ 1 * (dyadicSymbol d ((r : ℤ) + 1) (intFreq m) * (‖u m‖ * ‖v (ξ - m)‖)) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg (dyadicSymbol_nonneg _ _) hnn_uv)
        _ = _ := one_mul _
    have hs : Summable (fun r : ℕ => ‖Q r m‖) :=
      hs_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_Q
    refine ⟨hs, ?_⟩
    calc ∑' r : ℕ, ‖Q r m‖
        ≤ (∑' r : ℕ, dyadicSymbol d (((r + 2 : ℕ) : ℤ) - 1) (intFreq m)) *
            (‖u m‖ * ‖v (ξ - m)‖) := by
          rw [← tsum_mul_right]
          exact hs.tsum_le_tsum hpt_Q hs_dom
      _ ≤ 1 * (‖u m‖ * ‖v (ξ - m)‖) :=
          mul_le_mul_of_nonneg_right
            ((tsum_comp_le_tsum_of_inj (hasSum_dyadicSymbol (intFreq m)).summable
              (fun _ => dyadicSymbol_nonneg _ _) hinj).trans_eq (tsum_dyadicSymbol _)) hnn_uv
      _ = _ := one_mul _
  have hR_bd : ∀ m, Summable (fun n => ‖R n m‖) ∧ ∑' n, ‖R n m‖ ≤ ‖u m‖ * ‖v (ξ - m)‖ := fun m => by
    have hpt_n : ∀ n : ℕ, ‖R n m‖ ≤ dyadicSymbol d ((n : ℤ) - 1) (intFreq m) * (‖u m‖ * ‖v (ξ - m)‖) := by
      intro n
      calc ‖R n m‖
          ≤ ∑ δ ∈ remainderOffsets,
              ‖if -1 ≤ ((n : ℤ) - 1) + δ then
                (dyadicSymbol d ((n : ℤ) - 1) (intFreq m) : ℂ) * u m *
                  ((dyadicSymbol d (((n : ℤ) - 1) + δ) (intFreq (ξ - m)) : ℂ) * v (ξ - m))
              else 0‖ := norm_sum_le _ _
        _ = (dyadicSymbol d ((n : ℤ) - 1) (intFreq m) * (‖u m‖ * ‖v (ξ - m)‖)) *
              ∑ δ ∈ remainderOffsets,
                if -1 ≤ ((n : ℤ) - 1) + δ then
                  dyadicSymbol d (((n : ℤ) - 1) + δ) (intFreq (ξ - m))
                else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ => ?_
            split_ifs
            · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicSymbol_nonneg _ _)]
              ring
            · simp
        _ ≤ dyadicSymbol d ((n : ℤ) - 1) (intFreq m) * (‖u m‖ * ‖v (ξ - m)‖) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (dyadicSymbol_nonneg _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            let S : Finset ℕ := remainderOffsets.image fun δ => (((n : ℤ) - 1) + δ + 1).toNat
            let T : Finset ℕ := (remainderOffsets.filter fun δ => -1 ≤ ((n : ℤ) - 1) + δ).image
              fun δ => (((n : ℤ) - 1) + δ + 1).toNat
            have heq_ST : (∑ δ ∈ remainderOffsets, if -1 ≤ ((n : ℤ) - 1) + δ then
                  dyadicSymbol d (((n : ℤ) - 1) + δ) (intFreq (ξ - m)) else 0) =
                ∑ k ∈ T, dyadicSymbol d ((k : ℤ) - 1) (intFreq (ξ - m)) := by
              rw [← Finset.sum_filter, Finset.sum_image]
              · refine Finset.sum_congr rfl fun δ hδ => ?_
                simp only [Finset.mem_filter] at hδ; congr 1; omega
              · intro δ₁ hδ₁ δ₂ hδ₂ h
                simp only [Finset.mem_coe, Finset.mem_filter] at hδ₁ hδ₂
                dsimp only at h; omega
            calc ∑ δ ∈ remainderOffsets, (if -1 ≤ ((n : ℤ) - 1) + δ then
                    dyadicSymbol d (((n : ℤ) - 1) + δ) (intFreq (ξ - m)) else 0)
                = ∑ k ∈ T, dyadicSymbol d ((k : ℤ) - 1) (intFreq (ξ - m)) := heq_ST
              _ ≤ ∑ k ∈ S, dyadicSymbol d ((k : ℤ) - 1) (intFreq (ξ - m)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.image_subset_image (Finset.filter_subset _ _))
                    (fun _ _ _ => dyadicSymbol_nonneg _ _)
              _ ≤ ∑' k : ℕ, dyadicSymbol d ((k : ℤ) - 1) (intFreq (ξ - m)) :=
                  (hasSum_dyadicSymbol (intFreq (ξ - m))).summable.sum_le_tsum S
                    fun _ _ => dyadicSymbol_nonneg _ _
              _ = 1 := tsum_dyadicSymbol _
        _ = _ := mul_one _
    have hs : Summable (fun n : ℕ => ‖R n m‖) :=
      ((hasSum_dyadicSymbol (intFreq m)).summable.mul_right _).of_nonneg_of_le
        (fun _ => norm_nonneg _) hpt_n
    refine ⟨hs, ?_⟩
    calc ∑' n : ℕ, ‖R n m‖
        ≤ (∑' n : ℕ, dyadicSymbol d ((n : ℤ) - 1) (intFreq m)) * (‖u m‖ * ‖v (ξ - m)‖) := by
          rw [← tsum_mul_right]
          exact hs.tsum_le_tsum hpt_n ((hasSum_dyadicSymbol (intFreq m)).summable.mul_right _)
      _ = _ := by rw [tsum_dyadicSymbol, one_mul]
  have hP_eq : bonyParaproductCoeff d u v ξ = ∑' m : Fin d → ℤ, ∑' r : ℕ, P r m := by
    unfold bonyParaproductCoeff
    simp_rw [mFourierCoeff_paraproductTerm, show ∀ r : ℕ, (r : ℤ) + 1 - 1 = (r : ℤ) by omega]
    calc ∑' r : ℕ, ∑ m ∈ blockCube d (r : ℤ), P r m
        = ∑' r : ℕ, ∑' m : Fin d → ℤ, P r m := tsum_congr fun r =>
            (tsum_eq_sum fun m hm => by
              have hz : lowSymbol d (r : ℤ) (intFreq m) = 0 := by
                by_contra hne; exact hm (mem_blockCube_of_lowSymbol_ne_zero hne)
              simp [P, hz]).symm
      _ = ∑' m : Fin d → ℤ, ∑' r : ℕ, P r m :=
          hswap P (fun m => (hP_bd m).1) (fun m => (hP_bd m).2) fun r =>
            summable_of_ne_finset_zero (s := blockCube d (r : ℤ)) fun m hm => by
              have hz : lowSymbol d (r : ℤ) (intFreq m) = 0 := by
                by_contra hne; exact hm (mem_blockCube_of_lowSymbol_ne_zero hne)
              simp [P, hz]
  have hQ_eq : bonyParaproductCoeff d v u ξ = ∑' m : Fin d → ℤ, ∑' r : ℕ, Q r m := by
    unfold bonyParaproductCoeff
    simp_rw [mFourierCoeff_paraproductTerm, show ∀ r : ℕ, (r : ℤ) + 1 - 1 = (r : ℤ) by omega]
    calc ∑' r : ℕ, ∑ m ∈ blockCube d (r : ℤ),
            (lowSymbol d (r : ℤ) (intFreq m) : ℂ) * v m *
              ((dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) : ℂ) * u (ξ - m))
        = ∑' r : ℕ, ∑' m : Fin d → ℤ,
            (lowSymbol d (r : ℤ) (intFreq m) : ℂ) * v m *
              ((dyadicSymbol d ((r : ℤ) + 1) (intFreq (ξ - m)) : ℂ) * u (ξ - m)) :=
          tsum_congr fun r => (tsum_eq_sum fun m hm => by
            have hz : lowSymbol d (r : ℤ) (intFreq m) = 0 := by
              by_contra hne; exact hm (mem_blockCube_of_lowSymbol_ne_zero hne)
            simp [hz]).symm
      _ = ∑' r : ℕ, ∑' m : Fin d → ℤ, Q r m :=
          tsum_congr fun r => by
            let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.subLeft ξ
            rw [← e.tsum_eq]
            refine tsum_congr fun m => by simp [e, Q]
      _ = ∑' m : Fin d → ℤ, ∑' r : ℕ, Q r m :=
          hswap Q (fun m => (hQ_bd m).1) (fun m => (hQ_bd m).2) fun r => by
            refine (Equiv.subLeft ξ).summable_iff.mp ?_
            refine summable_of_ne_finset_zero (s := blockCube d (r : ℤ)) fun m hm => ?_
            have hz : lowSymbol d (r : ℤ) (intFreq m) = 0 := by
              by_contra hne; exact hm (mem_blockCube_of_lowSymbol_ne_zero hne)
            simp [Q, hz]
  have hR_eq : bonyRemainderCoeff d u v ξ = ∑' m : Fin d → ℤ, ∑' n : ℕ, R n m := by
    unfold bonyRemainderCoeff
    calc ∑' n : ℕ, UnitAddTorus.mFourierCoeff (⇑(remainderSlice d n u v)) ξ
        = ∑' n : ℕ, ∑' m : Fin d → ℤ, R n m := tsum_congr fun n => by
            rw [mFourierCoeff_remainderSlice]
            simp_rw [mFourierCoeff_remainderTerm]
            rw [tsum_eq_sum (s := blockCube d ((n : ℤ) - 1)) fun m hm => by
              have hz : dyadicSymbol d ((n : ℤ) - 1) (intFreq m) = 0 := by
                by_contra hne; exact hm (mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hne)
              refine Finset.sum_eq_zero fun δ _ => by split_ifs <;> simp [hz]]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun δ _ => ?_
            split_ifs <;> simp
      _ = ∑' m : Fin d → ℤ, ∑' n : ℕ, R n m :=
          hswap R (fun m => (hR_bd m).1) (fun m => (hR_bd m).2) fun n =>
            summable_of_ne_finset_zero (s := blockCube d ((n : ℤ) - 1)) fun m hm => by
              have hz : dyadicSymbol d ((n : ℤ) - 1) (intFreq m) = 0 := by
                by_contra hne; exact hm (mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hne)
              refine Finset.sum_eq_zero fun δ _ => by split_ifs <;> simp [hz]
  have hPs : Summable (fun m => ∑' r, P r m) :=
    Summable.of_norm_bounded huv fun m =>
      (norm_tsum_le_tsum_norm (hP_bd m).1).trans (hP_bd m).2
  have hQs : Summable (fun m => ∑' r, Q r m) :=
    Summable.of_norm_bounded huv fun m =>
      (norm_tsum_le_tsum_norm (hQ_bd m).1).trans (hQ_bd m).2
  have hRs : Summable (fun m => ∑' n, R n m) :=
    Summable.of_norm_bounded huv fun m =>
      (norm_tsum_le_tsum_norm (hR_bd m).1).trans (hR_bd m).2
  rw [hP_eq, hQ_eq, hR_eq, ← hPs.tsum_add hQs, ← (hPs.add hQs).tsum_add hRs]
  exact tsum_congr fun m => (hpt m).symm

/-- **Exact Bony Decomposition for `L²(𝕋^d)` functions**:
`mFourierCoeff (u * v) ξ = T_u v (ξ) + T_v u (ξ) + R(u, v) (ξ)`. -/
theorem mFourierCoeff_mul_eq_bony {d : ℕ}
    (u v : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (ξ : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => u x * v x) ξ =
      bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) (UnitAddTorus.mFourierCoeff (⇑v)) ξ +
      bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑v)) (UnitAddTorus.mFourierCoeff (⇑u)) ξ +
      bonyRemainderCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) (UnitAddTorus.mFourierCoeff (⇑v)) ξ := by
  have hsu : Summable (fun m : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff (⇑u) m‖ ^ 2) :=
    (UnitAddTorus.hasSum_sq_mFourierCoeff u).summable
  have hsv : Summable (fun m : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff (⇑v) m‖ ^ 2) :=
    (UnitAddTorus.hasSum_sq_mFourierCoeff v).summable
  have huv : Summable (fun m : Fin d → ℤ =>
      ‖UnitAddTorus.mFourierCoeff (⇑u) m‖ * ‖UnitAddTorus.mFourierCoeff (⇑v) (ξ - m)‖) := by
    have hsv_sh : Summable (fun m : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff (⇑v) (ξ - m)‖ ^ 2) :=
      (Equiv.subLeft ξ).summable_iff.mpr hsv
    exact ((hsu.add hsv_sh).mul_left (1 / 2)).of_nonneg_of_le (fun _ => by positivity) fun m => by
      nlinarith [sq_nonneg (‖UnitAddTorus.mFourierCoeff (⇑u) m‖ -
        ‖UnitAddTorus.mFourierCoeff (⇑v) (ξ - m)‖)]
  rw [← tsum_mul_eq_bony huv]
  -- Identify `∫ u(x) v(x) e^{-2π i ξ·x}` with `∑_m û(m) v̂(ξ - m)` via Parseval on `L²`.
  have hwf : AEStronglyMeasurable (fun x => UnitAddTorus.mFourier ξ x * conj (v x)) volume :=
    (UnitAddTorus.mFourier ξ).continuous.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
  have hwm : MemLp (fun x => UnitAddTorus.mFourier ξ x * conj (v x)) 2 volume :=
    (Lp.memLp v).norm.mono' hwf (ae_of_all _ fun x => by
      rw [norm_mul, norm_mFourier_apply, one_mul, Complex.norm_conj])
  let w : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hwm.toLp _
  have hinner : ⟪w, u⟫_ℂ = UnitAddTorus.mFourierCoeff (fun x => u x * v x) ξ := by
    rw [L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hwm] with x hx
    rw [hx, RCLike.inner_apply, map_mul, Complex.conj_conj, ← UnitAddTorus.mFourier_neg, smul_eq_mul]
    ring
  have hw_coeff : ∀ m : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (⇑w) m = conj (UnitAddTorus.mFourierCoeff (⇑v) (ξ - m)) := by
    intro m; unfold UnitAddTorus.mFourierCoeff
    rw [← integral_conj]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hwm] with x hx
    rw [hx, smul_eq_mul, smul_eq_mul, map_mul]
    have hmul : UnitAddTorus.mFourier (-m) x * UnitAddTorus.mFourier ξ x =
        UnitAddTorus.mFourier (ξ - m) x := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by
        simp [fourier_apply, sub_eq_add_neg, add_zsmul, AddCircle.toCircle_add]
        exact mul_comm _ _
    have hconj_mf : conj (UnitAddTorus.mFourier (-(ξ - m)) x) = UnitAddTorus.mFourier (ξ - m) x := by
      rw [UnitAddTorus.mFourier_neg, Complex.conj_conj]
    rw [hconj_mf,
        show UnitAddTorus.mFourier (-m) x * (UnitAddTorus.mFourier ξ x * conj (v x)) =
          (UnitAddTorus.mFourier (-m) x * UnitAddTorus.mFourier ξ x) * conj (v x) by ring,
        hmul]
  rw [← hinner]
  have hparseval := (UnitAddTorus.mFourierBasis (d := Fin d)).hasSum_inner_mul_inner w u
  have hterm : ∀ m : Fin d → ℤ,
      ⟪w, UnitAddTorus.mFourierBasis (d := Fin d) m⟫_ℂ *
        ⟪UnitAddTorus.mFourierBasis (d := Fin d) m, u⟫_ℂ =
        UnitAddTorus.mFourierCoeff (⇑u) m * UnitAddTorus.mFourierCoeff (⇑v) (ξ - m) := by
    intro m
    rw [UnitAddTorus.coe_mFourierBasis]
    have h1 : ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 m, u⟫_ℂ = UnitAddTorus.mFourierCoeff (⇑u) m := by
      rw [L2.inner_def]; unfold UnitAddTorus.mFourierCoeff
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 m] with x hx
      rw [hx, RCLike.inner_apply, smul_eq_mul, UnitAddTorus.mFourier_neg, mul_comm]
    have h2 : ⟪w, UnitAddTorus.mFourierLp (d := Fin d) 2 m⟫_ℂ =
        UnitAddTorus.mFourierCoeff (⇑v) (ξ - m) := by
      rw [← inner_conj_symm, L2.inner_def]
      have : ∫ x, ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 m x, w x⟫_ℂ =
          UnitAddTorus.mFourierCoeff (⇑w) m := by
        unfold UnitAddTorus.mFourierCoeff
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 m] with x hx
        rw [hx, RCLike.inner_apply, smul_eq_mul, UnitAddTorus.mFourier_neg, mul_comm]
      rw [this, hw_coeff m, Complex.conj_conj]
    rw [h1, h2, mul_comm]
  exact (hparseval.congr_fun fun m => (hterm m).symm).tsum_eq.symm

/-! ## Discrete Young / Schur Test for Geometric Tails in `ℓ^q(ℕ)` -/

private theorem discrete_tail_kernel_sums {s : ℝ} (hs : 0 < s) (K : ℕ) :
    let W : ℝ := (2 : ℝ) ^ ((K : ℝ) * s) * (1 - (2 : ℝ) ^ (-s))⁻¹
    let kern : ℕ → ℕ → ℝ := fun n m =>
      if n ≤ m + K then (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) else 0
    (∀ n m, 0 ≤ kern n m) ∧
    (∀ n : ℕ, Summable (kern n) ∧ ∑' m : ℕ, kern n m ≤ W) ∧
    (∀ m : ℕ, Summable (fun n : ℕ => kern n m) ∧ ∑' n : ℕ, kern n m ≤ W) := by
  intro W kern
  have hr_lt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun t : ℕ => (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ t) :=
    (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  have hW_eq : ∑' t : ℕ, (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ t = W := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
  have hkern_nn : ∀ n m, 0 ≤ kern n m := fun n m => by
    dsimp [kern]; split_ifs <;> [exact Real.rpow_nonneg (by norm_num) _; exact le_rfl]
  have hterm_eq : ∀ n m : ℕ, n ≤ m + K →
      (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) =
        (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ (m + K - n) := fun n m h => by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) _, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine congr_arg _ ?_
    have hcast : ((m + K - n : ℕ) : ℝ) = (m : ℝ) + (K : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub h, Nat.cast_add]
    rw [hcast]; ring
  refine ⟨hkern_nn, ?_, ?_⟩
  · intro n
    have hshift : ∀ m : ℕ, kern n m ≤
        (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ (m + K - n) := fun m => by
      dsimp [kern]; split_ifs with h
      · exact (hterm_eq n m h).le
      · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    have hsum_s : Summable (fun m : ℕ =>
        (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ (m + K - n)) := by
      refine (summable_nat_add_iff n).mp ?_
      refine (hgeom.comp_injective
        (show Function.Injective (fun m : ℕ => m + K) from fun a b h => by dsimp only at h; omega)).congr fun m => ?_
      dsimp only [Function.comp_apply]; congr 2; omega
    have hs_n : Summable (kern n) := hsum_s.of_nonneg_of_le (hkern_nn n) hshift
    refine ⟨hs_n, hasSum_le_of_sum_le hs_n.hasSum fun F => ?_⟩
    let G : Finset ℕ := F.filter fun m : ℕ => n ≤ m + K
    calc ∑ m ∈ F, kern n m
        = ∑ m ∈ G, (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ (m + K - n) := by
          have h1 : ∑ m ∈ F, kern n m = ∑ m ∈ G, (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) := by
            dsimp [kern]; exact (Finset.sum_filter _ _).symm
          rw [h1]
          refine Finset.sum_congr rfl fun m hm => hterm_eq n m (Finset.mem_filter.mp hm).2
      _ = ∑ t ∈ G.image (fun m => m + K - n),
            (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ t := by
          rw [Finset.sum_image]
          intro m₁ hm₁ m₂ hm₂ h
          simp only [G, Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
          dsimp only at h; omega
      _ ≤ ∑' t : ℕ, (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ t :=
          hgeom.sum_le_tsum _ fun _ _ =>
            mul_nonneg (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
      _ = W := hW_eq
  · intro m
    have hfin : ∀ n : ℕ, n ∉ Finset.range (m + K + 1) → kern n m = 0 := fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      dsimp [kern]; exact ite_eq_right (by omega)
    refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
    rw [tsum_eq_sum hfin]
    calc ∑ n ∈ Finset.range (m + K + 1), kern n m
        = ∑ t ∈ (Finset.range (m + K + 1)).image (fun n => m + K - n),
            (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ t := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun n hn => ?_
            simp only [Finset.mem_range] at hn
            dsimp [kern]; rw [ite_eq_left (by omega)]
            exact hterm_eq n m (by omega)
          · intro n₁ hn₁ n₂ hn₂ h
            simp only [Finset.mem_coe, Finset.mem_range] at hn₁ hn₂
            dsimp only at h; omega
      _ ≤ ∑' t : ℕ, (2 : ℝ) ^ ((K : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ t :=
          hgeom.sum_le_tsum _ fun _ _ =>
            mul_nonneg (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
      _ = W := hW_eq

private theorem discrete_tail_rpow_le {k : ℕ → ℝ} {b : ℕ → ℝ} {W q : ℝ}
    (hk_nn : ∀ m, 0 ≤ k m) (hb_nn : ∀ m, 0 ≤ b m)
    (hk_sum : Summable k) (hk_le : ∑' m, k m ≤ W)
    (hq_ge : 1 ≤ q) (hkb_sum : Summable fun m => k m * b m)
    (hkbq_sum : Summable fun m => k m * b m ^ q) :
    (∑' m, k m * b m) ^ q ≤ W ^ (q - 1) * ∑' m, k m * b m ^ q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge
  have hW_nn : 0 ≤ W := (tsum_nonneg hk_nn).trans hk_le
  have hterm_nn : ∀ m, 0 ≤ k m * b m ^ q := fun m => mul_nonneg (hk_nn m) (Real.rpow_nonneg (hb_nn m) _)
  have hkb_nn : ∀ m, 0 ≤ k m * b m := fun m => mul_nonneg (hk_nn m) (hb_nn m)
  have hfin : ∀ F : Finset ℕ,
      (∑ m ∈ F, k m * b m) ^ q ≤ W ^ (q - 1) * ∑' m, k m * b m ^ q := fun F => by
    by_cases hq1 : q = 1
    · simp only [hq1, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      exact hkb_sum.sum_le_tsum F fun m _ => hkb_nn m
    · have hq_gt1 : 1 < q := lt_of_le_of_ne hq_ge (Ne.symm hq1)
      have hq1_ne : q - 1 ≠ 0 := by linarith
      have hconj : (q / (q - 1)).HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨by rw [one_lt_div (by linarith)]; linarith, ?_⟩
        field_simp [hq1_ne]; ring
      have hh := Real.inner_le_Lp_mul_Lq F
        (fun m => k m ^ (1 - q⁻¹)) (fun m => k m ^ q⁻¹ * b m) hconj
      have hrew : ∑ m ∈ F, k m ^ (1 - q⁻¹) * (k m ^ q⁻¹ * b m) = ∑ m ∈ F, k m * b m :=
        Finset.sum_congr rfl fun m _ => by
          by_cases hz : k m = 0
          · simp [hz, Real.zero_rpow (inv_ne_zero hq_pos.ne')]
          · rw [← mul_assoc, ← Real.rpow_add (lt_of_le_of_ne (hk_nn m) (Ne.symm hz)),
                sub_add_cancel, Real.rpow_one]
      have hpow1 : ∑ m ∈ F, |k m ^ (1 - q⁻¹)| ^ (q / (q - 1)) = ∑ m ∈ F, k m :=
        Finset.sum_congr rfl fun m _ => by
          rw [abs_of_nonneg (Real.rpow_nonneg (hk_nn m) _), ← Real.rpow_mul (hk_nn m),
              show (1 - q⁻¹) * (q / (q - 1)) = 1 by field_simp [hq_pos.ne', hq1_ne], Real.rpow_one]
      have hpow2 : ∑ m ∈ F, |k m ^ q⁻¹ * b m| ^ q = ∑ m ∈ F, k m * b m ^ q :=
        Finset.sum_congr rfl fun m _ => by
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hk_nn m) _) (hb_nn m)),
              Real.mul_rpow (Real.rpow_nonneg (hk_nn m) _) (hb_nn m),
              ← Real.rpow_mul (hk_nn m), inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
      have he1 : 1 / (q / (q - 1)) = 1 - q⁻¹ := by field_simp [hq_pos.ne', hq1_ne]
      have he2 : 1 / q = q⁻¹ := one_div q
      rw [hrew, hpow1, hpow2, he1, he2] at hh
      have hsk_nn : 0 ≤ ∑ m ∈ F, k m := Finset.sum_nonneg fun m _ => hk_nn m
      have hst_nn : 0 ≤ ∑ m ∈ F, k m * b m ^ q := Finset.sum_nonneg fun m _ => hterm_nn m
      have hraised := Real.rpow_le_rpow (Finset.sum_nonneg fun m _ => hkb_nn m) hh hq_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hsk_nn _) (Real.rpow_nonneg hst_nn _),
          ← Real.rpow_mul hsk_nn, ← Real.rpow_mul hst_nn,
          inv_mul_cancel₀ hq_pos.ne', Real.rpow_one,
          show (1 - q⁻¹) * q = q - 1 by field_simp [hq_pos.ne']] at hraised
      exact hraised.trans (mul_le_mul
        (Real.rpow_le_rpow hsk_nn ((hk_sum.sum_le_tsum F fun m _ => hk_nn m).trans hk_le) (by linarith))
        (hkbq_sum.sum_le_tsum F fun m _ => hterm_nn m)
        hst_nn (Real.rpow_nonneg hW_nn _))
  exact le_of_tendsto (hkb_sum.hasSum.rpow_const (Or.inr hq_pos.le)) (Filter.Eventually.of_forall hfin)

private theorem discrete_tail_memℓp_le {s : ℝ} (hs : 0 < s) (K : ℕ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {b : ℕ → ℝ} (hb : ∀ m, 0 ≤ b m) (hm : Memℓp b q) :
    let W : ℝ := (2 : ℝ) ^ ((K : ℝ) * s) * (1 - (2 : ℝ) ^ (-s))⁻¹
    let c : ℕ → ℝ := fun n =>
      ∑' m : ℕ, if n ≤ m + K then (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) * b m else 0
    (∀ n, 0 ≤ c n) ∧
    (∀ n, Summable fun m : ℕ =>
      if n ≤ m + K then (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) * b m else 0) ∧
    Memℓp c q ∧
    ∀ (hc : Memℓp c q),
      ‖(⟨c, hc⟩ : lp (fun _ : ℕ => ℝ) q)‖ ≤ W * ‖(⟨b, hm⟩ : lp (fun _ : ℕ => ℝ) q)‖ := by
  intro W c
  have hr_lt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hW_nn : 0 ≤ W :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (inv_nonneg.mpr (sub_nonneg.mpr hr_lt.le))
  let kern : ℕ → ℕ → ℝ := fun n m =>
    if n ≤ m + K then (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) else 0
  obtain ⟨hkern_nn, hrow_sum, hcol_sum⟩ := discrete_tail_kernel_sums hs K
  set B : ℝ := ‖(⟨b, hm⟩ : lp (fun _ : ℕ => ℝ) q)‖
  have hB_nn : 0 ≤ B := norm_nonneg _
  have hb_le_B : ∀ m : ℕ, b m ≤ B := fun m => by
    simpa only [Real.norm_of_nonneg (hb m)] using
      lp.norm_apply_le_norm (lt_of_lt_of_le zero_lt_one Fact.out).ne' ⟨b, hm⟩ m
  have hkb_sum : ∀ n : ℕ, Summable (fun m : ℕ => kern n m * b m) := fun n =>
    ((hrow_sum n).1.mul_right B).of_nonneg_of_le
      (fun m => mul_nonneg (hkern_nn n m) (hb m))
      fun m => mul_le_mul_of_nonneg_left (hb_le_B m) (hkern_nn n m)
  have hc_sum : ∀ n : ℕ, Summable fun m : ℕ =>
      if n ≤ m + K then (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) * b m else 0 := fun n =>
    (hkb_sum n).congr fun m => by dsimp [kern]; split_ifs <;> simp
  have hc_nn : ∀ n, 0 ≤ c n := fun n => tsum_nonneg fun m => by
    split_ifs <;> [exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hb m); exact le_rfl]
  have hc_eq : ∀ n, c n = ∑' m : ℕ, kern n m * b m := fun n =>
    tsum_congr fun m => by dsimp [kern]; split_ifs <;> simp
  by_cases hqt : q = ⊤
  · subst hqt
    have hle : ∀ n : ℕ, c n ≤ W * B := fun n => by
      rw [hc_eq n]
      calc ∑' m : ℕ, kern n m * b m
          ≤ ∑' m : ℕ, kern n m * B :=
            (hkb_sum n).tsum_le_tsum
              (fun m => mul_le_mul_of_nonneg_left (hb_le_B m) (hkern_nn n m))
              ((hrow_sum n).1.mul_right B)
        _ = (∑' m : ℕ, kern n m) * B := tsum_mul_right
        _ ≤ W * B := mul_le_mul_of_nonneg_right (hrow_sum n).2 hB_nn
    have hc_mem : Memℓp c ⊤ := memℓp_infty ⟨W * B, by
      rintro _ ⟨n, rfl⟩; dsimp only; rw [Real.norm_of_nonneg (hc_nn n)]; exact hle n⟩
    exact ⟨hc_nn, hc_sum, hc_mem, fun _ => lp.norm_le_of_forall_le (mul_nonneg hW_nn hB_nn)
      fun n => by dsimp only; rw [Real.norm_of_nonneg (hc_nn n)]; exact hle n⟩
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hqt
    have hq_ge : 1 ≤ q.toReal := by
      have := ENNReal.toReal_mono hqt (Fact.out : (1 : ℝ≥0∞) ≤ q)
      rwa [ENNReal.toReal_one] at this
    have hbq_sum : Summable (fun m : ℕ => b m ^ q.toReal) :=
      ((memℓp_gen_iff hq_pos).mp hm).congr fun m => by simp [Real.norm_of_nonneg (hb m)]
    have hkbq_nn : ∀ n m : ℕ, 0 ≤ kern n m * b m ^ q.toReal := fun n m =>
      mul_nonneg (hkern_nn n m) (Real.rpow_nonneg (hb m) _)
    have hkbq_sum : ∀ n : ℕ, Summable (fun m : ℕ => kern n m * b m ^ q.toReal) := fun n =>
      ((hrow_sum n).1.mul_right (B ^ q.toReal)).of_nonneg_of_le (hkbq_nn n) fun m =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb m) (hb_le_B m) hq_pos.le) (hkern_nn n m)
    have hc_pow : ∀ n : ℕ, c n ^ q.toReal ≤ W ^ (q.toReal - 1) * ∑' m : ℕ, kern n m * b m ^ q.toReal :=
      fun n => by
        rw [hc_eq n]
        exact discrete_tail_rpow_le (hkern_nn n) hb (hrow_sum n).1 (hrow_sum n).2 hq_ge
          (hkb_sum n) (hkbq_sum n)
    have hcol_bound : ∀ F : Finset ℕ,
        ∑ n ∈ F, ∑' m : ℕ, kern n m * b m ^ q.toReal ≤ W * ∑' m : ℕ, b m ^ q.toReal := fun F => by
      calc ∑ n ∈ F, ∑' m : ℕ, kern n m * b m ^ q.toReal
          = ∑' m : ℕ, ∑ n ∈ F, kern n m * b m ^ q.toReal :=
            (Summable.tsum_finsetSum fun n _ => hkbq_sum n).symm
        _ ≤ ∑' m : ℕ, W * b m ^ q.toReal :=
            (summable_sum fun n _ => hkbq_sum n).tsum_le_tsum
              (fun m => by
                rw [← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right
                  (((hcol_sum m).1.sum_le_tsum F fun _ _ => hkern_nn _ m).trans (hcol_sum m).2)
                  (Real.rpow_nonneg (hb m) _)) (hbq_sum.mul_left W)
        _ = W * ∑' m : ℕ, b m ^ q.toReal := tsum_mul_left
    have hrow_tsum_sum : Summable (fun n : ℕ => ∑' m : ℕ, kern n m * b m ^ q.toReal) :=
      summable_of_sum_le (fun _ => tsum_nonneg fun m => hkbq_nn _ m) hcol_bound
    have hRHS_le : ∑' n : ℕ, ∑' m : ℕ, kern n m * b m ^ q.toReal ≤ W * B ^ q.toReal := by
      have hts := hasSum_le_of_sum_le hrow_tsum_sum.hasSum hcol_bound
      refine hts.trans_eq ?_
      congr 1
      have hB := lp.norm_rpow_eq_tsum hq_pos ⟨b, hm⟩
      exact (tsum_congr fun m => by
        change b m ^ q.toReal = ‖b m‖ ^ q.toReal
        rw [Real.norm_of_nonneg (hb m)]).trans hB.symm
    have hc_pow_sum : Summable (fun n : ℕ => c n ^ q.toReal) :=
      (hrow_tsum_sum.mul_left (W ^ (q.toReal - 1))).of_nonneg_of_le
        (fun n => Real.rpow_nonneg (hc_nn n) _) hc_pow
    have hc_mem : Memℓp c q := (memℓp_gen_iff hq_pos).mpr
      (hc_pow_sum.congr fun n => by simp [Real.norm_of_nonneg (hc_nn n)])
    refine ⟨hc_nn, hc_sum, hc_mem, fun _ => ?_⟩
    have hts : ‖(⟨c, hc_mem⟩ : lp (fun _ : ℕ => ℝ) q)‖ ^ q.toReal ≤ (W * B) ^ q.toReal := by
      rw [lp.norm_rpow_eq_tsum hq_pos ⟨c, hc_mem⟩]
      calc ∑' n : ℕ, ‖c n‖ ^ q.toReal
          = ∑' n : ℕ, c n ^ q.toReal := tsum_congr fun n => by simp [Real.norm_of_nonneg (hc_nn n)]
        _ ≤ W ^ (q.toReal - 1) * ∑' n : ℕ, ∑' m : ℕ, kern n m * b m ^ q.toReal := by
            rw [← tsum_mul_left]
            exact hc_pow_sum.tsum_le_tsum hc_pow (hrow_tsum_sum.mul_left _)
        _ ≤ W ^ (q.toReal - 1) * (W * B ^ q.toReal) :=
            mul_le_mul_of_nonneg_left hRHS_le (Real.rpow_nonneg hW_nn _)
        _ = (W * B) ^ q.toReal := by
            rw [Real.mul_rpow hW_nn hB_nn, ← mul_assoc]
            congr 1
            by_cases hW0 : W = 0
            · rw [hW0, mul_zero, Real.zero_rpow hq_pos.ne']
            · rw [show W ^ (q.toReal - 1) * W = W ^ (q.toReal - 1) * W ^ (1 : ℝ) by rw [Real.rpow_one],
                  ← Real.rpow_add (lt_of_le_of_ne hW_nn (Ne.symm hW0)), sub_add_cancel]
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hW_nn hB_nn) hq_pos).mp hts

/-! ## Paraproduct and Remainder Continuity Theorems (BCD Thms. 2.82 & 2.85) -/

private theorem eLpNorm_mul_le_top_mul {d : ℕ} {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (p : ℝ≥0∞) :
    eLpNorm (fun x => f x * g x) p volume ≤ eLpNorm f ⊤ volume * eLpNorm g p volume := by
  have hle : ∀ᵐ x ∂volume, ‖f x * g x‖ₑ ≤ eLpNorm f ⊤ volume * ‖g x‖ₑ := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
    rw [enorm_mul, eLpNorm_exponent_top hf]
    exact mul_le_mul_of_nonneg_right hx bot_le
  change eLpNorm (f * g) p volume ≤ eLpNorm f ⊤ volume * eLpNorm g p volume
  by_cases hpt : p = ⊤
  · subst hpt
    rw [eLpNorm_exponent_top (hf.mul hg), eLpNorm_exponent_top hg]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    filter_upwards [hle, ae_le_eLpNormEssSup (f := g) (μ := volume)] with x h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 bot_le)
  · by_cases hp0 : p = 0
    · subst hp0; rw [eLpNorm_exponent_zero (hf.mul hg)]; exact bot_le
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hf.mul hg),
          eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hg]
      simp_rw [one_div, Pi.mul_apply]
      calc (∫⁻ x, ‖f x * g x‖ₑ ^ p.toReal) ^ p.toReal⁻¹
          ≤ (∫⁻ x, (eLpNorm f ⊤ volume * ‖g x‖ₑ) ^ p.toReal) ^ p.toReal⁻¹ :=
            ENNReal.rpow_le_rpow (lintegral_mono_ae (hle.mono fun _ h =>
              ENNReal.rpow_le_rpow h hp_pos.le)) (by positivity)
        _ = (eLpNorm f ⊤ volume ^ p.toReal * ∫⁻ x, ‖g x‖ₑ ^ p.toReal) ^ p.toReal⁻¹ := by
            congr 1; simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
            exact lintegral_const_mul'' _ (hg.enorm.pow_const _)
        _ = eLpNorm f ⊤ volume * (∫⁻ x, ‖g x‖ₑ ^ p.toReal) ^ p.toReal⁻¹ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]

private theorem sum_besovSeq_idx_le_offsets {d : ℕ} (s : ℝ) (p : ℝ≥0∞)
    (v : (Fin d → ℤ) → ℂ) (n : ℕ) :
    let ℓ : ℤ := (n : ℤ) - 1
    let idx : Finset ℕ := (Finset.Icc (max 1 (ℓ - 1)) (ℓ + 3)).image fun j => (j - 1).toNat
    ∑ r ∈ idx, besovSeq d s p v (r + 2) ≤
      ∑ δ ∈ ({-1, 0, 1, 2, 3} : Finset ℤ),
        if 0 ≤ (n : ℤ) + δ then besovSeq d s p v ((n : ℤ) + δ).toNat else 0 := by
  intro ℓ idx
  have hinj : idx.image (fun r => ((r + 2 : ℕ) : ℤ) - (n : ℤ)) ⊆
      ({-1, 0, 1, 2, 3} : Finset ℤ) := by
    intro δ hδ
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hδ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    simp only [Finset.mem_Icc] at hj
    have h1 : 1 ≤ j := le_trans (le_max_left _ _) hj.1
    have h2 : (n : ℤ) - 2 ≤ j := by
      have := le_trans (le_max_right _ _) hj.1; dsimp [ℓ] at this; omega
    have h3 : j ≤ (n : ℤ) + 2 := by have := hj.2; dsimp [ℓ] at this; omega
    have h4 : (((j - 1).toNat + 2 : ℕ) : ℤ) = j + 1 := by
      rw [Nat.cast_add, Nat.cast_ofNat, Int.toNat_of_nonneg (by omega)]; ring
    rw [h4]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hsum_eq : ∑ r ∈ idx, besovSeq d s p v (r + 2) =
      ∑ δ ∈ idx.image (fun r => ((r + 2 : ℕ) : ℤ) - (n : ℤ)),
        if 0 ≤ (n : ℤ) + δ then besovSeq d s p v ((n : ℤ) + δ).toNat else 0 := by
    symm
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ite_eq_left (by omega)]; congr 2; omega
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => by
    split_ifs <;> [exact besovSeq_nonneg _ _ _ _ _; exact le_rfl]

private theorem shift_besovSeq_lp_norm_le {d : ℕ} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (v : PeriodicBesov d s p q) (δ : ℤ) :
    Memℓp (fun n : ℕ => if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat else 0) q ∧
    ∀ hm, ‖(⟨fun n : ℕ => if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat else 0, hm⟩ :
      lp (fun _ : ℕ => ℝ) q)‖ ≤ ‖v‖ := by
  let a : ℕ → ℝ := fun n => if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat else 0
  have ha_nn : ∀ n, 0 ≤ a n := fun n => by
    dsimp [a]; split_ifs <;> [exact besovSeq_nonneg _ _ _ _ _; exact le_rfl]
  by_cases hqt : q = ⊤
  · subst hqt
    have hle : ∀ n, a n ≤ ‖v‖ := fun n => by
      dsimp [a]; split_ifs
      · exact PeriodicBesov.besovSeq_le_norm v _
      · exact norm_nonneg v
    have hm : Memℓp a ⊤ := memℓp_infty ⟨‖v‖, by
      rintro _ ⟨n, rfl⟩; dsimp only; rw [Real.norm_of_nonneg (ha_nn n)]; exact hle n⟩
    exact ⟨hm, fun _ => lp.norm_le_of_forall_le (norm_nonneg v) fun n => by
      dsimp only; rw [Real.norm_of_nonneg (ha_nn n)]; exact hle n⟩
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hqt
    have hv_sum : Summable (fun m : ℕ => besovSeq d s p v.coeff m ^ q.toReal) :=
      ((memℓp_gen_iff hq_pos).mp v.memℓp).congr fun m => by
        simp [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
    have hfin : ∀ F : Finset ℕ, ∑ n ∈ F, a n ^ q.toReal ≤ ‖v‖ ^ q.toReal := fun F => by
      let G : Finset ℕ := F.filter fun n : ℕ => 0 ≤ (n : ℤ) + δ
      calc ∑ n ∈ F, a n ^ q.toReal
          = ∑ n ∈ G, besovSeq d s p v.coeff ((n : ℤ) + δ).toNat ^ q.toReal := by
            rw [show (∑ n ∈ F, a n ^ q.toReal) = ∑ n ∈ F,
                if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat ^ q.toReal else 0 from
              Finset.sum_congr rfl fun n _ => by dsimp [a]; split_ifs <;> simp [Real.zero_rpow hq_pos.ne']]
            exact (Finset.sum_filter _ _).symm
        _ = ∑ m ∈ G.image (fun n : ℕ => ((n : ℤ) + δ).toNat), besovSeq d s p v.coeff m ^ q.toReal := by
            rw [Finset.sum_image]
            intro n₁ hn₁ n₂ hn₂ h
            simp only [G, Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
            dsimp only at h
            have h1 := Int.toNat_of_nonneg hn₁.2
            have h2 := Int.toNat_of_nonneg hn₂.2
            omega
        _ ≤ ∑' m : ℕ, besovSeq d s p v.coeff m ^ q.toReal :=
            hv_sum.sum_le_tsum _ fun _ _ => Real.rpow_nonneg (besovSeq_nonneg _ _ _ _ _) _
        _ = ‖v‖ ^ q.toReal := by
            rw [PeriodicBesov.norm_eq_tsum_rpow hqt v,
                ← Real.rpow_mul (tsum_nonneg fun _ => Real.rpow_nonneg (besovSeq_nonneg _ _ _ _ _) _),
                inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
    have ha_sum : Summable (fun n : ℕ => ‖a n‖ ^ q.toReal) :=
      summable_of_sum_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) fun F => by
        simpa only [Real.norm_of_nonneg (ha_nn _)] using hfin F
    have hm : Memℓp a q := (memℓp_gen_iff hq_pos).mpr ha_sum
    refine ⟨hm, fun _ => ?_⟩
    have hts : ‖(⟨a, hm⟩ : lp (fun _ : ℕ => ℝ) q)‖ ^ q.toReal ≤ ‖v‖ ^ q.toReal := by
      rw [lp.norm_rpow_eq_tsum hq_pos ⟨a, hm⟩]
      exact hasSum_le_of_sum_le ha_sum.hasSum fun F => by
        simpa only [Real.norm_of_nonneg (ha_nn _)] using hfin F
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg v) hq_pos).mp hts

/-- Explicit constant for the Bony paraproduct `T : L^∞ × B^s_{p,q} → B^s_{p,q}`. -/
def bonyParaproductLinfConst (d : ℕ) (s : ℝ) : ℝ :=
  5 * lpKernelConst d ^ 2 * (2 : ℝ) ^ (3 * |s|)

/-- **Bony Paraproduct Continuity (BCD Thm. 2.82, `t = 0`)**:
`T : L^∞(𝕋^d) →L[ℂ] B^s_{p,q}(𝕋^d) →L[ℂ] B^s_{p,q}(𝕋^d)` for all `d : ℕ`, `s : ℝ`, and
`1 ≤ p, q ≤ ∞`. -/
def bonyParaproductLinfCLM (d : ℕ) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
      PeriodicBesov d s p q →L[ℂ] PeriodicBesov d s p q :=
  let C : ℝ := bonyParaproductLinfConst d s
  have hC_nn : 0 ≤ C := by unfold C bonyParaproductLinfConst; positivity
  have hterm : ∀ (u : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))))
      (v : PeriodicBesov d s p q) (n : ℕ),
      besovSeq d s p (bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff) n ≤
        (lpKernelConst d ^ 2 * (2 : ℝ) ^ (3 * |s|) * ‖u‖) *
          ∑ δ ∈ ({-1, 0, 1, 2, 3} : Finset ℤ),
            if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat else 0 := by
    intro u v n
    let ℓ : ℤ := (n : ℤ) - 1
    let idx : Finset ℕ := (Finset.Icc (max 1 (ℓ - 1)) (ℓ + 3)).image fun j => (j - 1).toNat
    have hbp := blockPoly_bonyParaproductCoeff n (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff
    unfold besovSeq blockLpNorm
    rw [hbp]
    have htri : eLpNorm (⇑(∑ r ∈ idx,
          blockPoly d ℓ (UnitAddTorus.mFourierCoeff
            (⇑(paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff))))) p volume ≤
        ∑ r ∈ idx, eLpNorm
          (⇑(blockPoly d ℓ (UnitAddTorus.mFourierCoeff
            (⇑(paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff))))) p volume := by
      have hcoe : (⇑(∑ r ∈ idx,
          blockPoly d ℓ (UnitAddTorus.mFourierCoeff
            (⇑(paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff)))) :
          UnitAddTorus (Fin d) → ℂ) =
        ∑ r ∈ idx, ⇑(blockPoly d ℓ (UnitAddTorus.mFourierCoeff
          (⇑(paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff)))) := by
        ext x; simp
      rw [hcoe]
      exact eLpNorm_sum_le Fact.out
    have hfin_r : ∀ r ∈ idx,
        (eLpNorm (⇑(blockPoly d ℓ (UnitAddTorus.mFourierCoeff
            (⇑(paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff))))) p volume).toReal ≤
          lpKernelConst d ^ 2 * ‖u‖ * blockLpNorm d p v.coeff (r + 2) := by
      intro r _
      have hm_para : MemLp (⇑(paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff))
          p volume :=
        MemLp.of_bound (paraproductTerm _ _ _ _).continuous.aestronglyMeasurable
          ‖paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff‖
          (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm _ x)
      have h1 := eLpNorm_blockPoly_mFourierCoeff_le ℓ Fact.out hm_para
      have h2 := eLpNorm_mul_le_top_mul
        (lowPoly d (((r : ℤ) + 1) - 1) (UnitAddTorus.mFourierCoeff (⇑u))).continuous.aestronglyMeasurable
        (blockPoly d ((r : ℤ) + 1) v.coeff).continuous.aestronglyMeasurable p
      have h3 := eLpNorm_lowPoly_mFourierCoeff_le (((r : ℤ) + 1) - 1) le_top (Lp.memLp u)
      have hcomb := h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_right h3 bot_le)) bot_le)
      have hfin_u : eLpNorm (⇑u) ⊤ volume ≠ ⊤ := (Lp.eLpNorm_lt_top u).ne
      have hfin_v : eLpNorm (⇑(blockPoly d ((r : ℤ) + 1) v.coeff)) p volume ≠ ⊤ :=
        eLpNorm_continuous_ne_top _ p
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_u) hfin_v)) hcomb
      refine hto.trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (lpKernelConst_nonneg d), ← Lp.norm_def]
      have hidx : (((r + 2 : ℕ) : ℤ) - 1) = (r : ℤ) + 1 := by omega
      simp only [blockLpNorm, hidx]; ring
    have htri_real :
        (eLpNorm (⇑(∑ r ∈ idx, blockPoly d ℓ (UnitAddTorus.mFourierCoeff
          (⇑(paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff))))) p volume).toReal ≤
        ∑ r ∈ idx, lpKernelConst d ^ 2 * ‖u‖ * blockLpNorm d p v.coeff (r + 2) := by
      have hfin_s : (∑ r ∈ idx, eLpNorm (⇑(blockPoly d ℓ (UnitAddTorus.mFourierCoeff
          (⇑(paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff))))) p volume) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun r _ => eLpNorm_continuous_ne_top _ p
      exact (ENNReal.toReal_mono hfin_s htri).trans
        (by rw [ENNReal.toReal_sum (fun r _ => eLpNorm_continuous_ne_top _ p)]
            exact Finset.sum_le_sum hfin_r)
    calc (2 : ℝ) ^ (((n : ℝ) - 1) * s) * _
        ≤ (2 : ℝ) ^ (((n : ℝ) - 1) * s) *
            ∑ r ∈ idx, lpKernelConst d ^ 2 * ‖u‖ * blockLpNorm d p v.coeff (r + 2) :=
          mul_le_mul_of_nonneg_left htri_real (by positivity)
      _ ≤ (lpKernelConst d ^ 2 * (2 : ℝ) ^ (3 * |s|) * ‖u‖) *
            ∑ r ∈ idx, besovSeq d s p v.coeff (r + 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun r hr => ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          simp only [Finset.mem_Icc] at hj
          have hdiff : |(n : ℝ) - (((j - 1).toNat + 2 : ℕ) : ℝ)| ≤ 3 := by
            have hj' : ((j - 1).toNat + 2 : ℤ) = j + 1 := by omega
            have h1 : |(n : ℤ) - ((j - 1).toNat + 2 : ℤ)| ≤ 3 := by
              rw [hj', abs_le]; omega
            exact_mod_cast h1
          have hpow : (2 : ℝ) ^ (((n : ℝ) - 1) * s) ≤
              (2 : ℝ) ^ (3 * |s|) * (2 : ℝ) ^ (((((j - 1).toNat + 2 : ℕ) : ℝ) - 1) * s) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h1 : ((n : ℝ) - (((j - 1).toNat + 2 : ℕ) : ℝ)) * s ≤ 3 * |s| := by
              calc _ ≤ |((n : ℝ) - (((j - 1).toNat + 2 : ℕ) : ℝ)) * s| := le_abs_self _
                _ = |(n : ℝ) - (((j - 1).toNat + 2 : ℕ) : ℝ)| * |s| := abs_mul _ _
                _ ≤ 3 * |s| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg s)
            linarith
          unfold besovSeq
          calc (2 : ℝ) ^ (((n : ℝ) - 1) * s) *
                  (lpKernelConst d ^ 2 * ‖u‖ * blockLpNorm d p v.coeff ((j - 1).toNat + 2))
              ≤ ((2 : ℝ) ^ (3 * |s|) * (2 : ℝ) ^ (((((j - 1).toNat + 2 : ℕ) : ℝ) - 1) * s)) *
                  (lpKernelConst d ^ 2 * ‖u‖ * blockLpNorm d p v.coeff ((j - 1).toNat + 2)) :=
                mul_le_mul_of_nonneg_right hpow
                  (mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg u)) (blockLpNorm_nonneg _ _ _ _))
            _ = _ := by ring
      _ ≤ (lpKernelConst d ^ 2 * (2 : ℝ) ^ (3 * |s|) * ‖u‖) *
            ∑ δ ∈ ({-1, 0, 1, 2, 3} : Finset ℤ),
              if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat else 0 :=
          mul_le_mul_of_nonneg_left (sum_besovSeq_idx_le_offsets s p v.coeff n) (by positivity)
  have hmem_and_norm : ∀ (u : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))))
      (v : PeriodicBesov d s p q),
      Memℓp (besovSeq d s p (bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff)) q ∧
      ∀ hm, ‖(⟨besovSeq d s p (bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff), hm⟩ :
        lp (fun _ : ℕ => ℝ) q)‖ ≤ C * ‖u‖ * ‖v‖ := by
    intro u v
    let S : Finset ℤ := {-1, 0, 1, 2, 3}
    let sh : ℤ → lp (fun _ : ℕ => ℝ) q := fun δ =>
      ⟨fun n => if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat else 0,
        (shift_besovSeq_lp_norm_le v δ).1⟩
    let dom : lp (fun _ : ℕ => ℝ) q := (lpKernelConst d ^ 2 * (2 : ℝ) ^ (3 * |s|) * ‖u‖) • ∑ δ ∈ S, sh δ
    have hdom_le : ∀ n, besovSeq d s p
        (bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff) n ≤ dom n := fun n => by
      dsimp only [dom, sh, S]
      rw [lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact hterm u v n
    have hm : Memℓp (besovSeq d s p (bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff)) q :=
      dom.2.mono fun n => by
        rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ n)]
        exact hdom_le n
    refine ⟨hm, fun _ => ?_⟩
    calc ‖(⟨besovSeq d s p (bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff), hm⟩ :
            lp (fun _ : ℕ => ℝ) q)‖
        ≤ ‖dom‖ := lp.norm_mono (lt_of_lt_of_le zero_lt_one Fact.out).ne' fun n => by
            change ‖besovSeq d s p (bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff) n‖ ≤
              ‖dom n‖
            rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ n)]
            exact (hdom_le n).trans (Real.le_norm_self _)
      _ ≤ (lpKernelConst d ^ 2 * (2 : ℝ) ^ (3 * |s|) * ‖u‖) * ∑ δ ∈ S, ‖sh δ‖ := by
          dsimp [dom]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_sum_le S sh) (by positivity)
      _ ≤ (lpKernelConst d ^ 2 * (2 : ℝ) ^ (3 * |s|) * ‖u‖) * (5 * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ δ ∈ S, ‖sh δ‖ ≤ ∑ _δ ∈ S, ‖v‖ :=
                Finset.sum_le_sum fun δ _ => (shift_besovSeq_lp_norm_le v δ).2 _
            _ = 5 * ‖v‖ := by simp [S]
      _ = C * ‖u‖ * ‖v‖ := by dsimp [C, bonyParaproductLinfConst]; ring
  have hadd_u : ∀ (u₁ u₂ : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))))
      (v : PeriodicBesov d s p q) (ξ : Fin d → ℤ),
      bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑(u₁ + u₂))) v.coeff ξ =
        bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u₁)) v.coeff ξ +
        bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u₂)) v.coeff ξ := by
    intro u₁ u₂ v ξ
    have hc_add : UnitAddTorus.mFourierCoeff (⇑(u₁ + u₂)) =
        UnitAddTorus.mFourierCoeff (⇑u₁) + UnitAddTorus.mFourierCoeff (⇑u₂) := by
      funext k; exact congr_arg (fun g => g.coeff k) ((ofLpCLM d ⊤).map_add u₁ u₂)
    rw [hc_add]
    have hfin : ∀ (u : (Fin d → ℤ) → ℂ),
        Summable (fun r : ℕ => UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v.coeff)) ξ) :=
      fun u => summable_of_ne_finset_zero (s := Finset.range (⌈4 * ‖intFreq ξ‖⌉₊ + 2)) fun r hr => by
        simp only [Finset.mem_range, not_lt] at hr
        refine mFourierCoeff_paraproductTerm_eq_zero (by omega) u v.coeff (Or.inl ?_)
        have h1 : 4 * ‖intFreq ξ‖ ≤ (⌈4 * ‖intFreq ξ‖⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈4 * ‖intFreq ξ‖⌉₊ : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have h3 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((r : ℤ) + 1) := by
          have : r + 1 ≤ 2 ^ (r + 1) := Nat.le_of_lt Nat.lt_two_pow_self
          have : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast this
          rwa [← zpow_natCast, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by omega] at this
        linarith
    unfold bonyParaproductCoeff
    rw [← (hfin _).tsum_add (hfin _)]
    refine tsum_congr fun r => ?_
    simp_rw [mFourierCoeff_paraproductTerm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by simp only [Pi.add_apply]; ring
  have hsmul_u : ∀ (a : ℂ) (u : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))))
      (v : PeriodicBesov d s p q) (ξ : Fin d → ℤ),
      bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑(a • u))) v.coeff ξ =
        a * bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff ξ := by
    intro a u v ξ
    have hc_smul : UnitAddTorus.mFourierCoeff (⇑(a • u)) = a • UnitAddTorus.mFourierCoeff (⇑u) := by
      funext k; exact congr_arg (fun g => g.coeff k) ((ofLpCLM d ⊤).map_smul a u)
    rw [hc_smul]; unfold bonyParaproductCoeff; rw [← tsum_mul_left]
    refine tsum_congr fun r => ?_
    simp_rw [mFourierCoeff_paraproductTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hadd_v : ∀ (u : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))))
      (v₁ v₂ : PeriodicBesov d s p q) (ξ : Fin d → ℤ),
      bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) (v₁ + v₂).coeff ξ =
        bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v₁.coeff ξ +
        bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v₂.coeff ξ := by
    intro u v₁ v₂ ξ
    have hfin : ∀ (v : (Fin d → ℤ) → ℂ),
        Summable (fun r : ℕ => UnitAddTorus.mFourierCoeff
          (⇑(paraproductTerm d ((r : ℤ) + 1) (UnitAddTorus.mFourierCoeff (⇑u)) v)) ξ) :=
      fun v => summable_of_ne_finset_zero (s := Finset.range (⌈4 * ‖intFreq ξ‖⌉₊ + 2)) fun r hr => by
        simp only [Finset.mem_range, not_lt] at hr
        refine mFourierCoeff_paraproductTerm_eq_zero (by omega) _ v (Or.inl ?_)
        have h1 : 4 * ‖intFreq ξ‖ ≤ (⌈4 * ‖intFreq ξ‖⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈4 * ‖intFreq ξ‖⌉₊ : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have h3 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((r : ℤ) + 1) := by
          have : r + 1 ≤ 2 ^ (r + 1) := Nat.le_of_lt Nat.lt_two_pow_self
          have : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast this
          rwa [← zpow_natCast, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by omega] at this
        linarith
    unfold bonyParaproductCoeff
    rw [← (hfin _).tsum_add (hfin _)]
    refine tsum_congr fun r => ?_
    simp_rw [mFourierCoeff_paraproductTerm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by simp only [PeriodicBesov.coeff_add]; ring
  have hsmul_v : ∀ (u : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))))
      (a : ℂ) (v : PeriodicBesov d s p q) (ξ : Fin d → ℤ),
      bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) (a • v).coeff ξ =
        a * bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff ξ := by
    intro u a v ξ
    unfold bonyParaproductCoeff; rw [← tsum_mul_left]
    refine tsum_congr fun r => ?_
    simp_rw [mFourierCoeff_paraproductTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [PeriodicBesov.coeff_smul]; ring
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v =>
            ⟨bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff, (hmem_and_norm u v).1⟩
          map_add' := fun v₁ v₂ => by ext ξ; exact hadd_v u v₁ v₂ ξ
          map_smul' := fun a v => by ext ξ; exact hsmul_v u a v ξ }
      map_add' := fun u₁ u₂ => by ext v ξ; exact hadd_u u₁ u₂ v ξ
      map_smul' := fun a u => by ext v ξ; exact hsmul_u a u v ξ }
    C fun u v => (hmem_and_norm u v).2 _

@[simp]
theorem coeff_bonyParaproductLinfCLM {d : ℕ} (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d)))) (v : PeriodicBesov d s p q)
    (ξ : Fin d → ℤ) :
    (bonyParaproductLinfCLM d s p q u v).coeff ξ =
      bonyParaproductCoeff d (UnitAddTorus.mFourierCoeff (⇑u)) v.coeff ξ := rfl

theorem norm_bonyParaproductLinfCLM_le {d : ℕ} (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d)))) (v : PeriodicBesov d s p q) :
    ‖bonyParaproductLinfCLM d s p q u v‖ ≤ bonyParaproductLinfConst d s * ‖u‖ * ‖v‖ := by
  have hC : 0 ≤ bonyParaproductLinfConst d s := by unfold bonyParaproductLinfConst; positivity
  unfold bonyParaproductLinfCLM
  exact (ContinuousLinearMap.le_opNorm₂ _ u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous₂_norm_le _ hC _) (norm_nonneg u))
      (norm_nonneg v))

/-- Explicit constant for the negative-regularity Bony paraproduct
`T : B^t_{∞,∞} × B^s_{p,q} → B^{s+t}_{p,q}` (`t < 0`). -/
def bonyParaproductNegConst (d : ℕ) (t s : ℝ) : ℝ :=
  5 * lpKernelConst d * (2 : ℝ) ^ (2 * (-t)) * (1 - (2 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (3 * |s + t|)

/-- **Bony Paraproduct Continuity (BCD Thm. 2.82, `t < 0`)**:
`T : B^t_{∞,∞}(𝕋^d) →L[ℂ] B^s_{p,q}(𝕋^d) →L[ℂ] B^{s+t}_{p,q}(𝕋^d)` for all `t < 0`, `s : ℝ`, and
`1 ≤ p, q ≤ ∞`. -/
def bonyParaproductNegCLM (d : ℕ) {t : ℝ} (ht : t < 0) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    PeriodicBesov d t ⊤ ⊤ →L[ℂ] PeriodicBesov d s p q →L[ℂ] PeriodicBesov d (s + t) p q :=
  let Gt : ℝ := (2 : ℝ) ^ (2 * (-t)) * (1 - (2 : ℝ) ^ t)⁻¹
  let C : ℝ := bonyParaproductNegConst d t s
  have h2t_lt : (2 : ℝ) ^ t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ht
  have hGt_nn : 0 ≤ Gt := mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr h2t_lt.le))
  have hlow_bound : ∀ (u : PeriodicBesov d t ⊤ ⊤) (r : ℕ),
      (eLpNorm (⇑(lowPoly d (r : ℤ) u.coeff)) ⊤ volume).toReal ≤
        Gt * (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) - 1) * 0 + Gt * (2 : ℝ) ^ (-(((r + 2 : ℕ) : ℝ) - 1) * t) * ‖u‖ := by
    intro u r
    simp only [mul_zero, zero_add]
    have hlow_eq : lowPoly d (r : ℤ) u.coeff =
        ∑ m ∈ Finset.range (r + 1), blockPoly d ((m : ℤ) - 1) u.coeff := by
      ext x
      simp only [lowPoly, blockPoly, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      calc ∑ k ∈ blockCube d (r : ℤ), (lowSymbol d (r : ℤ) (intFreq k) : ℂ) * u.coeff k *
              UnitAddTorus.mFourier k x
          = ∑ k ∈ blockCube d (r : ℤ), (∑ m ∈ Finset.range (r + 1),
              (dyadicSymbol d ((m : ℤ) - 1) (intFreq k) : ℂ)) * u.coeff k *
              UnitAddTorus.mFourier k x := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 2; rw [← Complex.ofReal_sum]; congr 1
            rw [← sum_dyadicSymbol_Ico]
            refine Finset.sum_bij (fun j _ => (j + 1).toNat) ?_ ?_ ?_ fun j hj => ?_
            · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
            · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
            · intro m hm; simp only [Finset.mem_range] at hm
              exact ⟨(m : ℤ) - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
            · simp only [Finset.mem_Ico] at hj; congr 1; omega
        _ = ∑ m ∈ Finset.range (r + 1), ∑ k ∈ blockCube d (r : ℤ),
              (dyadicSymbol d ((m : ℤ) - 1) (intFreq k) : ℂ) * u.coeff k *
              UnitAddTorus.mFourier k x := by
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        _ = ∑ m ∈ Finset.range (r + 1), ∑ k ∈ blockCube d ((m : ℤ) - 1),
              (dyadicSymbol d ((m : ℤ) - 1) (intFreq k) : ℂ) * u.coeff k *
              UnitAddTorus.mFourier k x := by
            refine Finset.sum_congr rfl fun m hm => ?_
            simp only [Finset.mem_range] at hm
            symm; refine Finset.sum_subset ?_ fun k _ hk => ?_
            · intro k hk; unfold blockCube at hk ⊢; rw [mem_freqCube_iff] at hk ⊢; intro i
              refine (hk i).trans ?_
              rw [Int.toNat_natCast]
              have hp : 2 ^ (((m : ℤ) - 1).toNat) ≤ 2 ^ r :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast Nat.mul_le_mul_left 3 hp
            · have hz : dyadicSymbol d ((m : ℤ) - 1) (intFreq k) = 0 := by
                by_contra hne; exact hk (mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hne)
              simp [hz]
    rw [hlow_eq]
    have htri : eLpNorm (⇑(∑ m ∈ Finset.range (r + 1), blockPoly d ((m : ℤ) - 1) u.coeff)) ⊤ volume ≤
        ∑ m ∈ Finset.range (r + 1), eLpNorm (⇑(blockPoly d ((m : ℤ) - 1) u.coeff)) ⊤ volume := by
      have hcoe : (⇑(∑ m ∈ Finset.range (r + 1), blockPoly d ((m : ℤ) - 1) u.coeff) :
          UnitAddTorus (Fin d) → ℂ) =
        ∑ m ∈ Finset.range (r + 1), ⇑(blockPoly d ((m : ℤ) - 1) u.coeff) := by
        ext x; simp
      rw [hcoe]
      exact eLpNorm_sum_le (le_top : 1 ≤ (⊤ : ℝ≥0∞))
    have hfin_s : (∑ m ∈ Finset.range (r + 1), eLpNorm (⇑(blockPoly d ((m : ℤ) - 1) u.coeff)) ⊤ volume) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun m _ => eLpNorm_continuous_ne_top _ ⊤
    have hsum_le : (eLpNorm (⇑(∑ m ∈ Finset.range (r + 1), blockPoly d ((m : ℤ) - 1) u.coeff)) ⊤ volume).toReal ≤
        ∑ m ∈ Finset.range (r + 1), blockLpNorm d ⊤ u.coeff m :=
      (ENNReal.toReal_mono hfin_s htri).trans_eq
        (ENNReal.toReal_sum fun m _ => eLpNorm_continuous_ne_top _ ⊤)
    refine hsum_le.trans ?_
    calc ∑ m ∈ Finset.range (r + 1), blockLpNorm d ⊤ u.coeff m
        ≤ ∑ m ∈ Finset.range (r + 1), (2 : ℝ) ^ (-(((m : ℝ) - 1) * t)) * ‖u‖ := by
          refine Finset.sum_le_sum fun m _ => ?_
          have heq : blockLpNorm d ⊤ u.coeff m =
              (2 : ℝ) ^ (-(((m : ℝ) - 1) * t)) * besovSeq d t ⊤ u.coeff m := by
            unfold besovSeq; rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              neg_add_cancel, Real.rpow_zero, one_mul]
          rw [heq]
          exact mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm u m) (by positivity)
      _ = (2 : ℝ) ^ (-(((r + 2 : ℕ) : ℝ) - 1) * t) * ‖u‖ *
            ∑ m ∈ Finset.range (r + 1), ((2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) - (m : ℝ))) ^ t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm (2 ^ _) ‖u‖, mul_comm (2 ^ (-(((r + 2 : ℕ) : ℝ) - 1) * t)) ‖u‖,
              mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(((r + 2 : ℕ) : ℝ) - 1) * t) * ‖u‖ * Gt := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : ∑ m ∈ Finset.range (r + 1), ((2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) - (m : ℝ))) ^ t =
              ∑ k ∈ (Finset.range (r + 1)).image (fun m => r + 2 - m), ((2 : ℝ) ^ t) ^ k := by
            rw [Finset.sum_image (fun a ha b hb h => by
              simp only [Finset.mem_coe, Finset.mem_range] at ha hb; omega)]
            refine Finset.sum_congr rfl fun m hm => ?_
            simp only [Finset.mem_range] at hm
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_natCast ((2 : ℝ) ^ t) _, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            rw [Nat.cast_sub (by omega)]; ring
          rw [hsub]
          calc ∑ k ∈ (Finset.range (r + 1)).image (fun m => r + 2 - m), ((2 : ℝ) ^ t) ^ k
              ≤ ∑' k : ℕ, ((2 : ℝ) ^ t) ^ k :=
                (summable_geometric_of_lt_one (by positivity) h2t_lt).sum_le_tsum _ fun _ _ => by positivity
            _ = (1 - (2 : ℝ) ^ t)⁻¹ := tsum_geometric_of_lt_one (by positivity) h2t_lt
            _ ≤ Gt := by
                dsimp [Gt]
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (-t)) := Real.one_le_rpow (by norm_num) (by linarith)
                have h2 : 0 ≤ (1 - (2 : ℝ) ^ t)⁻¹ := by positivity
                nlinarith
      _ = _ := by ring
  have hterm : ∀ (u : PeriodicBesov d t ⊤ ⊤) (v : PeriodicBesov d s p q) (n : ℕ),
      besovSeq d (s + t) p (bonyParaproductCoeff d u.coeff v.coeff) n ≤
        (lpKernelConst d * Gt * (2 : ℝ) ^ (3 * |s + t|) * ‖u‖) *
          ∑ δ ∈ ({-1, 0, 1, 2, 3} : Finset ℤ),
            if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat else 0 := by
    intro u v n
    let ℓ : ℤ := (n : ℤ) - 1
    let idx : Finset ℕ := (Finset.Icc (max 1 (ℓ - 1)) (ℓ + 3)).image fun j => (j - 1).toNat
    have hbp := blockPoly_bonyParaproductCoeff n u.coeff v.coeff
    unfold besovSeq blockLpNorm
    rw [hbp]
    have htri : eLpNorm (⇑(∑ r ∈ idx,
        blockPoly d ℓ (UnitAddTorus.mFourierCoeff
          (⇑(paraproductTerm d ((r : ℤ) + 1) u.coeff v.coeff))))) p volume ≤
      ∑ r ∈ idx, eLpNorm (⇑(blockPoly d ℓ (UnitAddTorus.mFourierCoeff
        (⇑(paraproductTerm d ((r : ℤ) + 1) u.coeff v.coeff))))) p volume := by
      have hcoe : (⇑(∑ r ∈ idx,
          blockPoly d ℓ (UnitAddTorus.mFourierCoeff
            (⇑(paraproductTerm d ((r : ℤ) + 1) u.coeff v.coeff)))) :
          UnitAddTorus (Fin d) → ℂ) =
        ∑ r ∈ idx, ⇑(blockPoly d ℓ (UnitAddTorus.mFourierCoeff
          (⇑(paraproductTerm d ((r : ℤ) + 1) u.coeff v.coeff)))) := by
        ext x; simp
      rw [hcoe]
      exact eLpNorm_sum_le Fact.out
    have hfin_r : ∀ r ∈ idx,
        (eLpNorm (⇑(blockPoly d ℓ (UnitAddTorus.mFourierCoeff
          (⇑(paraproductTerm d ((r : ℤ) + 1) u.coeff v.coeff))))) p volume).toReal ≤
        lpKernelConst d * Gt * ‖u‖ *
          ((2 : ℝ) ^ (-((((r + 2 : ℕ) : ℝ) - 1) * t)) * blockLpNorm d p v.coeff (r + 2)) := by
      intro r _
      have hm_para : MemLp (⇑(paraproductTerm d ((r : ℤ) + 1) u.coeff v.coeff)) p volume :=
        MemLp.of_bound (paraproductTerm _ _ _ _).continuous.aestronglyMeasurable
          ‖paraproductTerm d ((r : ℤ) + 1) u.coeff v.coeff‖
          (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm _ x)
      have h1 := eLpNorm_blockPoly_mFourierCoeff_le ℓ Fact.out hm_para
      have h2 := eLpNorm_mul_le_top_mul
        (lowPoly d (((r : ℤ) + 1) - 1) u.coeff).continuous.aestronglyMeasurable
        (blockPoly d ((r : ℤ) + 1) v.coeff).continuous.aestronglyMeasurable p
      have hcomb := h1.trans (mul_le_mul_of_nonneg_left h2 bot_le)
      have hfin_u := eLpNorm_continuous_ne_top (lowPoly d (((r : ℤ) + 1) - 1) u.coeff) ⊤
      have hfin_v := eLpNorm_continuous_ne_top (blockPoly d ((r : ℤ) + 1) v.coeff) p
      have hto := (ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hfin_u hfin_v)) hcomb).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpKernelConst_nonneg d)])
      have hlb := hlow_bound u r
      simp only [mul_zero, zero_add] at hlb
      have hsub : ((r : ℤ) + 1) - 1 = (r : ℤ) := by omega
      have hidx : (((r + 2 : ℕ) : ℤ) - 1) = (r : ℤ) + 1 := by omega
      rw [hsub] at hto
      calc _ ≤ lpKernelConst d *
              ((Gt * (2 : ℝ) ^ (-(((r + 2 : ℕ) : ℝ) - 1) * t) * ‖u‖) *
                blockLpNorm d p v.coeff (r + 2)) := by
            simp only [blockLpNorm, hidx]
            exact hto.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlb ENNReal.toReal_nonneg) (lpKernelConst_nonneg d))
        _ = _ := by rw [neg_mul]; ring
    have htri_real :
        (eLpNorm (⇑(∑ r ∈ idx, blockPoly d ℓ (UnitAddTorus.mFourierCoeff
          (⇑(paraproductTerm d ((r : ℤ) + 1) u.coeff v.coeff))))) p volume).toReal ≤
        ∑ r ∈ idx, lpKernelConst d * Gt * ‖u‖ *
          ((2 : ℝ) ^ (-((((r + 2 : ℕ) : ℝ) - 1) * t)) * blockLpNorm d p v.coeff (r + 2)) := by
      have hfin_s : (∑ r ∈ idx, eLpNorm (⇑(blockPoly d ℓ (UnitAddTorus.mFourierCoeff
          (⇑(paraproductTerm d ((r : ℤ) + 1) u.coeff v.coeff))))) p volume) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun r _ => eLpNorm_continuous_ne_top _ p
      exact (ENNReal.toReal_mono hfin_s htri).trans
        (by rw [ENNReal.toReal_sum (fun r _ => eLpNorm_continuous_ne_top _ p)]
            exact Finset.sum_le_sum hfin_r)
    calc (2 : ℝ) ^ (((n : ℝ) - 1) * (s + t)) * _
        ≤ (2 : ℝ) ^ (((n : ℝ) - 1) * (s + t)) *
            ∑ r ∈ idx, lpKernelConst d * Gt * ‖u‖ *
              ((2 : ℝ) ^ (-((((r + 2 : ℕ) : ℝ) - 1) * t)) * blockLpNorm d p v.coeff (r + 2)) :=
          mul_le_mul_of_nonneg_left htri_real (by positivity)
      _ ≤ (lpKernelConst d * Gt * (2 : ℝ) ^ (3 * |s + t|) * ‖u‖) *
            ∑ r ∈ idx, besovSeq d s p v.coeff (r + 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun r hr => ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          simp only [Finset.mem_Icc] at hj
          have hdiff : |(n : ℝ) - (((j - 1).toNat + 2 : ℕ) : ℝ)| ≤ 3 := by
            have hj' : ((j - 1).toNat + 2 : ℤ) = j + 1 := by omega
            have h1 : |(n : ℤ) - ((j - 1).toNat + 2 : ℤ)| ≤ 3 := by rw [hj', abs_le]; omega
            exact_mod_cast h1
          have hpow : (2 : ℝ) ^ (((n : ℝ) - 1) * (s + t)) *
              (2 : ℝ) ^ (-(((((j - 1).toNat + 2 : ℕ) : ℝ) - 1) * t)) ≤
              (2 : ℝ) ^ (3 * |s + t|) * (2 : ℝ) ^ (((((j - 1).toNat + 2 : ℕ) : ℝ) - 1) * s) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h1 : ((n : ℝ) - (((j - 1).toNat + 2 : ℕ) : ℝ)) * (s + t) ≤ 3 * |s + t| := by
              calc _ ≤ |((n : ℝ) - (((j - 1).toNat + 2 : ℕ) : ℝ)) * (s + t)| := le_abs_self _
                _ = |(n : ℝ) - (((j - 1).toNat + 2 : ℕ) : ℝ)| * |s + t| := abs_mul _ _
                _ ≤ 3 * |s + t| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
            linarith
          unfold besovSeq
          calc (2 : ℝ) ^ (((n : ℝ) - 1) * (s + t)) *
                  (lpKernelConst d * Gt * ‖u‖ *
                    ((2 : ℝ) ^ (-(((((j - 1).toNat + 2 : ℕ) : ℝ) - 1) * t)) *
                      blockLpNorm d p v.coeff ((j - 1).toNat + 2)))
              = (lpKernelConst d * Gt * ‖u‖) *
                  (((2 : ℝ) ^ (((n : ℝ) - 1) * (s + t)) *
                    (2 : ℝ) ^ (-(((((j - 1).toNat + 2 : ℕ) : ℝ) - 1) * t))) *
                    blockLpNorm d p v.coeff ((j - 1).toNat + 2)) := by ring
            _ ≤ (lpKernelConst d * Gt * ‖u‖) *
                  (((2 : ℝ) ^ (3 * |s + t|) *
                    (2 : ℝ) ^ (((((j - 1).toNat + 2 : ℕ) : ℝ) - 1) * s)) *
                    blockLpNorm d p v.coeff ((j - 1).toNat + 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hpow (blockLpNorm_nonneg _ _ _ _))
                  (mul_nonneg (mul_nonneg (lpKernelConst_nonneg d) hGt_nn) (norm_nonneg u))
            _ = _ := by ring
      _ ≤ (lpKernelConst d * Gt * (2 : ℝ) ^ (3 * |s + t|) * ‖u‖) *
            ∑ δ ∈ ({-1, 0, 1, 2, 3} : Finset ℤ),
              if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat else 0 :=
          mul_le_mul_of_nonneg_left (sum_besovSeq_idx_le_offsets s p v.coeff n)
            (mul_nonneg (mul_nonneg (mul_nonneg (lpKernelConst_nonneg d) hGt_nn)
              (Real.rpow_nonneg (by norm_num) _)) (norm_nonneg u))
  have hmem_and_norm : ∀ (u : PeriodicBesov d t ⊤ ⊤) (v : PeriodicBesov d s p q),
      Memℓp (besovSeq d (s + t) p (bonyParaproductCoeff d u.coeff v.coeff)) q ∧
      ∀ hm, ‖(⟨besovSeq d (s + t) p (bonyParaproductCoeff d u.coeff v.coeff), hm⟩ :
        lp (fun _ : ℕ => ℝ) q)‖ ≤ C * ‖u‖ * ‖v‖ := by
    intro u v
    let S : Finset ℤ := {-1, 0, 1, 2, 3}
    let sh : ℤ → lp (fun _ : ℕ => ℝ) q := fun δ =>
      ⟨fun n => if 0 ≤ (n : ℤ) + δ then besovSeq d s p v.coeff ((n : ℤ) + δ).toNat else 0,
        (shift_besovSeq_lp_norm_le v δ).1⟩
    let c₀ : ℝ := lpKernelConst d * Gt * (2 : ℝ) ^ (3 * |s + t|) * ‖u‖
    have hc₀_nn : 0 ≤ c₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (lpKernelConst_nonneg d) hGt_nn)
        (Real.rpow_nonneg (by norm_num) _)) (norm_nonneg u)
    let dom : lp (fun _ : ℕ => ℝ) q := c₀ • ∑ δ ∈ S, sh δ
    have hdom_le : ∀ n, besovSeq d (s + t) p (bonyParaproductCoeff d u.coeff v.coeff) n ≤ dom n :=
      fun n => by
        dsimp only [dom, sh, S, c₀]
        rw [lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        exact hterm u v n
    have hm : Memℓp (besovSeq d (s + t) p (bonyParaproductCoeff d u.coeff v.coeff)) q :=
      dom.2.mono fun n => by
        rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ n)]
        exact hdom_le n
    refine ⟨hm, fun _ => ?_⟩
    calc _ ≤ ‖dom‖ := lp.norm_mono (lt_of_lt_of_le zero_lt_one Fact.out).ne' fun n => by
            change ‖besovSeq d (s + t) p (bonyParaproductCoeff d u.coeff v.coeff) n‖ ≤ ‖dom n‖
            rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ n)]
            exact (hdom_le n).trans (Real.le_norm_self _)
      _ ≤ c₀ * ∑ δ ∈ S, ‖sh δ‖ := by
          dsimp [dom]; rw [norm_smul, Real.norm_of_nonneg hc₀_nn]
          exact mul_le_mul_of_nonneg_left (norm_sum_le S sh) hc₀_nn
      _ ≤ c₀ * (5 * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hc₀_nn
          calc ∑ δ ∈ S, ‖sh δ‖ ≤ ∑ _δ ∈ S, ‖v‖ :=
                Finset.sum_le_sum fun δ _ => (shift_besovSeq_lp_norm_le v δ).2 _
            _ = 5 * ‖v‖ := by simp [S]
      _ = C * ‖u‖ * ‖v‖ := by dsimp [c₀, C, bonyParaproductNegConst, Gt]; ring
  have hfin_p : ∀ (u v : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ),
      Summable (fun r : ℕ => UnitAddTorus.mFourierCoeff (⇑(paraproductTerm d ((r : ℤ) + 1) u v)) ξ) :=
    fun u v ξ => summable_of_ne_finset_zero (s := Finset.range (⌈4 * ‖intFreq ξ‖⌉₊ + 2)) fun r hr => by
      simp only [Finset.mem_range, not_lt] at hr
      refine mFourierCoeff_paraproductTerm_eq_zero (by omega) u v (Or.inl ?_)
      have h1 : 4 * ‖intFreq ξ‖ ≤ (⌈4 * ‖intFreq ξ‖⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈4 * ‖intFreq ξ‖⌉₊ : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have h3 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((r : ℤ) + 1) := by
        have : r + 1 ≤ 2 ^ (r + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        have : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast this
        rwa [← zpow_natCast, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by omega] at this
      linarith
  have hadd_p : ∀ (u v₁ v₂ : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ),
      bonyParaproductCoeff d u (v₁ + v₂) ξ =
        bonyParaproductCoeff d u v₁ ξ + bonyParaproductCoeff d u v₂ ξ := fun u v₁ v₂ ξ => by
    unfold bonyParaproductCoeff
    rw [← (hfin_p _ _ _).tsum_add (hfin_p _ _ _)]
    refine tsum_congr fun r => ?_
    simp_rw [mFourierCoeff_paraproductTerm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by simp only [Pi.add_apply]; ring
  have hsmul_p : ∀ (u v : (Fin d → ℤ) → ℂ) (a : ℂ) (ξ : Fin d → ℤ),
      bonyParaproductCoeff d u (a • v) ξ = a * bonyParaproductCoeff d u v ξ := fun u v a ξ => by
    unfold bonyParaproductCoeff; rw [← tsum_mul_left]
    refine tsum_congr fun r => ?_
    simp_rw [mFourierCoeff_paraproductTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hadd_pl : ∀ (u₁ u₂ v : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ),
      bonyParaproductCoeff d (u₁ + u₂) v ξ =
        bonyParaproductCoeff d u₁ v ξ + bonyParaproductCoeff d u₂ v ξ := fun u₁ u₂ v ξ => by
    unfold bonyParaproductCoeff
    rw [← (hfin_p _ _ _).tsum_add (hfin_p _ _ _)]
    refine tsum_congr fun r => ?_
    simp_rw [mFourierCoeff_paraproductTerm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by simp only [Pi.add_apply]; ring
  have hsmul_pl : ∀ (a : ℂ) (u v : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ),
      bonyParaproductCoeff d (a • u) v ξ = a * bonyParaproductCoeff d u v ξ := fun a u v ξ => by
    unfold bonyParaproductCoeff; rw [← tsum_mul_left]
    refine tsum_congr fun r => ?_
    simp_rw [mFourierCoeff_paraproductTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => ⟨bonyParaproductCoeff d u.coeff v.coeff, (hmem_and_norm u v).1⟩
          map_add' := fun v₁ v₂ => by ext ξ; exact hadd_p u.coeff v₁.coeff v₂.coeff ξ
          map_smul' := fun a v => by ext ξ; exact hsmul_p u.coeff v.coeff a ξ }
      map_add' := fun u₁ u₂ => by ext v ξ; exact hadd_pl u₁.coeff u₂.coeff v.coeff ξ
      map_smul' := fun a u => by ext v ξ; exact hsmul_pl a u.coeff v.coeff ξ }
    C fun u v => (hmem_and_norm u v).2 _

@[simp]
theorem coeff_bonyParaproductNegCLM {d : ℕ} {t : ℝ} (ht : t < 0) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : PeriodicBesov d t ⊤ ⊤) (v : PeriodicBesov d s p q)
    (ξ : Fin d → ℤ) :
    (bonyParaproductNegCLM d ht s p q u v).coeff ξ =
      bonyParaproductCoeff d u.coeff v.coeff ξ := rfl

theorem norm_bonyParaproductNegCLM_le {d : ℕ} {t : ℝ} (ht : t < 0) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : PeriodicBesov d t ⊤ ⊤) (v : PeriodicBesov d s p q) :
    ‖bonyParaproductNegCLM d ht s p q u v‖ ≤ bonyParaproductNegConst d t s * ‖u‖ * ‖v‖ := by
  have h2t_lt : (2 : ℝ) ^ t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ht
  have hC : 0 ≤ bonyParaproductNegConst d t s := by
    unfold bonyParaproductNegConst
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (lpKernelConst_nonneg d))
      (by positivity)) (inv_nonneg.mpr (sub_nonneg.mpr h2t_lt.le))) (by positivity)
  unfold bonyParaproductNegCLM
  exact (ContinuousLinearMap.le_opNorm₂ _ u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous₂_norm_le _ hC _) (norm_nonneg u))
      (norm_nonneg v))

private theorem bonyRemainder_slice_bound {d : ℕ} {s₁ s₂ : ℝ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : PeriodicBesov d s₁ ⊤ ⊤) (v : PeriodicBesov d s₂ p q) (m : ℕ) :
    (eLpNorm (⇑(remainderSlice d m v.coeff u.coeff)) p volume).toReal ≤
      3 * (2 : ℝ) ^ |s₁| * ‖u‖ *
        ((2 : ℝ) ^ (-(((m : ℝ) - 1) * (s₁ + s₂))) * besovSeq d s₂ p v.coeff m) := by
  unfold remainderSlice
  have htri : eLpNorm (⇑(∑ δ ∈ remainderOffsets,
      if -1 ≤ ((m : ℤ) - 1) + δ then
        remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff else 0)) p volume ≤
    ∑ δ ∈ remainderOffsets, eLpNorm (⇑(if -1 ≤ ((m : ℤ) - 1) + δ then
      remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff else 0)) p volume := by
    have hcoe : (⇑(∑ δ ∈ remainderOffsets,
        if -1 ≤ ((m : ℤ) - 1) + δ then
          remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff else 0) :
        UnitAddTorus (Fin d) → ℂ) =
      ∑ δ ∈ remainderOffsets, ⇑(if -1 ≤ ((m : ℤ) - 1) + δ then
        remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff else 0) := by
      ext x; simp
    rw [hcoe]
    exact eLpNorm_sum_le Fact.out
  have hfin_s : (∑ δ ∈ remainderOffsets, eLpNorm (⇑(if -1 ≤ ((m : ℤ) - 1) + δ then
      remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff else 0)) p volume) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => eLpNorm_continuous_ne_top _ p
  have htr := (ENNReal.toReal_mono hfin_s htri).trans_eq
    (ENNReal.toReal_sum fun _ _ => eLpNorm_continuous_ne_top _ p)
  refine htr.trans ?_
  calc ∑ δ ∈ remainderOffsets, (eLpNorm (⇑(if -1 ≤ ((m : ℤ) - 1) + δ then
          remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff else 0)) p volume).toReal
      ≤ ∑ _δ ∈ remainderOffsets, (2 : ℝ) ^ |s₁| * ‖u‖ *
          ((2 : ℝ) ^ (-(((m : ℝ) - 1) * (s₁ + s₂))) * besovSeq d s₂ p v.coeff m) := by
        refine Finset.sum_le_sum fun δ hδ => ?_
        split_ifs with hge
        · let k : ℕ := (((m : ℤ) - 1) + δ + 1).toNat
          have hk_eq : ((k : ℤ) - 1) = ((m : ℤ) - 1) + δ := by omega
          have hmul := eLpNorm_mul_le_top_mul
            (blockPoly d (((m : ℤ) - 1) + δ) u.coeff).continuous.aestronglyMeasurable
            (blockPoly d ((m : ℤ) - 1) v.coeff).continuous.aestronglyMeasurable p
          have hcomm : (⇑(remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff)) =
              fun x => blockPoly d (((m : ℤ) - 1) + δ) u.coeff x *
                blockPoly d ((m : ℤ) - 1) v.coeff x := funext fun x => by
            dsimp only [remainderTerm]; rw [ContinuousMap.coe_mul, Pi.mul_apply, mul_comm]
          rw [hcomm]
          have hto := (ENNReal.toReal_mono
            (ENNReal.mul_ne_top (eLpNorm_continuous_ne_top _ ⊤) (eLpNorm_continuous_ne_top _ p))
            hmul).trans_eq ENNReal.toReal_mul
          have hu_b : blockLpNorm d ⊤ u.coeff k ≤ (2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * ‖u‖ := by
            have heq : blockLpNorm d ⊤ u.coeff k =
                (2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * besovSeq d s₁ ⊤ u.coeff k := by
              unfold besovSeq; rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                neg_add_cancel, Real.rpow_zero, one_mul]
            rw [heq]
            exact mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm u k)
              (Real.rpow_nonneg (by norm_num) _)
          have hv_b : blockLpNorm d p v.coeff m =
              (2 : ℝ) ^ (-(((m : ℝ) - 1) * s₂)) * besovSeq d s₂ p v.coeff m := by
            unfold besovSeq; rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              neg_add_cancel, Real.rpow_zero, one_mul]
          have hδ_abs : |((m : ℝ) - (k : ℝ))| ≤ 1 := by
            have h1 : |(m : ℤ) - (k : ℤ)| ≤ 1 := by
              simp only [remainderOffsets, Finset.mem_insert, Finset.mem_singleton] at hδ
              rw [abs_le]; omega
            exact_mod_cast h1
          have hpow : (2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * (2 : ℝ) ^ (-(((m : ℝ) - 1) * s₂)) ≤
              (2 : ℝ) ^ |s₁| * (2 : ℝ) ^ (-(((m : ℝ) - 1) * (s₁ + s₂))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h1 : ((m : ℝ) - (k : ℝ)) * s₁ ≤ |s₁| := by
              calc _ ≤ |((m : ℝ) - (k : ℝ)) * s₁| := le_abs_self _
                _ = |(m : ℝ) - (k : ℝ)| * |s₁| := abs_mul _ _
                _ ≤ 1 * |s₁| := mul_le_mul_of_nonneg_right hδ_abs (abs_nonneg _)
                _ = |s₁| := one_mul _
            linarith
          calc (eLpNorm (fun x => blockPoly d (((m : ℤ) - 1) + δ) u.coeff x *
                  blockPoly d ((m : ℤ) - 1) v.coeff x) p volume).toReal
              ≤ blockLpNorm d ⊤ u.coeff k * blockLpNorm d p v.coeff m := by
                simpa [blockLpNorm, hk_eq] using hto
            _ ≤ ((2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * ‖u‖) *
                  ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s₂)) * besovSeq d s₂ p v.coeff m) :=
                mul_le_mul hu_b hv_b.le (blockLpNorm_nonneg _ _ _ _)
                  (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg u))
            _ = ((2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * (2 : ℝ) ^ (-(((m : ℝ) - 1) * s₂))) *
                  (‖u‖ * besovSeq d s₂ p v.coeff m) := by ring
            _ ≤ ((2 : ℝ) ^ |s₁| * (2 : ℝ) ^ (-(((m : ℝ) - 1) * (s₁ + s₂)))) *
                  (‖u‖ * besovSeq d s₂ p v.coeff m) :=
                mul_le_mul_of_nonneg_right hpow (mul_nonneg (norm_nonneg u) (besovSeq_nonneg _ _ _ _ _))
            _ = _ := by ring
        · simp only [ContinuousMap.coe_zero, eLpNorm_zero, ENNReal.toReal_zero]
          exact mul_nonneg
            (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (norm_nonneg u))
            (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (besovSeq_nonneg _ _ _ _ _))
    _ = _ := by simp [remainderOffsets]; ring

private theorem bonyRemainderCoeff_eq_tsum_symm {d : ℕ} {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : PeriodicBesov d s₁ ⊤ ⊤) (v : PeriodicBesov d s₂ p q) (ξ : Fin d → ℤ) :
    bonyRemainderCoeff d u.coeff v.coeff ξ =
      ∑' m : ℕ, UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ := by
  let s : ℝ := s₁ + s₂
  have hr_lt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow_m : ∀ m : ℕ, (2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) = (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ m := fun m => by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) m,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  let f : ℤ → ℕ → ℂ := fun δ m =>
    if -1 ≤ ((m : ℤ) - 1) + δ then
      UnitAddTorus.mFourierCoeff (⇑(remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) u.coeff v.coeff)) ξ
    else 0
  let g : ℤ → ℕ → ℂ := fun δ m =>
    if -1 ≤ ((m : ℤ) - 1) + δ then
      UnitAddTorus.mFourierCoeff (⇑(remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff)) ξ
    else 0
  have hcoeff_le_lp : ∀ (F : C(UnitAddTorus (Fin d), ℂ)),
      ‖UnitAddTorus.mFourierCoeff (⇑F) ξ‖ ≤ (eLpNorm (⇑F) p volume).toReal := fun F => by
    have ha : ‖UnitAddTorus.mFourierCoeff (⇑F) ξ‖ ≤ (eLpNorm (⇑F) 1 volume).toReal := by
      unfold UnitAddTorus.mFourierCoeff
      rw [eLpNorm_one_eq_lintegral_enorm F.continuous.aestronglyMeasurable]
      calc ‖∫ y, UnitAddTorus.mFourier (-ξ) y • F y‖
          ≤ ∫ y, ‖UnitAddTorus.mFourier (-ξ) y • F y‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ y, ‖F y‖ := MeasureTheory.integral_congr_ae (ae_of_all _ fun y => by
              dsimp only; rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul])
        _ = (∫⁻ y, ‖F y‖ₑ).toReal := by
              rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
                    F.continuous.norm.aestronglyMeasurable]
              simp_rw [ofReal_norm]
    exact ha.trans (ENNReal.toReal_mono (eLpNorm_continuous_ne_top _ p)
      (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p)))
  have hg_bd : ∀ δ ∈ remainderOffsets, ∀ m : ℕ,
      ‖g δ m‖ ≤ (2 : ℝ) ^ |s₁| * ‖u‖ * ‖v‖ * (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ m := fun δ hδ m => by
    dsimp [g]; split_ifs with hge
    · let k : ℕ := (((m : ℤ) - 1) + δ + 1).toNat
      have hk_eq : ((k : ℤ) - 1) = ((m : ℤ) - 1) + δ := by omega
      have hmul := eLpNorm_mul_le_top_mul
        (blockPoly d (((m : ℤ) - 1) + δ) u.coeff).continuous.aestronglyMeasurable
        (blockPoly d ((m : ℤ) - 1) v.coeff).continuous.aestronglyMeasurable p
      have hcomm : (⇑(remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff)) =
          fun x => blockPoly d (((m : ℤ) - 1) + δ) u.coeff x *
            blockPoly d ((m : ℤ) - 1) v.coeff x := funext fun x => by
        dsimp only [remainderTerm]; rw [ContinuousMap.coe_mul, Pi.mul_apply, mul_comm]
      have hto := (ENNReal.toReal_mono
        (ENNReal.mul_ne_top (eLpNorm_continuous_ne_top _ ⊤) (eLpNorm_continuous_ne_top _ p))
        hmul).trans_eq ENNReal.toReal_mul
      have hu_b : blockLpNorm d ⊤ u.coeff k ≤ (2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * ‖u‖ := by
        have heq : blockLpNorm d ⊤ u.coeff k =
            (2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * besovSeq d s₁ ⊤ u.coeff k := by
          unfold besovSeq; rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            neg_add_cancel, Real.rpow_zero, one_mul]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm u k)
          (Real.rpow_nonneg (by norm_num) _)
      have hv_b : blockLpNorm d p v.coeff m ≤ (2 : ℝ) ^ (-(((m : ℝ) - 1) * s₂)) * ‖v‖ := by
        have heq : blockLpNorm d p v.coeff m =
            (2 : ℝ) ^ (-(((m : ℝ) - 1) * s₂)) * besovSeq d s₂ p v.coeff m := by
          unfold besovSeq; rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            neg_add_cancel, Real.rpow_zero, one_mul]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm v m)
          (Real.rpow_nonneg (by norm_num) _)
      have hδ_abs : |((m : ℝ) - (k : ℝ))| ≤ 1 := by
        have h1 : |(m : ℤ) - (k : ℤ)| ≤ 1 := by
          simp only [remainderOffsets, Finset.mem_insert, Finset.mem_singleton] at hδ
          rw [abs_le]; omega
        exact_mod_cast h1
      have hpow : (2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * (2 : ℝ) ^ (-(((m : ℝ) - 1) * s₂)) ≤
          (2 : ℝ) ^ |s₁| * (2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1 : ((m : ℝ) - (k : ℝ)) * s₁ ≤ |s₁| := by
          calc _ ≤ |((m : ℝ) - (k : ℝ)) * s₁| := le_abs_self _
            _ = |(m : ℝ) - (k : ℝ)| * |s₁| := abs_mul _ _
            _ ≤ 1 * |s₁| := mul_le_mul_of_nonneg_right hδ_abs (abs_nonneg _)
            _ = |s₁| := one_mul _
        dsimp [s]; linarith
      calc ‖UnitAddTorus.mFourierCoeff (⇑(remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff)) ξ‖
          ≤ (eLpNorm (⇑(remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) v.coeff u.coeff)) p volume).toReal :=
            hcoeff_le_lp _
        _ ≤ blockLpNorm d ⊤ u.coeff k * blockLpNorm d p v.coeff m := by
            rw [hcomm]; simpa [blockLpNorm, hk_eq] using hto
        _ ≤ ((2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * ‖u‖) * ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s₂)) * ‖v‖) :=
            mul_le_mul hu_b hv_b (blockLpNorm_nonneg _ _ _ _)
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg u))
        _ = ((2 : ℝ) ^ (-(((k : ℝ) - 1) * s₁)) * (2 : ℝ) ^ (-(((m : ℝ) - 1) * s₂))) * (‖u‖ * ‖v‖) := by ring
        _ ≤ ((2 : ℝ) ^ |s₁| * (2 : ℝ) ^ (-(((m : ℝ) - 1) * s))) * (‖u‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_right hpow (mul_nonneg (norm_nonneg u) (norm_nonneg v))
        _ = _ := by rw [hpow_m m]; ring
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (norm_nonneg u)) (norm_nonneg v))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
        (pow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) _)
  have hneg_mem : ∀ δ ∈ remainderOffsets, -δ ∈ remainderOffsets := by
    intro δ hδ; simp only [remainderOffsets, Finset.mem_insert, Finset.mem_singleton] at hδ ⊢; omega
  have hpt_fg : ∀ δ ∈ remainderOffsets, ∀ m : ℕ, 0 ≤ (m : ℤ) + δ →
      f δ m = g (-δ) ((m : ℤ) + δ).toNat := fun δ _ m hnn => by
    let k : ℕ := ((m : ℤ) + δ).toNat
    have hk : (k : ℤ) = (m : ℤ) + δ := Int.toNat_of_nonneg hnn
    have h1 : -1 ≤ ((m : ℤ) - 1) + δ := by omega
    have h2 : -1 ≤ ((k : ℤ) - 1) + (-δ) := by omega
    dsimp only [f, g]; rw [ite_eq_left h1, ite_eq_left h2]
    congr 1; ext x
    dsimp only [remainderTerm]
    rw [ContinuousMap.coe_mul, ContinuousMap.coe_mul, Pi.mul_apply, Pi.mul_apply, mul_comm,
        show ((k : ℤ) - 1) = ((m : ℤ) - 1) + δ by omega,
        show ((m : ℤ) - 1) + δ + (-δ) = ((m : ℤ) - 1) by ring]
  have hg_sum : ∀ δ ∈ remainderOffsets, Summable (g δ) := fun δ hδ =>
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr_lt).mul_left
        ((2 : ℝ) ^ |s₁| * ‖u‖ * ‖v‖ * (2 : ℝ) ^ s)) (hg_bd δ hδ)
  have hf_sum : ∀ δ ∈ remainderOffsets, Summable (f δ) := fun δ hδ => by
    have hsh : Summable (fun m : ℕ => f δ (m + 1)) := by
      have hdom : Summable (fun m : ℕ => g (-δ) ((((m + 1 : ℕ) : ℤ) + δ).toNat)) :=
        (hg_sum (-δ) (hneg_mem δ hδ)).comp_injective fun a b h => by
          simp only [remainderOffsets, Finset.mem_insert, Finset.mem_singleton] at hδ
          change (((a + 1 : ℕ) : ℤ) + δ).toNat = (((b + 1 : ℕ) : ℤ) + δ).toNat at h; omega
      refine hdom.norm.of_norm_bounded fun m => ?_
      have hnn : 0 ≤ ((m + 1 : ℕ) : ℤ) + δ := by
        simp only [remainderOffsets, Finset.mem_insert, Finset.mem_singleton] at hδ; omega
      rw [hpt_fg δ hδ (m + 1) hnn]
    exact (summable_nat_add_iff 1).mp hsh
  have htsum_fg : ∀ δ ∈ remainderOffsets, ∑' m : ℕ, f δ m = ∑' k : ℕ, g (-δ) k := fun δ hδ => by
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun m => (((m.1 : ℤ) + δ).toNat)) ?_ ?_ ?_
    · rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h
      have h1 : 0 ≤ (m₁ : ℤ) + δ := by
        by_contra hlt; exact hm₁ (by dsimp [f]; rw [ite_eq_right (by omega)])
      have h2 : 0 ≤ (m₂ : ℤ) + δ := by
        by_contra hlt; exact hm₂ (by dsimp [f]; rw [ite_eq_right (by omega)])
      apply Subtype.ext
      change ((m₁ : ℤ) + δ).toNat = ((m₂ : ℤ) + δ).toNat at h
      change m₁ = m₂; omega
    · intro k hk
      have hgk : -1 ≤ ((k : ℤ) - 1) + (-δ) := by
        by_contra hlt; exact hk (by dsimp [g]; rw [ite_eq_right hlt])
      let m : ℕ := ((k : ℤ) - δ).toNat
      have hm_eq : (m : ℤ) = (k : ℤ) - δ := Int.toNat_of_nonneg (by omega)
      have hnn : 0 ≤ (m : ℤ) + δ := by omega
      have hki : ((m : ℤ) + δ).toNat = k := by omega
      refine ⟨⟨m, ?_⟩, hki⟩
      rw [Function.mem_support, hpt_fg δ hδ m hnn, hki]; exact hk
    · rintro ⟨m, hm⟩
      have hnn : 0 ≤ (m : ℤ) + δ := by
        by_contra hlt; exact hm (by dsimp [f]; rw [ite_eq_right (by omega)])
      exact (hpt_fg δ hδ m hnn).symm
  have hslice_eq : ∀ (a b : (Fin d → ℤ) → ℂ) (m : ℕ),
      UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m a b)) ξ =
        ∑ δ ∈ remainderOffsets,
          if -1 ≤ ((m : ℤ) - 1) + δ then
            UnitAddTorus.mFourierCoeff (⇑(remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) a b)) ξ
          else 0 := fun a b m => by
    unfold remainderSlice
    have hcoe : (⇑(∑ δ ∈ remainderOffsets,
        if -1 ≤ ((m : ℤ) - 1) + δ then
          remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) a b else 0) :
        UnitAddTorus (Fin d) → ℂ) =
      ∑ δ ∈ remainderOffsets, ⇑(if -1 ≤ ((m : ℤ) - 1) + δ then
        remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) a b else 0) := by
      ext x; simp
    rw [hcoe]
    unfold UnitAddTorus.mFourierCoeff
    simp_rw [Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun δ _ => by
      by_cases h : -1 ≤ ((m : ℤ) - 1) + δ
      · rw [ite_eq_left h]
        exact ((UnitAddTorus.mFourier (-ξ)).continuous.mul
          (remainderTerm d ((m : ℤ) - 1) (((m : ℤ) - 1) + δ) a b).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · rw [ite_eq_right h]; simp]
    refine Finset.sum_congr rfl fun δ _ => by split_ifs <;> simp
  calc bonyRemainderCoeff d u.coeff v.coeff ξ
      = ∑' m : ℕ, ∑ δ ∈ remainderOffsets, f δ m :=
        tsum_congr fun m => hslice_eq u.coeff v.coeff m
    _ = ∑ δ ∈ remainderOffsets, ∑' m : ℕ, f δ m := Summable.tsum_finsetSum hf_sum
    _ = ∑ δ ∈ remainderOffsets, ∑' k : ℕ, g (-δ) k := Finset.sum_congr rfl htsum_fg
    _ = ∑ δ ∈ remainderOffsets, ∑' k : ℕ, g δ k :=
        Finset.sum_bij (fun δ _ => -δ) hneg_mem (fun _ _ _ _ h => neg_injective h)
          (fun δ hδ => ⟨-δ, hneg_mem δ hδ, neg_neg δ⟩) (fun _ _ => rfl)
    _ = ∑' m : ℕ, ∑ δ ∈ remainderOffsets, g δ m := (Summable.tsum_finsetSum hg_sum).symm
    _ = ∑' m : ℕ, UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ :=
        tsum_congr fun m => (hslice_eq v.coeff u.coeff m).symm

private theorem bonyRemainder_lp_bound {d : ℕ} {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : PeriodicBesov d s₁ ⊤ ⊤) (v : PeriodicBesov d s₂ p q) (n : ℕ) :
    besovSeq d (s₁ + s₂) p (bonyRemainderCoeff d u.coeff v.coeff) n ≤
      (3 * lpKernelConst d * (2 : ℝ) ^ |s₁| * ‖u‖) *
        ∑' m : ℕ, if n ≤ m + 3 then (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * (s₁ + s₂))) *
          besovSeq d s₂ p v.coeff m else 0 := by
  let s : ℝ := s₁ + s₂
  have hslice_bound := bonyRemainder_slice_bound p q u v
  have hr_lt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow_m : ∀ m : ℕ, (2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) = (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ m := fun m => by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) m,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hblock_le : ∀ m : ℕ,
      (eLpNorm (⇑(blockPoly d ((n : ℤ) - 1)
        (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff))))) p volume).toReal ≤
      lpKernelConst d * (3 * (2 : ℝ) ^ |s₁| * ‖u‖ *
        ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * besovSeq d s₂ p v.coeff m)) := fun m => by
    have h1 := eLpNorm_blockPoly_mFourierCoeff_le ((n : ℤ) - 1) (Fact.out : 1 ≤ p)
      (MemLp.of_bound (remainderSlice d m v.coeff u.coeff).continuous.aestronglyMeasurable
        ‖remainderSlice d m v.coeff u.coeff‖
        (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm _ x))
    have hto := (ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (eLpNorm_continuous_ne_top _ p)) h1).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpKernelConst_nonneg d)])
    exact hto.trans (mul_le_mul_of_nonneg_left (hslice_bound m) (lpKernelConst_nonneg d))
  have hterm_s : Summable (fun m : ℕ =>
      blockPoly d ((n : ℤ) - 1) (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)))) := by
    have hdom_m : Summable (fun m : ℕ =>
        critEmbedConst d p * (2 : ℝ) ^ (((n : ℝ) - 1) * ((d : ℝ) / p.toReal)) *
          (lpKernelConst d * 3 * (2 : ℝ) ^ |s₁| * ‖u‖ * ‖v‖) *
          ((2 : ℝ) ^ s) * ((2 : ℝ) ^ (-s)) ^ m) :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr_lt).mul_left _
    refine Summable.of_norm_bounded hdom_m fun m => ?_
    have hbn := norm_blockPoly_le_besovSeq p
      (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff))) n
    refine hbn.trans ?_
    unfold besovSeq blockLpNorm
    have hc1_nn : 0 ≤ critEmbedConst d p * (2 : ℝ) ^ (((n : ℝ) - 1) * ((d : ℝ) / p.toReal)) :=
      mul_nonneg (critEmbedConst_nonneg d p) (Real.rpow_nonneg (by norm_num) _)
    calc critEmbedConst d p *
            ((2 : ℝ) ^ (((n : ℝ) - 1) * ((d : ℝ) / p.toReal)) *
              (eLpNorm (⇑(blockPoly d ((n : ℤ) - 1)
                (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff))))) p volume).toReal)
        = (critEmbedConst d p * (2 : ℝ) ^ (((n : ℝ) - 1) * ((d : ℝ) / p.toReal))) *
            (eLpNorm (⇑(blockPoly d ((n : ℤ) - 1)
              (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff))))) p volume).toReal := by ring
      _ ≤ (critEmbedConst d p * (2 : ℝ) ^ (((n : ℝ) - 1) * ((d : ℝ) / p.toReal))) *
            (lpKernelConst d * (3 * (2 : ℝ) ^ |s₁| * ‖u‖ *
              ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * besovSeq d s₂ p v.coeff m))) :=
          mul_le_mul_of_nonneg_left (hblock_le m) hc1_nn
      _ ≤ (critEmbedConst d p * (2 : ℝ) ^ (((n : ℝ) - 1) * ((d : ℝ) / p.toReal))) *
            (lpKernelConst d * (3 * (2 : ℝ) ^ |s₁| * ‖u‖ *
              ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * ‖v‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm v m)
                  (Real.rpow_nonneg (by norm_num) _))
                (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) (norm_nonneg u)))
              (lpKernelConst_nonneg d)) hc1_nn
      _ = _ := by rw [hpow_m m]; ring
  have hbp_eq : blockPoly d ((n : ℤ) - 1) (bonyRemainderCoeff d u.coeff v.coeff) =
      ∑' m : ℕ, blockPoly d ((n : ℤ) - 1)
        (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff))) := by
    ext x
    have heval : (ContinuousMap.evalCLM ℂ x)
        (∑' m : ℕ, blockPoly d ((n : ℤ) - 1)
          (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)))) =
        ∑' m : ℕ, blockPoly d ((n : ℤ) - 1)
          (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff))) x :=
      (ContinuousMap.evalCLM ℂ x).map_tsum hterm_s
    rw [show (∑' m : ℕ, blockPoly d ((n : ℤ) - 1)
          (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)))) x = _ from heval]
    simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, bonyRemainderCoeff_eq_tsum_symm hs p q u v]
    have hsum_k : ∀ ξ ∈ blockCube d ((n : ℤ) - 1),
        Summable (fun m : ℕ =>
          (dyadicSymbol d ((n : ℤ) - 1) (intFreq ξ) : ℂ) *
            UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ *
            UnitAddTorus.mFourier ξ x) := by
      intro ξ _
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr_lt).mul_left
          (3 * (2 : ℝ) ^ |s₁| * ‖u‖ * ‖v‖ * (2 : ℝ) ^ s)) fun m => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicSymbol_nonneg _ _),
          norm_mFourier_apply, mul_one]
      have hmc : ‖UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ‖ ≤
          (eLpNorm (⇑(remainderSlice d m v.coeff u.coeff)) p volume).toReal := by
        have h1 : ‖UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ‖ ≤
            (eLpNorm (⇑(remainderSlice d m v.coeff u.coeff)) 1 volume).toReal := by
          unfold UnitAddTorus.mFourierCoeff
          rw [eLpNorm_one_eq_lintegral_enorm (remainderSlice _ _ _ _).continuous.aestronglyMeasurable]
          calc ‖∫ y, UnitAddTorus.mFourier (-ξ) y • remainderSlice d m v.coeff u.coeff y‖
              ≤ ∫ y, ‖UnitAddTorus.mFourier (-ξ) y • remainderSlice d m v.coeff u.coeff y‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ = ∫ y, ‖remainderSlice d m v.coeff u.coeff y‖ :=
                MeasureTheory.integral_congr_ae (ae_of_all _ fun y => by
                  dsimp only; rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul])
            _ = (∫⁻ y, ‖remainderSlice d m v.coeff u.coeff y‖ₑ).toReal := by
                rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
                      (remainderSlice _ _ _ _).continuous.norm.aestronglyMeasurable]
                simp_rw [ofReal_norm]
        exact h1.trans (ENNReal.toReal_mono (eLpNorm_continuous_ne_top _ p)
          (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p)))
      calc dyadicSymbol d ((n : ℤ) - 1) (intFreq ξ) *
              ‖UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ‖
          ≤ 1 * (3 * (2 : ℝ) ^ |s₁| * ‖u‖ *
              ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * besovSeq d s₂ p v.coeff m)) :=
            mul_le_mul (dyadicSymbol_le_one _ _) (hmc.trans (hslice_bound m))
              (norm_nonneg _) zero_le_one
        _ ≤ 3 * (2 : ℝ) ^ |s₁| * ‖u‖ * ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * ‖v‖) := by
            rw [one_mul]; gcongr; exact PeriodicBesov.besovSeq_le_norm v m
        _ = _ := by rw [hpow_m m]; ring
    calc ∑ ξ ∈ blockCube d ((n : ℤ) - 1),
            (dyadicSymbol d ((n : ℤ) - 1) (intFreq ξ) : ℂ) *
              (∑' m : ℕ, UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ) *
              UnitAddTorus.mFourier ξ x
        = ∑ ξ ∈ blockCube d ((n : ℤ) - 1),
            ∑' m : ℕ, (dyadicSymbol d ((n : ℤ) - 1) (intFreq ξ) : ℂ) *
              UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ *
              UnitAddTorus.mFourier ξ x :=
          Finset.sum_congr rfl fun ξ _ => by rw [← tsum_mul_left, ← tsum_mul_right]
      _ = ∑' m : ℕ, ∑ ξ ∈ blockCube d ((n : ℤ) - 1),
            (dyadicSymbol d ((n : ℤ) - 1) (intFreq ξ) : ℂ) *
              UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ *
              UnitAddTorus.mFourier ξ x :=
          (Summable.tsum_finsetSum hsum_k).symm
  let G : ℕ → C(UnitAddTorus (Fin d), ℂ) := fun m =>
    blockPoly d ((n : ℤ) - 1) (UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)))
  have hG_sum : Summable (fun m : ℕ => (eLpNorm (⇑(G m)) p volume).toReal) := by
    refine ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr_lt).mul_left
      (lpKernelConst d * 3 * (2 : ℝ) ^ |s₁| * ‖u‖ * ‖v‖ * (2 : ℝ) ^ s)).of_nonneg_of_le
      (fun _ => ENNReal.toReal_nonneg) fun m => by
        calc (eLpNorm (⇑(G m)) p volume).toReal
            ≤ lpKernelConst d * (3 * (2 : ℝ) ^ |s₁| * ‖u‖ *
                ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * besovSeq d s₂ p v.coeff m)) := hblock_le m
          _ ≤ lpKernelConst d * (3 * (2 : ℝ) ^ |s₁| * ‖u‖ *
                ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * ‖v‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm v m)
                    (Real.rpow_nonneg (by norm_num) _))
                  (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) (norm_nonneg u)))
                (lpKernelConst_nonneg d)
          _ = _ := by rw [hpow_m m]; ring
  let partialS : ℕ → C(UnitAddTorus (Fin d), ℂ) := fun N => ∑ m ∈ Finset.range N, G m
  have ht_unif : Tendsto (fun N => ‖partialS N - ∑' m, G m‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hterm_s.hasSum.tendsto_sum_nat
  have ht_lp : Tendsto (fun N => (eLpNorm (⇑(partialS N)) p volume).toReal) atTop
      (nhds (eLpNorm (⇑(∑' m, G m)) p volume).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) ht_unif
    rw [Real.norm_eq_abs, abs_le]
    have hsub : (eLpNorm (⇑(partialS N - ∑' m, G m)) p volume).toReal ≤
        ‖partialS N - ∑' m, G m‖ := by
      have h1 := eLpNorm_le_eLpNorm_of_exponent_le (f := ⇑(partialS N - ∑' m, G m))
        (μ := volume) (le_top : p ≤ ⊤)
      rw [eLpNorm_exponent_top (partialS N - ∑' m, G m).continuous.aestronglyMeasurable] at h1
      have h2 := h1.trans (eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x =>
        ContinuousMap.norm_coe_le_norm _ x))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg _))
    have ha1 := eLpNorm_add_le (f := ⇑(partialS N - ∑' m, G m))
      (g := ⇑(∑' m, G m)) (μ := volume) (Fact.out : 1 ≤ p)
    have hrew1 : ⇑(partialS N - ∑' m, G m) + ⇑(∑' m, G m) = ⇑(partialS N) := by ext x; simp
    rw [hrew1] at ha1
    have ht1 := (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨eLpNorm_continuous_ne_top _ p, eLpNorm_continuous_ne_top _ p⟩)
      ha1).trans_eq (ENNReal.toReal_add (eLpNorm_continuous_ne_top _ p) (eLpNorm_continuous_ne_top _ p))
    have ha2 := eLpNorm_add_le (f := ⇑(∑' m, G m - partialS N))
      (g := ⇑(partialS N)) (μ := volume) (Fact.out : 1 ≤ p)
    have hrew2 : ⇑(∑' m, G m - partialS N) + ⇑(partialS N) = ⇑(∑' m, G m) := by ext x; simp
    rw [hrew2] at ha2
    have ht2 := (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨eLpNorm_continuous_ne_top _ p, eLpNorm_continuous_ne_top _ p⟩)
      ha2).trans_eq (ENNReal.toReal_add (eLpNorm_continuous_ne_top _ p) (eLpNorm_continuous_ne_top _ p))
    have hneg : eLpNorm (⇑(∑' m, G m - partialS N)) p volume =
        eLpNorm (⇑(partialS N - ∑' m, G m)) p volume := by
      rw [show ⇑(∑' m, G m - partialS N) = -⇑(partialS N - ∑' m, G m) by ext x; simp, eLpNorm_neg]
    rw [hneg] at ht2
    constructor <;> linarith
  have hlp_norm_le :
      (eLpNorm (⇑(blockPoly d ((n : ℤ) - 1) (bonyRemainderCoeff d u.coeff v.coeff))) p volume).toReal ≤
        ∑' m : ℕ, (eLpNorm (⇑(G m)) p volume).toReal := by
    rw [hbp_eq]
    refine le_of_tendsto ht_lp (Filter.Eventually.of_forall fun N => ?_)
    have htri : eLpNorm (⇑(partialS N)) p volume ≤
        ∑ m ∈ Finset.range N, eLpNorm (⇑(G m)) p volume := by
      have hcoe : (⇑(partialS N) : UnitAddTorus (Fin d) → ℂ) =
          ∑ m ∈ Finset.range N, ⇑(G m) := by dsimp [partialS]; ext x; simp
      rw [hcoe]
      exact eLpNorm_sum_le Fact.out
    have hfin_s : (∑ m ∈ Finset.range N, eLpNorm (⇑(G m)) p volume) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => eLpNorm_continuous_ne_top _ p
    exact ((ENNReal.toReal_mono hfin_s htri).trans_eq
      (ENNReal.toReal_sum fun _ _ => eLpNorm_continuous_ne_top _ p)).trans
      (hG_sum.sum_le_tsum (Finset.range N) fun _ _ => ENNReal.toReal_nonneg)
  have hpt_m : ∀ m : ℕ,
      (2 : ℝ) ^ (((n : ℝ) - 1) * s) * (eLpNorm (⇑(G m)) p volume).toReal ≤
        (3 * lpKernelConst d * (2 : ℝ) ^ |s₁| * ‖u‖) *
          (if n ≤ m + 3 then (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) *
            besovSeq d s₂ p v.coeff m else 0) := fun m => by
    by_cases hsep : m + 4 ≤ n
    · rw [ite_eq_right (by omega), mul_zero]
      simp [G, blockPoly_remainderSlice_eq_zero hsep v.coeff u.coeff]
    · rw [ite_eq_left (by omega)]
      calc _ ≤ (2 : ℝ) ^ (((n : ℝ) - 1) * s) *
              (lpKernelConst d * (3 * (2 : ℝ) ^ |s₁| * ‖u‖ *
                ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * besovSeq d s₂ p v.coeff m))) :=
            mul_le_mul_of_nonneg_left (hblock_le m) (Real.rpow_nonneg (by norm_num) _)
        _ = _ := by
            have hp : (2 : ℝ) ^ (((n : ℝ) - 1) * s) * (2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) =
                (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
            calc _ = (3 * lpKernelConst d * (2 : ℝ) ^ |s₁| * ‖u‖) *
                    (((2 : ℝ) ^ (((n : ℝ) - 1) * s) * (2 : ℝ) ^ (-(((m : ℝ) - 1) * s))) *
                      besovSeq d s₂ p v.coeff m) := by ring
              _ = _ := by rw [hp]
  obtain ⟨_, hc_sum, _, _⟩ := discrete_tail_memℓp_le hs 3 (besovSeq_nonneg d s₂ p v.coeff) v.memℓp
  unfold besovSeq blockLpNorm
  calc (2 : ℝ) ^ (((n : ℝ) - 1) * s) *
          (eLpNorm (⇑(blockPoly d ((n : ℤ) - 1) (bonyRemainderCoeff d u.coeff v.coeff))) p volume).toReal
      ≤ (2 : ℝ) ^ (((n : ℝ) - 1) * s) * ∑' m : ℕ, (eLpNorm (⇑(G m)) p volume).toReal :=
        mul_le_mul_of_nonneg_left hlp_norm_le (Real.rpow_nonneg (by norm_num) _)
    _ = ∑' m : ℕ, (2 : ℝ) ^ (((n : ℝ) - 1) * s) * (eLpNorm (⇑(G m)) p volume).toReal :=
        tsum_mul_left.symm
    _ ≤ ∑' m : ℕ, (3 * lpKernelConst d * (2 : ℝ) ^ |s₁| * ‖u‖) *
          (if n ≤ m + 3 then (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * s)) *
            besovSeq d s₂ p v.coeff m else 0) :=
        (hG_sum.mul_left _).tsum_le_tsum hpt_m ((hc_sum n).mul_left _)
    _ = _ := tsum_mul_left

/-- Explicit constant for the Bony remainder
`R : B^{s₁}_{∞,∞} × B^{s₂}_{p,q} → B^{s₁+s₂}_{p,q}` (`s₁ + s₂ > 0`). -/
def bonyRemainderConst (d : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  3 * lpKernelConst d * (2 : ℝ) ^ |s₁| * (2 : ℝ) ^ (3 * (s₁ + s₂)) *
    (1 - (2 : ℝ) ^ (-(s₁ + s₂)))⁻¹

theorem bonyRemainder_mem_and_norm {d : ℕ} {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : PeriodicBesov d s₁ ⊤ ⊤) (v : PeriodicBesov d s₂ p q) :
    Memℓp (besovSeq d (s₁ + s₂) p (bonyRemainderCoeff d u.coeff v.coeff)) q ∧
    ∀ hm, ‖(⟨besovSeq d (s₁ + s₂) p (bonyRemainderCoeff d u.coeff v.coeff), hm⟩ :
      lp (fun _ : ℕ => ℝ) q)‖ ≤ bonyRemainderConst d s₁ s₂ * ‖u‖ * ‖v‖ := by
  let W : ℝ := (2 : ℝ) ^ ((3 : ℝ) * (s₁ + s₂)) * (1 - (2 : ℝ) ^ (-(s₁ + s₂)))⁻¹
  let c₀ : ℝ := 3 * lpKernelConst d * (2 : ℝ) ^ |s₁| * ‖u‖
  have hc₀_nn : 0 ≤ c₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (lpKernelConst_nonneg d))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) (norm_nonneg u)
  obtain ⟨_, _, hc_mem, hc_norm⟩ :=
    discrete_tail_memℓp_le hs 3 (besovSeq_nonneg d s₂ p v.coeff) v.memℓp
  let c : ℕ → ℝ := fun n =>
    ∑' m : ℕ, if n ≤ m + 3 then (2 : ℝ) ^ (-(((m : ℝ) - (n : ℝ)) * (s₁ + s₂))) *
      besovSeq d s₂ p v.coeff m else 0
  let cLP : lp (fun _ : ℕ => ℝ) q := ⟨c, hc_mem⟩
  let dom : lp (fun _ : ℕ => ℝ) q := c₀ • cLP
  have hdom_le : ∀ n : ℕ, besovSeq d (s₁ + s₂) p (bonyRemainderCoeff d u.coeff v.coeff) n ≤ dom n :=
    fun n => by
      dsimp only [dom, cLP, c₀, c]
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact bonyRemainder_lp_bound hs p q u v n
  have hm : Memℓp (besovSeq d (s₁ + s₂) p (bonyRemainderCoeff d u.coeff v.coeff)) q :=
    dom.2.mono fun n => by
      rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ n)]
      exact hdom_le n
  refine ⟨hm, fun _ => ?_⟩
  calc ‖(⟨besovSeq d (s₁ + s₂) p (bonyRemainderCoeff d u.coeff v.coeff), hm⟩ :
          lp (fun _ : ℕ => ℝ) q)‖
      ≤ ‖dom‖ := lp.norm_mono (lt_of_lt_of_le zero_lt_one Fact.out).ne' fun n => by
          change ‖besovSeq d (s₁ + s₂) p (bonyRemainderCoeff d u.coeff v.coeff) n‖ ≤ ‖dom n‖
          rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ n)]
          exact (hdom_le n).trans (Real.le_norm_self _)
    _ = c₀ * ‖cLP‖ := by dsimp [dom]; rw [norm_smul, Real.norm_of_nonneg hc₀_nn]
    _ ≤ c₀ * (W * ‖v‖) := mul_le_mul_of_nonneg_left (hc_norm hc_mem) hc₀_nn
    _ = bonyRemainderConst d s₁ s₂ * ‖u‖ * ‖v‖ := by dsimp [c₀, bonyRemainderConst, W]; ring

private theorem bonyRemainder_summable_slice {d : ℕ} {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : PeriodicBesov d s₁ ⊤ ⊤) (v : PeriodicBesov d s₂ p q) (ξ : Fin d → ℤ) :
    Summable (fun m : ℕ => UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ) := by
  let s : ℝ := s₁ + s₂
  have hr : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr).mul_left
      (3 * (2 : ℝ) ^ |s₁| * ‖u‖ * ‖v‖ * (2 : ℝ) ^ s)) fun m => ?_
  have h1 : ‖UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ‖ ≤
      (eLpNorm (⇑(remainderSlice d m v.coeff u.coeff)) p volume).toReal := by
    have ha : ‖UnitAddTorus.mFourierCoeff (⇑(remainderSlice d m v.coeff u.coeff)) ξ‖ ≤
        (eLpNorm (⇑(remainderSlice d m v.coeff u.coeff)) 1 volume).toReal := by
      unfold UnitAddTorus.mFourierCoeff
      rw [eLpNorm_one_eq_lintegral_enorm (remainderSlice _ _ _ _).continuous.aestronglyMeasurable]
      calc ‖∫ y, UnitAddTorus.mFourier (-ξ) y • remainderSlice d m v.coeff u.coeff y‖
          ≤ ∫ y, ‖UnitAddTorus.mFourier (-ξ) y • remainderSlice d m v.coeff u.coeff y‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ y, ‖remainderSlice d m v.coeff u.coeff y‖ :=
            MeasureTheory.integral_congr_ae (ae_of_all _ fun y => by
              dsimp only; rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul])
        _ = (∫⁻ y, ‖remainderSlice d m v.coeff u.coeff y‖ₑ).toReal := by
            rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
                  (remainderSlice _ _ _ _).continuous.norm.aestronglyMeasurable]
            simp_rw [ofReal_norm]
    exact ha.trans (ENNReal.toReal_mono (eLpNorm_continuous_ne_top _ p)
      (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p)))
  calc _ ≤ 3 * (2 : ℝ) ^ |s₁| * ‖u‖ *
          ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * besovSeq d s₂ p v.coeff m) :=
        h1.trans (bonyRemainder_slice_bound p q u v m)
    _ ≤ 3 * (2 : ℝ) ^ |s₁| * ‖u‖ * ((2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) * ‖v‖) := by
        gcongr; exact PeriodicBesov.besovSeq_le_norm v m
    _ = _ := by
        have hp : (2 : ℝ) ^ (-(((m : ℝ) - 1) * s)) = (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ m := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) m,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        rw [hp]; ring

/-- **Bony Remainder Continuity (BCD Thm. 2.85)**:
`R : B^{s₁}_{∞,∞}(𝕋^d) →L[ℂ] B^{s₂}_{p,q}(𝕋^d) →L[ℂ] B^{s₁+s₂}_{p,q}(𝕋^d)` for all
`s₁, s₂ : ℝ` with `s₁ + s₂ > 0` and all `1 ≤ p, q ≤ ∞`. -/
def bonyRemainderCLM (d : ℕ) {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    PeriodicBesov d s₁ ⊤ ⊤ →L[ℂ] PeriodicBesov d s₂ p q →L[ℂ] PeriodicBesov d (s₁ + s₂) p q :=
  have hadd_v : ∀ (u : PeriodicBesov d s₁ ⊤ ⊤) (v₁ v₂ : PeriodicBesov d s₂ p q) (ξ : Fin d → ℤ),
      bonyRemainderCoeff d u.coeff (v₁ + v₂).coeff ξ =
        bonyRemainderCoeff d u.coeff v₁.coeff ξ + bonyRemainderCoeff d u.coeff v₂.coeff ξ :=
    fun u v₁ v₂ ξ => by
      rw [bonyRemainderCoeff_eq_tsum_symm hs p q u (v₁ + v₂) ξ,
          bonyRemainderCoeff_eq_tsum_symm hs p q u v₁ ξ,
          bonyRemainderCoeff_eq_tsum_symm hs p q u v₂ ξ,
          ← (bonyRemainder_summable_slice hs p q u v₁ ξ).tsum_add
            (bonyRemainder_summable_slice hs p q u v₂ ξ)]
      refine tsum_congr fun m => ?_
      simp_rw [mFourierCoeff_remainderSlice, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun δ _ => by
        split_ifs
        · simp_rw [mFourierCoeff_remainderTerm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by simp only [PeriodicBesov.coeff_add]; ring
        · simp
  have hsmul_v : ∀ (u : PeriodicBesov d s₁ ⊤ ⊤) (a : ℂ) (v : PeriodicBesov d s₂ p q) (ξ : Fin d → ℤ),
      bonyRemainderCoeff d u.coeff (a • v).coeff ξ = a * bonyRemainderCoeff d u.coeff v.coeff ξ :=
    fun u a v ξ => by
      rw [bonyRemainderCoeff_eq_tsum_symm hs p q u (a • v) ξ,
          bonyRemainderCoeff_eq_tsum_symm hs p q u v ξ, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      simp_rw [mFourierCoeff_remainderSlice, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => by
        split_ifs
        · simp_rw [mFourierCoeff_remainderTerm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp only [PeriodicBesov.coeff_smul]; ring
        · simp
  have hadd_u : ∀ (u₁ u₂ : PeriodicBesov d s₁ ⊤ ⊤) (v : PeriodicBesov d s₂ p q) (ξ : Fin d → ℤ),
      bonyRemainderCoeff d (u₁ + u₂).coeff v.coeff ξ =
        bonyRemainderCoeff d u₁.coeff v.coeff ξ + bonyRemainderCoeff d u₂.coeff v.coeff ξ :=
    fun u₁ u₂ v ξ => by
      rw [bonyRemainderCoeff_eq_tsum_symm hs p q (u₁ + u₂) v ξ,
          bonyRemainderCoeff_eq_tsum_symm hs p q u₁ v ξ,
          bonyRemainderCoeff_eq_tsum_symm hs p q u₂ v ξ,
          ← (bonyRemainder_summable_slice hs p q u₁ v ξ).tsum_add
            (bonyRemainder_summable_slice hs p q u₂ v ξ)]
      refine tsum_congr fun m => ?_
      simp_rw [mFourierCoeff_remainderSlice, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun δ _ => by
        split_ifs
        · simp_rw [mFourierCoeff_remainderTerm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by simp only [PeriodicBesov.coeff_add]; ring
        · simp
  have hsmul_u : ∀ (a : ℂ) (u : PeriodicBesov d s₁ ⊤ ⊤) (v : PeriodicBesov d s₂ p q) (ξ : Fin d → ℤ),
      bonyRemainderCoeff d (a • u).coeff v.coeff ξ = a * bonyRemainderCoeff d u.coeff v.coeff ξ :=
    fun a u v ξ => by
      rw [bonyRemainderCoeff_eq_tsum_symm hs p q (a • u) v ξ,
          bonyRemainderCoeff_eq_tsum_symm hs p q u v ξ, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      simp_rw [mFourierCoeff_remainderSlice, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => by
        split_ifs
        · simp_rw [mFourierCoeff_remainderTerm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp only [PeriodicBesov.coeff_smul]; ring
        · simp
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => ⟨bonyRemainderCoeff d u.coeff v.coeff, (bonyRemainder_mem_and_norm hs p q u v).1⟩
          map_add' := fun v₁ v₂ => by ext ξ; exact hadd_v u v₁ v₂ ξ
          map_smul' := fun a v => by ext ξ; exact hsmul_v u a v ξ }
      map_add' := fun u₁ u₂ => by ext v ξ; exact hadd_u u₁ u₂ v ξ
      map_smul' := fun a u => by ext v ξ; exact hsmul_u a u v ξ }
    (bonyRemainderConst d s₁ s₂) fun u v => (bonyRemainder_mem_and_norm hs p q u v).2 _

@[simp]
theorem coeff_bonyRemainderCLM {d : ℕ} {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : PeriodicBesov d s₁ ⊤ ⊤) (v : PeriodicBesov d s₂ p q) (ξ : Fin d → ℤ) :
    (bonyRemainderCLM d hs p q u v).coeff ξ = bonyRemainderCoeff d u.coeff v.coeff ξ := rfl

theorem norm_bonyRemainderCLM_le {d : ℕ} {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : PeriodicBesov d s₁ ⊤ ⊤) (v : PeriodicBesov d s₂ p q) :
    ‖bonyRemainderCLM d hs p q u v‖ ≤ bonyRemainderConst d s₁ s₂ * ‖u‖ * ‖v‖ := by
  have hC_nn : 0 ≤ bonyRemainderConst d s₁ s₂ := by
    unfold bonyRemainderConst
    have hr : (2 : ℝ) ^ (-(s₁ + s₂)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (lpKernelConst_nonneg d))
      (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _))
      (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
  unfold bonyRemainderCLM
  exact (ContinuousLinearMap.le_opNorm₂ _ u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous₂_norm_le _ hC_nn _) (norm_nonneg u))
      (norm_nonneg v))

/-! ## Kato–Ponce / Moser Tame Product Estimates -/

/-- Explicit constant for the Kato–Ponce / Moser tame product estimate in `B^s_{p,q}(𝕋^d)`
(`s > 0`). -/
def katoPonceBesovConst (d : ℕ) (s : ℝ) : ℝ :=
  bonyParaproductLinfConst d s + bonyRemainderConst d 0 s * lpKernelConst d

/-- **Kato–Ponce / Moser Tame Product Estimate in `B^s_{p,q}(𝕋^d)`** (`s > 0`, `1 ≤ p, q ≤ ∞`):
for any `u, v ∈ L^∞(𝕋^d)` whose Fourier series belong to `B^s_{p,q}(𝕋^d)`, the pointwise product
`u * v` belongs to `B^s_{p,q}(𝕋^d)` with
`‖u v‖_{B^s_{p,q}} ≤ C_{d,s} * (‖u‖_{L^∞} * ‖v‖_{B^s_{p,q}} + ‖v‖_{L^∞} * ‖u‖_{B^s_{p,q}})`. -/
theorem norm_mul_besov_tame {d : ℕ} {s : ℝ} (hs : 0 < s) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u v : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))))
    (hu : PeriodicBesov d s p q) (hv : PeriodicBesov d s p q)
    (hcu : ∀ k, hu.coeff k = UnitAddTorus.mFourierCoeff (⇑u) k)
    (hcv : ∀ k, hv.coeff k = UnitAddTorus.mFourierCoeff (⇑v) k) :
    ∃ w : PeriodicBesov d s p q,
      (∀ k, w.coeff k = UnitAddTorus.mFourierCoeff (fun x => u x * v x) k) ∧
      ‖w‖ ≤ katoPonceBesovConst d s * (‖u‖ * ‖hv‖ + ‖v‖ * ‖hu‖) := by
  let u0 : PeriodicBesov d 0 ⊤ ⊤ := ofLpCLM d ⊤ u
  have h0s : 0 < 0 + s := by linarith
  let w_raw : PeriodicBesov d (0 + s) p q := bonyRemainderCLM d h0s p q u0 hv
  let w_rem : PeriodicBesov d s p q := ⟨w_raw.coeff, by simpa only [zero_add] using w_raw.memℓp⟩
  let w : PeriodicBesov d s p q :=
    bonyParaproductLinfCLM d s p q u hv + bonyParaproductLinfCLM d s p q v hu + w_rem
  refine ⟨w, fun ξ => ?_, ?_⟩
  · have hm_u2 : MemLp (⇑u) 2 volume := (Lp.memLp u).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
    have hm_v2 : MemLp (⇑v) 2 volume := (Lp.memLp v).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
    let hu2 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hm_u2.toLp (⇑u)
    let hv2 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hm_v2.toLp (⇑v)
    have hcu2 : UnitAddTorus.mFourierCoeff (⇑hu2) = UnitAddTorus.mFourierCoeff (⇑u) :=
      funext fun k => by
        unfold UnitAddTorus.mFourierCoeff
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hm_u2] with x hx; rw [show hu2 x = u x from hx]
    have hcv2 : UnitAddTorus.mFourierCoeff (⇑hv2) = UnitAddTorus.mFourierCoeff (⇑v) :=
      funext fun k => by
        unfold UnitAddTorus.mFourierCoeff
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hm_v2] with x hx; rw [show hv2 x = v x from hx]
    have hprod_eq : UnitAddTorus.mFourierCoeff (fun x => hu2 x * hv2 x) ξ =
        UnitAddTorus.mFourierCoeff (fun x => u x * v x) ξ := by
      unfold UnitAddTorus.mFourierCoeff
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hm_u2, MemLp.coeFn_toLp hm_v2] with x hx hy
      rw [show hu2 x = u x from hx, show hv2 x = v x from hy]
    rw [← hprod_eq, mFourierCoeff_mul_eq_bony hu2 hv2 ξ, hcu2, hcv2]
    simp only [w, w_rem, w_raw, PeriodicBesov.coeff_add, coeff_bonyParaproductLinfCLM,
      coeff_bonyRemainderCLM, u0]
    rw [show (ofLpCLM d ⊤ u).coeff = UnitAddTorus.mFourierCoeff (⇑u) from
          funext (coeff_ofLpCLM ⊤ u),
        show hv.coeff = UnitAddTorus.mFourierCoeff (⇑v) from funext hcv,
        show hu.coeff = UnitAddTorus.mFourierCoeff (⇑u) from funext hcu]
  · have hrem_norm : ‖w_rem‖ = ‖w_raw‖ := by
      change ‖(⟨besovSeq d s p w_raw.coeff, w_rem.memℓp⟩ : lp (fun _ : ℕ => ℝ) q)‖ =
        ‖(⟨besovSeq d (0 + s) p w_raw.coeff, w_raw.memℓp⟩ : lp (fun _ : ℕ => ℝ) q)‖
      congr 1; ext n; simp [besovSeq]
    have h1 := norm_bonyParaproductLinfCLM_le s p q u hv
    have h2 := norm_bonyParaproductLinfCLM_le s p q v hu
    have hrem_nn : 0 ≤ bonyRemainderConst d 0 s := by
      unfold bonyRemainderConst
      have hr : (2 : ℝ) ^ (-(0 + s)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (lpKernelConst_nonneg d))
        (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _))
        (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
    have h3 : ‖w_rem‖ ≤ bonyRemainderConst d 0 s * lpKernelConst d * ‖u‖ * ‖hv‖ := by
      rw [hrem_norm]
      calc ‖w_raw‖ ≤ bonyRemainderConst d 0 s * ‖u0‖ * ‖hv‖ :=
            norm_bonyRemainderCLM_le h0s p q u0 hv
        _ ≤ bonyRemainderConst d 0 s * (lpKernelConst d * ‖u‖) * ‖hv‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((ofLpCLM d ⊤).le_opNorm u |>.trans
                (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _
                  (lpKernelConst_nonneg d) _) (norm_nonneg u))) hrem_nn) (norm_nonneg hv)
        _ = _ := by ring
    have hpara_nn : 0 ≤ bonyParaproductLinfConst d s := by
      unfold bonyParaproductLinfConst; positivity
    calc ‖w‖ ≤ ‖bonyParaproductLinfCLM d s p q u hv‖ +
            ‖bonyParaproductLinfCLM d s p q v hu‖ + ‖w_rem‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ bonyParaproductLinfConst d s * ‖u‖ * ‖hv‖ +
            bonyParaproductLinfConst d s * ‖v‖ * ‖hu‖ +
            bonyRemainderConst d 0 s * lpKernelConst d * ‖u‖ * ‖hv‖ := by linarith
      _ ≤ katoPonceBesovConst d s * (‖u‖ * ‖hv‖ + ‖v‖ * ‖hu‖) := by
          unfold katoPonceBesovConst
          nlinarith [mul_nonneg hrem_nn (lpKernelConst_nonneg d),
            mul_nonneg (norm_nonneg v) (norm_nonneg hu)]

/-- Explicit constant for the Kato–Ponce / Moser tame product estimate in `PeriodicSobolev d s`. -/
def katoPonceSobolevConst (d : ℕ) (s : ℝ) : ℝ :=
  √2 * weightHighConst s * katoPonceBesovConst d s * (weightLowConst s)⁻¹

/-- **Kato–Ponce / Moser Tame Product Estimate in `H^s(𝕋^d)`** (`s > 0`, `u, v ∈ H^s ∩ L^∞`):
`‖u v‖_{H^s} ≤ C_{d,s} * (‖u‖_{L^∞} * ‖v‖_{H^s} + ‖v‖_{L^∞} * ‖u‖_{H^s})`. -/
theorem norm_mul_sobolev_tame_of_memLinf {d : ℕ} {s : ℝ} (hs : 0 < s)
    (u v : PeriodicSobolev d s)
    (uInf vInf : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))))
    (hcu : ∀ k, u.coeff k = UnitAddTorus.mFourierCoeff (⇑uInf) k)
    (hcv : ∀ k, v.coeff k = UnitAddTorus.mFourierCoeff (⇑vInf) k) :
    ∃ w : PeriodicSobolev d s,
      (∀ k, w.coeff k = UnitAddTorus.mFourierCoeff (fun x => uInf x * vInf x) k) ∧
      ‖w‖ ≤ katoPonceSobolevConst d s * (‖uInf‖ * ‖v‖ + ‖vInf‖ * ‖u‖) := by
  let bu := (besovSobolevEquiv d s).symm u
  let bv := (besovSobolevEquiv d s).symm v
  obtain ⟨bw, hbw_c, hbw_n⟩ := norm_mul_besov_tame hs 2 2 uInf vInf bu bv hcu hcv
  refine ⟨besovSobolevEquiv d s bw, fun k => by rw [coeff_besovSobolevEquiv, hbw_c k], ?_⟩
  have h1 := besovSobolevEquiv_norm_le s bw
  have hu_n := norm_besovSobolevEquiv_symm_le s u
  have hv_n := norm_besovSobolevEquiv_symm_le s v
  have hC_nn : 0 ≤ katoPonceBesovConst d s := by
    unfold katoPonceBesovConst bonyParaproductLinfConst bonyRemainderConst
    have hr : (2 : ℝ) ^ (-(0 + s)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (lpKernelConst_nonneg d))
        (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _))
        (inv_nonneg.mpr (sub_nonneg.mpr hr.le))) (lpKernelConst_nonneg d))
  calc ‖besovSobolevEquiv d s bw‖
      ≤ √2 * weightHighConst s * ‖bw‖ := h1
    _ ≤ √2 * weightHighConst s * (katoPonceBesovConst d s * (‖uInf‖ * ‖bv‖ + ‖vInf‖ * ‖bu‖)) :=
        mul_le_mul_of_nonneg_left hbw_n (mul_nonneg (Real.sqrt_nonneg _) (weightHighConst_pos s).le)
    _ ≤ √2 * weightHighConst s * (katoPonceBesovConst d s *
          (‖uInf‖ * ((weightLowConst s)⁻¹ * ‖v‖) + ‖vInf‖ * ((weightLowConst s)⁻¹ * ‖u‖))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_nn)
          (mul_nonneg (Real.sqrt_nonneg _) (weightHighConst_pos s).le)
        exact add_le_add (mul_le_mul_of_nonneg_left hv_n (norm_nonneg uInf))
          (mul_le_mul_of_nonneg_left hu_n (norm_nonneg vInf))
    _ = katoPonceSobolevConst d s * (‖uInf‖ * ‖v‖ + ‖vInf‖ * ‖u‖) := by
        unfold katoPonceSobolevConst; ring

/-- **Kato–Ponce / Moser Tame Product Estimate on `PeriodicSobolev d s`** (`s > d / 2`):
directly bounds the Banach-algebra product `FluidKinetic.mul _ u v` by
`C_{d,s} * (‖u‖_{L^∞} * ‖v‖_{H^s} + ‖v‖_{L^∞} * ‖u‖_{H^s})` using
`toContinuousMapCLM`. -/
theorem norm_mul_sobolev_tame {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicSobolev d s) :
    ‖FluidKinetic.mul (by linarith : (d : ℝ) < 2 * s) u v‖ ≤
      katoPonceSobolevConst d s *
        (‖toContinuousMapCLM (by linarith : (d : ℝ) < 2 * s) u‖ * ‖v‖ +
         ‖toContinuousMapCLM (by linarith : (d : ℝ) < 2 * s) v‖ * ‖u‖) := by
  have hs2 : (d : ℝ) < 2 * s := by linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hs0 : 0 ≤ s := hs_pos.le
  let uc := toContinuousMapCLM hs2 u
  let vc := toContinuousMapCLM hs2 v
  let uInf : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))) := ContinuousMap.toLp ⊤ volume ℂ uc
  let vInf : Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))) := ContinuousMap.toLp ⊤ volume ℂ vc
  have hcoeff_top : ∀ (f : C(UnitAddTorus (Fin d), ℂ)) (k : Fin d → ℤ),
      UnitAddTorus.mFourierCoeff (⇑(ContinuousMap.toLp ⊤ volume ℂ f)) k =
        UnitAddTorus.mFourierCoeff (⇑f) k := fun f k => by
    unfold UnitAddTorus.mFourierCoeff
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := ⊤) volume f] with x hx
    rw [hx]
  have hcu : ∀ k, u.coeff k = UnitAddTorus.mFourierCoeff (⇑uInf) k := fun k => by
    rw [show uInf = ContinuousMap.toLp ⊤ volume ℂ uc from rfl, hcoeff_top uc k]
    have hlp := toLp_toContinuousMapCLM hs2 u
    rw [← UnitAddTorus.mFourierCoeff_toLp, hlp, PeriodicSobolev.mFourierCoeff_toL2CLM]
  have hcv : ∀ k, v.coeff k = UnitAddTorus.mFourierCoeff (⇑vInf) k := fun k => by
    rw [show vInf = ContinuousMap.toLp ⊤ volume ℂ vc from rfl, hcoeff_top vc k]
    have hlp := toLp_toContinuousMapCLM hs2 v
    rw [← UnitAddTorus.mFourierCoeff_toLp, hlp, PeriodicSobolev.mFourierCoeff_toL2CLM]
  obtain ⟨w, hw_c, hw_n⟩ := norm_mul_sobolev_tame_of_memLinf hs_pos u v uInf vInf hcu hcv
  have hEq : FluidKinetic.mul hs2 u v = w := by
    apply PeriodicSobolev.ext_coeff; intro k
    rw [hw_c k]
    have hmul_c : (FluidKinetic.mul hs2 u v).coeff k = UnitAddTorus.mFourierCoeff (fun x => uc x * vc x) k := by
      have hlp := toLp_toContinuousMapCLM hs2 (FluidKinetic.mul hs2 u v)
      have hcont := toContinuousMapCLM_mul hs2 u v
      rw [← PeriodicSobolev.mFourierCoeff_toL2CLM hs0 (FluidKinetic.mul hs2 u v) k,
          ← hlp, UnitAddTorus.mFourierCoeff_toLp, hcont]
      rfl
    rw [hmul_c]
    unfold UnitAddTorus.mFourierCoeff
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := ⊤) volume uc,
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := ⊤) volume vc] with x hx hy
    rw [hx, hy]
  have hu_le : ‖uInf‖ ≤ ‖uc‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := ⊤) volume uc),
        eLpNorm_exponent_top uc.continuous.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm uc x))).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg uc))
  have hv_le : ‖vInf‖ ≤ ‖vc‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := ⊤) volume vc),
        eLpNorm_exponent_top vc.continuous.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm vc x))).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg vc))
  have hC_nn : 0 ≤ katoPonceSobolevConst d s := by
    unfold katoPonceSobolevConst katoPonceBesovConst bonyParaproductLinfConst bonyRemainderConst
    have hr : (2 : ℝ) ^ (-(0 + s)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (weightHighConst_pos s).le)
      (add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (lpKernelConst_nonneg d))
          (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _))
          (inv_nonneg.mpr (sub_nonneg.mpr hr.le))) (lpKernelConst_nonneg d))))
      (inv_nonneg.mpr (weightLowConst_pos s).le)
  rw [hEq]
  exact hw_n.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hu_le (norm_nonneg v))
      (mul_le_mul_of_nonneg_right hv_le (norm_nonneg u))) hC_nn)

end

end TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley
