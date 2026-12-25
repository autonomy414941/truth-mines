module

public import TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley.BonyParaproduct

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuous Witnesses for Periodic Littlewood–Paley, Besov, and Bony Theory

This module provides concrete, machine-checked non-vacuity and sharpness witnesses for every main
construction in `LittlewoodPaley`:

1. **Exact dyadic isolation of powers of `2`**: for `k = Pi.single 0 (2 ^ (a + 1))` (`a : ℕ`,
   `d ≥ 1`), `dyadicSymbol d a (intFreq k) = 1` and `dyadicSymbol d j (intFreq k) = 0` for all
   `j ≠ a`.
2. **Pure Fourier-mode Besov elements** (`modeBesov`) with positive norm, and a nonzero
   `B^{d/2}_{2,1}(𝕋^d) ↪ C(𝕋^d)` witness (`modeBesov_zero_toContinuousMap_eq_one`).
3. **Strict critical embedding `B^{d/2}_{2,1}(𝕋^d) ⊊ B^{d/2}_{2,∞}(𝕋^d)`** (`d ≥ 1`):
   the lacunary distribution `lacunaryBesov d` has `‖lacunaryBesov d‖_{B^{d/2}_{2,∞}} = 1` while
   no element of `B^{d/2}_{2,1}(𝕋^d)` has the same Fourier coefficients.
4. **Nonzero Bony decomposition witness** (`d ≥ 1`): explicit trigonometric polynomials `u, v`
   with `T_u v ≠ 0`, `R(u, v) ≠ 0`, and exact identity `u v = T_u v + T_v u + R(u, v)`.
5. **Nonzero Kato–Ponce / Moser tame estimate witness** (`d ≥ 1`): explicit nonzero
   `u = v ∈ H^{d/2 + 1}(𝕋^d)` with `FluidKinetic.mul _ u v ≠ 0` satisfying `norm_mul_sobolev_tame`.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley

noncomputable section

open scoped ENNReal Classical TruthMines.Core.EuclideanPeriodization
open Filter Topology MeasureTheory
open TruthMines.Core.EuclideanPeriodization TruthMines.Core.Analysis.FluidKinetic

/-! ## Exact Dyadic Isolation of Dyadic Axis Frequencies -/

/-- Exact Euclidean norm of a single-axis integer frequency `Pi.single i z`. -/
theorem norm_intFreq_single {d : ℕ} (i : Fin d) (z : ℤ) :
    ‖intFreq (Pi.single i z)‖ = |(z : ℝ)| := by
  have hsq : ‖intFreq (Pi.single i z)‖ ^ 2 = |(z : ℝ)| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single i]
    · simp [intFreq_apply, Real.norm_eq_abs]
    · intro j _ hj; simp [intFreq_apply, Pi.single_eq_of_ne hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- For any axis power-of-two frequency `k = Pi.single i (2 ^ (a + 1))` (`a : ℕ`), the dyadic
symbol `ψ_j(k)` equals `1` at `j = a` and `0` for every `j ≠ a`. -/
theorem dyadicSymbol_single_two_pow {d : ℕ} (i : Fin d) (a : ℕ) (j : ℤ) :
    dyadicSymbol d j (intFreq (Pi.single i ((2 : ℤ) ^ (a + 1)))) =
      if j = (a : ℤ) then 1 else 0 := by
  have hnorm : ‖intFreq (Pi.single i ((2 : ℤ) ^ (a + 1)))‖ = (2 : ℝ) ^ (a + 1) := by
    rw [norm_intFreq_single]
    push_cast; exact abs_of_nonneg (by positivity)
  split_ifs with hja
  · subst hja
    rw [dyadicSymbol_of_nonneg (Nat.cast_nonneg a)]
    unfold lpShell
    have hns : ‖(2 : ℝ) ^ (-(a : ℤ)) • intFreq (Pi.single i ((2 : ℤ) ^ (a + 1)))‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm, zpow_neg, zpow_natCast,
          pow_succ, mul_comm ((2 : ℝ) ^ a) 2, ← mul_assoc, mul_comm ((2 : ℝ) ^ a)⁻¹ 2,
          mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    have hnh : ‖(2 : ℝ)⁻¹ • ((2 : ℝ) ^ (-(a : ℤ)) • intFreq (Pi.single i ((2 : ℤ) ^ (a + 1))))‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hns]; norm_num
    rw [lpCutoff_eq_one_of_norm_le hnh.le,
        lpCutoff_eq_zero_of_norm_ge (by linarith [hns] : (3 / 2 : ℝ) ≤ _), sub_zero]
  · by_cases hlt : j < -1
    · exact dyadicSymbol_of_lt hlt _
    · by_cases hm1 : j = -1
      · subst hm1; rw [dyadicSymbol_neg_one]
        apply lpCutoff_eq_zero_of_norm_ge
        rw [hnorm]
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (a + 1) := by
          have : 2 ≤ 2 ^ (a + 1) := by
            simpa [pow_one] using Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos a)
          exact_mod_cast this
        linarith
      · have hj0 : 0 ≤ j := by omega
        by_cases hlt' : j < (a : ℤ)
        · apply dyadicSymbol_eq_zero_of_norm_ge (by omega)
          rw [hnorm]
          have hle : j + 2 ≤ (a : ℤ) + 1 := by omega
          calc 3 * (2 : ℝ) ^ j
              ≤ 4 * (2 : ℝ) ^ j := by
                have : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
                linarith
            _ = (2 : ℝ) ^ (j + 2) := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            _ ≤ (2 : ℝ) ^ ((a : ℤ) + 1) := zpow_le_zpow_right₀ (by norm_num) hle
            _ = (2 : ℝ) ^ (a + 1) := by
                rw [show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by omega, zpow_natCast]
        · have hgt : (a : ℤ) + 1 ≤ j := by omega
          apply dyadicSymbol_eq_zero_of_norm_le hj0
          rw [hnorm, show (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ ((a : ℤ) + 1) by
            rw [show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by omega, zpow_natCast]]
          exact zpow_le_zpow_right₀ (by norm_num) hgt

/-! ## Pure Fourier-Mode Besov Witness and Constant-Mode Critical Embedding -/

/-- The `eLpNorm` of a pure character `a • mFourier k` equals `‖a‖` for all `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_smul_mFourier {d : ℕ} (a : ℂ) (k : Fin d → ℤ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (eLpNorm (fun x : UnitAddTorus (Fin d) => a * UnitAddTorus.mFourier k x) p volume).toReal = ‖a‖ := by
  have heq : (fun x : UnitAddTorus (Fin d) => ‖a * UnitAddTorus.mFourier k x‖ₑ) =
      fun _ => ‖a‖ₑ := funext fun x => by
    rw [enorm_mul, ← ofReal_norm (UnitAddTorus.mFourier k x), norm_mFourier_apply,
        ENNReal.ofReal_one, mul_one]
  have hmeas : AEStronglyMeasurable (fun x : UnitAddTorus (Fin d) => a * UnitAddTorus.mFourier k x) volume :=
    (continuous_const.mul (UnitAddTorus.mFourier k).continuous).aestronglyMeasurable
  by_cases hpt : p = ⊤
  · subst hpt
    rw [eLpNorm_exponent_top hmeas]
    have h1 : eLpNormEssSup (fun x : UnitAddTorus (Fin d) => a * UnitAddTorus.mFourier k x) volume = ‖a‖ₑ := by
      have : eLpNormEssSup (fun x : UnitAddTorus (Fin d) => a * UnitAddTorus.mFourier k x) volume =
          essSup (fun _ : UnitAddTorus (Fin d) => ‖a‖ₑ) volume := by
        unfold eLpNormEssSup; congr 1
      rw [this, essSup_const _ (by
        intro h; have h1 := congr_arg (fun μ => μ Set.univ) h; simp at h1)]
    rw [h1, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg a)]
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hmeas]
    have heq' : ∀ x : UnitAddTorus (Fin d),
        ‖a * UnitAddTorus.mFourier k x‖ₑ = ‖a‖ₑ := congr_fun heq
    simp_rw [heq']
    simp only [one_div, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg a)]

/-- Pure zero-frequency mode `1 ∈ B^s_{p,q}(𝕋^d)` for all `d, s, p, q`. -/
def modeZeroBesov (d : ℕ) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    PeriodicBesov d s p q :=
  ⟨Pi.single 0 1, by
    by_cases hqt : q = ⊤
    · subst hqt
      exact memℓp_infty ⟨besovSeq d s p (Pi.single 0 (1 : ℂ)) 0, by
        rintro _ ⟨n, rfl⟩; dsimp only
        rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
        by_cases hn : n = 0
        · subst hn; exact le_rfl
        · have hz : besovSeq d s p (Pi.single 0 (1 : ℂ)) n = 0 := by
            unfold besovSeq blockLpNorm
            have hb : blockPoly d ((n : ℤ) - 1) (Pi.single 0 (1 : ℂ)) = 0 := by
              ext x; simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply,
                ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply]
              refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hk : k = 0
              · subst hk
                rw [dyadicSymbol_eq_zero_of_norm_le (by omega : 0 ≤ (n : ℤ) - 1)
                  (by rw [intFreq_zero, norm_zero]; positivity)]; simp
              · simp [Pi.single_eq_of_ne hk]
            simp [hb]
          rw [hz]; exact besovSeq_nonneg _ _ _ _ _⟩
    · have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hqt
      refine (memℓp_gen_iff hq_pos).mpr (summable_of_ne_finset_zero (s := {0}) fun n hn => ?_)
      simp only [Finset.mem_singleton] at hn
      have hz : besovSeq d s p (Pi.single 0 (1 : ℂ)) n = 0 := by
        unfold besovSeq blockLpNorm
        have hb : blockPoly d ((n : ℤ) - 1) (Pi.single 0 (1 : ℂ)) = 0 := by
          ext x; simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply,
            ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = 0
          · subst hk
            rw [dyadicSymbol_eq_zero_of_norm_le (by omega : 0 ≤ (n : ℤ) - 1)
              (by rw [intFreq_zero, norm_zero]; positivity)]; simp
          · simp [Pi.single_eq_of_ne hk]
        simp [hb]
      simp [hz, Real.zero_rpow hq_pos.ne']⟩

theorem blockPoly_zero_mode_zero {d : ℕ} :
    blockPoly d (-1) (Pi.single 0 (1 : ℂ)) = 1 := by
  ext x
  simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, ContinuousMap.one_apply]
  rw [Finset.sum_eq_single 0]
  · simp [dyadicSymbol_neg_one, intFreq_zero,
      lpCutoff_eq_one_of_norm_le (by rw [norm_zero]; norm_num : ‖(0 : Space d)‖ ≤ 1),
      UnitAddTorus.mFourier]
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro h0; exact (h0 (mem_freqCube_iff.mpr fun _ => by simp)).elim

/-- Non-vacuity of the critical embedding `B^{d/2}_{2,1}(𝕋^d) ↪ C(𝕋^d)`: the constant mode `1`
maps to the constant function `1` of norm `1 > 0`. -/
theorem modeZeroBesov_toContinuousMap_eq_one (d : ℕ) :
    toContinuousMapOfBesov21CLM d (modeZeroBesov d ((d : ℝ) / 2) 2 1) = 1 ∧
      0 < ‖toContinuousMapOfBesov21CLM d (modeZeroBesov d ((d : ℝ) / 2) 2 1)‖ := by
  have heq : toContinuousMapOfBesov21CLM d (modeZeroBesov d ((d : ℝ) / 2) 2 1) = 1 := by
    change ∑' n : ℕ, blockPoly d ((n : ℤ) - 1) (Pi.single 0 (1 : ℂ)) = 1
    rw [tsum_eq_single 0]
    · exact blockPoly_zero_mode_zero
    · intro n hn
      ext x; simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = 0
      · subst hk
        rw [dyadicSymbol_eq_zero_of_norm_le (by omega : 0 ≤ (n : ℤ) - 1)
          (by rw [intFreq_zero, norm_zero]; positivity)]
        simp
      · simp [Pi.single_eq_of_ne hk]
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 : ‖(1 : C(UnitAddTorus (Fin d), ℂ))‖ = 1 := by
    refine le_antisymm (ContinuousMap.norm_le _ zero_le_one |>.mpr fun _ => by simp) ?_
    simp
  linarith

/-! ## Strict Critical Embedding Witness: `B^{d/2}_{2,1}(𝕋^d) ⊊ B^{d/2}_{2,∞}(𝕋^d)` -/

/-- Lacunary Fourier coefficient sequence supported on `k_m = Pi.single 0 (2^(3m + 1))` with
amplitude `2^(-3m * d / 2)`. -/
def lacunaryCoeff (d : ℕ) [NeZero d] (k : Fin d → ℤ) : ℂ :=
  if h : ∃ m : ℕ, k = Pi.single 0 ((2 : ℤ) ^ (3 * m + 1)) then
    (((2 : ℝ) ^ (-((3 * (Classical.choose h) : ℝ) * ((d : ℝ) / 2))) : ℝ) : ℂ)
  else 0

private theorem lacunaryCoeff_blockPoly {d : ℕ} [NeZero d] (n : ℕ) :
    blockPoly d ((n : ℤ) - 1) (lacunaryCoeff d) =
      if ∃ m : ℕ, n = 3 * m + 1 then
        ((((2 : ℝ) ^ (-((((n - 1) : ℕ) : ℝ) * ((d : ℝ) / 2))) : ℝ) : ℂ)) •
          UnitAddTorus.mFourier (Pi.single 0 ((2 : ℤ) ^ n))
      else 0 := by
  have hne_0 : ∀ m : ℕ,
      Pi.single (0 : Fin d) ((2 : ℤ) ^ (3 * m + 1)) ∈ blockCube d ((3 * m : ℕ) : ℤ) := by
    intro m; apply mem_blockCube_of_dyadicSymbol_ne_zero (by omega)
    rw [show dyadicSymbol d ((3 * m : ℕ) : ℤ) (intFreq (Pi.single 0 ((2 : ℤ) ^ (3 * m + 1)))) = 1 by
      simpa using dyadicSymbol_single_two_pow 0 (3 * m) ((3 * m : ℕ) : ℤ)]
    norm_num
  split_ifs with hex
  · obtain ⟨m, rfl⟩ := hex
    ext x
    simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (Pi.single (0 : Fin d) ((2 : ℤ) ^ (3 * m + 1)))]
    · have hidx : ((3 * m + 1 : ℕ) : ℤ) - 1 = ((3 * m : ℕ) : ℤ) := by omega
      rw [hidx, dyadicSymbol_single_two_pow 0 (3 * m) ((3 * m : ℕ) : ℤ), ite_eq_left rfl,
          Complex.ofReal_one, one_mul]
      have hhex : ∃ m' : ℕ, (Pi.single 0 ((2 : ℤ) ^ (3 * m + 1)) : Fin d → ℤ) =
          Pi.single 0 ((2 : ℤ) ^ (3 * m' + 1)) := ⟨m, rfl⟩
      have hch : Classical.choose hhex = m := by
        have hspec := congr_fun (Classical.choose_spec hhex) 0
        simp only [Pi.single_eq_same] at hspec
        have hpow : (2 : ℤ) ^ (3 * m + 1) = (2 : ℤ) ^ (3 * Classical.choose hhex + 1) := hspec
        have he : 3 * m + 1 = 3 * Classical.choose hhex + 1 :=
          Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by exact_mod_cast hpow)
        omega
      simp only [lacunaryCoeff, dite_eq_left hhex, hch, show 3 * m + 1 - 1 = 3 * m by omega]
      push_cast; rfl
    · intro k _ hk
      by_cases hkm : ∃ m' : ℕ, k = Pi.single 0 ((2 : ℤ) ^ (3 * m' + 1))
      · obtain ⟨m', rfl⟩ := hkm
        have hne : m' ≠ m := fun h => hk (by subst h; rfl)
        have hidx : ((3 * m + 1 : ℕ) : ℤ) - 1 = ((3 * m : ℕ) : ℤ) := by omega
        rw [hidx, dyadicSymbol_single_two_pow 0 (3 * m') ((3 * m : ℕ) : ℤ),
            ite_eq_right (by omega : ((3 * m : ℕ) : ℤ) ≠ ((3 * m' : ℕ) : ℤ)),
            Complex.ofReal_zero, zero_mul, zero_mul]
      · simp [lacunaryCoeff, dite_eq_right hkm]
    · intro hnot
      have hidx : ((3 * m + 1 : ℕ) : ℤ) - 1 = ((3 * m : ℕ) : ℤ) := by omega
      rw [hidx] at hnot; exact (hnot (hne_0 m)).elim
  · ext x
    simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkm : ∃ m : ℕ, k = Pi.single 0 ((2 : ℤ) ^ (3 * m + 1))
    · obtain ⟨m, rfl⟩ := hkm
      have hne : ((n : ℤ) - 1) ≠ ((3 * m : ℕ) : ℤ) := fun h => hex ⟨m, by omega⟩
      rw [dyadicSymbol_single_two_pow 0 (3 * m) ((n : ℤ) - 1), ite_eq_right hne,
          Complex.ofReal_zero, zero_mul, zero_mul]
    · simp [lacunaryCoeff, dite_eq_right hkm]

theorem besovSeq_lacunaryCoeff {d : ℕ} [NeZero d] (n : ℕ) :
    besovSeq d ((d : ℝ) / 2) 2 (lacunaryCoeff d) n =
      if ∃ m : ℕ, n = 3 * m + 1 then 1 else 0 := by
  unfold besovSeq blockLpNorm
  rw [lacunaryCoeff_blockPoly n]
  split_ifs with hex
  · obtain ⟨m, rfl⟩ := hex
    have hn := eLpNorm_smul_mFourier (d := d)
      (((2 : ℝ) ^ (-((((3 * m + 1 - 1 : ℕ) : ℝ) * ((d : ℝ) / 2)))) : ℝ) : ℂ)
      (Pi.single 0 ((2 : ℤ) ^ (3 * m + 1))) 2
    change (2 : ℝ) ^ ((((3 * m + 1 : ℕ) : ℝ) - 1) * ((d : ℝ) / 2)) *
        (eLpNorm (fun x =>
          (((2 : ℝ) ^ (-((((3 * m + 1 - 1 : ℕ) : ℝ) * ((d : ℝ) / 2)))) : ℝ) : ℂ) *
          UnitAddTorus.mFourier (Pi.single 0 ((2 : ℤ) ^ (3 * m + 1))) x) 2 volume).toReal = 1
    rw [hn, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show 3 * m + 1 - 1 = 3 * m by omega]
    push_cast; simp
  · simp [ContinuousMap.coe_zero]

/-- The lacunary distribution in `B^{d/2}_{2,∞}(𝕋^d)` (`d ≥ 1`). -/
def lacunaryBesov (d : ℕ) [NeZero d] : PeriodicBesov d ((d : ℝ) / 2) 2 ⊤ :=
  ⟨lacunaryCoeff d, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _), besovSeq_lacunaryCoeff]
    split_ifs <;> norm_num⟩⟩

/-- **Strict Critical Embedding**: for every `d ≥ 1`, `lacunaryBesov d` has unit norm in
`B^{d/2}_{2,∞}(𝕋^d)` and admits NO representative in `B^{d/2}_{2,1}(𝕋^d)`. -/
theorem norm_lacunaryBesov_and_not_mem_B_one (d : ℕ) [NeZero d] :
    ‖lacunaryBesov d‖ = 1 ∧
      ¬ ∃ f : PeriodicBesov d ((d : ℝ) / 2) 2 1, f.coeff = (lacunaryBesov d).coeff := by
  refine ⟨?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine PeriodicBesov.norm_le_of_forall_besovSeq_le zero_le_one _ fun n => ?_
      change besovSeq d ((d : ℝ) / 2) 2 (lacunaryCoeff d) n ≤ 1
      rw [besovSeq_lacunaryCoeff]; split_ifs <;> norm_num
    · have h1 := PeriodicBesov.besovSeq_le_norm (lacunaryBesov d) 1
      change besovSeq d ((d : ℝ) / 2) 2 (lacunaryCoeff d) 1 ≤ _ at h1
      rw [besovSeq_lacunaryCoeff, ite_eq_left (⟨0, by norm_num⟩ : ∃ m : ℕ, 1 = 3 * m + 1)] at h1
      exact h1
  · rintro ⟨f, hf⟩
    have hsum : Summable (fun n : ℕ => besovSeq d ((d : ℝ) / 2) 2 (lacunaryCoeff d) n) := by
      have h := (memℓp_gen_iff one_pos).mp f.memℓp
      exact h.congr fun n => by
        change ‖besovSeq d ((d : ℝ) / 2) 2 f.coeff n‖ ^ (1 : ℝ≥0∞).toReal = _
        rw [hf]; change ‖besovSeq d ((d : ℝ) / 2) 2 (lacunaryCoeff d) n‖ ^ (1 : ℝ≥0∞).toReal = _
        simp [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
    have hsub : Summable (fun _m : ℕ => (1 : ℝ)) :=
      (hsum.comp_injective (fun a b h => by dsimp only at h; omega :
        Function.Injective fun m : ℕ => 3 * m + 1)).congr
        fun m => by
          change besovSeq d ((d : ℝ) / 2) 2 (lacunaryCoeff d) (3 * m + 1) = 1
          rw [besovSeq_lacunaryCoeff, ite_eq_left ⟨m, rfl⟩]
    have ht := hsub.tendsto_atTop_zero
    have : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at this

/-! ## Nonzero Bony Decomposition and Kato–Ponce Tame Estimate Witnesses -/

/-- Explicit nonzero Bony decomposition witness (`d ≥ 1`): for `e₀ = e_0` and `k₁ = 16 e_0`,
both the paraproduct `T_u v` and the remainder `R(u, v)` are strictly nonzero and satisfy the
exact Bony identity `u v = T_u v + T_v u + R(u, v)`. -/
theorem bony_decomposition_nonzero_witness (d : ℕ) [NeZero d] :
    let e₀ : Fin d → ℤ := Pi.single 0 1
    let k₁ : Fin d → ℤ := Pi.single 0 16
    let u : C(UnitAddTorus (Fin d), ℂ) := UnitAddTorus.mFourier e₀ + UnitAddTorus.mFourier k₁
    let v : C(UnitAddTorus (Fin d), ℂ) := UnitAddTorus.mFourier k₁
    let cu := UnitAddTorus.mFourierCoeff (⇑u)
    let cv := UnitAddTorus.mFourierCoeff (⇑v)
    bonyParaproductCoeff d cu cv (e₀ + k₁) = 1 ∧
      bonyRemainderCoeff d cu cv (k₁ + k₁) = 1 ∧
      ∀ ξ : Fin d → ℤ, UnitAddTorus.mFourierCoeff (fun x => u x * v x) ξ =
        bonyParaproductCoeff d cu cv ξ + bonyParaproductCoeff d cv cu ξ +
        bonyRemainderCoeff d cu cv ξ := by
  intro e₀ k₁ u v cu cv
  have hne : e₀ ≠ k₁ := fun h => by
    have := congr_fun h 0; simp [e₀, k₁] at this
  have hcu : ∀ m : Fin d → ℤ, cu m = (if m = e₀ then 1 else 0) + (if m = k₁ then 1 else 0) := by
    intro m
    have heq : u = ∑ r ∈ ({e₀, k₁} : Finset (Fin d → ℤ)), (1 : ℂ) • UnitAddTorus.mFourier r := by
      simp [u, Finset.sum_pair hne]
    change UnitAddTorus.mFourierCoeff (⇑u) m = _
    rw [heq, mFourierCoeff_finset_sum_mFourier]
    by_cases h1 : m = e₀
    · subst h1; simp [hne]
    · by_cases h2 : m = k₁
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hcv : ∀ m : Fin d → ℤ, cv m = if m = k₁ then 1 else 0 := by
    intro m
    have heq : v = ∑ r ∈ ({k₁} : Finset (Fin d → ℤ)), (1 : ℂ) • UnitAddTorus.mFourier r := by
      simp [v]
    change UnitAddTorus.mFourierCoeff (⇑v) m = _
    rw [heq, mFourierCoeff_finset_sum_mFourier]; simp
  have hk1_eq : k₁ = Pi.single 0 ((2 : ℤ) ^ (3 + 1)) := by simp [k₁]
  have hdy_k1 : ∀ j : ℤ, dyadicSymbol d j (intFreq k₁) = if j = 3 then 1 else 0 := fun j => by
    rw [hk1_eq]; simpa using dyadicSymbol_single_two_pow 0 3 j
  have hlow_e0 : lowSymbol d 2 (intFreq e₀) = 1 :=
    lowSymbol_eq_one_of_norm_le (by norm_num) (by rw [norm_intFreq_single]; norm_num)
  have hlow_k1 : lowSymbol d 2 (intFreq k₁) = 0 :=
    lowSymbol_eq_zero_of_norm_ge (by rw [norm_intFreq_single]; norm_num)
  have hslice_eq : ∀ (n : ℕ) (a b : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℤ),
      UnitAddTorus.mFourierCoeff (⇑(remainderSlice d n a b)) ξ =
        ∑ δ ∈ remainderOffsets,
          if -1 ≤ ((n : ℤ) - 1) + δ then
            UnitAddTorus.mFourierCoeff (⇑(remainderTerm d ((n : ℤ) - 1) (((n : ℤ) - 1) + δ) a b)) ξ
          else 0 := fun n a b ξ => by
    unfold remainderSlice
    have hcoe : (⇑(∑ δ ∈ remainderOffsets,
        if -1 ≤ ((n : ℤ) - 1) + δ then
          remainderTerm d ((n : ℤ) - 1) (((n : ℤ) - 1) + δ) a b else 0) :
        UnitAddTorus (Fin d) → ℂ) =
      ∑ δ ∈ remainderOffsets, ⇑(if -1 ≤ ((n : ℤ) - 1) + δ then
        remainderTerm d ((n : ℤ) - 1) (((n : ℤ) - 1) + δ) a b else 0) := by
      ext x; simp
    rw [hcoe]
    unfold UnitAddTorus.mFourierCoeff
    simp_rw [Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun δ _ => by
      by_cases h : -1 ≤ ((n : ℤ) - 1) + δ
      · rw [ite_eq_left h]
        exact ((UnitAddTorus.mFourier (-ξ)).continuous.mul
          (remainderTerm d ((n : ℤ) - 1) (((n : ℤ) - 1) + δ) a b).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · rw [ite_eq_right h]; simp]
    refine Finset.sum_congr rfl fun δ _ => by split_ifs <;> simp
  have hpara : bonyParaproductCoeff d cu cv (e₀ + k₁) = 1 := by
    unfold bonyParaproductCoeff
    rw [tsum_eq_single 2]
    · rw [mFourierCoeff_paraproductTerm]
      have hsub : ∀ m, cv (e₀ + k₁ - m) ≠ 0 → m = e₀ := fun m hm => by
        rw [hcv] at hm; split_ifs at hm with h
        · have := congr_arg (fun f => e₀ + k₁ - f) h; simpa using this
        · exact (hm rfl).elim
      rw [Finset.sum_eq_single e₀]
      · simp [hcu, hcv, hne, hlow_e0, hdy_k1]
      · intro m _ hm
        by_cases hz : cv (e₀ + k₁ - m) = 0
        · simp [hz]
        · exact (hm (hsub m hz)).elim
      · intro hnot
        exact (hnot (mem_blockCube_of_lowSymbol_ne_zero (by
          rw [show ((2 : ℕ) : ℤ) + 1 - 1 = 2 by norm_num, hlow_e0]; norm_num))).elim
    · intro r hr
      rw [mFourierCoeff_paraproductTerm]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hz : cv (e₀ + k₁ - m) = 0
      · simp [hz]
      · rw [hcv] at hz; split_ifs at hz with h
        · rw [h, hdy_k1, ite_eq_right (by omega : (r : ℤ) + 1 ≠ 3)]; simp
        · exact (hz rfl).elim
  have hrem : bonyRemainderCoeff d cu cv (k₁ + k₁) = 1 := by
    unfold bonyRemainderCoeff
    rw [tsum_eq_single 4]
    · rw [hslice_eq]
      rw [Finset.sum_eq_single 0]
      · rw [ite_eq_left (by norm_num), mFourierCoeff_remainderTerm]
        rw [Finset.sum_eq_single k₁]
        · simp [hcu, hcv, hne.symm, hdy_k1]
        · intro m _ hm
          have hz : cv (k₁ + k₁ - m) = 0 := by
            rw [hcv, ite_eq_right]; intro h
            apply hm; have := congr_arg (fun f => k₁ + k₁ - f) h; simpa using this
          simp [hz]
        · intro hnot
          exact (hnot (mem_blockCube_of_dyadicSymbol_ne_zero (by omega)
            (by simp [hdy_k1]))).elim
      · intro δ hδ hδ0
        simp only [remainderOffsets, Finset.mem_insert, Finset.mem_singleton] at hδ
        split_ifs with hge
        · rw [mFourierCoeff_remainderTerm]
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hz : cv (k₁ + k₁ - m) = 0
          · simp [hz]
          · rw [hcv] at hz; split_ifs at hz with h
            · have hm : m = k₁ := by
                have := congr_arg (fun f => k₁ + k₁ - f) h; simpa using this
              subst hm; rw [h, hdy_k1 (((4 : ℕ) : ℤ) - 1 + δ), ite_eq_right (by omega)]; simp
            · exact (hz rfl).elim
        · rfl
      · intro hnot; simp [remainderOffsets] at hnot
    · intro n hn
      rw [hslice_eq]
      refine Finset.sum_eq_zero fun δ _ => ?_
      split_ifs with hge
      · rw [mFourierCoeff_remainderTerm]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hz : cv (k₁ + k₁ - m) = 0
        · simp [hz]
        · rw [hcv] at hz; split_ifs at hz with h
          · have hm : m = k₁ := by
              have := congr_arg (fun f => k₁ + k₁ - f) h; simpa using this
            subst hm; rw [hdy_k1, ite_eq_right (by omega)]; simp
          · exact (hz rfl).elim
      · rfl
  refine ⟨hpara, hrem, fun ξ => ?_⟩
  have h := mFourierCoeff_mul_eq_bony
    (ContinuousMap.toLp 2 volume ℂ u) (ContinuousMap.toLp 2 volume ℂ v) ξ
  have hu_c : UnitAddTorus.mFourierCoeff (⇑(ContinuousMap.toLp 2 volume ℂ u)) = cu :=
    funext (UnitAddTorus.mFourierCoeff_toLp u)
  have hv_c : UnitAddTorus.mFourierCoeff (⇑(ContinuousMap.toLp 2 volume ℂ v)) = cv :=
    funext (UnitAddTorus.mFourierCoeff_toLp v)
  have hprod : UnitAddTorus.mFourierCoeff
      (fun x => ContinuousMap.toLp 2 volume ℂ u x * ContinuousMap.toLp 2 volume ℂ v x) ξ =
      UnitAddTorus.mFourierCoeff (fun x => u x * v x) ξ := by
    unfold UnitAddTorus.mFourierCoeff
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume u,
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume v] with x hx hy
    rw [hx, hy]
  rwa [hprod, hu_c, hv_c] at h

/-- Nonzero witness for the Kato–Ponce / Moser tame estimate `norm_mul_sobolev_tame` (`d ≥ 1`). -/
theorem norm_mul_sobolev_tame_nonzero_witness (d : ℕ) [NeZero d] :
    let s : ℝ := (d : ℝ) / 2 + 1
    let hs : (d : ℝ) / 2 < s := by dsimp [s]; linarith
    let hs2 : (d : ℝ) < 2 * s := by linarith
    let e₀ : Fin d → ℤ := Pi.single 0 1
    let u : PeriodicSobolev d s := PeriodicSobolev.mode s e₀
    0 < ‖FluidKinetic.mul hs2 u u‖ ∧
      ‖FluidKinetic.mul hs2 u u‖ ≤
        katoPonceSobolevConst d s *
          (‖toContinuousMapCLM hs2 u‖ * ‖u‖ +
           ‖toContinuousMapCLM hs2 u‖ * ‖u‖) := by
  intro s hs hs2 e₀ u
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  refine ⟨?_, norm_mul_sobolev_tame hs u u⟩
  refine norm_pos_iff.mpr fun h0 => ?_
  have hc := congr_arg (fun f : PeriodicSobolev d s => f.coeff (e₀ + e₀)) h0
  rw [PeriodicSobolev.coeff_zero] at hc
  have hval : (FluidKinetic.mul hs2 u u).coeff (e₀ + e₀) = 1 := by
    have hlp := toLp_toContinuousMapCLM hs2 (FluidKinetic.mul hs2 u u)
    have hcont := toContinuousMapCLM_mul hs2 u u
    rw [← PeriodicSobolev.mFourierCoeff_toL2CLM hs0 (FluidKinetic.mul hs2 u u) (e₀ + e₀),
        ← hlp, UnitAddTorus.mFourierCoeff_toLp, hcont]
    have hu_eq : toContinuousMapCLM hs2 u = UnitAddTorus.mFourier e₀ :=
      toContinuousMapCLM_mode hs2 e₀
    change UnitAddTorus.mFourierCoeff
      (⇑(toContinuousMapCLM hs2 u * toContinuousMapCLM hs2 u))
      (e₀ + e₀) = 1
    rw [hu_eq,
        show UnitAddTorus.mFourier e₀ = ∑ r ∈ ({e₀} : Finset (Fin d → ℤ)),
          (1 : ℂ) • UnitAddTorus.mFourier r by simp,
        mFourierCoeff_mul_finset_sum_mFourier]
    rw [Finset.sum_singleton]; simp
  rw [hval] at hc
  exact one_ne_zero hc

end

end TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley
