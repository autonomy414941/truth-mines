module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley.KernelBernstein
public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.EmbeddingAlgebra

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Besov Spaces `B^s_{p,q}(𝕋^d)`, Embeddings, and Besov–Sobolev Equivalence

For arbitrary dimension `d : ℕ`, regularity `s : ℝ`, and integrability/summability exponents
`p, q : ℝ≥0∞` with `1 ≤ p ≤ ∞` and `1 ≤ q ≤ ∞`, this module constructs the periodic Besov Banach
space `PeriodicBesov d s p q` as formal Fourier coefficient sequences `c : (Fin d → ℤ) → ℂ` for
which the weighted dyadic `L^p(𝕋^d)` sequence
`n ↦ 2^((n - 1) s) * ‖Δ_{n-1} c‖_{L^p(𝕋^d)}` belongs to `ℓ^q(ℕ)`.

Main results (all unconditional, zero `sorry`):

1. **Banach space structure**: `NormedAddCommGroup`, `NormedSpace ℂ`, `NormedSpace ℝ`,
   `CompleteSpace`, exact norm formulas (`norm_eq_tsum_rpow`, `norm_eq_ciSup`), and `IsRealValued`.
2. **Canonical maps & monotonicity embeddings**:
   * `ofLpCLM : Lp ℂ p volume →L[ℂ] PeriodicBesov d 0 p ⊤` and
     `ofContinuousMapToBesovCLM : C(𝕋^d, ℂ) →L[ℂ] PeriodicBesov d 0 p ⊤`.
   * `embeddingQCLM` (`q₁ ≤ q₂`), `embeddingPCLM` (`p₁ ≤ p₂`), `embeddingSLeCLM` (`s₁ ≤ s₂`),
     `embeddingSCLM` (`s₁ < s₂`, any `q₁, q₂`), and
     `embeddingBernsteinCLM` (`B^{s + d(1/p - 1/r)}_{p,q} ↪ B^s_{r,q}` for `1 ≤ p ≤ r ≤ ∞`).
3. **Exact Besov–Sobolev identification**:
   `besovSobolevEquiv (d : ℕ) (s : ℝ) : PeriodicBesov d s 2 2 ≃L[ℂ] PeriodicSobolev d s`,
   preserving Fourier coefficients and real-valuedness, with explicit two-sided norm constants.
4. **Critical embedding**:
   `toContinuousMapOfBesovCLM : PeriodicBesov d (d / p.toReal) p 1 →L[ℂ] C(𝕋^d, ℂ)`
   (plus `toLinftyOfBesovCLM` and the `p = 2` specialization `B^{d/2}_{2,1} ↪ C(𝕋^d) ↪ L^∞`),
   recovering all Fourier coefficients identically.
5. **Logarithmic interpolation (Brezis–Gallouët / Bahouri–Chemin–Danchin)**:
   `norm_toContinuousMap_log_interp` for general `1 ≤ p ≤ ∞` and `ε > 0`, plus the `p = 2` and
   `PeriodicSobolev` (`s > d / 2`) corollaries.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.EuclideanPeriodization
open Filter Topology MeasureTheory
open TruthMines.Core.EuclideanPeriodization TruthMines.Core.Analysis.FluidKinetic

/-! ## Dyadic Block `L^p` Norms and Weighted Besov Sequences -/

/-- The `L^p(𝕋^d)` norm of the `n`-th dyadic block `Δ_{n-1} c` (`n : ℕ`). -/
def blockLpNorm (d : ℕ) (p : ℝ≥0∞) (c : (Fin d → ℤ) → ℂ) (n : ℕ) : ℝ :=
  (eLpNorm (⇑(blockPoly d ((n : ℤ) - 1) c)) p volume).toReal

/-- The weighted Besov sequence `n ↦ 2^((n - 1) s) * ‖Δ_{n-1} c‖_{L^p(𝕋^d)}`. -/
def besovSeq (d : ℕ) (s : ℝ) (p : ℝ≥0∞) (c : (Fin d → ℤ) → ℂ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (((n : ℝ) - 1) * s) * blockLpNorm d p c n

theorem eLpNorm_continuous_ne_top {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ)) (p : ℝ≥0∞) :
    eLpNorm (⇑f) p volume ≠ ⊤ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  exact ((MemLp.of_bound f.continuous.aestronglyMeasurable M
    (ae_of_all _ fun x => hM x (Set.mem_univ x))).eLpNorm_lt_top).ne

theorem blockLpNorm_nonneg (d : ℕ) (p : ℝ≥0∞) (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    0 ≤ blockLpNorm d p c n :=
  ENNReal.toReal_nonneg

theorem blockLpNorm_zero (d : ℕ) (p : ℝ≥0∞) (n : ℕ) :
    blockLpNorm d p 0 n = 0 := by
  simp [blockLpNorm, blockPoly_zero]

theorem blockLpNorm_add_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c₁ c₂ : (Fin d → ℤ) → ℂ) (n : ℕ) :
    blockLpNorm d p (c₁ + c₂) n ≤ blockLpNorm d p c₁ n + blockLpNorm d p c₂ n := by
  unfold blockLpNorm
  rw [blockPoly_add]
  have h1 := eLpNorm_add_le (f := ⇑(blockPoly d ((n : ℤ) - 1) c₁))
    (g := ⇑(blockPoly d ((n : ℤ) - 1) c₂)) (μ := volume) hp
  have hfin1 := eLpNorm_continuous_ne_top (blockPoly d ((n : ℤ) - 1) c₁) p
  have hfin2 := eLpNorm_continuous_ne_top (blockPoly d ((n : ℤ) - 1) c₂) p
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1).trans_eq
    (ENNReal.toReal_add hfin1 hfin2)

theorem blockLpNorm_smul (d : ℕ) (p : ℝ≥0∞) (a : ℂ) (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    blockLpNorm d p (a • c) n = ‖a‖ * blockLpNorm d p c n := by
  unfold blockLpNorm
  rw [blockPoly_smul, ContinuousMap.coe_smul, eLpNorm_const_smul, ENNReal.toReal_mul,
      ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg a)]

theorem blockLpNorm_neg (d : ℕ) (p : ℝ≥0∞) (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    blockLpNorm d p (-c) n = blockLpNorm d p c n := by
  have h : -c = (-1 : ℂ) • c := by ext k; simp
  rw [h, blockLpNorm_smul, norm_neg, norm_one, one_mul]

theorem blockLpNorm_mono_p {d : ℕ} {p₁ p₂ : ℝ≥0∞} (hp : p₁ ≤ p₂)
    (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    blockLpNorm d p₁ c n ≤ blockLpNorm d p₂ c n := by
  unfold blockLpNorm
  exact ENNReal.toReal_mono (eLpNorm_continuous_ne_top _ p₂)
    (eLpNorm_le_eLpNorm_of_exponent_le hp)

theorem blockLpNorm_le_norm_continuous {d : ℕ} (p : ℝ≥0∞)
    (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    blockLpNorm d p c n ≤ ‖blockPoly d ((n : ℤ) - 1) c‖ := by
  refine (blockLpNorm_mono_p le_top c n).trans ?_
  unfold blockLpNorm
  have h : eLpNorm (⇑(blockPoly d ((n : ℤ) - 1) c)) ⊤ volume ≤
      ENNReal.ofReal ‖blockPoly d ((n : ℤ) - 1) c‖ := by
    rw [eLpNorm_exponent_top (blockPoly d ((n : ℤ) - 1) c).continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x =>
      ContinuousMap.norm_coe_le_norm _ x)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))

theorem besovSeq_nonneg (d : ℕ) (s : ℝ) (p : ℝ≥0∞) (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    0 ≤ besovSeq d s p c n :=
  mul_nonneg (by positivity) (blockLpNorm_nonneg d p c n)

theorem besovSeq_zero (d : ℕ) (s : ℝ) (p : ℝ≥0∞) (n : ℕ) :
    besovSeq d s p 0 n = 0 := by
  simp [besovSeq, blockLpNorm_zero]

theorem besovSeq_add_le {d : ℕ} (s : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c₁ c₂ : (Fin d → ℤ) → ℂ) (n : ℕ) :
    besovSeq d s p (c₁ + c₂) n ≤ besovSeq d s p c₁ n + besovSeq d s p c₂ n := by
  unfold besovSeq
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (blockLpNorm_add_le hp c₁ c₂ n) (by positivity)

theorem besovSeq_smul (d : ℕ) (s : ℝ) (p : ℝ≥0∞) (a : ℂ) (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    besovSeq d s p (a • c) n = ‖a‖ * besovSeq d s p c n := by
  unfold besovSeq; rw [blockLpNorm_smul]; ring

theorem besovSeq_neg (d : ℕ) (s : ℝ) (p : ℝ≥0∞) (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    besovSeq d s p (-c) n = besovSeq d s p c n := by
  unfold besovSeq; rw [blockLpNorm_neg]

/-- Every Fourier mode `k` is dominated by some dyadic block with weight at least `1 / 2`. -/
theorem exists_dyadicSymbol_ge_half {d : ℕ} (k : Fin d → ℤ) :
    ∃ n : ℕ, (1 / 2 : ℝ) ≤ dyadicSymbol d ((n : ℤ) - 1) (intFreq k) := by
  by_contra hall; push Not at hall
  have hsum := hasSum_dyadicSymbol (intFreq k)
  by_cases hex : ∃ n : ℕ, dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ≠ 0
  · let m : ℕ := Nat.find hex
    have hm_ne : dyadicSymbol d ((m : ℤ) - 1) (intFreq k) ≠ 0 := Nat.find_spec hex
    have hzero : ∀ n : ℕ, n ∉ ({m, m + 1} : Finset ℕ) →
        dyadicSymbol d ((n : ℤ) - 1) (intFreq k) = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      by_cases hlt : n < m
      · exact not_not.mp (Nat.find_min hex hlt)
      · exact (mul_eq_zero.mp (dyadicSymbol_mul_eq_zero (j := (m : ℤ) - 1) (k := (n : ℤ) - 1)
          (by rw [le_abs]; omega) (intFreq k))).resolve_left hm_ne
    have hpair : dyadicSymbol d ((m : ℤ) - 1) (intFreq k) +
        dyadicSymbol d (((m + 1 : ℕ) : ℤ) - 1) (intFreq k) = 1 := by
      have h1 := hsum.unique (hasSum_sum_of_ne_finset_zero hzero)
      rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self m))] at h1
      exact h1.symm
    linarith [hall m, hall (m + 1)]
  · push Not at hex
    have h0 := hsum.unique (by simpa only [hex] using hasSum_zero)
    norm_num at h0

/-- Pointwise control of any Fourier coefficient by `blockLpNorm d p c n` (`1 ≤ p ≤ ∞`). -/
theorem norm_coeff_le_two_mul_blockLpNorm {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c : (Fin d → ℤ) → ℂ} {k : Fin d → ℤ} {n : ℕ}
    (hn : (1 / 2 : ℝ) ≤ dyadicSymbol d ((n : ℤ) - 1) (intFreq k)) :
    ‖c k‖ ≤ 2 * blockLpNorm d p c n := by
  have h1 : ‖UnitAddTorus.mFourierCoeff (⇑(blockPoly d ((n : ℤ) - 1) c)) k‖ ≤
      blockLpNorm d 1 c n := by
    unfold UnitAddTorus.mFourierCoeff blockLpNorm
    rw [eLpNorm_one_eq_lintegral_enorm (blockPoly d ((n : ℤ) - 1) c).continuous.aestronglyMeasurable]
    have hfin := eLpNorm_continuous_ne_top (blockPoly d ((n : ℤ) - 1) c) 1
    rw [eLpNorm_one_eq_lintegral_enorm (blockPoly d ((n : ℤ) - 1) c).continuous.aestronglyMeasurable] at hfin
    calc ‖∫ x, UnitAddTorus.mFourier (-k) x • blockPoly d ((n : ℤ) - 1) c x‖
        ≤ ∫ x, ‖UnitAddTorus.mFourier (-k) x • blockPoly d ((n : ℤ) - 1) c x‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ x, ‖blockPoly d ((n : ℤ) - 1) c x‖ :=
          MeasureTheory.integral_congr_ae (ae_of_all _ fun x => by
            dsimp only
            rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul])
      _ = (∫⁻ x, ‖blockPoly d ((n : ℤ) - 1) c x‖ₑ).toReal := by
          have hint : Integrable (fun x => ‖blockPoly d ((n : ℤ) - 1) c x‖) volume :=
            (blockPoly d ((n : ℤ) - 1) c).continuous.norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
                hint.aestronglyMeasurable]
          simp_rw [ofReal_norm]
  rw [mFourierCoeff_blockPoly, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (dyadicSymbol_nonneg _ _)] at h1
  have h2 : (1 / 2 : ℝ) * ‖c k‖ ≤ blockLpNorm d 1 c n :=
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans h1
  have h3 := blockLpNorm_mono_p hp c n
  linarith

/-! ## Helper `ℓ^q` Monotonicity Lemmas -/

theorem memℓp_of_nonneg_le {q : ℝ≥0∞} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hle : ∀ n, a n ≤ b n) (hb : Memℓp b q) :
    Memℓp a q := by
  by_cases hqt : q = ⊤
  · subst hqt
    refine memℓp_infty ?_
    obtain ⟨M, hM⟩ := hb.bddAbove
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (ha n)]
    exact (hle n).trans (le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hM ⟨n, rfl⟩))
  · by_cases hq0 : q = 0
    · subst hq0
      rw [memℓp_zero_iff] at hb ⊢
      exact hb.subset fun n hn => by
        simp only [ne_eq] at hn ⊢
        intro h0; exact hn (le_antisymm (h0 ▸ hle n) (ha n))
    · rw [memℓp_gen_iff (ENNReal.toReal_pos hq0 hqt)]
      have hsb := (memℓp_gen_iff (ENNReal.toReal_pos hq0 hqt)).mp hb
      refine hsb.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [Real.norm_of_nonneg (ha n), Real.norm_of_nonneg ((ha n).trans (hle n))]
      exact Real.rpow_le_rpow (ha n) (hle n) (ENNReal.toReal_pos hq0 hqt).le

theorem lp_norm_le_of_nonneg_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {a b : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hle : ∀ n, a n ≤ b n) (hb : Memℓp b q) :
    ‖(⟨a, memℓp_of_nonneg_le ha hle hb⟩ : lp (fun _ : ℕ => ℝ) q)‖ ≤
      ‖(⟨b, hb⟩ : lp (fun _ : ℕ => ℝ) q)‖ := by
  by_cases hqt : q = ⊤
  · subst hqt
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun n => ?_
    rw [Real.norm_of_nonneg (ha n)]
    exact (hle n).trans ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by simp) (⟨b, hb⟩ : lp (fun _ : ℕ => ℝ) ⊤) n))
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hqt
    have ha_m := memℓp_of_nonneg_le ha hle hb
    have ha_eq := lp.norm_rpow_eq_tsum hq_pos ⟨a, ha_m⟩
    have hb_eq := lp.norm_rpow_eq_tsum hq_pos ⟨b, hb⟩
    have hts : ‖(⟨a, ha_m⟩ : lp (fun _ : ℕ => ℝ) q)‖ ^ q.toReal ≤
        ‖(⟨b, hb⟩ : lp (fun _ : ℕ => ℝ) q)‖ ^ q.toReal := by
      rw [ha_eq, hb_eq]
      exact ((memℓp_gen_iff hq_pos).mp ha_m).tsum_le_tsum (fun n => by
        rw [Real.norm_of_nonneg (ha n), Real.norm_of_nonneg ((ha n).trans (hle n))]
        exact Real.rpow_le_rpow (ha n) (hle n) hq_pos.le) ((memℓp_gen_iff hq_pos).mp hb)
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq_pos).mp hts

theorem memℓp_mono_q_mem {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] (hq : q₁ ≤ q₂)
    {a : ℕ → ℝ} (hm : Memℓp a q₁) : Memℓp a q₂ := by
  by_cases h2 : q₂ = ⊤
  · subst h2
    refine memℓp_infty ⟨‖(⟨a, hm⟩ : lp (fun _ : ℕ => ℝ) q₁)‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact lp.norm_apply_le_norm (lt_of_lt_of_le zero_lt_one Fact.out).ne' ⟨a, hm⟩ n
  · have h1 : q₁ ≠ ⊤ := ne_top_of_le_ne_top h2 hq
    have hq1_pos : 0 < q₁.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' h1
    have hq2_pos : 0 < q₂.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one ((Fact.out : 1 ≤ q₁).trans hq)).ne' h2
    have hq_le : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono h2 hq
    rw [memℓp_gen_iff hq2_pos]
    refine (((memℓp_gen_iff hq1_pos).mp hm).mul_left
      (‖(⟨a, hm⟩ : lp (fun _ : ℕ => ℝ) q₁)‖ ^ (q₂.toReal - q₁.toReal))).of_nonneg_of_le
        (fun _ => by positivity) fun n => ?_
    have hle_n : ‖a n‖ ≤ ‖(⟨a, hm⟩ : lp (fun _ : ℕ => ℝ) q₁)‖ :=
      lp.norm_apply_le_norm (lt_of_lt_of_le zero_lt_one Fact.out).ne' ⟨a, hm⟩ n
    calc ‖a n‖ ^ q₂.toReal
        = ‖a n‖ ^ (q₂.toReal - q₁.toReal) * ‖a n‖ ^ q₁.toReal := by
          by_cases hz : ‖a n‖ = 0
          · rw [hz, Real.zero_rpow hq2_pos.ne', Real.zero_rpow hq1_pos.ne', mul_zero]
          · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)), sub_add_cancel]
      _ ≤ ‖(⟨a, hm⟩ : lp (fun _ : ℕ => ℝ) q₁)‖ ^ (q₂.toReal - q₁.toReal) * ‖a n‖ ^ q₁.toReal :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) hle_n (sub_nonneg.mpr hq_le)) (by positivity)

theorem memℓp_mono_q {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] (hq : q₁ ≤ q₂)
    {a : ℕ → ℝ} (hm : Memℓp a q₁) :
    ‖(⟨a, memℓp_mono_q_mem hq hm⟩ : lp (fun _ : ℕ => ℝ) q₂)‖ ≤
      ‖(⟨a, hm⟩ : lp (fun _ : ℕ => ℝ) q₁)‖ := by
  have : Fact (1 ≤ q₂) := ⟨(Fact.out : 1 ≤ q₁).trans hq⟩
  by_cases h2 : q₂ = ⊤
  · subst h2
    exact lp.norm_le_of_forall_le (norm_nonneg _) fun n =>
      lp.norm_apply_le_norm (lt_of_lt_of_le zero_lt_one Fact.out).ne' ⟨a, hm⟩ n
  · have h1 : q₁ ≠ ⊤ := ne_top_of_le_ne_top h2 hq
    have hq1_pos : 0 < q₁.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' h1
    have hq2_pos : 0 < q₂.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one ((Fact.out : 1 ≤ q₁).trans hq)).ne' h2
    have hq_le : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono h2 hq
    have hmem : Memℓp a q₂ := memℓp_mono_q_mem hq hm
    set M := ‖(⟨a, hm⟩ : lp (fun _ : ℕ => ℝ) q₁)‖
    have hpow : ‖(⟨a, hmem⟩ : lp (fun _ : ℕ => ℝ) q₂)‖ ^ q₂.toReal ≤ M ^ q₂.toReal := by
      rw [lp.norm_rpow_eq_tsum hq2_pos ⟨a, hmem⟩]
      calc ∑' n : ℕ, ‖a n‖ ^ q₂.toReal
          ≤ ∑' n : ℕ, M ^ (q₂.toReal - q₁.toReal) * ‖a n‖ ^ q₁.toReal := by
            refine ((memℓp_gen_iff hq2_pos).mp hmem).tsum_le_tsum (fun n => ?_)
              (((memℓp_gen_iff hq1_pos).mp hm).mul_left _)
            have hle_n : ‖a n‖ ≤ M :=
              lp.norm_apply_le_norm (lt_of_lt_of_le zero_lt_one Fact.out).ne' ⟨a, hm⟩ n
            by_cases hz : ‖a n‖ = 0
            · rw [hz, Real.zero_rpow hq2_pos.ne', Real.zero_rpow hq1_pos.ne', mul_zero]
            · rw [show ‖a n‖ ^ q₂.toReal = ‖a n‖ ^ (q₂.toReal - q₁.toReal) * ‖a n‖ ^ q₁.toReal by
                rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)), sub_add_cancel]]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (norm_nonneg _) hle_n (sub_nonneg.mpr hq_le)) (by positivity)
        _ = M ^ (q₂.toReal - q₁.toReal) * ∑' n : ℕ, ‖a n‖ ^ q₁.toReal := tsum_mul_left
        _ = M ^ (q₂.toReal - q₁.toReal) * M ^ q₁.toReal := by
            rw [← lp.norm_rpow_eq_tsum hq1_pos ⟨a, hm⟩]
        _ = M ^ q₂.toReal := by
            by_cases hM : M = 0
            · rw [hM, Real.zero_rpow hq1_pos.ne', Real.zero_rpow hq2_pos.ne', mul_zero]
            · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hM)), sub_add_cancel]
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq2_pos).mp hpow

/-! ## Periodic Besov Space `B^s_{p,q}(𝕋^d)` and Banach Space Structure -/

/-- The periodic Besov space `B^s_{p,q}(𝕋^d)` (`s : ℝ`, `1 ≤ p, q ≤ ∞`), modeled as formal Fourier
coefficient sequences `coeff : (Fin d → ℤ) → ℂ` whose dyadic `L^p(𝕋^d)` block sequence
`n ↦ 2^((n - 1) s) ‖Δ_{n-1} coeff‖_{L^p(𝕋^d)}` lies in `ℓ^q(ℕ)`. -/
@[ext]
structure PeriodicBesov (d : ℕ) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] where
  /-- Fourier coefficient sequence on `ℤ^d`. -/
  coeff : (Fin d → ℤ) → ℂ
  /-- `ℓ^q` summability of the weighted dyadic block norms. -/
  memℓp : Memℓp (besovSeq d s p coeff) q

namespace PeriodicBesov

variable {d : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Reality condition for a periodic Besov distribution: `conj (c k) = c (-k)`. -/
def IsRealValued (f : PeriodicBesov d s p q) : Prop :=
  ∀ k : Fin d → ℤ, conj (f.coeff k) = f.coeff (-k)

/-- The underlying nonnegative sequence in `ℓ^q(ℕ)`. -/
def toLpSeq (f : PeriodicBesov d s p q) : lp (fun _ : ℕ => ℝ) q :=
  ⟨besovSeq d s p f.coeff, f.memℓp⟩

instance : Zero (PeriodicBesov d s p q) where
  zero := ⟨0, by
    have h : besovSeq d s p 0 = 0 := funext (besovSeq_zero d s p)
    rw [h]; exact zero_memℓp⟩

@[simp] theorem coeff_zero (k : Fin d → ℤ) : (0 : PeriodicBesov d s p q).coeff k = 0 := rfl

instance : Add (PeriodicBesov d s p q) where
  add f g := ⟨f.coeff + g.coeff,
    memℓp_of_nonneg_le (besovSeq_nonneg d s p _) (besovSeq_add_le s Fact.out f.coeff g.coeff)
      (f.toLpSeq + g.toLpSeq).2⟩

@[simp] theorem coeff_add (f g : PeriodicBesov d s p q) (k : Fin d → ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := rfl

instance : Neg (PeriodicBesov d s p q) where
  neg f := ⟨-f.coeff, by
    have h : besovSeq d s p (-f.coeff) = besovSeq d s p f.coeff := funext (besovSeq_neg d s p f.coeff)
    rw [h]; exact f.memℓp⟩

@[simp] theorem coeff_neg (f : PeriodicBesov d s p q) (k : Fin d → ℤ) :
    (-f).coeff k = -f.coeff k := rfl

instance : Sub (PeriodicBesov d s p q) where
  sub f g := f + -g

@[simp] theorem coeff_sub (f g : PeriodicBesov d s p q) (k : Fin d → ℤ) :
    (f - g).coeff k = f.coeff k - g.coeff k := sub_eq_add_neg _ _

instance : SMul ℂ (PeriodicBesov d s p q) where
  smul a f := ⟨a • f.coeff, by
    have h : besovSeq d s p (a • f.coeff) = ‖a‖ • besovSeq d s p f.coeff :=
      funext (besovSeq_smul d s p a f.coeff)
    rw [h]; exact f.memℓp.const_smul ‖a‖⟩

@[simp] theorem coeff_smul (a : ℂ) (f : PeriodicBesov d s p q) (k : Fin d → ℤ) :
    (a • f).coeff k = a * f.coeff k := rfl

instance : SMul ℝ (PeriodicBesov d s p q) where
  smul r f := (r : ℂ) • f

@[simp] theorem coeff_real_smul (r : ℝ) (f : PeriodicBesov d s p q) (k : Fin d → ℤ) :
    (r • f).coeff k = (r : ℂ) * f.coeff k := rfl

instance : AddCommGroup (PeriodicBesov d s p q) where
  add_assoc _ _ _ := by ext k; exact add_assoc _ _ _
  zero_add _ := by ext k; exact zero_add _
  add_zero _ := by ext k; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext k; exact neg_add_cancel _
  add_comm _ _ := by ext k; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl

instance : Module ℂ (PeriodicBesov d s p q) where
  one_smul _ := by ext k; simp
  mul_smul _ _ _ := by ext k; simp [mul_assoc]
  smul_zero _ := by ext k; simp
  smul_add _ _ _ := by ext k; exact mul_add _ _ _
  add_smul _ _ _ := by ext k; simp [add_mul]
  zero_smul _ := by ext k; simp

instance : Module ℝ (PeriodicBesov d s p q) where
  one_smul _ := by ext k; simp
  mul_smul _ _ _ := by ext k; simp [mul_assoc]
  smul_zero _ := by ext k; simp
  smul_add _ _ _ := by ext k; exact mul_add _ _ _
  add_smul _ _ _ := by ext k; simp [add_mul]
  zero_smul _ := by ext k; simp

instance : IsScalarTower ℝ ℂ (PeriodicBesov d s p q) where
  smul_assoc r a f := by ext k; simp [mul_assoc]

@[simp] theorem coeff_sum {ι : Type*} (S : Finset ι) (f : ι → PeriodicBesov d s p q)
    (k : Fin d → ℤ) : (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

instance : Norm (PeriodicBesov d s p q) where
  norm f := ‖f.toLpSeq‖

theorem norm_def (f : PeriodicBesov d s p q) : ‖f‖ = ‖f.toLpSeq‖ := rfl

theorem norm_nonneg' (f : PeriodicBesov d s p q) : 0 ≤ ‖f‖ := norm_nonneg f.toLpSeq

theorem besovSeq_le_norm (f : PeriodicBesov d s p q) (n : ℕ) :
    besovSeq d s p f.coeff n ≤ ‖f‖ := by
  have h := lp.norm_apply_le_norm (lt_of_lt_of_le zero_lt_one Fact.out).ne' f.toLpSeq n
  rw [norm_def]
  simpa only [toLpSeq, Real.norm_of_nonneg (besovSeq_nonneg d s p f.coeff n)] using h

theorem norm_eq_tsum_rpow (hq : q ≠ ⊤) (f : PeriodicBesov d s p q) :
    ‖f‖ = (∑' n : ℕ, besovSeq d s p f.coeff n ^ q.toReal) ^ q.toReal⁻¹ := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hq
  rw [norm_def, lp.norm_eq_tsum_rpow hq_pos, one_div]
  congr 1; refine tsum_congr fun n => ?_
  rw [show f.toLpSeq n = besovSeq d s p f.coeff n from rfl,
      Real.norm_of_nonneg (besovSeq_nonneg d s p f.coeff n)]

theorem norm_eq_ciSup (f : PeriodicBesov d s p ⊤) :
    ‖f‖ = ⨆ n : ℕ, besovSeq d s p f.coeff n := by
  rw [norm_def, lp.norm_eq_ciSup]
  refine iSup_congr fun n => ?_
  rw [show f.toLpSeq n = besovSeq d s p f.coeff n from rfl,
      Real.norm_of_nonneg (besovSeq_nonneg d s p f.coeff n)]

theorem norm_le_of_forall_besovSeq_le {C : ℝ} (hC : 0 ≤ C) (f : PeriodicBesov d s p ⊤)
    (h : ∀ n : ℕ, besovSeq d s p f.coeff n ≤ C) : ‖f‖ ≤ C := by
  refine lp.norm_le_of_forall_le hC fun n => ?_
  simpa only [toLpSeq, Real.norm_of_nonneg (besovSeq_nonneg d s p f.coeff n)] using h n

theorem eq_zero_of_norm_eq_zero {f : PeriodicBesov d s p q} (h : ‖f‖ = 0) : f = 0 := by
  ext k
  obtain ⟨n, hn⟩ := exists_dyadicSymbol_ge_half k
  have hbn : besovSeq d s p f.coeff n = 0 :=
    le_antisymm (h ▸ besovSeq_le_norm f n) (besovSeq_nonneg d s p f.coeff n)
  have hbl : blockLpNorm d p f.coeff n = 0 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (((n : ℝ) - 1) * s) := by positivity
    exact (mul_eq_zero.mp hbn).resolve_left hpos.ne'
  have hc := norm_coeff_le_two_mul_blockLpNorm (Fact.out : 1 ≤ p) hn (c := f.coeff)
  rw [hbl, mul_zero] at hc
  exact norm_eq_zero.mp (le_antisymm hc (norm_nonneg _))

instance : NormedAddCommGroup (PeriodicBesov d s p q) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        change ‖(0 : PeriodicBesov d s p q).toLpSeq‖ = 0
        have : (0 : PeriodicBesov d s p q).toLpSeq = 0 := by
          ext n; exact besovSeq_zero d s p n
        rw [this, norm_zero]
      add_le' := fun f g => by
        calc ‖f + g‖
            ≤ ‖f.toLpSeq + g.toLpSeq‖ :=
              lp_norm_le_of_nonneg_le (besovSeq_nonneg d s p _)
                (besovSeq_add_le s Fact.out f.coeff g.coeff) (f.toLpSeq + g.toLpSeq).2
          _ ≤ ‖f.toLpSeq‖ + ‖g.toLpSeq‖ := norm_add_le _ _
      neg' := fun f => by
        change ‖(-f).toLpSeq‖ = ‖f.toLpSeq‖
        congr 1; ext n; exact besovSeq_neg d s p f.coeff n
      eq_zero_of_map_eq_zero' := fun _ h => eq_zero_of_norm_eq_zero h }

instance : NormedSpace ℂ (PeriodicBesov d s p q) where
  norm_smul_le a f := by
    change ‖(a • f).toLpSeq‖ ≤ ‖a‖ * ‖f.toLpSeq‖
    have h : (a • f).toLpSeq = ‖a‖ • f.toLpSeq := by
      ext n; exact besovSeq_smul d s p a f.coeff n
    rw [h, norm_smul, Real.norm_of_nonneg (norm_nonneg a)]

instance : NormedSpace ℝ (PeriodicBesov d s p q) where
  norm_smul_le r f := by
    change ‖((r : ℂ) • f)‖ ≤ ‖r‖ * ‖f‖
    simpa only [Complex.norm_real] using norm_smul_le (r : ℂ) f

theorem norm_coeff_le_mul_norm (_f : PeriodicBesov d s p q) (k : Fin d → ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : PeriodicBesov d s p q, ‖g.coeff k‖ ≤ C * ‖g‖ := by
  obtain ⟨n, hn⟩ := exists_dyadicSymbol_ge_half k
  refine ⟨2 * (2 : ℝ) ^ (-(((n : ℝ) - 1) * s)), by positivity, fun g => ?_⟩
  have h1 := norm_coeff_le_two_mul_blockLpNorm (Fact.out : 1 ≤ p) hn (c := g.coeff)
  have h2 : blockLpNorm d p g.coeff n =
      (2 : ℝ) ^ (-(((n : ℝ) - 1) * s)) * besovSeq d s p g.coeff n := by
    unfold besovSeq
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
        Real.rpow_zero, one_mul]
  rw [h2] at h1
  calc ‖g.coeff k‖
      ≤ 2 * ((2 : ℝ) ^ (-(((n : ℝ) - 1) * s)) * besovSeq d s p g.coeff n) := h1
    _ = 2 * (2 : ℝ) ^ (-(((n : ℝ) - 1) * s)) * besovSeq d s p g.coeff n := by ring
    _ ≤ 2 * (2 : ℝ) ^ (-(((n : ℝ) - 1) * s)) * ‖g‖ :=
        mul_le_mul_of_nonneg_left (besovSeq_le_norm g n) (by positivity)

theorem tendsto_besovSeq_of_tendsto_coeff {u : ℕ → (Fin d → ℤ) → ℂ} {c : (Fin d → ℤ) → ℂ}
    (hu : ∀ k : Fin d → ℤ, Tendsto (fun i => u i k) atTop (nhds (c k))) (n : ℕ) :
    Tendsto (fun i => besovSeq d s p (u i) n) atTop (nhds (besovSeq d s p c n)) := by
  unfold besovSeq
  refine Tendsto.const_mul _ ?_
  have hsub : Tendsto (fun i => blockLpNorm d p (u i - c) n) atTop (nhds 0) := by
    have hsum : Tendsto (fun i => ∑ k ∈ blockCube d ((n : ℤ) - 1),
        dyadicSymbol d ((n : ℤ) - 1) (intFreq k) * ‖u i k - c k‖) atTop (nhds 0) := by
      have ht := tendsto_finsetSum (blockCube d ((n : ℤ) - 1)) fun k _ => by
        simpa [dist_eq_norm] using (tendsto_iff_norm_sub_tendsto_zero.mp (hu k)).const_mul
          (dyadicSymbol d ((n : ℤ) - 1) (intFreq k))
      rwa [Finset.sum_const_zero] at ht
    refine squeeze_zero (fun i => blockLpNorm_nonneg d p _ n) (fun i => ?_) hsum
    refine (blockLpNorm_le_norm_continuous p (u i - c) n).trans ?_
    refine ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (dyadicSymbol_nonneg _ _) (norm_nonneg _)) |>.mpr fun x => ?_
    calc ‖blockPoly d ((n : ℤ) - 1) (u i - c) x‖
        ≤ ∑ k ∈ blockCube d ((n : ℤ) - 1),
            ‖((dyadicSymbol d ((n : ℤ) - 1) (intFreq k) : ℂ) * (u i k - c k)) *
              UnitAddTorus.mFourier k x‖ := by
          simp only [blockPoly, ContinuousMap.coe_sum, Finset.sum_apply,
            ContinuousMap.smul_apply, smul_eq_mul, Pi.sub_apply]
          exact norm_sum_le _ _
      _ = ∑ k ∈ blockCube d ((n : ℤ) - 1),
            dyadicSymbol d ((n : ℤ) - 1) (intFreq k) * ‖u i k - c k‖ :=
          Finset.sum_congr rfl fun k _ => by
            rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (dyadicSymbol_nonneg _ _), norm_mFourier_apply, mul_one]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hsub
  rw [Real.norm_eq_abs, abs_le]
  have h1 := blockLpNorm_add_le (Fact.out : 1 ≤ p) (u i - c) c n
  rw [sub_add_cancel] at h1
  have h2 := blockLpNorm_add_le (Fact.out : 1 ≤ p) c (u i - c) n
  have h3 := blockLpNorm_add_le (Fact.out : 1 ≤ p) (c - u i) (u i) n
  rw [sub_add_cancel] at h3
  have hneg : blockLpNorm d p (c - u i) n = blockLpNorm d p (u i - c) n := by
    rw [show c - u i = -(u i - c) by abel, blockLpNorm_neg]
  rw [hneg] at h3
  constructor <;> linarith

private theorem cauchySeq_besovSeq_tail {u : ℕ → PeriodicBesov d s p q}
    {c : (Fin d → ℤ) → ℂ} (hu : CauchySeq u)
    (hc : ∀ k : Fin d → ℤ, Tendsto (fun i => (u i).coeff k) atTop (nhds (c k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N,
      Memℓp (besovSeq d s p ((u i).coeff - c)) q ∧
        ∀ (hm : Memℓp (besovSeq d s p ((u i).coeff - c)) q),
          ‖(⟨besovSeq d s p ((u i).coeff - c), hm⟩ : lp (fun _ : ℕ => ℝ) q)‖ ≤ ε := by
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun i hi => ?_⟩
  have hpt_tend : ∀ n : ℕ,
      Tendsto (fun j => besovSeq d s p ((u i).coeff - (u j).coeff) n) atTop
        (nhds (besovSeq d s p ((u i).coeff - c) n)) := fun n =>
    tendsto_besovSeq_of_tendsto_coeff (fun k => tendsto_const_nhds.sub (hc k)) n
  have hbound_j : ∀ j ≥ N, ‖u i - u j‖ ≤ ε := fun j hj =>
    le_of_lt (by simpa [dist_eq_norm] using hN i hi j hj)
  by_cases hqt : q = ⊤
  · subst hqt
    have hle_n : ∀ n : ℕ, besovSeq d s p ((u i).coeff - c) n ≤ ε := fun n =>
      le_of_tendsto (hpt_tend n)
        (Filter.eventually_atTop.mpr ⟨N, fun j hj =>
          (besovSeq_le_norm (u i - u j) n).trans (hbound_j j hj)⟩)
    have hm : Memℓp (besovSeq d s p ((u i).coeff - c)) ⊤ :=
      memℓp_infty ⟨ε, by
        rintro _ ⟨n, rfl⟩
        dsimp only
        rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
        exact hle_n n⟩
    exact ⟨hm, fun _ => lp.norm_le_of_forall_le hε.le fun n => by
      rw [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]; exact hle_n n⟩
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hqt
    have hfin_le : ∀ F : Finset ℕ,
        ∑ n ∈ F, besovSeq d s p ((u i).coeff - c) n ^ q.toReal ≤ ε ^ q.toReal := by
      intro F
      have ht_F : Tendsto (fun j => ∑ n ∈ F,
          besovSeq d s p ((u i).coeff - (u j).coeff) n ^ q.toReal) atTop
          (nhds (∑ n ∈ F, besovSeq d s p ((u i).coeff - c) n ^ q.toReal)) :=
        tendsto_finsetSum F fun n _ =>
          (hpt_tend n).rpow_const (Or.inr hq_pos.le)
      refine le_of_tendsto ht_F (Filter.eventually_atTop.mpr ⟨N, fun j hj => ?_⟩)
      have hcoeff_sub : (u i - u j).coeff = (u i).coeff - (u j).coeff :=
        funext fun k => coeff_sub (u i) (u j) k
      have hs_j : Summable (fun n : ℕ => besovSeq d s p ((u i).coeff - (u j).coeff) n ^ q.toReal) :=
        ((memℓp_gen_iff hq_pos).mp (u i - u j).memℓp).congr fun n => by
          rw [hcoeff_sub, Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
      have hsum_le : ∑ n ∈ F, besovSeq d s p ((u i).coeff - (u j).coeff) n ^ q.toReal ≤
          ∑' n : ℕ, besovSeq d s p ((u i).coeff - (u j).coeff) n ^ q.toReal :=
        hs_j.sum_le_tsum F fun n _ => Real.rpow_nonneg (besovSeq_nonneg _ _ _ _ n) _
      have htsum_eq : ∑' n : ℕ, besovSeq d s p ((u i).coeff - (u j).coeff) n ^ q.toReal =
          ‖u i - u j‖ ^ q.toReal := by
        rw [norm_eq_tsum_rpow hqt (u i - u j), hcoeff_sub,
            ← Real.rpow_mul (tsum_nonneg fun n => Real.rpow_nonneg (besovSeq_nonneg _ _ _ _ n) _),
            inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
      exact hsum_le.trans (htsum_eq ▸ Real.rpow_le_rpow (norm_nonneg _) (hbound_j j hj) hq_pos.le)
    have hs : Summable (fun n : ℕ => ‖besovSeq d s p ((u i).coeff - c) n‖ ^ q.toReal) :=
      summable_of_sum_le
        (fun n => Real.rpow_nonneg (norm_nonneg _) _)
        fun F => by
          simpa only [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)] using hfin_le F
    have hm : Memℓp (besovSeq d s p ((u i).coeff - c)) q := (memℓp_gen_iff hq_pos).mpr hs
    refine ⟨hm, fun _ => ?_⟩
    have hts : ‖(⟨besovSeq d s p ((u i).coeff - c), hm⟩ : lp (fun _ : ℕ => ℝ) q)‖ ^ q.toReal ≤
        ε ^ q.toReal := by
      rw [lp.norm_rpow_eq_tsum hq_pos ⟨_, hm⟩]
      exact hasSum_le_of_sum_le hs.hasSum fun F => by
        simpa only [Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)] using hfin_le F
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) hε.le hq_pos).mp hts

/-- Completeness of `PeriodicBesov d s p q` for all `s : ℝ` and all `1 ≤ p, q ≤ ∞`. -/
instance : CompleteSpace (PeriodicBesov d s p q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc_cauchy : ∀ k : Fin d → ℤ, CauchySeq (fun i => (u i).coeff k) := by
    intro k
    obtain ⟨n, hn⟩ := exists_dyadicSymbol_ge_half k
    let C : ℝ := 2 * (2 : ℝ) ^ (-(((n : ℝ) - 1) * s))
    have hC_pos : 0 < C := by positivity
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have h1 := norm_coeff_le_two_mul_blockLpNorm (Fact.out : 1 ≤ p) hn (c := (u i - u j).coeff)
    have h2 : blockLpNorm d p (u i - u j).coeff n =
        (2 : ℝ) ^ (-(((n : ℝ) - 1) * s)) * besovSeq d s p (u i - u j).coeff n := by
      unfold besovSeq
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
          Real.rpow_zero, one_mul]
    rw [h2, ← mul_assoc] at h1
    have h3 : ‖(u i).coeff k - (u j).coeff k‖ ≤ C * ‖u i - u j‖ := by
      calc ‖(u i).coeff k - (u j).coeff k‖
          ≤ C * besovSeq d s p (u i - u j).coeff n := h1
        _ ≤ C * ‖u i - u j‖ := mul_le_mul_of_nonneg_left (besovSeq_le_norm (u i - u j) n) hC_pos.le
    calc ‖(u i).coeff k - (u j).coeff k‖
        ≤ C * ‖u i - u j‖ := h3
      _ < C * (ε / C) := by
          have := hN i hi j hj; rw [dist_eq_norm] at this
          exact mul_lt_mul_of_pos_left this hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  choose c hc using fun k => cauchySeq_tendsto_of_complete (hc_cauchy k)
  obtain ⟨N₀, hN₀⟩ := cauchySeq_besovSeq_tail hu hc zero_lt_one
  have hc_mem : Memℓp (besovSeq d s p c) q := by
    have h1 : Memℓp (besovSeq d s p ((u N₀).coeff - c)) q := (hN₀ N₀ le_rfl).1
    have hrew : c = (u N₀).coeff + -((u N₀).coeff - c) := by abel
    rw [hrew]
    refine memℓp_of_nonneg_le (besovSeq_nonneg d s p _)
      (besovSeq_add_le s Fact.out (u N₀).coeff (-((u N₀).coeff - c))) ?_
    have hneg : besovSeq d s p (-((u N₀).coeff - c)) = besovSeq d s p ((u N₀).coeff - c) :=
      funext (besovSeq_neg d s p _)
    let v : lp (fun _ : ℕ => ℝ) q := ⟨besovSeq d s p (-((u N₀).coeff - c)), by rwa [hneg]⟩
    exact ((u N₀).toLpSeq + v).2
  refine ⟨⟨c, hc_mem⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := cauchySeq_besovSeq_tail hu hc (half_pos hε)
  refine ⟨N, fun i hi => ?_⟩
  rw [dist_eq_norm, PeriodicBesov.norm_def]
  obtain ⟨hm, hle⟩ := hN i hi
  have hto : (u i - ⟨c, hc_mem⟩).toLpSeq = ⟨besovSeq d s p ((u i).coeff - c), hm⟩ := by
    ext n
    have hc_eq : (u i - ⟨c, hc_mem⟩).coeff = (u i).coeff - c :=
      funext fun k => PeriodicBesov.coeff_sub (u i) ⟨c, hc_mem⟩ k
    change besovSeq d s p (u i - ⟨c, hc_mem⟩).coeff n = besovSeq d s p ((u i).coeff - c) n
    rw [hc_eq]
  rw [hto]
  exact lt_of_le_of_lt (hle hm) (half_lt_self hε)

end PeriodicBesov

/-! ## Canonical Maps and Monotonicity / Bernstein Embeddings -/

/-- Bounded linear embedding `C(𝕋^d, ℂ) →L[ℂ] L^p(𝕋^d)` (operator norm `≤ 1`). -/
def continuousMapToLpCLM (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(UnitAddTorus (Fin d), ℂ) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := fun f => ContinuousMap.toLp p volume ℂ f
      map_add' := fun f g => map_add (ContinuousMap.toLp p volume ℂ) f g
      map_smul' := fun a f => map_smul (ContinuousMap.toLp p volume ℂ) a f }
    1 fun f => by
      rw [one_mul, Lp.norm_def]
      change (eLpNorm (⇑(ContinuousMap.toLp p volume ℂ f)) p volume).toReal ≤ ‖f‖
      rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := p) volume f)]
      have hle : eLpNorm (⇑f) p volume ≤ ENNReal.ofReal ‖f‖ :=
        (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans
          (by rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
              exact eLpNormEssSup_le_of_ae_bound
                (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm f x))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg f))

/-- Canonical bounded embedding `L^p(𝕋^d) ↪ B^0_{p,∞}(𝕋^d)` (`1 ≤ p ≤ ∞`). -/
def ofLpCLM (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ] PeriodicBesov d 0 p ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨UnitAddTorus.mFourierCoeff (⇑f), memℓp_infty ⟨lpKernelConst d * ‖f‖, by
          rintro _ ⟨n, rfl⟩
          dsimp only
          rw [Real.norm_of_nonneg (besovSeq_nonneg d 0 p _ n)]
          unfold besovSeq blockLpNorm
          simp only [mul_zero, Real.rpow_zero, one_mul]
          have hb := eLpNorm_blockPoly_mFourierCoeff_le ((n : ℤ) - 1) (Fact.out : 1 ≤ p) (Lp.memLp f)
          have hfin : eLpNorm (⇑f) p volume ≠ ⊤ := (Lp.eLpNorm_lt_top f).ne
          exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb).trans_eq
            (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpKernelConst_nonneg d),
                    Lp.norm_def])⟩⟩
      map_add' := fun f g => by
        ext k
        change UnitAddTorus.mFourierCoeff (⇑(f + g)) k =
          UnitAddTorus.mFourierCoeff (⇑f) k + UnitAddTorus.mFourierCoeff (⇑g) k
        have h1 : Integrable (⇑f) volume := (Lp.memLp f).integrable Fact.out
        have h2 : Integrable (⇑g) volume := (Lp.memLp g).integrable Fact.out
        have hi1 : Integrable (fun x => UnitAddTorus.mFourier (-k) x • (⇑f) x) volume :=
          h1.norm.mono' (((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable).smul
            h1.aestronglyMeasurable) (ae_of_all _ fun x => by
              rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul])
        have hi2 : Integrable (fun x => UnitAddTorus.mFourier (-k) x • (⇑g) x) volume :=
          h2.norm.mono' (((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable).smul
            h2.aestronglyMeasurable) (ae_of_all _ fun x => by
              rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul])
        unfold UnitAddTorus.mFourierCoeff
        rw [← MeasureTheory.integral_add hi1 hi2]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, smul_add]
      map_smul' := fun a f => by
        ext k
        change UnitAddTorus.mFourierCoeff (⇑(a • f)) k = a * UnitAddTorus.mFourierCoeff (⇑f) k
        unfold UnitAddTorus.mFourierCoeff
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul a f] with x hx
        simp [hx, smul_eq_mul]; ring }
    (lpKernelConst d) fun f => by
      refine PeriodicBesov.norm_le_of_forall_besovSeq_le
        (mul_nonneg (lpKernelConst_nonneg d) (norm_nonneg f)) _ fun n => ?_
      unfold besovSeq blockLpNorm
      simp only [mul_zero, Real.rpow_zero, one_mul]
      have hb := eLpNorm_blockPoly_mFourierCoeff_le ((n : ℤ) - 1) (Fact.out : 1 ≤ p) (Lp.memLp f)
      have hfin : eLpNorm (⇑f) p volume ≠ ⊤ := (Lp.eLpNorm_lt_top f).ne
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpKernelConst_nonneg d), Lp.norm_def])

@[simp]
theorem coeff_ofLpCLM {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    (ofLpCLM d p f).coeff k = UnitAddTorus.mFourierCoeff (⇑f) k := rfl

/-- Canonical bounded embedding `C(𝕋^d, ℂ) ↪ B^0_{p,∞}(𝕋^d)` (`1 ≤ p ≤ ∞`). -/
def ofContinuousMapToBesovCLM (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(UnitAddTorus (Fin d), ℂ) →L[ℂ] PeriodicBesov d 0 p ⊤ :=
  (ofLpCLM d p).comp (continuousMapToLpCLM d p)

@[simp]
theorem coeff_ofContinuousMapToBesovCLM {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : C(UnitAddTorus (Fin d), ℂ)) (k : Fin d → ℤ) :
    (ofContinuousMapToBesovCLM d p f).coeff k = UnitAddTorus.mFourierCoeff (⇑f) k := by
  change UnitAddTorus.mFourierCoeff (⇑(ContinuousMap.toLp p volume ℂ f)) k = _
  exact UnitAddTorus.mFourierCoeff_toLp f k

theorem norm_ofContinuousMapToBesovCLM_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : C(UnitAddTorus (Fin d), ℂ)) :
    ‖ofContinuousMapToBesovCLM d p f‖ ≤ lpKernelConst d * ‖f‖ := by
  refine PeriodicBesov.norm_le_of_forall_besovSeq_le
    (mul_nonneg (lpKernelConst_nonneg d) (norm_nonneg f)) _ fun n => ?_
  unfold besovSeq blockLpNorm
  simp only [mul_zero, Real.rpow_zero, one_mul]
  have hfun : (ofContinuousMapToBesovCLM d p f).coeff = UnitAddTorus.mFourierCoeff (⇑f) :=
    funext (coeff_ofContinuousMapToBesovCLM p f)
  rw [hfun]
  have hf_mem : MemLp (⇑f) p volume :=
    MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm f x)
  have hb := eLpNorm_blockPoly_mFourierCoeff_le ((n : ℤ) - 1) (Fact.out : 1 ≤ p) hf_mem
  have hfp : eLpNorm (⇑f) p volume ≤ ENNReal.ofReal ‖f‖ :=
    (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans
      (by rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
          exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm f x))
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (hb.trans (mul_le_mul_of_nonneg_left hfp bot_le))).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpKernelConst_nonneg d),
            ENNReal.toReal_ofReal (norm_nonneg f)])

/-- Monotonicity embedding `B^s_{p,q₁}(𝕋^d) ↪ B^s_{p,q₂}(𝕋^d)` for `q₁ ≤ q₂` (norm `≤ 1`). -/
def embeddingQCLM (d : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₁ ≤ q₂) :
    PeriodicBesov d s p q₁ →L[ℂ] PeriodicBesov d s p q₂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨f.coeff, memℓp_mono_q_mem hq f.memℓp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, PeriodicBesov.norm_def, PeriodicBesov.norm_def]
      exact memℓp_mono_q hq f.memℓp

@[simp]
theorem coeff_embeddingQCLM {d : ℕ} (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₁ ≤ q₂)
    (f : PeriodicBesov d s p q₁) (k : Fin d → ℤ) :
    (embeddingQCLM d s p hq f).coeff k = f.coeff k := rfl

/-- Monotonicity embedding `B^s_{p₂,q}(𝕋^d) ↪ B^s_{p₁,q}(𝕋^d)` for `p₁ ≤ p₂` (norm `≤ 1`). -/
def embeddingPCLM (d : ℕ) (s : ℝ) {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hp : p₁ ≤ p₂) :
    PeriodicBesov d s p₂ q →L[ℂ] PeriodicBesov d s p₁ q :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨f.coeff,
        memℓp_of_nonneg_le (besovSeq_nonneg d s p₁ f.coeff)
          (fun n => mul_le_mul_of_nonneg_left (blockLpNorm_mono_p hp f.coeff n) (by positivity))
          f.memℓp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, PeriodicBesov.norm_def, PeriodicBesov.norm_def]
      exact lp_norm_le_of_nonneg_le (besovSeq_nonneg d s p₁ f.coeff)
        (fun n => mul_le_mul_of_nonneg_left (blockLpNorm_mono_p hp f.coeff n) (by positivity))
        f.memℓp

@[simp]
theorem coeff_embeddingPCLM {d : ℕ} (s : ℝ) {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hp : p₁ ≤ p₂) (f : PeriodicBesov d s p₂ q) (k : Fin d → ℤ) :
    (embeddingPCLM d s q hp f).coeff k = f.coeff k := rfl

/-- Monotonicity embedding `B^{s₂}_{p,q}(𝕋^d) ↪ B^{s₁}_{p,q}(𝕋^d)` for `s₁ ≤ s₂`
(norm `≤ 2^(s₂ - s₁)`). -/
def embeddingSLeCLM (d : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    PeriodicBesov d s₂ p q →L[ℂ] PeriodicBesov d s₁ p q :=
  let C : ℝ := (2 : ℝ) ^ (s₂ - s₁)
  have hle : ∀ (c : (Fin d → ℤ) → ℂ) (n : ℕ),
      besovSeq d s₁ p c n ≤ C * besovSeq d s₂ p c n := fun c n => by
    unfold besovSeq
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (blockLpNorm_nonneg d p c n)
    rw [show C * (2 : ℝ) ^ (((n : ℝ) - 1) * s₂) = (2 : ℝ) ^ ((s₂ - s₁) + ((n : ℝ) - 1) * s₂) by
      exact (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  LinearMap.mkContinuous
    { toFun := fun f => ⟨f.coeff,
        memℓp_of_nonneg_le (besovSeq_nonneg d s₁ p f.coeff) (hle f.coeff)
          (f.memℓp.const_smul C)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    C fun f => by
      have h1 := lp_norm_le_of_nonneg_le (besovSeq_nonneg d s₁ p f.coeff) (hle f.coeff)
        (f.memℓp.const_smul C)
      have h2 : (⟨fun n => C * besovSeq d s₂ p f.coeff n, f.memℓp.const_smul C⟩ :
          lp (fun _ : ℕ => ℝ) q) = C • f.toLpSeq := rfl
      rw [h2, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ C)] at h1
      exact h1

@[simp]
theorem coeff_embeddingSLeCLM {d : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f : PeriodicBesov d s₂ p q) (k : Fin d → ℤ) :
    (embeddingSLeCLM d hs p q f).coeff k = f.coeff k := rfl

/-- Strict regularity embedding `B^{s₂}_{p,q₁}(𝕋^d) ↪ B^{s₁}_{p,q₂}(𝕋^d)` for `s₁ < s₂` and
arbitrary `1 ≤ q₁, q₂ ≤ ∞`. -/
def embeddingSCLM (d : ℕ) {s₁ s₂ : ℝ} (hs : s₁ < s₂) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (q₁ q₂ : ℝ≥0∞) [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] :
    PeriodicBesov d s₂ p q₁ →L[ℂ] PeriodicBesov d s₁ p q₂ :=
  let δ : ℝ := s₂ - s₁
  have hδ : 0 < δ := sub_pos.mpr hs
  have hr_lt : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun n : ℕ => (2 : ℝ) ^ (-(((n : ℝ) - 1) * δ))) := by
    have heq : (fun n : ℕ => (2 : ℝ) ^ (-(((n : ℝ) - 1) * δ))) =
        fun n : ℕ => (2 : ℝ) ^ δ * ((2 : ℝ) ^ (-δ)) ^ n := funext fun n => by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  let C : ℝ := ∑' n : ℕ, (2 : ℝ) ^ (-(((n : ℝ) - 1) * δ))
  have hC_nn : 0 ≤ C := tsum_nonneg fun _ => by positivity
  let toOne : PeriodicBesov d s₂ p q₁ →L[ℂ] PeriodicBesov d s₁ p 1 :=
    LinearMap.mkContinuous
      { toFun := fun f => ⟨f.coeff, by
          rw [memℓp_gen_iff one_pos]
          refine (hgeom.mul_left ‖f‖).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
          rw [ENNReal.toReal_one, Real.rpow_one,
              Real.norm_of_nonneg (besovSeq_nonneg d s₁ p f.coeff n)]
          have heq : besovSeq d s₁ p f.coeff n =
              (2 : ℝ) ^ (-(((n : ℝ) - 1) * δ)) * besovSeq d s₂ p f.coeff n := by
            unfold besovSeq; rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2; dsimp [δ]; ring
          rw [heq, mul_comm ‖f‖]
          exact mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm f n) (by positivity)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      C fun f => by
        rw [PeriodicBesov.norm_eq_tsum_rpow (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
        simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
        have hf_sum : Summable (fun n : ℕ => besovSeq d s₁ p f.coeff n) := by
          refine (hgeom.mul_left ‖f‖).of_nonneg_of_le (besovSeq_nonneg d s₁ p f.coeff) fun n => ?_
          have heq : besovSeq d s₁ p f.coeff n =
              (2 : ℝ) ^ (-(((n : ℝ) - 1) * δ)) * besovSeq d s₂ p f.coeff n := by
            unfold besovSeq; rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2; dsimp [δ]; ring
          rw [heq, mul_comm ‖f‖]
          exact mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm f n) (by positivity)
        calc ∑' n : ℕ, besovSeq d s₁ p f.coeff n
            ≤ ∑' n : ℕ, (2 : ℝ) ^ (-(((n : ℝ) - 1) * δ)) * ‖f‖ :=
              hf_sum.tsum_le_tsum (fun n => by
                have heq : besovSeq d s₁ p f.coeff n =
                    (2 : ℝ) ^ (-(((n : ℝ) - 1) * δ)) * besovSeq d s₂ p f.coeff n := by
                  unfold besovSeq; rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                  congr 2; dsimp [δ]; ring
                rw [heq]
                exact mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm f n) (by positivity))
                (hgeom.mul_right ‖f‖)
          _ = C * ‖f‖ := tsum_mul_right
  (embeddingQCLM d s₁ p (Fact.out : 1 ≤ q₂)).comp toOne

@[simp]
theorem coeff_embeddingSCLM {d : ℕ} {s₁ s₂ : ℝ} (hs : s₁ < s₂) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (q₁ q₂ : ℝ≥0∞) [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (f : PeriodicBesov d s₂ p q₁) (k : Fin d → ℤ) :
    (embeddingSCLM d hs p q₁ q₂ f).coeff k = f.coeff k := rfl

/-- **Bernstein Besov embedding**: `B^{s + d(1/p - 1/r)}_{p,q}(𝕋^d) ↪ B^s_{r,q}(𝕋^d)` for all
`1 ≤ p ≤ r ≤ ∞`, `s : ℝ`, and `1 ≤ q ≤ ∞`. -/
def embeddingBernsteinCLM (d : ℕ) (s : ℝ) {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hpr : p ≤ r) :
    PeriodicBesov d (s + (d : ℝ) * (p.toReal⁻¹ - r.toReal⁻¹)) p q →L[ℂ] PeriodicBesov d s r q :=
  let δ : ℝ := (d : ℝ) * (p.toReal⁻¹ - r.toReal⁻¹)
  have hδ_nn : 0 ≤ δ := by
    dsimp [δ]; refine mul_nonneg (Nat.cast_nonneg d) ?_
    by_cases hrt : r = ⊤
    · subst hrt; simp
    · have hpt : p ≠ ⊤ := ne_top_of_le_ne_top hrt hpr
      exact sub_nonneg.mpr (inv_anti₀
        (ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hpt)
        (ENNReal.toReal_mono hrt hpr))
  let C : ℝ := bernsteinConst d * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ δ
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (bernsteinConst_nonneg d) (by positivity)) (by positivity)
  have hterm : ∀ (c : (Fin d → ℤ) → ℂ) (n : ℕ),
      besovSeq d s r c n ≤ C * besovSeq d (s + δ) p c n := fun c n => by
    have hb := eLpNorm_blockPoly_le_bernstein (d := d) (j := (n : ℤ) - 1) (by omega) c Fact.out hpr
    have hfin := eLpNorm_continuous_ne_top (blockPoly d ((n : ℤ) - 1) c) p
    have hbl : blockLpNorm d r c n ≤
        bernsteinConst d * (2 : ℝ) ^ (d : ℝ) *
          (2 : ℝ) ^ (max ((n : ℝ) - 1) 0 * δ) * blockLpNorm d p c n := by
      unfold blockLpNorm
      have hcast : (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; rfl
      have hnn : 0 ≤ bernsteinConst d * (2 : ℝ) ^ (d : ℝ) *
          (2 : ℝ) ^ ((max (((n : ℤ) - 1 : ℤ) : ℝ) 0) * (d : ℝ) * (p.toReal⁻¹ - r.toReal⁻¹)) :=
        mul_nonneg (mul_nonneg (bernsteinConst_nonneg d) (by positivity)) (by positivity)
      have h' := (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn])
      rw [hcast] at h'
      simpa only [δ, mul_assoc] using h'
    have hexp : max ((n : ℝ) - 1) 0 * δ ≤ δ + ((n : ℝ) - 1) * δ := by
      have hm : max ((n : ℝ) - 1) 0 ≤ 1 + ((n : ℝ) - 1) := by
        have h1 : (n : ℝ) - 1 ≤ 1 + ((n : ℝ) - 1) := by linarith
        have h2 : (0 : ℝ) ≤ 1 + ((n : ℝ) - 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact max_le h1 h2
      nlinarith
    unfold besovSeq
    calc (2 : ℝ) ^ (((n : ℝ) - 1) * s) * blockLpNorm d r c n
        ≤ (2 : ℝ) ^ (((n : ℝ) - 1) * s) *
            (bernsteinConst d * (2 : ℝ) ^ (d : ℝ) *
              (2 : ℝ) ^ (max ((n : ℝ) - 1) 0 * δ) * blockLpNorm d p c n) :=
          mul_le_mul_of_nonneg_left hbl (by positivity)
      _ ≤ (2 : ℝ) ^ (((n : ℝ) - 1) * s) *
            (bernsteinConst d * (2 : ℝ) ^ (d : ℝ) *
              (2 : ℝ) ^ (δ + ((n : ℝ) - 1) * δ) * blockLpNorm d p c n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)
                (mul_nonneg (bernsteinConst_nonneg d) (by positivity)))
              (blockLpNorm_nonneg d p c n))
            (by positivity)
      _ = C * ((2 : ℝ) ^ (((n : ℝ) - 1) * (s + δ)) * blockLpNorm d p c n) := by
          dsimp [C]
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) δ (((n : ℝ) - 1) * δ),
              show ((n : ℝ) - 1) * (s + δ) = ((n : ℝ) - 1) * s + ((n : ℝ) - 1) * δ by ring,
              Real.rpow_add (by norm_num : (0 : ℝ) < 2) (((n : ℝ) - 1) * s) (((n : ℝ) - 1) * δ)]
          ring
  LinearMap.mkContinuous
    { toFun := fun f => ⟨f.coeff,
        memℓp_of_nonneg_le (besovSeq_nonneg d s r f.coeff) (hterm f.coeff) (f.memℓp.const_smul C)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    C fun f => by
      have h1 := lp_norm_le_of_nonneg_le (besovSeq_nonneg d s r f.coeff) (hterm f.coeff)
        (f.memℓp.const_smul C)
      have h2 : (⟨fun n => C * besovSeq d (s + δ) p f.coeff n, f.memℓp.const_smul C⟩ :
          lp (fun _ : ℕ => ℝ) q) = C • f.toLpSeq := rfl
      rw [h2, norm_smul, Real.norm_of_nonneg hC_nn] at h1
      exact h1

@[simp]
theorem coeff_embeddingBernsteinCLM {d : ℕ} (s : ℝ) {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hpr : p ≤ r)
    (f : PeriodicBesov d (s + (d : ℝ) * (p.toReal⁻¹ - r.toReal⁻¹)) p q) (k : Fin d → ℤ) :
    (embeddingBernsteinCLM d s q hpr f).coeff k = f.coeff k := rfl

/-! ## Exact Besov–Sobolev Equivalence `B^s_{2,2}(𝕋^d) ≃L[ℂ] H^s(𝕋^d)` -/

private theorem dyadic_sobolev_weight_tsum_bounds {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
        dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2) ∧
    (2 * weightHighConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 ≤
      ∑' n : ℕ, (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
        dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 ∧
    ∑' n : ℕ, (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
        dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 ≤
      (weightLowConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 := by
  have hlow_pos := weightLowConst_pos s
  have hhigh_pos := weightHighConst_pos s
  have hpt : ∀ n : ℕ,
      (weightHighConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 *
          dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 ≤
        (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) * dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 ∧
      (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) * dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 ≤
        (weightLowConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 *
          dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 := by
    intro n
    by_cases h0 : dyadicSymbol d ((n : ℤ) - 1) (intFreq k) = 0
    · simp [h0]
    · obtain ⟨hlo, hhi⟩ := sobolevWeight_bounds_on_dyadicSymbol s (by omega) h0
      have hcast : (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; rfl
      rw [hcast] at hlo hhi
      have hpow_sq : ((2 : ℝ) ^ (((n : ℝ) - 1) * s)) ^ 2 = (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
      have hlo_sq : (weightLowConst s) ^ 2 * (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) ≤
          sobolevWeight s k ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hlo 2
        rwa [mul_pow, hpow_sq] at this
      have hhi_sq : sobolevWeight s k ^ 2 ≤
          (weightHighConst s) ^ 2 * (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) := by
        have := pow_le_pow_left₀ (sobolevWeight_nonneg s k) hhi 2
        rwa [mul_pow, hpow_sq] at this
      have h1 : (weightHighConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 ≤
          (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) := by
        rw [inv_mul_le_iff₀ (pow_pos hhigh_pos 2)]; exact hhi_sq
      have h2 : (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) ≤
          (weightLowConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 := by
        rw [le_inv_mul_iff₀ (pow_pos hlow_pos 2)]; exact hlo_sq
      exact ⟨mul_le_mul_of_nonneg_right h1 (sq_nonneg _),
             mul_le_mul_of_nonneg_right h2 (sq_nonneg _)⟩
  have hsq_sum := dyadicSymbol_sq_summable (intFreq k)
  have hsum : Summable (fun n : ℕ => (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
      dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2) :=
    (hsq_sum.mul_left _).of_nonneg_of_le (fun _ => by positivity) fun n => (hpt n).2
  refine ⟨hsum, ?_, ?_⟩
  · calc (2 * weightHighConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2
        = (weightHighConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 * (1 / 2) := by ring
      _ ≤ (weightHighConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 *
            ∑' n : ℕ, dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 :=
          mul_le_mul_of_nonneg_left (half_le_tsum_dyadicSymbol_sq (intFreq k)) (by positivity)
      _ = ∑' n : ℕ, (weightHighConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 *
            dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 := tsum_mul_left.symm
      _ ≤ ∑' n : ℕ, (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
            dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 :=
          (hsq_sum.mul_left _).tsum_le_tsum (fun n => (hpt n).1) hsum
  · calc ∑' n : ℕ, (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
            dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2
        ≤ ∑' n : ℕ, (weightLowConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 *
            dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 :=
          hsum.tsum_le_tsum (fun n => (hpt n).2) (hsq_sum.mul_left _)
      _ = (weightLowConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 *
            ∑' n : ℕ, dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 := tsum_mul_left
      _ ≤ (weightLowConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (tsum_dyadicSymbol_sq_le_one (intFreq k)) (by positivity)
      _ = (weightLowConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2 := mul_one _

private theorem besovSeq_two_sq_eq_tsum {d : ℕ} (s : ℝ) (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    besovSeq d s 2 c n ^ 2 =
      ∑' k : Fin d → ℤ, (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
        dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 * ‖c k‖ ^ 2 := by
  unfold besovSeq blockLpNorm
  rw [mul_pow, eLpNorm_two_blockPoly_sq (by omega) c]
  have hpow : ((2 : ℝ) ^ (((n : ℝ) - 1) * s)) ^ 2 = (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  rw [hpow, Finset.mul_sum]
  simp_rw [← mul_assoc]
  symm
  exact (hasSum_sum_of_ne_finset_zero (s := blockCube d ((n : ℤ) - 1)) fun k hk => by
    have hz : dyadicSymbol d ((n : ℤ) - 1) (intFreq k) = 0 := by
      by_contra hne; exact hk (mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hne)
    simp [hz]).tsum_eq

theorem sobolev_finset_sum_le_besov {d : ℕ} (s : ℝ) (f : PeriodicBesov d s 2 2)
    (S : Finset (Fin d → ℤ)) :
    ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 ≤
      2 * weightHighConst s ^ 2 * ‖f‖ ^ 2 := by
  have hhigh_pos := weightHighConst_pos s
  have hsq_mem : Summable (fun n : ℕ => besovSeq d s 2 f.coeff n ^ 2) :=
    ((memℓp_gen_iff two_pos).mp f.memℓp).congr fun n => by
      simp [Real.norm_of_nonneg (besovSeq_nonneg d s 2 f.coeff n)]
  calc ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2
      ≤ ∑ k ∈ S, (2 * weightHighConst s ^ 2) *
          (∑' n : ℕ, (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
            dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 * ‖f.coeff k‖ ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← sobolevWeight_sq s k, tsum_mul_right, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc sobolevWeight s k ^ 2
            = (2 * weightHighConst s ^ 2) *
                ((2 * weightHighConst s ^ 2)⁻¹ * sobolevWeight s k ^ 2) := by
              field_simp [hhigh_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left
                (dyadic_sobolev_weight_tsum_bounds s k).2.1 (by positivity)
    _ = (2 * weightHighConst s ^ 2) *
          ∑' n : ℕ, ∑ k ∈ S, (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
            dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 * ‖f.coeff k‖ ^ 2 := by
        rw [← Finset.mul_sum]; congr 1
        exact (Summable.tsum_finsetSum (s := S) fun k _ =>
          (dyadic_sobolev_weight_tsum_bounds s k).1.mul_right _).symm
    _ ≤ (2 * weightHighConst s ^ 2) * ∑' n : ℕ, besovSeq d s 2 f.coeff n ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (summable_sum fun k _ =>
          (dyadic_sobolev_weight_tsum_bounds s k).1.mul_right _).tsum_le_tsum (fun n => ?_) hsq_mem
        rw [besovSeq_two_sq_eq_tsum]
        exact (summable_of_ne_finset_zero (s := blockCube d ((n : ℤ) - 1)) fun k hk => by
          have hz : dyadicSymbol d ((n : ℤ) - 1) (intFreq k) = 0 := by
            by_contra hne; exact hk (mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hne)
          simp [hz]).sum_le_tsum S fun _ _ =>
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)) (sq_nonneg _)
    _ = 2 * weightHighConst s ^ 2 * ‖f‖ ^ 2 := by
        congr 1
        rw [PeriodicBesov.norm_eq_tsum_rpow (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
        simp only [ENNReal.toReal_ofNat]
        rw [← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (tsum_nonneg fun n => Real.rpow_nonneg (besovSeq_nonneg d s 2 f.coeff n) _)]
        norm_num

theorem besov_finset_sum_le_sobolev {d : ℕ} (s : ℝ) (g : PeriodicSobolev d s)
    (F : Finset ℕ) :
    ∑ n ∈ F, besovSeq d s 2 g.coeff n ^ 2 ≤ (weightLowConst s ^ 2)⁻¹ * ‖g‖ ^ 2 := by
  let S : Finset (Fin d → ℤ) := F.biUnion fun n => blockCube d ((n : ℤ) - 1)
  calc ∑ n ∈ F, besovSeq d s 2 g.coeff n ^ 2
      = ∑ n ∈ F, ∑ k ∈ S, (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
          dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 * ‖g.coeff k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [besovSeq_two_sq_eq_tsum]
        refine tsum_eq_sum fun k hk => ?_
        have hnb : k ∉ blockCube d ((n : ℤ) - 1) := fun hb =>
          hk (Finset.mem_biUnion.mpr ⟨n, hn, hb⟩)
        have hz : dyadicSymbol d ((n : ℤ) - 1) (intFreq k) = 0 := by
          by_contra hne; exact hnb (mem_blockCube_of_dyadicSymbol_ne_zero (by omega) hne)
        simp [hz]
    _ = ∑ k ∈ S, ∑ n ∈ F, (2 : ℝ) ^ (2 * (((n : ℝ) - 1) * s)) *
          dyadicSymbol d ((n : ℤ) - 1) (intFreq k) ^ 2 * ‖g.coeff k‖ ^ 2 :=
        Finset.sum_comm
    _ ≤ ∑ k ∈ S, (weightLowConst s ^ 2)⁻¹ * (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖g.coeff k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.sum_mul, ← sobolevWeight_sq s k]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact ((dyadic_sobolev_weight_tsum_bounds s k).1.sum_le_tsum F fun _ _ =>
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)).trans
            (dyadic_sobolev_weight_tsum_bounds s k).2.2
    _ = (weightLowConst s ^ 2)⁻¹ * ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖g.coeff k‖ ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    _ ≤ (weightLowConst s ^ 2)⁻¹ * ‖g‖ ^ 2 := by
        rw [PeriodicSobolev.norm_sq_eq_tsum]
        exact mul_le_mul_of_nonneg_left
          ((PeriodicSobolev.summable_norm_sq g).sum_le_tsum S fun _ _ =>
            mul_nonneg (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos _).le _) (sq_nonneg _))
          (inv_nonneg.mpr (sq_nonneg _))

/-- **Exact Besov–Sobolev Equivalence**: `B^s_{2,2}(𝕋^d) ≃L[ℂ] H^s(𝕋^d)` for every `d : ℕ` and
`s : ℝ`, preserving Fourier coefficients identically. -/
def besovSobolevEquiv (d : ℕ) (s : ℝ) :
    PeriodicBesov d s 2 2 ≃L[ℂ] PeriodicSobolev d s :=
  have htoSob : ∀ f : PeriodicBesov d s 2 2,
      Summable (fun k : Fin d → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2) :=
    fun f => summable_of_sum_le (fun _ =>
      mul_nonneg (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos _).le _) (sq_nonneg _))
      (sobolev_finset_sum_le_besov s f)
  have htoBes : ∀ g : PeriodicSobolev d s, Memℓp (besovSeq d s 2 g.coeff) 2 := fun g => by
    rw [memℓp_gen_iff two_pos]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two,
      Real.norm_of_nonneg (besovSeq_nonneg d s 2 g.coeff _)]
    exact summable_of_sum_le (fun _ => sq_nonneg _) (besov_finset_sum_le_sobolev s g)
  let fwd : PeriodicBesov d s 2 2 →L[ℂ] PeriodicSobolev d s :=
    LinearMap.mkContinuous
      { toFun := fun f =>
          PeriodicSobolev.ofCoeff s f.coeff
            ((PeriodicSobolev.memℓp_weighted_iff s f.coeff).mpr (htoSob f))
        map_add' := fun _ _ =>
          PeriodicSobolev.ext_coeff fun k => by simp [PeriodicSobolev.coeff_ofCoeff]
        map_smul' := fun _ _ =>
          PeriodicSobolev.ext_coeff fun k => by simp [PeriodicSobolev.coeff_ofCoeff] }
      (√2 * weightHighConst s) fun f => by
        have hsq : ‖PeriodicSobolev.ofCoeff s f.coeff
            ((PeriodicSobolev.memℓp_weighted_iff s f.coeff).mpr (htoSob f))‖ ^ 2 ≤
            (√2 * weightHighConst s * ‖f‖) ^ 2 := by
          rw [PeriodicSobolev.norm_sq_eq_tsum]
          simp_rw [PeriodicSobolev.coeff_ofCoeff]
          exact (hasSum_le_of_sum_le (htoSob f).hasSum (sobolev_finset_sum_le_besov s f)).trans_eq
            (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)])
        exact (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (weightHighConst_pos s).le)
            (norm_nonneg f))).mp hsq
  let bwd : PeriodicSobolev d s →L[ℂ] PeriodicBesov d s 2 2 :=
    LinearMap.mkContinuous
      { toFun := fun g => ⟨g.coeff, htoBes g⟩
        map_add' := fun _ _ => by ext k; exact PeriodicSobolev.coeff_add _ _ k
        map_smul' := fun _ _ => by ext k; exact PeriodicSobolev.coeff_smul _ _ k }
      (weightLowConst s)⁻¹ fun g => by
        have hsq : ‖(⟨g.coeff, htoBes g⟩ : PeriodicBesov d s 2 2)‖ ^ 2 ≤
            ((weightLowConst s)⁻¹ * ‖g‖) ^ 2 := by
          rw [PeriodicBesov.norm_eq_tsum_rpow (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
          simp only [ENNReal.toReal_ofNat]
          rw [← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (tsum_nonneg fun n => Real.rpow_nonneg (besovSeq_nonneg d s 2 g.coeff n) _)]
          norm_num
          rw [mul_pow, inv_pow]
          have hs_mem : Summable (fun n : ℕ => besovSeq d s 2 g.coeff n ^ 2) :=
            ((memℓp_gen_iff two_pos).mp (htoBes g)).congr fun n => by
              simp [Real.norm_of_nonneg (besovSeq_nonneg d s 2 g.coeff n)]
          exact hasSum_le_of_sum_le hs_mem.hasSum (besov_finset_sum_le_sobolev s g)
        exact (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr (weightLowConst_pos s).le) (norm_nonneg g))).mp hsq
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun f => by ext k; exact PeriodicSobolev.coeff_ofCoeff _ _ _ k)
    (fun g => PeriodicSobolev.ext_coeff fun k => PeriodicSobolev.coeff_ofCoeff _ _ _ k)

@[simp]
theorem coeff_besovSobolevEquiv {d : ℕ} (s : ℝ) (f : PeriodicBesov d s 2 2) (k : Fin d → ℤ) :
    (besovSobolevEquiv d s f).coeff k = f.coeff k := by
  simp only [besovSobolevEquiv, ContinuousLinearEquiv.equivOfInverse_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    PeriodicSobolev.coeff_ofCoeff]

@[simp]
theorem coeff_besovSobolevEquiv_symm {d : ℕ} (s : ℝ) (g : PeriodicSobolev d s) (k : Fin d → ℤ) :
    ((besovSobolevEquiv d s).symm g).coeff k = g.coeff k := by
  have h := congr_arg (fun x : PeriodicSobolev d s => x.coeff k)
    ((besovSobolevEquiv d s).apply_symm_apply g)
  simpa only [coeff_besovSobolevEquiv] using h

theorem besovSobolevEquiv_norm_le {d : ℕ} (s : ℝ) (f : PeriodicBesov d s 2 2) :
    ‖besovSobolevEquiv d s f‖ ≤ √2 * weightHighConst s * ‖f‖ := by
  have hsq : ‖besovSobolevEquiv d s f‖ ^ 2 ≤ (√2 * weightHighConst s * ‖f‖) ^ 2 := by
    rw [PeriodicSobolev.norm_sq_eq_tsum]
    exact (hasSum_le_of_sum_le (PeriodicSobolev.summable_norm_sq _).hasSum fun S => by
      simp_rw [coeff_besovSobolevEquiv]
      exact sobolev_finset_sum_le_besov s f S).trans_eq
        (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)])
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (weightHighConst_pos s).le)
      (norm_nonneg f))).mp hsq

theorem norm_besovSobolevEquiv_symm_le {d : ℕ} (s : ℝ) (g : PeriodicSobolev d s) :
    ‖(besovSobolevEquiv d s).symm g‖ ≤ (weightLowConst s)⁻¹ * ‖g‖ := by
  have hsq : ‖(besovSobolevEquiv d s).symm g‖ ^ 2 ≤ ((weightLowConst s)⁻¹ * ‖g‖) ^ 2 := by
    rw [PeriodicBesov.norm_eq_tsum_rpow (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    simp only [ENNReal.toReal_ofNat]
    simp_rw [show ((besovSobolevEquiv d s).symm g).coeff = g.coeff from
      funext (coeff_besovSobolevEquiv_symm s g)]
    rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (tsum_nonneg fun n => Real.rpow_nonneg (besovSeq_nonneg d s 2 g.coeff n) _)]
    norm_num
    rw [mul_pow, inv_pow]
    have hs_mem : Summable (fun n : ℕ => besovSeq d s 2 g.coeff n ^ 2) :=
      ((memℓp_gen_iff two_pos).mp ((besovSobolevEquiv d s).symm g).memℓp).congr fun n => by
        simp_rw [show ((besovSobolevEquiv d s).symm g).coeff = g.coeff from
          funext (coeff_besovSobolevEquiv_symm s g)]
        rw [ENNReal.toReal_ofNat, Real.rpow_two,
            Real.norm_of_nonneg (besovSeq_nonneg d s 2 g.coeff n)]
    exact hasSum_le_of_sum_le hs_mem.hasSum (besov_finset_sum_le_sobolev s g)
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (weightLowConst_pos s).le) (norm_nonneg g))).mp hsq

theorem isRealValued_besovSobolevEquiv_iff {d : ℕ} (s : ℝ) (f : PeriodicBesov d s 2 2) :
    PeriodicSobolev.IsRealValued (besovSobolevEquiv d s f) ↔ f.IsRealValued := by
  simp only [PeriodicSobolev.IsRealValued, PeriodicBesov.IsRealValued, coeff_besovSobolevEquiv]
  exact forall_congr' fun _ => eq_comm

/-! ## Critical Embedding `B^{d/p}_{p,1}(𝕋^d) ↪ C(𝕋^d) ↪ L^∞(𝕋^d)` -/

theorem norm_blockPoly_le_besovSeq {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : (Fin d → ℤ) → ℂ) (n : ℕ) :
    ‖blockPoly d ((n : ℤ) - 1) c‖ ≤
      bernsteinConst d * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / p.toReal) *
        besovSeq d ((d : ℝ) / p.toReal) p c n := by
  have htop : ‖blockPoly d ((n : ℤ) - 1) c‖ =
      (eLpNorm (⇑(blockPoly d ((n : ℤ) - 1) c)) ⊤ volume).toReal := by
    have hle : eLpNorm (⇑(blockPoly d ((n : ℤ) - 1) c)) ⊤ volume ≤
        ENNReal.ofReal ‖blockPoly d ((n : ℤ) - 1) c‖ := by
      rw [eLpNorm_exponent_top (blockPoly d ((n : ℤ) - 1) c).continuous.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm _ x)
    have hge : ENNReal.ofReal ‖blockPoly d ((n : ℤ) - 1) c‖ ≤
        eLpNorm (⇑(blockPoly d ((n : ℤ) - 1) c)) ⊤ volume := by
      rw [eLpNorm_exponent_top (blockPoly d ((n : ℤ) - 1) c).continuous.aestronglyMeasurable]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      refine ContinuousMap.norm_le _ ENNReal.toReal_nonneg |>.mpr fun x => ?_
      by_contra hlt; push Not at hlt
      let M := (eLpNormEssSup (⇑(blockPoly d ((n : ℤ) - 1) c)) volume).toReal
      have hopen : IsOpen {y : UnitAddTorus (Fin d) | M < ‖blockPoly d ((n : ℤ) - 1) c y‖} :=
        isOpen_lt continuous_const (blockPoly d ((n : ℤ) - 1) c).continuous.norm
      have hpos : 0 < volume {y : UnitAddTorus (Fin d) | M < ‖blockPoly d ((n : ℤ) - 1) c y‖} :=
        hopen.measure_pos volume ⟨x, hlt⟩
      have hzero : volume {y : UnitAddTorus (Fin d) | M < ‖blockPoly d ((n : ℤ) - 1) c y‖} = 0 := by
        refine measure_mono_null (fun y hy => ?_)
          (ae_iff.mp (ae_le_eLpNormEssSup (f := ⇑(blockPoly d ((n : ℤ) - 1) c)) (μ := volume)))
        intro hle'
        have htop_ne : eLpNormEssSup (⇑(blockPoly d ((n : ℤ) - 1) c)) volume ≠ ⊤ := by
          have := eLpNorm_continuous_ne_top (blockPoly d ((n : ℤ) - 1) c) ⊤
          rwa [eLpNorm_exponent_top (blockPoly d ((n : ℤ) - 1) c).continuous.aestronglyMeasurable] at this
        have := ENNReal.toReal_mono htop_ne hle'
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at this
        exact not_le_of_gt hy this
      exact hpos.ne' hzero
    exact le_antisymm
      ((ENNReal.toReal_mono (eLpNorm_continuous_ne_top _ ⊤) hge).trans_eq'
        (ENNReal.toReal_ofReal (norm_nonneg _)))
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg _)))
  rw [htop]
  have hb := eLpNorm_blockPoly_le_bernstein (d := d) (p := p) (j := (n : ℤ) - 1) (by omega) c Fact.out le_top
  simp only [ENNReal.toReal_top, inv_zero, sub_zero] at hb
  have hfin := eLpNorm_continuous_ne_top (blockPoly d ((n : ℤ) - 1) c) p
  have hnn : 0 ≤ bernsteinConst d * (2 : ℝ) ^ (d : ℝ) *
      (2 : ℝ) ^ ((max (((n : ℤ) - 1 : ℤ) : ℝ) 0) * (d : ℝ) * p.toReal⁻¹) :=
    mul_nonneg (mul_nonneg (bernsteinConst_nonneg d) (by positivity)) (by positivity)
  have hcast : (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; rfl
  have hbr := (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn])
  rw [hcast] at hbr
  refine hbr.trans ?_
  unfold besovSeq blockLpNorm
  have hexp : max ((n : ℝ) - 1) 0 * (d : ℝ) * p.toReal⁻¹ ≤
      (d : ℝ) / p.toReal + ((n : ℝ) - 1) * ((d : ℝ) / p.toReal) := by
    have hm : max ((n : ℝ) - 1) 0 ≤ (n : ℝ) :=
      max_le (by linarith) (Nat.cast_nonneg n)
    have hdp : 0 ≤ (d : ℝ) / p.toReal := by positivity
    rw [div_eq_mul_inv] at hdp ⊢
    nlinarith
  calc bernsteinConst d * (2 : ℝ) ^ (d : ℝ) *
          (2 : ℝ) ^ (max ((n : ℝ) - 1) 0 * (d : ℝ) * p.toReal⁻¹) *
          (eLpNorm (⇑(blockPoly d ((n : ℤ) - 1) c)) p volume).toReal
      ≤ bernsteinConst d * (2 : ℝ) ^ (d : ℝ) *
          (2 : ℝ) ^ ((d : ℝ) / p.toReal + ((n : ℝ) - 1) * ((d : ℝ) / p.toReal)) *
          (eLpNorm (⇑(blockPoly d ((n : ℤ) - 1) c)) p volume).toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)
            (mul_nonneg (bernsteinConst_nonneg d) (by positivity)))
          ENNReal.toReal_nonneg
    _ = _ := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring

/-- Critical embedding constant `C_{d,p}` for `B^{d/p}_{p,1}(𝕋^d) ↪ C(𝕋^d)`. -/
def critEmbedConst (d : ℕ) (p : ℝ≥0∞) : ℝ :=
  bernsteinConst d * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / p.toReal)

theorem critEmbedConst_nonneg (d : ℕ) (p : ℝ≥0∞) : 0 ≤ critEmbedConst d p :=
  mul_nonneg (mul_nonneg (bernsteinConst_nonneg d) (by positivity)) (by positivity)

/-- **Critical Besov Embedding**: `B^{d / p}_{p, 1}(𝕋^d) ↪ C(𝕋^d, ℂ)` for all `d : ℕ` and
`1 ≤ p ≤ ∞` (including `B^{d/2}_{2,1} ↪ C(𝕋^d)` and `B^0_{∞,1} ↪ C(𝕋^d)`). -/
def toContinuousMapOfBesovCLM (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PeriodicBesov d ((d : ℝ) / p.toReal) p 1 →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  have hsum : ∀ f : PeriodicBesov d ((d : ℝ) / p.toReal) p 1,
      Summable (fun n : ℕ => blockPoly d ((n : ℤ) - 1) f.coeff) := fun f => by
    have hs := (memℓp_gen_iff one_pos).mp f.memℓp
    refine Summable.of_norm_bounded (hs.mul_left (critEmbedConst d p)) fun n => ?_
    rw [ENNReal.toReal_one, Real.rpow_one,
        Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
    exact norm_blockPoly_le_besovSeq p f.coeff n
  LinearMap.mkContinuous
    { toFun := fun f => ∑' n : ℕ, blockPoly d ((n : ℤ) - 1) f.coeff
      map_add' := fun f g => by
        have heq : (fun n : ℕ => blockPoly d ((n : ℤ) - 1) (f + g).coeff) =
            fun n : ℕ => blockPoly d ((n : ℤ) - 1) f.coeff + blockPoly d ((n : ℤ) - 1) g.coeff :=
          funext fun n => by
            rw [show (f + g).coeff = f.coeff + g.coeff from
              funext fun k => PeriodicBesov.coeff_add f g k, blockPoly_add]
        rw [heq]
        exact (hsum f).tsum_add (hsum g)
      map_smul' := fun a f => by
        simp only [RingHom.id_apply]
        have heq : (fun n : ℕ => blockPoly d ((n : ℤ) - 1) (a • f).coeff) =
            fun n : ℕ => a • blockPoly d ((n : ℤ) - 1) f.coeff :=
          funext fun n => blockPoly_smul d _ a f.coeff
        rw [heq]
        exact (hsum f).tsum_const_smul a }
    (critEmbedConst d p) fun f => by
      have hs_f : Summable (fun n : ℕ => besovSeq d ((d : ℝ) / p.toReal) p f.coeff n) :=
        ((memℓp_gen_iff one_pos).mp f.memℓp).congr fun n => by
          rw [ENNReal.toReal_one, Real.rpow_one,
              Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
      have hs_norm : Summable (fun n : ℕ => ‖blockPoly d ((n : ℤ) - 1) f.coeff‖) :=
        (hs_f.mul_left (critEmbedConst d p)).of_nonneg_of_le (fun _ => norm_nonneg _)
          (norm_blockPoly_le_besovSeq p f.coeff)
      calc ‖∑' n : ℕ, blockPoly d ((n : ℤ) - 1) f.coeff‖
          ≤ ∑' n : ℕ, ‖blockPoly d ((n : ℤ) - 1) f.coeff‖ := norm_tsum_le_tsum_norm hs_norm
        _ ≤ ∑' n : ℕ, critEmbedConst d p * besovSeq d ((d : ℝ) / p.toReal) p f.coeff n :=
            hs_norm.tsum_le_tsum (norm_blockPoly_le_besovSeq p f.coeff)
              (hs_f.mul_left (critEmbedConst d p))
        _ = critEmbedConst d p * ∑' n : ℕ, besovSeq d ((d : ℝ) / p.toReal) p f.coeff n :=
            tsum_mul_left
        _ = critEmbedConst d p * ‖f‖ := by
            rw [PeriodicBesov.norm_eq_tsum_rpow (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
            simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]

theorem mFourierCoeff_toContinuousMapOfBesovCLM {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : PeriodicBesov d ((d : ℝ) / p.toReal) p 1) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(toContinuousMapOfBesovCLM d p f)) k = f.coeff k := by
  have hsum : Summable (fun n : ℕ => blockPoly d ((n : ℤ) - 1) f.coeff) :=
    Summable.of_norm_bounded (((memℓp_gen_iff one_pos).mp f.memℓp).mul_left (critEmbedConst d p))
      fun n => by
        rw [ENNReal.toReal_one, Real.rpow_one,
            Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
        exact norm_blockPoly_le_besovSeq p f.coeff n
  let L : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g => UnitAddTorus.mFourierCoeff (⇑g) k
        map_add' := fun g₁ g₂ => by
          unfold UnitAddTorus.mFourierCoeff
          have hi₁ : Integrable (fun x => UnitAddTorus.mFourier (-k) x • g₁ x) volume :=
            ((UnitAddTorus.mFourier (-k)).continuous.mul g₁.continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi₂ : Integrable (fun x => UnitAddTorus.mFourier (-k) x • g₂ x) volume :=
            ((UnitAddTorus.mFourier (-k)).continuous.mul g₂.continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [← MeasureTheory.integral_add hi₁ hi₂]
          refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x => by
            dsimp only
            rw [ContinuousMap.add_apply, smul_add])
        map_smul' := fun a g => by
          simp only [RingHom.id_apply]; unfold UnitAddTorus.mFourierCoeff
          rw [smul_eq_mul, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x => by
            dsimp only
            rw [ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
            ring) }
      1 fun g => by
        simp only [one_mul]; unfold UnitAddTorus.mFourierCoeff
        calc ‖∫ x, UnitAddTorus.mFourier (-k) x • g x‖
            ≤ ∫ x, ‖UnitAddTorus.mFourier (-k) x • g x‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ _x : UnitAddTorus (Fin d), ‖g‖ :=
              MeasureTheory.integral_mono
                (((UnitAddTorus.mFourier (-k)).continuous.mul g.continuous).norm.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const _) fun x => by
                  rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul]
                  exact ContinuousMap.norm_coe_le_norm g x
          _ = ‖g‖ := by simp
  change L (∑' n : ℕ, blockPoly d ((n : ℤ) - 1) f.coeff) = f.coeff k
  rw [L.map_tsum hsum]
  change ∑' n : ℕ, UnitAddTorus.mFourierCoeff (⇑(blockPoly d ((n : ℤ) - 1) f.coeff)) k = f.coeff k
  simp_rw [mFourierCoeff_blockPoly]
  rw [tsum_mul_right, ← Complex.ofReal_tsum, tsum_dyadicSymbol, Complex.ofReal_one, one_mul]

/-- **Critical Besov–`L^∞` Embedding**: `B^{d / p}_{p, 1}(𝕋^d) ↪ L^∞(𝕋^d)`. -/
def toLinftyOfBesovCLM (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PeriodicBesov d ((d : ℝ) / p.toReal) p 1 →L[ℂ]
      Lp ℂ ⊤ (volume : Measure (UnitAddTorus (Fin d))) :=
  (continuousMapToLpCLM d ⊤).comp (toContinuousMapOfBesovCLM d p)

/-- Specialization of the critical embedding to `p = 2`: `B^{d / 2}_{2, 1}(𝕋^d) ↪ C(𝕋^d, ℂ)`. -/
def toContinuousMapOfBesov21CLM (d : ℕ) :
    PeriodicBesov d ((d : ℝ) / 2) 2 1 →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  toContinuousMapOfBesovCLM d 2

theorem mFourierCoeff_toContinuousMapOfBesov21CLM {d : ℕ}
    (f : PeriodicBesov d ((d : ℝ) / 2) 2 1) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(toContinuousMapOfBesov21CLM d f)) k = f.coeff k :=
  mFourierCoeff_toContinuousMapOfBesovCLM 2 f k

/-! ## Logarithmic Interpolation Inequality (Brezis–Gallouët / Bahouri–Chemin–Danchin) -/

/-- Explicit constant in the logarithmic Besov–`L^∞` interpolation inequality. -/
def logInterpConst (d : ℕ) (p : ℝ≥0∞) (ε : ℝ) : ℝ :=
  critEmbedConst d p * (2 + (ε * Real.log 2)⁻¹ + (2 : ℝ) ^ (2 * ε) * (1 - (2 : ℝ) ^ (-ε))⁻¹)

/-- **Logarithmic Interpolation Inequality** (general `1 ≤ p ≤ ∞`, `ε > 0`):
`‖f‖_{L^∞} ≤ C_{d,p,ε} * ‖f‖_{B^{d/p}_{p,∞}} * (1 + max 0 (log (‖f‖_{B^{d/p+ε}_{p,∞}} / ‖f‖_{B^{d/p}_{p,∞}})))`.
Covers both `B^{d/2}_{2,∞}` (`p = 2`) and `B^0_{∞,∞}` (`p = ∞`, where `d / p.toReal = 0`). -/
theorem norm_toContinuousMap_log_interp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {ε : ℝ} (hε : 0 < ε)
    (f : PeriodicBesov d ((d : ℝ) / p.toReal + ε) p ⊤) :
    let s₀ : ℝ := (d : ℝ) / p.toReal
    let f₀ : PeriodicBesov d s₀ p ⊤ := embeddingSLeCLM d (by linarith) p ⊤ f
    let f₁ : PeriodicBesov d s₀ p 1 := embeddingSCLM d (by linarith) p ⊤ 1 f
    ‖toContinuousMapOfBesovCLM d p f₁‖ ≤
      logInterpConst d p ε * ‖f₀‖ * (1 + max 0 (Real.log (‖f‖ / ‖f₀‖))) := by
  intro s₀ f₀ f₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_lt : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hC1_nn : 0 ≤ critEmbedConst d p := critEmbedConst_nonneg d p
  have hgeom_pos : 0 < 1 - (2 : ℝ) ^ (-ε) := sub_pos.mpr hr_lt
  by_cases h0 : ‖f₀‖ = 0
  · have hf0_zero : f₀ = 0 := norm_eq_zero.mp h0
    have hf1_zero : f₁ = 0 := by
      ext k
      have hk := congr_arg (fun g => g.coeff k) hf0_zero
      change ((embeddingSLeCLM d _ p ⊤ f).coeff k) = 0 at hk
      rw [coeff_embeddingSLeCLM] at hk
      change ((embeddingSCLM d _ p ⊤ 1 f).coeff k) = 0
      rw [coeff_embeddingSCLM, hk]
    simp [hf1_zero, h0]
  · have h0_pos : 0 < ‖f₀‖ := lt_of_le_of_ne (norm_nonneg f₀) (Ne.symm h0)
    let L : ℝ := max 0 (Real.log (‖f‖ / ‖f₀‖))
    have hL_nn : 0 ≤ L := le_max_left _ _
    let N : ℕ := ⌈L / (ε * Real.log 2)⌉₊
    have hN_ge : L / (ε * Real.log 2) ≤ (N : ℝ) := Nat.le_ceil _
    have hN_le : (N : ℝ) ≤ L / (ε * Real.log 2) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (div_nonneg hL_nn (mul_pos hε hlog2).le))
    have h2N : (2 : ℝ) ^ (-(N : ℝ) * ε) * ‖f‖ ≤ ‖f₀‖ := by
      have hlog_le : Real.log (‖f‖ / ‖f₀‖) ≤ (N : ℝ) * ε * Real.log 2 := by
        have h1 : L ≤ (N : ℝ) * (ε * Real.log 2) := (div_le_iff₀ (mul_pos hε hlog2)).mp hN_ge
        exact (le_max_right _ _).trans (by linarith)
      have hdiv_le : ‖f‖ / ‖f₀‖ ≤ (2 : ℝ) ^ ((N : ℝ) * ε) := by
        by_cases hf0 : ‖f‖ = 0
        · rw [hf0, zero_div]; positivity
        · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
          rw [← Real.exp_log (div_pos hf_pos h0_pos), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_le_exp.mpr (by linarith)
      have hmul : ‖f‖ ≤ (2 : ℝ) ^ ((N : ℝ) * ε) * ‖f₀‖ := (div_le_iff₀ h0_pos).mp hdiv_le
      calc (2 : ℝ) ^ (-(N : ℝ) * ε) * ‖f‖
          ≤ (2 : ℝ) ^ (-(N : ℝ) * ε) * ((2 : ℝ) ^ ((N : ℝ) * ε) * ‖f₀‖) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = ‖f₀‖ := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                show -(N : ℝ) * ε + (N : ℝ) * ε = 0 by ring, Real.rpow_zero, one_mul]
    have hnorm1 : ‖f₁‖ ≤ ((N : ℝ) + 1) * ‖f₀‖ + (2 : ℝ) ^ ε * (1 - (2 : ℝ) ^ (-ε))⁻¹ * ‖f₀‖ := by
      have hf1_coeff : f₁.coeff = f.coeff := funext (coeff_embeddingSCLM _ p ⊤ 1 f)
      rw [PeriodicBesov.norm_eq_tsum_rpow (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
      simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, hf1_coeff]
      have hs1 : Summable (fun n : ℕ => besovSeq d s₀ p f.coeff n) :=
        ((memℓp_gen_iff one_pos).mp f₁.memℓp).congr fun n => by
          rw [ENNReal.toReal_one, Real.rpow_one, hf1_coeff,
              Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
      rw [← hs1.sum_add_tsum_nat_add (N + 1)]
      have hlo : ∑ n ∈ Finset.range (N + 1), besovSeq d s₀ p f.coeff n ≤ ((N : ℝ) + 1) * ‖f₀‖ := by
        calc ∑ n ∈ Finset.range (N + 1), besovSeq d s₀ p f.coeff n
            ≤ ∑ _n ∈ Finset.range (N + 1), ‖f₀‖ :=
              Finset.sum_le_sum fun n _ => PeriodicBesov.besovSeq_le_norm f₀ n
          _ = ((N : ℝ) + 1) * ‖f₀‖ := by simp [Nat.cast_add]
      have hhi : ∑' m : ℕ, besovSeq d s₀ p f.coeff (m + (N + 1)) ≤
          (2 : ℝ) ^ ε * (1 - (2 : ℝ) ^ (-ε))⁻¹ * ‖f₀‖ := by
        have hgeom : Summable (fun m : ℕ => ((2 : ℝ) ^ (-ε)) ^ m) :=
          summable_geometric_of_lt_one (by positivity) hr_lt
        calc ∑' m : ℕ, besovSeq d s₀ p f.coeff (m + (N + 1))
            ≤ ∑' m : ℕ, ((2 : ℝ) ^ (-ε)) ^ m * ((2 : ℝ) ^ (-(N : ℝ) * ε) * ‖f‖) := by
              refine ((summable_nat_add_iff (N + 1)).mpr hs1).tsum_le_tsum (fun m => ?_)
                (hgeom.mul_right _)
              have heq : besovSeq d s₀ p f.coeff (m + (N + 1)) =
                  ((2 : ℝ) ^ (-ε)) ^ m * (2 : ℝ) ^ (-(N : ℝ) * ε) *
                    besovSeq d (s₀ + ε) p f.coeff (m + (N + 1)) := by
                unfold besovSeq
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) m,
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 2; push_cast; ring
              rw [heq, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (PeriodicBesov.besovSeq_le_norm f (m + (N + 1)))
                  (by positivity)) (by positivity)
          _ ≤ ∑' m : ℕ, ((2 : ℝ) ^ (-ε)) ^ m * ‖f₀‖ :=
              (hgeom.mul_right _).tsum_le_tsum
                (fun m => mul_le_mul_of_nonneg_left h2N (by positivity)) (hgeom.mul_right _)
          _ = (1 - (2 : ℝ) ^ (-ε))⁻¹ * ‖f₀‖ := by
              rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hr_lt]
          _ ≤ (2 : ℝ) ^ ε * (1 - (2 : ℝ) ^ (-ε))⁻¹ * ‖f₀‖ := by
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ε :=
                Real.one_le_rpow (by norm_num) hε.le
              have h2 : 0 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * ‖f₀‖ := by positivity
              nlinarith
      linarith
    have hcrit : ‖toContinuousMapOfBesovCLM d p f₁‖ ≤ critEmbedConst d p * ‖f₁‖ := by
      have hs_f1 : Summable (fun n : ℕ => besovSeq d s₀ p f₁.coeff n) :=
        ((memℓp_gen_iff one_pos).mp f₁.memℓp).congr fun n => by
          rw [ENNReal.toReal_one, Real.rpow_one,
              Real.norm_of_nonneg (besovSeq_nonneg _ _ _ _ _)]
      have hs_norm : Summable (fun n : ℕ => ‖blockPoly d ((n : ℤ) - 1) f₁.coeff‖) :=
        (hs_f1.mul_left (critEmbedConst d p)).of_nonneg_of_le (fun _ => norm_nonneg _)
          (norm_blockPoly_le_besovSeq p f₁.coeff)
      change ‖∑' n : ℕ, blockPoly d ((n : ℤ) - 1) f₁.coeff‖ ≤ _
      calc ‖∑' n : ℕ, blockPoly d ((n : ℤ) - 1) f₁.coeff‖
          ≤ ∑' n : ℕ, ‖blockPoly d ((n : ℤ) - 1) f₁.coeff‖ := norm_tsum_le_tsum_norm hs_norm
        _ ≤ ∑' n : ℕ, critEmbedConst d p * besovSeq d s₀ p f₁.coeff n :=
            hs_norm.tsum_le_tsum (norm_blockPoly_le_besovSeq p f₁.coeff)
              (hs_f1.mul_left (critEmbedConst d p))
        _ = critEmbedConst d p * ‖f₁‖ := by
            rw [tsum_mul_left, PeriodicBesov.norm_eq_tsum_rpow (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
            simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
    have h2e : (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ‖toContinuousMapOfBesovCLM d p f₁‖
        ≤ critEmbedConst d p *
            (((N : ℝ) + 1) * ‖f₀‖ + (2 : ℝ) ^ ε * (1 - (2 : ℝ) ^ (-ε))⁻¹ * ‖f₀‖) :=
          hcrit.trans (mul_le_mul_of_nonneg_left hnorm1 hC1_nn)
      _ ≤ critEmbedConst d p *
            (((L / (ε * Real.log 2) + 2) + (2 : ℝ) ^ (2 * ε) * (1 - (2 : ℝ) ^ (-ε))⁻¹) * ‖f₀‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hC1_nn
          have h1 : (2 : ℝ) ^ ε * (1 - (2 : ℝ) ^ (-ε))⁻¹ ≤
              (2 : ℝ) ^ (2 * ε) * (1 - (2 : ℝ) ^ (-ε))⁻¹ :=
            mul_le_mul_of_nonneg_right h2e (by positivity)
          have hsum_le : (N : ℝ) + 1 + (2 : ℝ) ^ ε * (1 - (2 : ℝ) ^ (-ε))⁻¹ ≤
              L / (ε * Real.log 2) + 2 + (2 : ℝ) ^ (2 * ε) * (1 - (2 : ℝ) ^ (-ε))⁻¹ :=
            add_le_add (by linarith [hN_le]) h1
          have hmul := mul_le_mul_of_nonneg_right hsum_le h0_pos.le
          linarith
      _ ≤ logInterpConst d p ε * ‖f₀‖ * (1 + L) := by
          unfold logInterpConst
          have hcoeff : L / (ε * Real.log 2) + 2 + (2 : ℝ) ^ (2 * ε) * (1 - (2 : ℝ) ^ (-ε))⁻¹ ≤
              (2 + (ε * Real.log 2)⁻¹ + (2 : ℝ) ^ (2 * ε) * (1 - (2 : ℝ) ^ (-ε))⁻¹) * (1 + L) := by
            rw [div_eq_mul_inv]
            nlinarith [show 0 ≤ (ε * Real.log 2)⁻¹ by positivity,
                       show 0 ≤ (2 : ℝ) ^ (2 * ε) * (1 - (2 : ℝ) ^ (-ε))⁻¹ by positivity]
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff h0_pos.le) hC1_nn
          linarith

private theorem norm_castBesov_eq {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : PeriodicBesov d s₁ p q) (g : PeriodicBesov d s₂ p q) (hc : f.coeff = g.coeff) :
    ‖f‖ = ‖g‖ := by
  subst h; congr 1; exact PeriodicBesov.ext hc

/-- Specialization of logarithmic interpolation to `B^{d / 2}_{2, ∞}(𝕋^d)`. -/
theorem norm_toContinuousMap_log_interp_two {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : PeriodicBesov d ((d : ℝ) / 2 + ε) 2 ⊤) :
    let f₀ : PeriodicBesov d ((d : ℝ) / 2) 2 ⊤ := embeddingSLeCLM d (by linarith) 2 ⊤ f
    let f₁ : PeriodicBesov d ((d : ℝ) / 2) 2 1 := embeddingSCLM d (by linarith) 2 ⊤ 1 f
    ‖toContinuousMapOfBesov21CLM d f₁‖ ≤
      logInterpConst d 2 ε * ‖f₀‖ * (1 + max 0 (Real.log (‖f‖ / ‖f₀‖))) := by
  intro f₀ f₁
  have h2 : (d : ℝ) / (2 : ℝ≥0∞).toReal = (d : ℝ) / 2 := by rw [ENNReal.toReal_ofNat]
  have hs : (d : ℝ) / 2 + ε = (d : ℝ) / (2 : ℝ≥0∞).toReal + ε := by rw [h2]
  let f' : PeriodicBesov d ((d : ℝ) / (2 : ℝ≥0∞).toReal + ε) 2 ⊤ :=
    ⟨f.coeff, by rw [← hs]; exact f.memℓp⟩
  let f₀' : PeriodicBesov d ((d : ℝ) / (2 : ℝ≥0∞).toReal) 2 ⊤ :=
    embeddingSLeCLM d (by linarith) 2 ⊤ f'
  let f₁' : PeriodicBesov d ((d : ℝ) / (2 : ℝ≥0∞).toReal) 2 1 :=
    embeddingSCLM d (by linarith) 2 ⊤ 1 f'
  have h := norm_toContinuousMap_log_interp (d := d) 2 hε f'
  dsimp only at h
  have hnorm_f : ‖f'‖ = ‖f‖ := norm_castBesov_eq hs.symm f' f rfl
  have hnorm_f₀ : ‖f₀'‖ = ‖f₀‖ :=
    norm_castBesov_eq h2 f₀' f₀ (funext fun k => by simp [f₀', f₀, f'])
  have hcont : toContinuousMapOfBesovCLM d 2 f₁' = toContinuousMapOfBesov21CLM d f₁ := by
    simp only [toContinuousMapOfBesov21CLM, toContinuousMapOfBesovCLM,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact tsum_congr fun n => congrArg (blockPoly d ((n : ℤ) - 1))
      (funext fun k => by simp [f₁', f₁, f'])
  rw [hcont, hnorm_f, hnorm_f₀] at h
  exact h

/-- Logarithmic interpolation for `PeriodicSobolev d s` (`s > d / 2`), recovering the classical
Brezis–Gallouët / Beale–Kato–Majda `L^∞` bound directly on `toContinuousMapCLM`. -/
theorem norm_toContinuousMapCLM_log_interp {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicSobolev d s) :
    let ε : ℝ := s - (d : ℝ) / 2
    let g : PeriodicBesov d s 2 ⊤ := embeddingQCLM d s 2 le_top ((besovSobolevEquiv d s).symm u)
    let f : PeriodicBesov d ((d : ℝ) / 2 + ε) 2 ⊤ :=
      ⟨g.coeff, by simpa only [show (d : ℝ) / 2 + ε = s by dsimp [ε]; ring] using g.memℓp⟩
    let f₀ : PeriodicBesov d ((d : ℝ) / 2) 2 ⊤ :=
      embeddingSLeCLM d (by dsimp [ε]; linarith) 2 ⊤ f
    ‖toContinuousMapCLM (by linarith : (d : ℝ) < 2 * s) u‖ ≤
      logInterpConst d 2 ε * ‖f₀‖ * (1 + max 0 (Real.log (‖f‖ / ‖f₀‖))) := by
  intro ε g f f₀
  have hs2 : (d : ℝ) < 2 * s := by linarith
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let f₁ : PeriodicBesov d ((d : ℝ) / 2) 2 1 :=
    embeddingSCLM d (by dsimp [ε]; linarith) 2 ⊤ 1 f
  have hEq : toContinuousMapCLM hs2 u = toContinuousMapOfBesov21CLM d f₁ := by
    have hcoeff : ∀ k : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff (⇑(toContinuousMapCLM hs2 u)) k =
          UnitAddTorus.mFourierCoeff (⇑(toContinuousMapOfBesov21CLM d f₁)) k := by
      intro k
      rw [mFourierCoeff_toContinuousMapOfBesov21CLM]
      have hlp : ContinuousMap.toLp 2 volume ℂ (toContinuousMapCLM hs2 u) =
          PeriodicSobolev.toL2CLM hs0 u :=
        toLp_toContinuousMapCLM hs2 u
      rw [← UnitAddTorus.mFourierCoeff_toLp, hlp, PeriodicSobolev.mFourierCoeff_toL2CLM]
      simp only [f₁, f, g, coeff_embeddingSCLM, coeff_embeddingQCLM, coeff_besovSobolevEquiv_symm]
    have hlp : ContinuousMap.toLp 2 volume ℂ (toContinuousMapCLM hs2 u) =
        ContinuousMap.toLp 2 volume ℂ (toContinuousMapOfBesov21CLM d f₁) := by
      apply (PeriodicSobolev.toL2Equiv d).symm.injective
      apply PeriodicSobolev.ext_coeff; intro k
      rw [PeriodicSobolev.coeff_toL2Equiv_symm, PeriodicSobolev.coeff_toL2Equiv_symm,
          UnitAddTorus.mFourierCoeff_toLp, UnitAddTorus.mFourierCoeff_toLp, hcoeff k]
    have hae : (⇑(toContinuousMapCLM hs2 u) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        ⇑(toContinuousMapOfBesov21CLM d f₁) := by
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume (toContinuousMapCLM hs2 u),
        ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume (toContinuousMapOfBesov21CLM d f₁),
        show (⇑(ContinuousMap.toLp 2 volume ℂ (toContinuousMapCLM hs2 u)) :
            UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
            ⇑(ContinuousMap.toLp 2 volume ℂ (toContinuousMapOfBesov21CLM d f₁)) from by rw [hlp]]
        with x h1 h2 h3
      exact h1.symm.trans (h3.trans h2)
    exact ContinuousMap.ext fun x =>
      congr_fun ((toContinuousMapCLM hs2 u).continuous.ae_eq_iff_eq volume
        (toContinuousMapOfBesov21CLM d f₁).continuous |>.mp hae) x
  rw [hEq]
  exact norm_toContinuousMap_log_interp_two (sub_pos.mpr hs) f

end

end TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley
