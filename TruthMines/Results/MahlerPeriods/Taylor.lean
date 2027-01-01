module

public import TruthMines.Results.MahlerPeriods.Statement
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Representations
public import Mathlib.Analysis.Analytic.Basic

/-!
# Taylor expansions along small parameters

An analytic germ at the origin with algebraic coefficients costs no
filtered degree to evaluate at an exponentially small parameter.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

open Core.NumberTheory.Transcendence Filter Topology FormalMultilinearSeries

variable {ι : Type} {x : ι → ℕ → ℚ} {t : ℕ → ℂ} {f : ℂ → ℂ}

private theorem remainder_growth [Sampling] {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : HasFPowerSeriesAt f p 0) (ht : t ∈ growth (-1)) (N : ℕ) :
    (fun n => f (t n) - p.partialSum N (t n)) ∈ growth (-(N : ℝ)) := by
  obtain ⟨b, hb, he⟩ := (hf.isBigO_sub_partialSum_pow N).exists_nonneg
  have hsmall := (growth.tendsto_zero ht).eventually he.bound
  obtain ⟨d, hd, ht'⟩ := growth.pow ht N
  refine ⟨b * d, mul_nonneg hb hd, ?_⟩
  filter_upwards [hsmall, ht'] with n hn hm
  rw [Pi.pow_apply, norm_pow, mul_neg_one] at hm
  rw [zero_add, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hn
  rw [mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left hm hb)

variable {F G : IntermediateField ℚ ℂ}

theorem AlgebraicTaylor.mono (hf : AlgebraicTaylor f F) (h : F ≤ G) :
    AlgebraicTaylor f G := by
  obtain ⟨p, hp, hc⟩ := hf
  exact ⟨p, hp, fun n => h (hc n)⟩

private theorem partialSum_mem [Sampling] {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : ∀ n, p.coeff n ∈ F) (ht : t ∈ parameters F x) (N : ℕ) :
    (fun n => p.partialSum N (t n)) ∈ level F x 0 := by
  have eq : (fun n => p.partialSum N (t n)) =
      ∑ j ∈ Finset.range N, (⟨p.coeff j, hp j⟩ : F) • t ^ j := by
    funext n
    rw [Finset.sum_apply, partialSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [apply_eq_pow_smul_coeff, smul_eq_mul, Pi.smul_apply, Pi.pow_apply, mul_comm]
    rfl
  rw [eq]
  refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
  apply Submodule.mem_iSup_of_mem j
  rw [pow_zero, one_mul]
  exact Submodule.pow_mem_pow _ ht _

theorem AlgebraicTaylor.approx [Sampling] (hf : AlgebraicTaylor f F)
    (ht : t ∈ parameters F x) (w : ℝ) :
    ∃ v ∈ level F x 0, (fun n => f (t n)) - v ∈ growth (-w) := by
  obtain ⟨p, hp, ha⟩ := hf
  obtain ⟨N, hN⟩ := exists_nat_ge w
  exact ⟨_, partialSum_mem ha ht N, growth.mono (neg_le_neg hN) (remainder_growth hp ht.2 N)⟩

end TruthMines.MahlerPeriods
