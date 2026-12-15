module

public import TruthMines.MahlerPeriods.Representations
public import Mathlib.Analysis.Analytic.Basic

/-!
# Taylor expansions along small parameters

An analytic germ at the origin with algebraic coefficients costs no
filtered degree to evaluate at an exponentially small parameter.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Topology FormalMultilinearSeries

/-- A complex analytic germ at zero with Taylor coefficients in the indicated field. -/
def AlgebraicTaylor (f : ℂ → ℂ) (F : IntermediateField ℚ ℂ := qbar) : Prop :=
  ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt f p 0 ∧ ∀ n, p.coeff n ∈ F

variable {ι : Type} {x : ι → ℕ → ℚ} {t : ℕ → ℂ} {f : ℂ → ℂ}

theorem growth.tendsto_zero [Sampling] (ht : t ∈ growth (-1)) : Tendsto t along (𝓝 0) := by
  obtain ⟨c, _, hc⟩ := ht
  have he : Tendsto (scale (-1)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((he.mono_left along_le).const_mul c))
    (Eventually.of_forall fun _ => norm_nonneg _) hc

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
