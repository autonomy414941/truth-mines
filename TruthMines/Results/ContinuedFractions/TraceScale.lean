module

public import TruthMines.Results.ContinuedFractions.TracePeriod
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ResidueAction

/-!
# Sequences of trace denominators

The matrix and the length of the period can vary with the scale.
All the trace quotients with exponents from zero to the period length
share a denominator. Its inverse is a parameter of filtered degree zero.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)

structure TraceScale where
  period : ℕ → TracePeriod
  cost : ℝ
  nonneg : 0 ≤ cost
  upper : ∀ᶠ n in atTop, ‖(period n).den‖ ≤ scale cost n
  lower : ∀ᶠ n in atTop, scale 1 n ≤ ((period n).den : ℝ)

namespace TraceScale

variable (P : TraceScale)

/-- The clock is independent of the selected exponents. -/
def clock (n : ℕ) := (P.period n).invDen

def length (n : ℕ) := (P.period n).m

def entry (s : ℕ → ℕ) (n : ℕ) := (P.period n).ratio (s n)

theorem controlled : LinearHeight P.clock := by
  apply linearHeight_iff_representatives.mpr
  refine ⟨P.cost, P.nonneg, fun _ => 1, fun n => (P.period n).den, ?_⟩
  filter_upwards [P.upper] with n hn
  have hd := (P.period n).den_pos
  refine ⟨hd.ne', ?_, ?_, hn⟩
  · simp [clock, TracePeriod.invDen, hd.ne']
  · apply le_trans _ hn
    simp only [norm_one, Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hd.ne'

variable [Sampling] {s : ℕ → ℕ}

theorem small : complexify P.clock ∈ growth (-1) := by
  apply mem_growth
  filter_upwards [P.lower.filter_mono along_le] with n hn
  rw [complexify_apply, clock, TracePeriod.invDen, Rat.cast_inv, Rat.cast_intCast, norm_inv,
    Complex.norm_intCast, abs_of_pos (by exact_mod_cast (P.period n).den_pos),
    scale, neg_mul, Real.exp_neg]
  exact inv_anti₀ (scale_pos 1 n) hn

omit [Sampling] in
private theorem norm_tr (n k : ℕ) (h : k ≤ P.length n) :
    ‖(P.period n).tr k‖ ≤ ((P.period n).den : ℝ) := by
  rw [Int.norm_eq_abs]
  exact_mod_cast (P.period n).bound k h

theorem bounded (hs : ∀ᶠ n in along, s n ≤ P.length n) :
    complexify (P.entry s) ∈ growth 0 := by
  apply mem_growth
  filter_upwards [hs] with n hn
  have hd : (0 : ℝ) < (P.period n).den := by exact_mod_cast (P.period n).den_pos
  rw [complexify_apply, entry, TracePeriod.ratio, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
    norm_div, Complex.norm_intCast, Complex.norm_intCast, abs_of_pos hd, scale_zero,
    div_le_iff₀ hd, one_mul, ← Int.norm_eq_abs]
  exact P.norm_tr _ _ hn

theorem height {ι : Type} [Fintype ι] (f : ι → ℕ → ℕ)
    (hf : ∀ i, ∀ᶠ n in along, f i n ≤ P.length n) :
    HeightBound (fun i => P.entry (f i)) P.cost := by
  refine ⟨fun n => (P.period n).den, fun n i => (P.period n).tr (f i n), ?_⟩
  filter_upwards [P.upper.filter_mono along_le, eventually_all.mpr hf] with n hn hk
  have hd := (P.period n).den_pos
  refine ⟨hd.ne', hn, fun i => ⟨?_, ?_⟩⟩
  · unfold entry TracePeriod.ratio
    rw [mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : ((P.period n).den : ℚ) ≠ 0)]
  · refine (P.norm_tr _ _ (hk i)).trans (le_trans ?_ hn)
    rw [Int.norm_eq_abs]
    exact le_abs_self _

end TraceScale
end TruthMines.ContinuedFractions
