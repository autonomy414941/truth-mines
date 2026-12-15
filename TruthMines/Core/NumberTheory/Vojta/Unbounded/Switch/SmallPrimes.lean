-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.Compactness

noncomputable section

open TruthMines.Core.NumberTheory.Vojta.Geometry TruthMines.Core.NumberTheory.Arith Filter

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
open Stage

public lemma exists_slack (s : Stage) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : s.ι → Error, Tendsto c s.u atTop ∧ (∀ i, 0 ≤ c i) ∧
      ∀ᶠ i in s.u, ∑ᶠ p, c i p ≤ δ * s.H i := by
  obtain ⟨a, ha⟩ := exists_seq_tendsto (atTop : Filter (Option Nat.Primes →₀ ℕ))
  let b (n : ℕ) : Error := Finsupp.mapRange Nat.cast Nat.cast_zero (a n)
  have hb : Tendsto b atTop atTop := tendsto_atTop.mpr fun C => by
    filter_upwards [tendsto_atTop.mp ha (Finsupp.mapRange Nat.ceil Nat.ceil_zero C)] with n hn p
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hn p))
  let P i n := ∑ᶠ p, b n p ≤ δ * s.H i
  have hP n : ∀ᶠ i in s.u, P i n :=
    tendsto_atTop.mp (s.tends.const_mul_atTop hδ) _
  classical
  let k i := Nat.findGreatest (P i) ⌊s.H i⌋₊
  have hk : Tendsto k s.u atTop := tendsto_atTop.mpr fun n => by
    filter_upwards [tendsto_atTop.mp (tendsto_nat_floor_atTop.comp s.tends) n, hP n]
      with i h1 h2
    exact Nat.le_findGreatest h1 h2
  exact ⟨b ∘ k, hb.comp hk, fun i p => Nat.cast_nonneg _,
    (hP 0).mono fun i hi => Nat.findGreatest_spec (P := P i) (Nat.zero_le _) hi⟩

end TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
