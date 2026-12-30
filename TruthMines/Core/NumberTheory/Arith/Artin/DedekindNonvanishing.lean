-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind

/-! # Nonvanishing of the actual Dedekind zeta function in its Euler-product half-plane -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Artin.Dedekind

open NumberField Filter Topology

variable {K : Type} [Field K] [NumberField K]

/-- The Dedekind zeta function does not vanish for Re(s) > 1. -/
theorem dedekindZeta_ne_zero_right {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s ≠ 0 := by
  intro h
  have H := excise_tendsto K hs
  simp only [h, mul_zero] at H
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds H)

end TruthMines.Core.NumberTheory.Artin.Dedekind
