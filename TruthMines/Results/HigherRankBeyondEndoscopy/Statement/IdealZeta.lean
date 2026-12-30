-- SPDX-License-Identifier: MIT
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

/-! Gaussian q-binomial normalization in the averaged ideal-zeta statement.
The global index-ideal definitions are shared in Core. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open scoped BigOperators Classical

/-- Gaussian `q`-binomial / complete homogeneous symmetric polynomial
`[e + m choose m]_x = h_e(1, x, x^2, …, x^m) = ∑_{d_0 + ⋯ + d_m = e} x^{∑_{i=0}^m i d_i}`. -/
def qBinom (e m : ℕ) (x : ℂ) : ℂ :=
  ∑ d ∈ (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (e + 1)).filter
      (fun d => (∑ i : Fin (m + 1), d i) = e),
    x ^ (∑ i : Fin (m + 1), (i : ℕ) * d i)

end TruthMines.Results.HigherRankBeyondEndoscopy
