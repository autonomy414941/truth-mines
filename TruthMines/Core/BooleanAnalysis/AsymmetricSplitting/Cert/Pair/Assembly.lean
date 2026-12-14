-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-research/symmetric-q-stability-lean (commit d891d0d792fc) for TruthMines.Core.
-- Copyright (c) 2026 Google LLC. Released under Apache 2.0 license (see TruthMines/Core/LICENSE-APACHE).
-- Modified for Truth Mines under mathematical subject namespace TruthMines.Core.BooleanAnalysis for Lean and Mathlib v4.35.0.
module

public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Glue.M0
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Glue.M1
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Glue.M2
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Glue.M3
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Glue.M4
import Mathlib.Tactic.FinCases

@[expose] public section

namespace TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert

open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting

/-- Kernel-checked two-point pair certificate for any cell sharing band `k`'s `(α, Λ, μ, d₀, d₁)` (`k ∈ {0, 1, 2, 3, 4}`). -/
theorem pairBoxCert_of_band (k : Fin 5) (c : Cell)
    (hal : (c.alpha : ℝ) = ((cqB k.val).aN : ℝ) / ((cqB k.val).aD : ℝ))
    (hla : (c.Lam : ℝ) = ((cqB k.val).lN : ℝ) / ((cqB k.val).lD : ℝ))
    (hmu : (c.mu : ℝ) = ((cqB k.val).mN : ℝ) / ((cqB k.val).mD : ℝ))
    (hd0 : (c.d0 : ℝ) = ((dB k.val).1 : ℝ) / 2 ^ 64)
    (hd1 : (c.d1 : ℝ) = (((dB k.val).1 : ℝ) + 2 * (dB k.val).2) / 2 ^ 64) :
    PairBoxCert c := by
  fin_cases k
  · exact pairBoxCert_of_good c (cqB 0) (dB 0).1 (dB 0).2 hal hla hmu hd0 hd1 good_M0c1 good_M0c2 good_M0c3
  · exact pairBoxCert_of_good c (cqB 1) (dB 1).1 (dB 1).2 hal hla hmu hd0 hd1 good_M1c1 good_M1c2 good_M1c3
  · exact pairBoxCert_of_good c (cqB 2) (dB 2).1 (dB 2).2 hal hla hmu hd0 hd1 good_M2c1 good_M2c2 good_M2c3
  · exact pairBoxCert_of_good c (cqB 3) (dB 3).1 (dB 3).2 hal hla hmu hd0 hd1 good_M3c1 good_M3c2 good_M3c3
  · exact pairBoxCert_of_good c (cqB 4) (dB 4).1 (dB 4).2 hal hla hmu hd0 hd1 good_M4c1 good_M4c2 good_M4c3

end TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert

end
