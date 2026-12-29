-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.LocalIdealDecomposition
public import TruthMines.Core.NumberTheory.Arith.Place.IdealExponents

/-! Local averaged coefficients on the actual number-field prime localizations. -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField
open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K]

/-- The reduced monogenic ideal coefficient averaged at a finite prime localization. -/
def averagedPrimeCoeff (n : ℕ) (c : 𝓞 K) (v : FinPlace K) (k : ℕ) : ℂ :=
  averagedLocalReducedIdealCoeff (PrimeDVR v) n (algebraMap (𝓞 K) (PrimeDVR v) c) (primeRep v) k

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
