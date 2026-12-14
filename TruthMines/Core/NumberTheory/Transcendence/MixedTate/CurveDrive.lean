-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module

public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.Drive.Defs
public import TruthMines.Core.NumberTheory.Transcendence.Groups.MatrixField
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.LoopD.Transfer

/-!
# Quantitative input on curve periods

Capture any finite list in the field of a single drive comparison matrix
with polynomial gate thresholds.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence.MixedTate

def CurveDriveSpec : Prop :=
  ∀ (α : Type) [Finite α] (x : α → ℂ), (∀ i, x i ∈ Curves.periodField) →
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
    (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Drive.Vertex K ι),
    V.Ready True ∧ Continuous V.gal ∧ ∀ i, x i ∈ Groups.matrixField qbar V.P

end TruthMines.Core.NumberTheory.Transcendence.MixedTate

namespace TruthMines.Core.NumberTheory.Transcendence.LoopD

open Groups Arith

variable {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem DAmp.matrixField [HybridTransfer] (h : DAmp) (V : Drive.Vertex K ι)
    (hv : V.Ready True) (hc : Continuous V.gal) :
    LinearHybridDiophantineType (matrixField qbar V.P) := by
  rw [← matrixField_inv]
  exact (h.measure V hv hc).type_adjoin

end TruthMines.Core.NumberTheory.Transcendence.LoopD
