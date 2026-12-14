-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module

public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Arith.Diophantine.Defs
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.CurveDrive

/-!
A common source of the quantitative results over curve periods in papers 2
and 4. The measure here is strong enough for fixed degree (linear dependence
of log-distance bound on height), arbitrary algebraic coefficients and
growing degree.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence.MixedTate

def CurveType : Prop := Arith.LinearHybridDiophantineType Curves.periodField

theorem CurveType.assemblyStep [Arith.HybridTransfer]
    (h : LoopD.DAmp) (hw : CurveDriveSpec) : CurveType := by
  intro α _ x hx
  obtain ⟨_, _, _, _, _, V, hv, hc, mem⟩ := hw α x hx
  exact h.matrixField V hv hc α x mem

end TruthMines.Core.NumberTheory.Transcendence.MixedTate
