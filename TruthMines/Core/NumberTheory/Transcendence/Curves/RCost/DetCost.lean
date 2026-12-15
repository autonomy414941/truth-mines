-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Arith.Gauge.Absolute
public import TruthMines.Core.NumberTheory.Transcendence.Curves.RCost.Split
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Taylor.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.FrameDefs

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Curves
namespace RCost
open Arith

/-- Absolute jet window height. `n+1 ≤ l` jets of sections of twist n. -/
def jetCost {L : Line qbar} (A : Cover L) (c : qbar) (n l : ℕ) : ℝ :=
  Gauge.cost (P := Emb qbar) (fun v (x : A.W n) => Gauge.sup v (A.jets c l x))

class DetCost : Prop where
  spec (L : Line qbar) (c : qbar) (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ A T : Cover L, A.SplitBy T → T.Regular →
    ∀ n : ℕ, L.d.natDegree + 1 ≤ n → n ≤ 4 * (L.d.natDegree + 1) →
    ∀ l : ℕ, n + 1 ≤ l → l ≤ 4 * (L.d.natDegree + 1) + 2 →
    jetCost A c n l ≤ C * A.deg * Real.log (A.deg + T.deg + 2)

end RCost
end TruthMines.Core.NumberTheory.Transcendence.Curves
