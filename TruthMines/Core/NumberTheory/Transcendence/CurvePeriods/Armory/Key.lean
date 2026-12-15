-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Adapt the module and namespace hierarchy to the shared arithmetic library.
module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Armory.Defs
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Key

/-!
# Key interface for arms
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods

open Arith

/-- The key obstruction for every assembled comparison in the sense of
`Arm.Lifted`, also allowing rational projections. -/
def KeyFromArm (P : ArmClass) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (i : RootI K)
    (n : Type) [Fintype n] [DecidableEq n] (A : Arm K n), A.Lifted P i →
    ∀ (d : Type) [Fintype d] [DecidableEq d] (cmp : Comparison K d),
      Projection A.cmp cmp → Key i cmp

theorem Arm.Lifted.mono {P Q : ArmClass} (h : P.Le Q)
    {K : Type} [Field K] [NumberField K] {i : RootI K}
    {n : Type} [Fintype n] [DecidableEq n] {A : Arm K n} (hA : A.Lifted P i) :
    A.Lifted Q i := by
  intro v g hg
  obtain ⟨d,fd,dd,B,hB,r,hr⟩ := hA hg
  exact ⟨d,fd,dd,B,h hB,r,hr⟩

theorem KeyFromArm.mono {P Q : ArmClass} (h : P.Le Q) (hQ : KeyFromArm Q) :
    KeyFromArm P :=
  fun K _ _ i n _ _ A hA => hQ K i n A (hA.mono h)

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
