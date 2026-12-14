-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Arith.Gauge.NF
public import TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.RamificationMean
import TruthMines.Core.NumberTheory.Arith.Gauge.NFLaws
import TruthMines.Core.NumberTheory.Arith.Place.Value

/-!
# The joint radical bound (interface)

Version of thm:joint in affine coordinates, with the simpler
(larger) field cost used in the main results.
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms
open TruthMines.Core.NumberTheory.Arith

variable {K ι : Type} [Field K] [NumberField K]

open scoped Classical in
/-- One value-group step at finite places where some entry reduces to
zero, one or infinity; zero otherwise. -/
@[expose] def jointRad (z : ι → K) (v : Place K) : ℝ :=
  if ∀ i, v.abv (z i) = 1 ∧ v.abv (1 - z i) = 1 then 0 else TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v

lemma light_jointRad [Finite ι] {z : ι → K} (h₀ : ∀ i, z i ≠ 0) (h₁ : ∀ i, z i ≠ 1) :
    Gauge.Light (jointRad z) :=
  Gauge.light_iff_eventually.mpr <|
    (Filter.eventually_all.mpr fun i => (Place.eventually_one (h₀ i)).and
      (Place.eventually_one (sub_ne_zero.mpr (Ne.symm (h₁ i))))).mono
      fun _ hv => ite_eq_left hv

/-- Joint radical bound on the product of marked lines. -/
@[expose] def JointRadicalBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (η : ℝ), 0 < η →
  ∃ P : MvPolynomial ι ℚ, P ≠ 0 ∧
  ∀ u : ℝ, 0 < u → ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (z : ι → K),
    MvPolynomial.aeval z P ≠ 0 → (∀ i, z i ≠ 0) → (∀ i, z i ≠ 1) →
    (1 - η) * (∑ i, height (z i)) ≤ Gauge.mean (jointRad z) + C * cost u K

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms
