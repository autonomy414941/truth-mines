-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine with CurvePeriods/Projective/Defs and adapt imports for Lean 4.35.0.
module

public import TruthMines.Core.NumberTheory.Arith.Adelic.Defs
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Marks
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Local

/-!
## Projective subspace property

We let the coefficient matrix at place v have entries in a subfield of
`closureAt v.base`, i.e., ℂ at infinity, `PadicAlgCl` at a finite place.
At a finite place this models an algebraic closure of Kᵥ, since Kᵥ is
finite over ℚ_p and embeds isometrically into `PadicAlgCl`
(`TruthMines.Core.NumberTheory.Arith.Place.Padic`). Heights are in natural log units;
the `h` in the paper equals `projHt` divided by log 2.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods

open Arith

variable {K : Type} [Field K] [NumberField K]
variable {d : Type} [Fintype d]

/-- Normalized product, `m v x i` denoting the absolute value
of the i-th linear form at v evaluated on x. -/
def normalizedProduct {S : Marks K} (m : S → (d → K) → d → ℝ) (x : d → K) : ℝ :=
  ∏ v : S, ∏ i, (m v x i / supNormAt v.val x) ^ v.val.weight

def ProductConclusion (S : Marks K) (m : S → (d → K) → d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ U : Finset (Submodule K (d → K)), (∀ W ∈ U, W ≠ ⊤) ∧
    ∀ x : d → K, x ≠ 0 →
      normalizedProduct m x < Real.exp (-(Fintype.card d + ε) * projHt x) →
      ∃ W ∈ U, x ∈ W

/-- Coefficient fields: given E at infinity and all algebraic coefficients
at finite places. -/
def coeffFieldAt (E : IntermediateField ℚ ℂ) (b : Option Nat.Primes) :
    IntermediateField ℚ (closureAt b) :=
  Option.rec (motive := fun b => IntermediateField ℚ (closureAt b))
    E (fun _ => algebraicClosure ℚ _) b

def ProjectiveAt (S : Marks K) (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ σ : ∀ v : S, K →+* closureAt v.val.base, (∀ v x, ‖σ v x‖ = v.val.abv x) →
  ∀ L : ∀ v : S, Matrix d d (closureAt v.val.base),
    (∀ v : S, LinearIndependent (closureAt v.val.base) (L v).row) →
    (∀ v i j, L v i j ∈ coeffFieldAt E v.val.base) →
    ProductConclusion S (fun v x i => ‖(L v).mulVec (fun j => σ v (x j)) i‖)

/-- The property over all number fields. -/
def GeneralProjective (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Marks K), ProjectiveAt S E

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods

end
end

/-!
# Subspace theorem for curve periods: statements

Integer version: thm:subspace.
Projective version: thm:projective.
See `CurvePeriods.Projective.Defs` for conventions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods

def PeriodComplex : IntermediateField ℚ ℂ :=
  Curves.periodField.restrictScalars ℚ

def PeriodReal : IntermediateField ℚ ℝ :=
  PeriodComplex.comap (algebraMap ℝ ℂ).toRatAlgHom

theorem mem_periodComplex {x : ℂ} : x ∈ PeriodComplex ↔ x ∈ Curves.periodField := Iff.rfl
theorem mem_periodReal {x : ℝ} : x ∈ PeriodReal ↔ (x : ℂ) ∈ Curves.periodField := Iff.rfl

/-- Subspace theorem (projective). -/
def ProjectiveTheorem : Prop :=
  GeneralProjective PeriodComplex

attribute [local instance] Arith.primes_fact

/-- Subspace theorem (integer). -/
def IntegerTheorem : Prop :=
  ∀ S : Finset Nat.Primes, IntegerProduct S PeriodComplex
    (P := fun p => PadicAlgCl p.val.val) (fun _ => algebraicClosure ℚ _)

/-- Integer specialization to ℝ at infinity and ℚ_p at p. -/
def RPInteger : Prop :=
  ∀ S : Finset Nat.Primes, IntegerProduct S PeriodReal
    (P := fun p => ℚ_[p.val.val]) (fun _ => algebraicClosure ℚ _)

def IQReal : Prop :=
  IntegerProduct ∅ PeriodReal (P := fun p => ℚ_[p.val.val]) (fun _ => ⊥)

def IQComplex : Prop :=
  IntegerProduct ∅ PeriodComplex (P := fun p => ℚ_[p.val.val]) (fun _ => ⊥)

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
