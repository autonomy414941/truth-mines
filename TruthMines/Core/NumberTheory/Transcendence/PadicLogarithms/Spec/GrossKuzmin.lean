-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Def
public import TruthMines.Core.NumberTheory.Arith.Place.Padic

/-! Gross–Kuz'min specification. -/

@[expose] public section

noncomputable section
namespace TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms

open NumberField Arith

/-- The vector of local norm logarithms at all places over p. -/
def normLog {F : Type*} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (u : F) (v : PPlace F p) : ℚ_[p] :=
  Padic.log (Algebra.norm ℚ_[p] (algebraMap F v.place.Completion u))

/-- `thm:reg`(ii), Gross–Kuz'min in its p-unit formulation.

The vectors of norm logarithms for p-units span the sum-zero hyperplane. -/
def GrossKuzmin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (x : PPlace F p → ℚ_[p]),
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => normLog p (u.val : F))) ↔
    ∑ v, x v = 0

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

lemma NormLog.alg (σ : F →+* ℂ_[p]) (x : F) : IsAlgebraic ℚ (σ x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map σ.toRatAlgHom).isAlgebraic

end TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms
