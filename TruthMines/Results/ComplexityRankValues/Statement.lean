module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Statements for Every Natural Number Being a Complexity Rank
-/

@[expose] public section

namespace TruthMines.Results.ComplexityRankValues

universe u

/-- A class of unital C⋆-algebras. -/
abbrev AlgClass := ∀ (A : Type u) [CStarAlgebra A], Prop

/-- `A` is locally finite-dimensional: every finite subset of `A` is, up to `ε`, contained in a
finite-dimensional C⋆-subalgebra. -/
def LocallyFD : AlgClass.{u} := fun A _ =>
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ F : NonUnitalStarSubalgebra ℂ A, FiniteDimensional ℂ F ∧ ∀ x ∈ X, ∃ y ∈ F, ‖x - y‖ < ε

/-- `A` decomposes over the class `𝒞`. -/
def DecomposesOver (𝒞 : AlgClass.{u}) : AlgClass.{u} := fun A _ =>
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (C D E : Type u) (_ : CStarAlgebra C) (_ : CStarAlgebra D) (_ : CStarAlgebra E)
      (i : C →⋆ₙₐ[ℂ] A) (j : D →⋆ₙₐ[ℂ] A) (k : E →⋆ₙₐ[ℂ] A) (h : A),
      (𝒞 C ∧ 𝒞 D ∧ 𝒞 E) ∧
      (Function.Injective i ∧ Function.Injective j ∧ Function.Injective k) ∧
      (∃ b : A, h = star b * b) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ < ε ∧ (∃ c, ‖h * x - i c‖ < ε) ∧
        (∃ d, ‖(1 - h) * x - j d‖ < ε) ∧ ∃ e, ‖h * (1 - h) * x - k e‖ < ε) ∧
      (∀ e, ‖e‖ ≤ 1 →
        (∃ c, ‖c‖ ≤ 1 ∧ ‖k e - i c‖ < ε) ∧ ∃ d, ‖d‖ ≤ 1 ∧ ‖k e - j d‖ < ε) ∧
      ∀ e, ‖e‖ ≤ 1 → ∃ e', ‖h * k e - k e'‖ < ε

/-- The class `𝒟_α` of unital C⋆-algebras of complexity rank at most `α`: for `α = 0` the locally
finite-dimensional ones, for `α > 0` those that decompose over `⋃_{β < α} 𝒟_β`. -/
def ComplexityRankLE (α : Ordinal.{0}) (A : Type u) [CStarAlgebra A] : Prop :=
  if α = 0 then LocallyFD A
  else DecomposesOver (fun B _ => ∃ β, ∃ _ : β < α, ComplexityRankLE β B) A
termination_by α

/-- `A` has complexity rank `α`: this is the least ordinal with `A ∈ 𝒟_α`. -/
def HasComplexityRank (A : Type u) [CStarAlgebra A] (α : Ordinal.{0}) : Prop :=
  ComplexityRankLE α A ∧ ∀ β < α, ¬ ComplexityRankLE β A

/-- **Every natural number is the complexity rank of a unital C⋆-algebra.** -/
def Claim.exists_hasComplexityRank : Prop :=
  ∀ n : ℕ, ∃ (A : Type) (_ : CStarAlgebra A), HasComplexityRank A n

end TruthMines.Results.ComplexityRankValues
