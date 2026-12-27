/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.WavePairing
public import TruthMines.Results.TripleProductBasic.GramExtension

/-!
# A unitary representation on the closed spherical part
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

variable {v} {χ : Scale v}

public lemma complete_part (χ : Scale v) : CompleteSpace (sphericalPart χ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

@[expose] public def label (χ : Scale v) (a : Labels χ) : sphericalPart χ :=
  ⟨family χ a,(Submodule.le_topologicalClosure _)
    (Submodule.subset_span (Set.mem_range_self a))⟩

public lemma label_total (χ : Scale v) : Total (label χ) := by
  intro x
  apply closure_subtype.mpr
  change x.val ∈ closure ((sphericalPart χ).subtype ''
    (Submodule.span ℂ (Set.range (label χ)) : Set (sphericalPart χ)))
  rw [← Submodule.map_coe,Submodule.map_span,← Set.range_comp]
  exact x.property

@[expose] public def acted (χ : Scale v) (g : Gamma v) (a : Labels χ) :=
  label χ (a.1,g * a.2)

public lemma acted_total (χ : Scale v) (g : Gamma v) : Total (acted χ g) := by
  apply (label_total χ).congr_range
  rintro _ ⟨⟨f,k⟩,rfl⟩
  exact ⟨(f,g⁻¹*k),by simp only [acted,mul_inv_cancel_left]⟩

public lemma acted_unitary (χ : Scale v) (g : Gamma v) :
    ∃ U : Operators χ, ∀ a, U (label χ a) = acted χ g a := by
  let : CompleteSpace (sphericalPart χ) := complete_part χ
  apply (label_total χ).unitary (acted_total χ g)
  intro a b
  exact a.1.property.inner_act b.1.property a.2 b.2 g

public lemma action_exists (χ : Scale v) :
    ∃ R : Gamma v →* Operators χ, rightAction χ R := by
  choose U hU using acted_unitary χ
  have h₁ : U 1 = 1 := by
    apply (label_total χ).ext
    intro a
    rw [hU,acted,one_mul]
    rfl
  have hm : ∀ g h, U (g*h) = U g * U h := by
    intro g h
    apply (label_total χ).ext
    intro a
    change U (g*h) (label χ a) = U g (U h (label χ a))
    simp only [hU,acted,mul_assoc]
  refine ⟨⟨⟨U,h₁⟩,hm⟩,?_⟩
  intro f hf g x hx h
  have he : x = label χ (⟨f,hf⟩,g) := Subtype.ext hx
  rw [he]
  exact congrArg Subtype.val (hU h (⟨f,hf⟩,g))

end Fourier

end TruthMines.Results.TripleProductBasic
