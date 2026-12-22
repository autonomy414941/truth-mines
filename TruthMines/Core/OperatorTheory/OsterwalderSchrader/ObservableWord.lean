module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicGram
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Vacuum Gram reconstruction for bounded adjoint-stable operator letters

Only the closed space the letters actually observe is used. No cyclicity of
the vacuum in the ambient Hilbert space is required. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableReconstruction

open Set

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The finite ordered operator product, applied to the given vector. -/
def word (D : I → H →L[ℂ] H) (Ω : H) (w : List I) : H := ((w.map D).prod) Ω

theorem word_cons (D : I → H →L[ℂ] H) (Ω : H) (a : I) (w : List I) :
    word D Ω (a::w) = D a (word D Ω w) := by simp [word]

/-- This closed space, rather than the whole ambient Hilbert space, is
observable by vacuum moments of the displayed letters. -/
def sector (D : I → H →L[ℂ] H) (Ω : H) : Submodule ℂ H :=
  (Submodule.span ℂ (range (word D Ω))).topologicalClosure

instance sectorComplete [CompleteSpace H] (D : I → H →L[ℂ] H) (Ω : H) :
    CompleteSpace (sector D Ω) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def vector (D : I → H →L[ℂ] H) (Ω : H) (w : List I) : sector D Ω :=
  ⟨word D Ω w,Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w,rfl⟩)⟩

/-- The finite sums of word vectors are dense in the actual sector. -/
theorem vector_dense (D : I → H →L[ℂ] H) (Ω : H) :
    DenseRange (Finsupp.linearCombination ℂ (vector D Ω)) := by
  let S := sector D Ω
  let L := Finsupp.linearCombination ℂ (vector D Ω)
  let M := Finsupp.linearCombination ℂ (word D Ω)
  have he (p : List I →₀ ℂ) : (L p : H) = M p := by
    exact Finsupp.apply_linearCombination ℂ S.subtype (vector D Ω) p
  intro x
  change x ∈ closure (range L)
  rw [closure_subtype]
  change (x : H) ∈ closure (Subtype.val '' range L)
  have him : Subtype.val '' range L = range M := by
    ext y
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,(he p).symm⟩
    · rintro ⟨p,rfl⟩
      exact ⟨L p,⟨p,rfl⟩,he p⟩
  rw [him,← LinearMap.coe_range,Finsupp.range_linearCombination]
  exact x.property

private theorem prod_append (D : I → H →L[ℂ] H) (u v : List I) :
    ((u++v).map D).prod = (u.map D).prod *(v.map D).prod := by simp

/-- The adjoint of a word reverses the order *before* taking the individual
adjoints; all operators can be noncommuting. -/
private theorem adjoint_word [CompleteSpace H] (σ : I → I) (D : I → H →L[ℂ] H)
    (hs : ∀ a, D (σ a) = star (D a)) (u : List I) :
    ((u.reverse.map σ).map D).prod = star (u.map D).prod := by
  induction u with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one,star_mul,ih,hs]

/-- Pairwise word Gram entries are ordinary vacuum moments of one longer word. -/
theorem word_gram [CompleteSpace H] (σ : I → I) (D : I → H →L[ℂ] H) (Ω : H)
    (hs : ∀ a, D (σ a) = star (D a)) (u v : List I) :
    inner ℂ (word D Ω u) (word D Ω v) =
      inner ℂ Ω (word D Ω ((u.reverse.map σ)++v)) := by
  rw [word,word,word,prod_append,adjoint_word σ D hs]
  change inner ℂ ((u.map D).prod Ω) ((v.map D).prod Ω) =
    inner ℂ Ω ((star (u.map D).prod) ((v.map D).prod Ω))
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableReconstruction
