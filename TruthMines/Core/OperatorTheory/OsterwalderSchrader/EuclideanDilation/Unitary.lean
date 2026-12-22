module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicGram

/-!
# Unitary identification from two total families

Use the existing cyclic Gram theorem. The second span here is dense
as well, so the identification is onto the whole Hilbert space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] {ι : Type*}

def Total (v : ι → A) : Prop :=
  (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤

theorem Total.dense {v : ι → A} (h : Total v) :
    DenseRange (Finsupp.linearCombination ℂ v) := by
  unfold DenseRange
  rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h

theorem Total.ext {v : ι → A} (hv : Total v)
    (L M : A ≃ₗᵢ[ℂ] B) (h : ∀ i, L (v i) = M (v i)) : L = M := by
  have he := hv.dense.equalizer L.continuous M.continuous (by
    funext w
    simp only [Function.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul, h])
  exact DFunLike.ext' he

variable [CompleteSpace A] [CompleteSpace B]

theorem Total.unitary {v : ι → A} {w : ι → B} (hv : Total v) (hw : Total w)
    (hg : ∀ i j, inner ℂ (w i) (w j) = inner ℂ (v i) (v j)) :
    ∃ W : A ≃ₗᵢ[ℂ] B, ∀ i, W (v i) = w i := by
  obtain ⟨U, hU⟩ := CyclicSpectrum.exists_gram_equivalence v w hv.dense hg
  exact ⟨U.trans (LinearIsometryEquiv.ofTop B _ hw), hU⟩


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
