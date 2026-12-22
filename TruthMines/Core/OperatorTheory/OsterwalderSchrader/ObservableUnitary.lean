module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableWord
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! # The unitary required by the vacuum words, on exactly their closed sectors -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableReconstruction

open Set
variable {I H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem letter_maps (D : I → H →L[ℂ] H) (Ω : H) (a : I) :
    ∀ x ∈ sector D Ω, D a x ∈ sector D Ω := by
  let S := sector D Ω
  let P := S.comap (D a).toLinearMap
  have hc : IsClosed (P : Set H) :=
    (show IsClosed (S : Set H) from Submodule.isClosed_topologicalClosure _).preimage (D a).continuous
  have hs : Submodule.span ℂ (range (word D Ω)) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    change D a (word D Ω w) ∈ S
    rw [← word_cons]
    exact (vector D Ω (a::w)).property
  exact fun _ hx => ((Submodule.span ℂ (range (word D Ω))).topologicalClosure_minimal hs hc) hx

/-- Restriction of the original letter to its invariant observable sector. -/
def letter (D : I → H →L[ℂ] H) (Ω : H) (a : I) :
    sector D Ω →L[ℂ] sector D Ω := (D a).restrict (letter_maps D Ω a)

theorem letter_vector (D : I → H →L[ℂ] H) (Ω : H) (a : I) (w : List I) :
    letter D Ω a (vector D Ω w) = vector D Ω (a::w) :=
  Subtype.ext (word_cons D Ω a w).symm

/-- Equality on all word vectors is equality on the generated sector. -/
theorem ext_on_words (D : I → H →L[ℂ] H) (Ω : H) (L M : sector D Ω →L[ℂ] K)
    (h : ∀ w, L (vector D Ω w) = M (vector D Ω w)) : L = M := by
  ext x
  refine (vector_dense D Ω).induction_on (p:=fun v => L v = M v) x (isClosed_eq L.continuous M.continuous) ?_
  intro p
  change L.toLinearMap (Finsupp.linearCombination ℂ (vector D Ω) p) =
    M.toLinearMap (Finsupp.linearCombination ℂ (vector D Ω) p)
  rw [Finsupp.apply_linearCombination,Finsupp.apply_linearCombination]
  exact congrArg (fun v => Finsupp.linearCombination ℂ v p) (funext h)

variable [CompleteSpace H] [CompleteSpace K]

/-- If the vacuum moments agree for every word in adjoint-stable letters, there
is exactly one vacuum-preserving unitary intertwining their restrictions.
No unobservable direct summand is silently included in the conclusion. -/
theorem unitary_of_word_moments (σ : I → I) (D : I → H →L[ℂ] H) (Ω : H)
    (E : I → K →L[ℂ] K) (Ξ : K) (hD : ∀ a, D (σ a) = star (D a))
    (hE : ∀ a, E (σ a) = star (E a))
    (hm : ∀ w, inner ℂ Ω (word D Ω w) = inner ℂ Ξ (word E Ξ w)) :
    ∃! U : sector D Ω ≃ₗᵢ[ℂ] sector E Ξ,
      U (vector D Ω []) = vector E Ξ [] ∧
        ∀ a x, U (letter D Ω a x) = letter E Ξ a (U x) := by
  have hg (u v : List I) : inner ℂ (word E Ξ u) (word E Ξ v) =
      inner ℂ (vector D Ω u) (vector D Ω v) :=
    (word_gram σ E Ξ hE u v).trans ((hm _).symm.trans (word_gram σ D Ω hD u v).symm)
  obtain ⟨U,hU⟩ := CyclicSpectrum.exists_gram_equivalence (vector D Ω) (word E Ξ)
    (vector_dense D Ω) hg
  have hw (w : List I) : U (vector D Ω w) = vector E Ξ w := Subtype.ext (hU w)
  let C := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hl (a : I) : C.comp (letter D Ω a) = (letter E Ξ a).comp C := by
    apply ext_on_words
    intro w
    change U (letter D Ω a (vector D Ω w)) = letter E Ξ a (U (vector D Ω w))
    rw [letter_vector,hw,hw,letter_vector]
  refine ⟨U,⟨hw [],fun a x => DFunLike.congr_fun (hl a) x⟩,?_⟩
  intro V hv
  have hV (w : List I) : V (vector D Ω w) = vector E Ξ w := by
    induction w with
    | nil => exact hv.1
    | cons a w ih => rw [← letter_vector,hv.2,ih,letter_vector]
  have eq := ext_on_words D Ω V.toContinuousLinearEquiv.toContinuousLinearMap C
    (fun w => (hV w).trans (hw w).symm)
  exact LinearIsometryEquiv.ext (fun x => DFunLike.congr_fun eq x)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableReconstruction
