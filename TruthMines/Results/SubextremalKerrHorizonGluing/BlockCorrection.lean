module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricCorrection
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A two-channel correction principle from the diagonal responses
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open ContinuousLinearMap Metric

variable {X E F Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : E ≃L[ℝ] Y) (B : F ≃L[ℝ] Z)

def lowerBlock (D : X × E × F →L[ℝ] Y × Z) : E →L[ℝ] Z :=
  (snd ℝ Y Z).comp (D.comp ((inr ℝ X (E × F)).comp (inl ℝ E F)))

lemma blocks {D : X × E × F →L[ℝ] Y × Z}
    (hA : ∀ u, (D (0,u,0)).1 = A u) (hB : ∀ v, D (0,0,v) = (0,B v)) (q : E × F) :
    D (0,q) = blockLowerTriangularEquiv A B (lowerBlock D) q := by
  have he : ((0:X),q) = (0,q.1,0) + (0,0,q.2) := by simp
  rw [he,map_add,hB,blockLowerTriangularEquiv_apply]
  exact Prod.ext ((add_zero _).trans (hA q.1)) rfl

variable [CompleteSpace E] [CompleteSpace F]

/-- No estimate is required for the response of the second equation
to the first pulse. This block is extracted from the actual differential. -/
theorem solve {R : X × E × F → Y × Z} (hr : ContDiffAt ℝ 1 R 0) (h₀ : R 0 = 0)
    (hA : ∀ u, (fderiv ℝ R 0 (0,u,0)).1 = A u)
    (hB : ∀ v, fderiv ℝ R 0 (0,0,v) = (0,B v))
    {S : Set (X × E × F)} (hS : S ∈ 𝓝 0) :
    ∀ᶠ p in 𝓝 (0 : X), ∃ q : E × F, (p,q) ∈ S ∧ R (p,q) = 0 := by
  have he := blocks A B hA hB
  obtain ⟨r,_,h⟩ := correct _ (hr.hasStrictFDerivAt one_ne_zero) h₀ he hS
  filter_upwards [h] with p hp
  obtain ⟨q,_,hs,hz,_⟩ := hp
  exact ⟨q,hs,hz⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
