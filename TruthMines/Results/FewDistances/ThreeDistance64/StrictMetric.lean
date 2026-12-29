module

public import TruthMines.Results.FewDistances.ThreeDistance64.RatioReduction
public import TruthMines.Results.FewDistances.ThreeDistance64.Normalization
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Reduction of the arbitrary three-dimensional norm to the strict case -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

universe u

/-- Only the strict ultrametric case is required to prove the unrestricted
three-distance statement. The other ratios have already been checked by packing. -/
theorem threeDistance64_of_strict_normalized
    (h : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (S : Finset V) (b c : ℝ), Module.finrank ℝ V = 3 → 2 < b → 2 * b < c →
      (∀ x ∈ S, ∀ y ∈ S, InPalette b c ‖x-y‖) → S.card ≤ 64) :
    ThreeDistance64Statement.{u} := by
  classical
  apply threeDistance64_of_normalized
  intro V _ _ _ S b c hdim hb hc hp
  let e : (Fin 3 → ℝ) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq ((Module.finrank_fin_fun ℝ).trans hdim.symm)
  let T := S.image e.symm
  have hpal : ∀ x ∈ T, ∀ y ∈ T, InPalette b c (pulledDist e x y) := by
    intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
    simpa only [pulledDist, map_sub, ContinuousLinearEquiv.apply_symm_apply] using hp x' hx' y' hy'
  rcases normalized_le64_or_strict e T hb hc hpal with hT | ⟨hb',hc'⟩
  · simpa only [T, Finset.card_image_of_injective S e.symm.injective] using hT
  · exact h V S b c hdim hb' hc' hp

end TruthMines.FewDistances.ThreeDistance64
