module

public import TruthMines.Results.MatchedSpinEnds.AngularQuadratic
import Mathlib.Tactic.LinearCombination

/-! One coefficient per chiral choice, independent of the spinor at infinity. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds


variable {m n : ℕ} {A : Law m n} {g : Action m n} {p : Angular n}
  {a w z : ℝ}

lemma Natural.project (h : Natural A g) {j k : ℂ}
    (ht : RayTest A p k j w) : ∃ d, (w:ℂ)/2 + response A p (d,k,j) = 0 := by
  obtain ⟨d,r,y₁,y₂,R,hr,he,h₁,h₂,hR,h₀,hf⟩ := ht
  refine ⟨d,?_⟩
  have hh := h.obstruction hr h₁ h₂ hR hf
  rw [he, h₀] at hh
  exact hh

lemma Natural.matching (h : Natural A g) (hp : Intertwines p g)
    (ht : Compatible A p a w) : 3*(w:ℂ)/2 + response A p (0,0,a) = 0 := by
  obtain ⟨k,ht,hu,hv⟩ := ht
  obtain ⟨d₀,h₀⟩ := h.project ht
  obtain ⟨d₁,h₁⟩ := h.project hu
  obtain ⟨d₂,h₂⟩ := h.project hv
  have hh := h.second_difference hp d₀ d₁ d₂ k a
  push_cast at h₀ h₁ h₂
  linear_combination h₁ / 2 + h₂ / 2 - h₀ - hh / 2

lemma Natural.unique (h : Natural A g) (hp : Intertwines p g)
    (ht : Compatible A p a w) (hu : Compatible A p a z) : w = z := by
  apply Complex.ofReal_injective
  linear_combination 2/3 * h.matching hp ht - 2/3 * h.matching hp hu

end TruthMines.Results.MatchedSpinEnds
