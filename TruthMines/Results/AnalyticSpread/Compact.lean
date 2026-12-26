module

public import TruthMines.Results.AnalyticSpread.Face

/-!
# Compact faces containing minimal points

Every point of the face through a coordinatewise minimal point is
itself minimal. Hence the face lies in the convex hull of generators.
Extremality then identifies it as the hull of the generators it contains.
-/

@[expose] public section

namespace TruthMines.Results.AnalyticSpread

variable {W : Type} {G : Finset (W → ℕ)} {P F : Set (W → ℝ)}

theorem from_generators (hP : Convex ℝ P) (hG : hull G ⊆ P)
    (hF : IsExtreme ℝ P F) (h : F ⊆ hull G) :
    F ⊆ convexHull ℝ ((point '' (G : Set (W → ℕ))) ∩ F) := by
  let S := (point '' (G : Set (W → ℕ))) ∩ F
  let K := {v ∈ P | v ∈ F → v ∈ convexHull ℝ S}
  have hk : Convex ℝ K := by
    rw [convex_iff_openSegment_subset]
    rintro x ⟨hx, h₁⟩ y ⟨hy, h₂⟩ z hz
    refine ⟨hP.openSegment_subset hx hy hz, fun hf => ?_⟩
    exact (convex_convexHull ℝ S).openSegment_subset
      (h₁ (hF.left_mem_of_mem_openSegment hx hy hf hz))
      (h₂ (hF.right_mem_of_mem_openSegment hx hy hf hz)) hz
  have hc : hull G ⊆ K :=
    convexHull_min (fun _ hx => ⟨hG (subset_convexHull ℝ _ hx),
      fun hf => subset_convexHull ℝ _ ⟨hx, hf⟩⟩) hk
  exact fun _ hx => (hc (h hx)).2 hx

theorem minimal_face {u : W → ℝ} (hu : u ∈ hull G)
    (hm : ∀ v ∈ hull G, v ≤ u → v = u) :
    ∃ H : Finset (W → ℕ), u ∈ hull H ∧ CompactFace (newton G) (hull H) := by
  classical
  let P := newton G
  let F := through P u
  have hp := newton_convex G
  have hpu := hull_newton G hu
  have he := extreme_through hp u
  have hf := convex_through hp hpu
  have hm' : ∀ v ∈ P, v ≤ u → v = u := by
    rintro v ⟨w, hw, hv⟩ h
    exact le_antisymm h ((hm _ hw (hv.trans h)) ▸ hv : u ≤ v)
  have hc : F ⊆ hull G := by
    intro x hx
    obtain ⟨v, hv, hl⟩ := he.subset hx
    exact minimal_through hp hm' hx (hull_newton G hv) hl ▸ hv
  let H := G.filter (fun x => point x ∈ F)
  have eq : point '' (H : Set (W → ℕ)) = (point '' (G : Set (W → ℕ))) ∩ F := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy,hf'⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨_, hy, rfl⟩, hf'⟩
    rintro ⟨⟨y, hy, rfl⟩, hf'⟩
    exact ⟨_, Finset.mem_filter.mpr ⟨hy, hf'⟩, rfl⟩
  have hh : hull H = F := by
    unfold hull
    rw [eq]
    exact (convexHull_min Set.inter_subset_right hf).antisymm
      (from_generators hp (hull_newton G) he hc)
  have h₀ : u ∈ hull H := hh.symm ▸ mem_through hpu
  refine ⟨H, h₀, ⟨⟨_, h₀⟩, hull_convex H, ?_, hull_compact H⟩⟩
  rw [hh]
  exact he

end TruthMines.Results.AnalyticSpread
