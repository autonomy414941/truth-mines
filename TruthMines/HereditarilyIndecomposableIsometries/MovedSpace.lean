module

public import TruthMines.HereditarilyIndecomposableIsometries.InvariantSubspace

/-!
# The space moved by a group of finite-rank isometries

For a group `𝒢` of isometries, `movedSpace 𝒢` is the span of the vectors `g y - y` with `g ∈ 𝒢`. If
the elements of `𝒢` are finite-rank perturbations of the identity, then this space contains no
nonzero vector fixed by `𝒢`.
-/

@[expose] public section

open Module Set TruthMines.MazurRotationFiniteRankIsometry

namespace TruthMines.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The span of the vectors `g y - y` with `g ∈ 𝒢`. -/
def movedSpace (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)) : Submodule ℂ X :=
  Submodule.span ℂ {z | ∃ g ∈ 𝒢, ∃ y, g y - y = z}

theorem sub_mem_movedSpace {𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)} {g : X ≃ₗᵢ[ℂ] X} (hg : g ∈ 𝒢) (y : X) :
    g y - y ∈ movedSpace 𝒢 := Submodule.subset_span ⟨g, hg, y, rfl⟩

theorem apply_mem_movedSpace {𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)} {g : X ≃ₗᵢ[ℂ] X} (hg : g ∈ 𝒢) {x : X}
    (hx : x ∈ movedSpace 𝒢) : g x ∈ movedSpace 𝒢 := by
  have h := (movedSpace 𝒢).add_mem (sub_mem_movedSpace hg x) hx
  rwa [sub_add_cancel] at h

/-- The space moved by a group of finite-rank isometries contains no nonzero fixed vector. -/
theorem eq_zero_of_mem_movedSpace_of_fixed {𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)}
    (hfin : ∀ g ∈ 𝒢, IsFinitary g) {x : X} (hx : x ∈ movedSpace 𝒢) (hfix : ∀ g ∈ 𝒢, g x = x) :
    x = 0 := by
  classical
  obtain ⟨t, ht, hxt⟩ := Submodule.mem_span_finite_of_mem_span hx
  have h1 : ∀ z : X, ∃ g : X ≃ₗᵢ[ℂ] X, z ∈ t → g ∈ 𝒢 ∧ ∃ y, g y - y = z := by
    intro z
    by_cases hz : z ∈ t
    · obtain ⟨g, hg, hy⟩ := ht hz
      exact ⟨g, fun _ => ⟨hg, hy⟩⟩
    · exact ⟨1, fun h => absurd h hz⟩
  choose g hg using h1
  obtain ⟨L, hLfin, hL⟩ := exists_finiteDimensional_moving (t.image g) (by
    intro h hh
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hh
    exact hfin _ (hg z hz).1)
  have hgL : ∀ z ∈ t, g z ∈ movingSubgroup L := fun z hz => hL _ (Finset.mem_image_of_mem g hz)
  let LR : Submodule ℝ X := L.restrictScalars ℝ
  have : FiniteDimensional ℝ LR := Module.Finite.trans (R := ℝ) ℂ L
  obtain ⟨φ, w, hφ, hw⟩ := exists_model_action LR
  have hxL : x ∈ L := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (t : Set X) ≤ L) hxt
    intro z hz
    obtain ⟨-, y, hy⟩ := hg z hz
    rw [← hy]
    exact hgL z hz y
  have key : ∀ z ∈ Submodule.span ℂ (t : Set X), ∀ c : ℂ, ∃ h : c • z ∈ LR,
      inner ℝ (φ ⟨c • z, h⟩) (φ ⟨x, hxL⟩) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro c
      obtain ⟨hgz, y, hy⟩ := hg z hz
      obtain ⟨P, hP⟩ := exists_isMovingProjection (g z) L (hgL z hz)
      have hPL : ∀ a, P a ∈ L := by
        intro a
        obtain ⟨b, hb⟩ := hP.mem_range a
        rw [hb]
        exact hgL z hz b
      have h2 : c • z = g z (P (c • y)) - P (c • y) := by
        rw [hP.sub_apply, map_smul, ← smul_sub, hy]
      have h3 : g z (P (c • y)) ∈ L := by
        have h4 := L.add_mem (hgL z hz (P (c • y))) (hPL (c • y))
        rwa [sub_add_cancel] at h4
      have h4 : c • z ∈ LR := by
        rw [h2]
        exact L.sub_mem h3 (hPL _)
      refine ⟨h4, ?_⟩
      have hreal : realIsometry (g z) ∈ movingSubgroup LR := hgL z hz
      have h5 : φ ⟨c • z, h4⟩ = w (realIsometry (g z)) (φ ⟨P (c • y), hPL _⟩) -
          φ ⟨P (c • y), hPL _⟩ := by
        rw [hw _ hreal ⟨P (c • y), hPL _⟩ h3, ← map_sub]
        congr 1
        exact Subtype.ext h2
      rw [h5]
      refine inner_sub_eq_zero_of_fixed _ _ ?_
      have h6 : g z x = x := hfix _ hgz
      rw [hw _ hreal ⟨x, hxL⟩ (by change g z x ∈ L; rwa [h6])]
      congr 1
      exact Subtype.ext h6
    | zero =>
      intro c
      have h2 : c • (0 : X) ∈ LR := by rw [smul_zero]; exact LR.zero_mem
      refine ⟨h2, ?_⟩
      have h3 : (⟨c • (0 : X), h2⟩ : LR) = 0 := Subtype.ext (smul_zero c)
      rw [h3, map_zero, inner_zero_left]
    | add a b _ _ ha hb =>
      intro c
      obtain ⟨h2, h3⟩ := ha c
      obtain ⟨h4, h5⟩ := hb c
      have h6 : c • (a + b) ∈ LR := by rw [smul_add]; exact LR.add_mem h2 h4
      refine ⟨h6, ?_⟩
      have h7 : (⟨c • (a + b), h6⟩ : LR) = ⟨c • a, h2⟩ + ⟨c • b, h4⟩ := Subtype.ext (smul_add c a b)
      rw [h7, map_add, inner_add_left, h3, h5, add_zero]
    | smul a b _ hb =>
      intro c
      obtain ⟨h2, h3⟩ := hb (c * a)
      have h4 : c • a • b = (c * a) • b := (mul_smul c a b).symm
      have h5 : c • a • b ∈ LR := by rw [h4]; exact h2
      refine ⟨h5, ?_⟩
      have h6 : (⟨c • a • b, h5⟩ : LR) = ⟨(c * a) • b, h2⟩ := Subtype.ext h4
      rw [h6, h3]
  obtain ⟨h2, h3⟩ := key x hxt 1
  have h4 : (⟨(1 : ℂ) • x, h2⟩ : LR) = ⟨x, hxL⟩ := Subtype.ext (one_smul ℂ x)
  rw [h4, inner_self_eq_zero] at h3
  exact congrArg Subtype.val (φ.map_eq_zero_iff.mp h3)

end TruthMines.HereditarilyIndecomposableIsometries
