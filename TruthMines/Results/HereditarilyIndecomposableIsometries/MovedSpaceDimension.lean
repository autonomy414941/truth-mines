module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.Averaging
public import TruthMines.Results.HereditarilyIndecomposableIsometries.InducedActions
public import TruthMines.Results.HereditarilyIndecomposableIsometries.MovedSpace

/-!
# The dimension of the moved space

Let `𝒢` be a group of finite-rank isometries. If the span of the vectors `g y - y` with `g ∈ 𝒢` has
dimension at least `N`, then `g - 1` has rank at least `N / 2` for some `g ∈ 𝒢`. In particular this
span is finite-dimensional if the ranks of the operators `g - 1` are bounded.

For a finitely generated group the span is finite-dimensional and contains no nonzero fixed vector,
so that the bound follows by averaging. In general, finitely many vectors of the span are already
moved by a finitely generated subgroup.
-/

@[expose] public section

open Module Set
open TruthMines.Core.Analysis.FiniteDimensionalIsometry

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- On a finite-dimensional invariant subspace `U` without nonzero fixed vectors, some element `g`
of the group satisfies `dim U ≤ 2 * rank (g - 1)`. -/
theorem exists_finrank_le_two_mul (𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)) (U : Submodule 𝕜 X)
    [FiniteDimensional 𝕜 U] (hU : ∀ g ∈ 𝒢, ∀ u ∈ U, g u ∈ U)
    (hfix : ∀ u ∈ U, (∀ g ∈ 𝒢, g u = u) → u = 0) :
    ∃ g ∈ 𝒢, finrank 𝕜 U ≤
      2 * finrank 𝕜 (U.map ((g.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id)) := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := isScalarTower_restrictScalars 𝕜 X
  have hUR : FiniteDimensional ℝ U := Module.Finite.trans (R := ℝ) 𝕜 U
  obtain ⟨_, ⟨h, ⟨g, hg, hh⟩, rfl⟩, h1⟩ := exists_finrank_le_two_mul_finrank_range (M := U)
    (realIsometry '' (restrictGroup 𝒢 U : Set (U ≃ₗᵢ[𝕜] U))) ⟨_, 1, Subgroup.one_mem _, rfl⟩ (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b, Subgroup.mul_mem _ ha hb, map_mul _ _ _⟩) (by
      intro u hu
      refine Subtype.ext (hfix u u.2 fun g hg => ?_)
      obtain ⟨h, hh, hhg⟩ := exists_mem_restrictGroup hU hg
      rw [← hhg]
      exact congrArg Subtype.val (hu _ ⟨h, hh, rfl⟩))
  refine ⟨g, hg, ?_⟩
  let D : U →ₗ[𝕜] U := (h.toLinearEquiv : U →ₗ[𝕜] U) - LinearMap.id
  have h2 : (((realIsometry h).toLinearEquiv : U →ₗ[ℝ] U) - LinearMap.id).range =
      D.range.restrictScalars ℝ := rfl
  have h3 : finrank ℝ 𝕜 * finrank 𝕜 D.range = finrank ℝ (D.range.restrictScalars ℝ) :=
    finrank_mul_finrank ℝ 𝕜 D.range
  have h4 : finrank ℝ 𝕜 * finrank 𝕜 U = finrank ℝ U := finrank_mul_finrank ℝ 𝕜 U
  have h5 : D.range.map U.subtype = U.map ((g.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id) := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨u, u.2, ?_⟩
      change g u - u = (h u : X) - u
      rw [hh]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨_, ⟨⟨u, hu⟩, rfl⟩, ?_⟩
      change (h ⟨u, hu⟩ : X) - u = g u - u
      rw [hh]
  rw [h2, ← h3, ← h4, ← Submodule.finrank_map_subtype_eq U D.range, h5, mul_left_comm] at h1
  exact Nat.le_of_mul_le_mul_left h1 finrank_pos

theorem movedSpace_mono {𝒢 ℋ : Subgroup (X ≃ₗᵢ[𝕜] X)} (h : 𝒢 ≤ ℋ) :
    movedSpace 𝒢 ≤ movedSpace ℋ :=
  Submodule.span_mono fun _ ⟨g, hg, hy⟩ => ⟨g, h hg, hy⟩

/-- Every vector of the moved space of `𝒢` lies in the moved space of a finitely generated
subgroup. -/
theorem exists_finset_mem_movedSpace_closure {𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)} {x : X}
    (hx : x ∈ movedSpace 𝒢) : ∃ t : Finset (X ≃ₗᵢ[𝕜] X), (t : Set (X ≃ₗᵢ[𝕜] X)) ⊆ 𝒢 ∧
      x ∈ movedSpace (Subgroup.closure (t : Set (X ≃ₗᵢ[𝕜] X))) := by
  classical
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, hg, y, rfl⟩ := hz
    refine ⟨{g}, by simpa using hg, sub_mem_movedSpace (Subgroup.subset_closure ?_) y⟩
    simp
  | zero => exact ⟨∅, by simp, Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨t, ht, ha⟩ := ha
    obtain ⟨u, hu, hb⟩ := hb
    refine ⟨t ∪ u, by simpa using ⟨ht, hu⟩, Submodule.add_mem _
      (movedSpace_mono (Subgroup.closure_mono ?_) ha)
      (movedSpace_mono (Subgroup.closure_mono ?_) hb)⟩ <;> simp
  | smul c a _ ha =>
    obtain ⟨t, ht, ha⟩ := ha
    exact ⟨t, ht, Submodule.smul_mem _ c ha⟩

/-- **The dimension of the moved space.** If the moved space of a group of finite-rank isometries
has dimension at least `N`, then `N ≤ 2 * rank (g - 1)` for some element `g` of the group. -/
theorem exists_le_two_mul_finrank_range (𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X))
    (hfin : ∀ g ∈ 𝒢, ∃ M : Submodule 𝕜 X, FiniteDimensional 𝕜 M ∧ ∀ y, g y - y ∈ M) {N : ℕ}
    (hN : (N : Cardinal) ≤ Module.rank 𝕜 (movedSpace 𝒢)) :
    ∃ g ∈ 𝒢, N ≤ 2 * finrank 𝕜 ((g.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id).range := by
  classical
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hN
  choose t ht hvt using fun i => exists_finset_mem_movedSpace_closure (v i).2
  let T : Finset (X ≃ₗᵢ[𝕜] X) := Finset.univ.biUnion t
  let ℋ : Subgroup (X ≃ₗᵢ[𝕜] X) := Subgroup.closure (T : Set (X ≃ₗᵢ[𝕜] X))
  have hT : (T : Set (X ≃ₗᵢ[𝕜] X)) ⊆ 𝒢 := by simpa [T] using ht
  have hℋ : ℋ ≤ 𝒢 := (Subgroup.closure_le _).mpr hT
  obtain ⟨L, hLfin, hL⟩ := exists_finiteDimensional_moving T fun g hg => hfin g (hT hg)
  have hUL : movedSpace ℋ ≤ L := Submodule.span_le.mpr (by
    rintro _ ⟨g, hg, y, rfl⟩
    exact ((Subgroup.closure_le (movingSubgroup L)).mpr hL hg) y)
  have hUfin : FiniteDimensional 𝕜 (movedSpace ℋ) := Submodule.finiteDimensional_of_le hUL
  have hvU : ∀ i, (v i : X) ∈ movedSpace ℋ := fun i =>
    movedSpace_mono (Subgroup.closure_mono (by
      exact_mod_cast Finset.subset_biUnion_of_mem t (Finset.mem_univ i))) (hvt i)
  obtain ⟨g, hg, h⟩ := exists_finrank_le_two_mul ℋ (movedSpace ℋ)
    (fun g hg u hu => apply_mem_movedSpace hg hu) fun u hu hfix =>
      eq_zero_of_mem_movedSpace_of_fixed (fun g hg => hfin g (hℋ hg)) hu hfix
  have h1 : N ≤ finrank 𝕜 (movedSpace ℋ) := by
    have h2 : LinearIndependent 𝕜 fun i => (⟨v i, hvU i⟩ : movedSpace ℋ) := by
      refine LinearIndependent.of_comp (movedSpace ℋ).subtype ?_
      exact hv.map' (movedSpace 𝒢).subtype (Submodule.ker_subtype _)
    simpa using h2.fintype_card_le_finrank
  obtain ⟨M, hMfin, hM⟩ := hfin g (hℋ hg)
  have h3 : FiniteDimensional 𝕜 ((g.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id).range := by
    refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
    rintro _ ⟨y, rfl⟩
    exact hM y
  exact ⟨g, hℋ hg, h1.trans (h.trans (Nat.mul_le_mul_left 2
    (Submodule.finrank_mono LinearMap.map_le_range)))⟩

end TruthMines.Results.HereditarilyIndecomposableIsometries
