module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import TruthMines.Results.HereditarilyIndecomposableIsometries.MovedSpace

/-!
# The rank of `g - 1` for a finite-rank isometry

For isometries `g` and `h` that are finite-rank perturbations of the identity, the rank of `g - 1`
is subadditive. If the ranges of `g - 1` and `h - 1` meet only in `0` and `h ≠ 1`, then the rank of
`h * g - 1` is larger than the rank of `g - 1`.
-/

@[expose] public section

open Module Set
open TruthMines.Core.Analysis.FiniteDimensionalIsometry TruthMines.Results.HereditarilyIndecomposableIsometries

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator `g - 1`. -/
def displacement (g : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E := (g.toLinearEquiv : E →ₗ[ℝ] E) - LinearMap.id

@[simp] theorem displacement_apply (g : E ≃ₗᵢ[ℝ] E) (x : E) : displacement g x = g x - x := rfl

/-- The rank of `g - 1`. -/
noncomputable def moveRank (g : E ≃ₗᵢ[ℝ] E) : ℕ := finrank ℝ (displacement g).range

@[simp] theorem moveRank_one : moveRank (1 : E ≃ₗᵢ[ℝ] E) = 0 := by
  have h : displacement (1 : E ≃ₗᵢ[ℝ] E) = 0 := by
    ext x
    exact sub_self x
  rw [moveRank, h, LinearMap.range_zero, finrank_bot]

theorem finiteDimensional_range_displacement {g : E ≃ₗᵢ[ℝ] E} (hg : IsFiniteRankIsometry g) :
    FiniteDimensional ℝ (displacement g).range := by
  obtain ⟨M, hMfin, hM⟩ := hg
  refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
  rintro _ ⟨x, rfl⟩
  exact hM x

theorem moveRank_mul_le {g h : E ≃ₗᵢ[ℝ] E} (hg : IsFiniteRankIsometry g)
    (hh : IsFiniteRankIsometry h) : moveRank (g * h) ≤ moveRank g + moveRank h := by
  have h1 := finiteDimensional_range_displacement hg
  have h2 := finiteDimensional_range_displacement hh
  have h3 : (displacement (g * h)).range ≤ (displacement g).range ⊔ (displacement h).range := by
    rintro _ ⟨x, rfl⟩
    have h4 : displacement (g * h) x = displacement g (h x) + displacement h x := by
      change g (h x) - x = (g (h x) - h x) + (h x - x)
      abel
    rw [h4]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  exact (Submodule.finrank_mono h3).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- If every vector fixed by `g` is fixed by `h`, then the range of `h - 1` is contained in the
range of `g - 1`. -/
theorem range_displacement_le {g h : E ≃ₗᵢ[ℝ] E} (hg : IsFiniteRankIsometry g)
    (hh : IsFiniteRankIsometry h) (hfix : ∀ x, g x = x → h x = x) :
    (displacement h).range ≤ (displacement g).range := by
  let 𝒦 : Subgroup (E ≃ₗᵢ[ℝ] E) := Subgroup.closure {g, h}
  have hg𝒦 : g ∈ 𝒦 := Subgroup.subset_closure (mem_insert _ _)
  have hh𝒦 : h ∈ 𝒦 := Subgroup.subset_closure (mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨M, hMfin, hM⟩ := hg
  obtain ⟨N, hNfin, hN⟩ := hh
  have h1 : 𝒦 ≤ movingSubgroup (M ⊔ N) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ (rfl | rfl)
    · exact fun x => Submodule.mem_sup_left (hM x)
    · exact fun x => Submodule.mem_sup_right (hN x)
  obtain ⟨P, hP⟩ := exists_isMovingProjection g M hM
  rintro _ ⟨y, rfl⟩
  have h2 : g (displacement h y - P (displacement h y)) = displacement h y - P (displacement h y) :=
    hP.sub_fixed _
  have h3 : displacement h y - P (displacement h y) ∈ movedSpace 𝒦 := by
    refine Submodule.sub_mem _ (sub_mem_movedSpace hh𝒦 y) ?_
    obtain ⟨z, hz⟩ := hP.mem_range (displacement h y)
    rw [hz]
    exact sub_mem_movedSpace hg𝒦 z
  have h4 : ∀ k ∈ 𝒦, k (displacement h y - P (displacement h y)) =
      displacement h y - P (displacement h y) := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem k hk =>
      rcases hk with rfl | rfl
      · exact h2
      · exact hfix _ h2
    | one => rfl
    | mul a b _ _ ha hb => exact (congrArg a hb).trans ha
    | inv a _ ha => exact (LinearIsometryEquiv.symm_apply_eq a).mpr ha.symm
  have h5 := eq_zero_of_mem_movedSpace_of_fixed (fun k hk => ⟨M ⊔ N, inferInstance, h1 hk⟩) h3 h4
  obtain ⟨z, hz⟩ := hP.mem_range (displacement h y)
  exact ⟨z, by rw [displacement_apply, ← hz, ← sub_eq_zero.mp h5]⟩

/-- If the ranges of `g - 1` and `h - 1` meet only in `0` and `h ≠ 1`, then `h * g - 1` has larger
rank than `g - 1`. -/
theorem moveRank_lt_moveRank_mul {g h : E ≃ₗᵢ[ℝ] E} (hg : IsFiniteRankIsometry g)
    (hh : IsFiniteRankIsometry h) (hh1 : h ≠ 1)
    (hgh : Disjoint (displacement h).range (displacement g).range) :
    moveRank g < moveRank (h * g) := by
  have hgfin := finiteDimensional_range_displacement hg
  have hhfin := finiteDimensional_range_displacement hh
  -- some vector is fixed by `g` and moved by `h`
  obtain ⟨y, hgy, hhy⟩ : ∃ y, g y = y ∧ h y ≠ y := by
    by_contra! hcon
    refine hh1 ?_
    ext x
    have h1 := range_displacement_le hg hh hcon
    have h2 : displacement h x = 0 := (Submodule.disjoint_def.mp hgh) _ ⟨x, rfl⟩ (h1 ⟨x, rfl⟩)
    exact sub_eq_zero.mp h2
  let q := (displacement h).range.mkQ
  let N : Submodule ℝ E := (displacement (h * g)).range
  have hD : ∀ x, displacement (h * g) x = displacement h (g x) + displacement g x := by
    intro x
    change h (g x) - x = (h (g x) - g x) + (g x - x)
    abel
  have hNfin : FiniteDimensional ℝ N := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (displacement h).range ⊔ (displacement g).range) ?_
    rintro _ ⟨x, rfl⟩
    rw [hD]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  have hqh : ∀ x, q (displacement h x) = 0 := fun x =>
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  have h1 : (q.domRestrict N).range = (displacement g).range.map q := by
    ext z
    constructor
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      refine ⟨displacement g x, ⟨x, rfl⟩, ?_⟩
      change q (displacement g x) = q (displacement (h * g) x)
      rw [hD, map_add, hqh, zero_add]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨⟨displacement (h * g) x, x, rfl⟩, ?_⟩
      change q (displacement (h * g) x) = q (displacement g x)
      rw [hD, map_add, hqh, zero_add]
  have h2 : finrank ℝ ((displacement g).range.map q) = moveRank g := by
    rw [← LinearMap.range_domRestrict]
    refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).mpr fun z hz => ?_)
    exact Subtype.ext ((Submodule.disjoint_def.mp hgh) _
      ((Submodule.Quotient.mk_eq_zero _).mp hz) z.2)
  have h3 := LinearMap.finrank_range_add_finrank_ker (q.domRestrict N)
  have h4 : 0 < finrank ℝ (LinearMap.ker (q.domRestrict N)) := by
    rw [finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
    refine ⟨⟨displacement (h * g) y, y, rfl⟩, ?_, fun h0 => hhy ?_⟩
    · change q (displacement (h * g) y) = 0
      rw [hD, map_add, hqh, zero_add, displacement_apply, hgy, sub_self, map_zero]
    · have h5 : displacement (h * g) y = 0 := congrArg Subtype.val h0
      rw [hD, hgy, displacement_apply g, hgy, sub_self, add_zero] at h5
      exact sub_eq_zero.mp h5
  rw [h1, h2] at h3
  have h5 : moveRank (h * g) = finrank ℝ N := rfl
  omega

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
