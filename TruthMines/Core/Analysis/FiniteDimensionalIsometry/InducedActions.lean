module

public import Mathlib.Analysis.Normed.Group.Quotient
public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.ScalarRestriction

/-!
# Induced actions on subspaces and quotients

A group of isometries acts by isometries on its invariant subspaces and on the quotients by
finite-dimensional invariant subspaces. Finite-rank perturbations of the identity induce finite-rank
perturbations of the identity.
-/

@[expose] public section

open Module Set

namespace TruthMines.Core.Analysis.FiniteDimensionalIsometry

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The isometries of a subspace `M` induced by elements of `𝒢`. -/
def restrictGroup (𝒢 : Subgroup (E ≃ₗᵢ[𝕜] E)) (M : Submodule 𝕜 E) : Subgroup (M ≃ₗᵢ[𝕜] M) where
  carrier := {h | ∃ g ∈ 𝒢, ∀ y : M, (h y : E) = g y}
  one_mem' := ⟨1, 𝒢.one_mem, fun y => rfl⟩
  mul_mem' := by
    rintro h h' ⟨g, hg, hh⟩ ⟨g', hg', hh'⟩
    refine ⟨g * g', 𝒢.mul_mem hg hg', fun y => ?_⟩
    change (h (h' y) : E) = g (g' y)
    rw [hh, hh']
  inv_mem' := by
    rintro h ⟨g, hg, hh⟩
    refine ⟨g⁻¹, 𝒢.inv_mem hg, fun y => ?_⟩
    change (h.symm y : E) = g.symm y
    rw [LinearIsometryEquiv.eq_symm_apply, ← hh, h.apply_symm_apply]

/-- Every element of `𝒢` induces an isometry of an invariant subspace. -/
theorem exists_mem_restrictGroup {𝒢 : Subgroup (E ≃ₗᵢ[𝕜] E)} {M : Submodule 𝕜 E}
    (hM : ∀ g ∈ 𝒢, ∀ x ∈ M, g x ∈ M) {g : E ≃ₗᵢ[𝕜] E} (hg : g ∈ 𝒢) :
    ∃ h ∈ restrictGroup 𝒢 M, ∀ y : M, (h y : E) = g y :=
  ⟨restrictInvariant g M (hM g hg) (hM g⁻¹ (𝒢.inv_mem hg)), ⟨g, hg, fun _ => rfl⟩, fun _ => rfl⟩

theorem isFiniteRankIsometry_of_mem_restrictGroup {𝒢 : Subgroup (E ≃ₗᵢ[𝕜] E)} {M : Submodule 𝕜 E}
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) : ∀ h ∈ restrictGroup 𝒢 M, IsFiniteRankIsometry h := by
  rintro h ⟨g, hg, hh⟩
  obtain ⟨N, hNfin, hN⟩ := hfin g hg
  have : FiniteDimensional 𝕜 M.subtype.ker := by
    rw [Submodule.ker_subtype]
    infer_instance
  refine ⟨N.comap M.subtype, inferInstance, fun y => ?_⟩
  change ((h y : E) - y) ∈ N
  rw [hh]
  exact hN y

section Quotient

variable (V : Submodule 𝕜 E) [hV : IsClosed (V : Set E)]

theorem norm_mk_apply_le {g : E ≃ₗᵢ[𝕜] E} (hg : ∀ v ∈ V, g v ∈ V) (x : E) :
    ‖(V.mkQ (g x) : E ⧸ V)‖ ≤ ‖(V.mkQ x : E ⧸ V)‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm, hmn⟩ := Submodule.Quotient.norm_mk_lt (V.mkQ x) hε
  have h1 : V.mkQ (g x) = V.mkQ (g m) := by
    refine (Submodule.Quotient.eq V).mpr ?_
    rw [← map_sub]
    exact hg _ ((Submodule.Quotient.eq V).mp hm.symm)
  rw [h1]
  refine (Submodule.Quotient.norm_mk_le V (g m)).trans ?_
  rw [g.norm_map]
  exact hmn.le

/-- The isometry of the quotient by an invariant subspace. -/
noncomputable def quotientIsometry (g : E ≃ₗᵢ[𝕜] E) (hg : ∀ v ∈ V, g v ∈ V)
    (hg' : ∀ v ∈ V, g.symm v ∈ V) : (E ⧸ V) ≃ₗᵢ[𝕜] (E ⧸ V) where
  toLinearEquiv := Submodule.Quotient.equiv V V g.toLinearEquiv (by
    refine le_antisymm ?_ fun v hv => ⟨g.symm v, hg' v hv, g.apply_symm_apply v⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hg v hv)
  norm_map' q := by
    obtain ⟨x, rfl⟩ := V.mkQ_surjective q
    change ‖(V.mkQ (g x) : E ⧸ V)‖ = ‖(V.mkQ x : E ⧸ V)‖
    refine le_antisymm (norm_mk_apply_le V hg x) ?_
    have h1 := norm_mk_apply_le V hg' (g x)
    rwa [g.symm_apply_apply] at h1

/-- The isometries of the quotient `E ⧸ V` induced by elements of `𝒢`. -/
def quotientGroup (𝒢 : Subgroup (E ≃ₗᵢ[𝕜] E)) : Subgroup ((E ⧸ V) ≃ₗᵢ[𝕜] (E ⧸ V)) where
  carrier := {h | ∃ g ∈ 𝒢, ∀ x : E, h (V.mkQ x) = V.mkQ (g x)}
  one_mem' := ⟨1, 𝒢.one_mem, fun y => rfl⟩
  mul_mem' := by
    rintro h h' ⟨g, hg, hh⟩ ⟨g', hg', hh'⟩
    refine ⟨g * g', 𝒢.mul_mem hg hg', fun y => ?_⟩
    change h (h' (V.mkQ y)) = V.mkQ (g (g' y))
    rw [hh', hh]
  inv_mem' := by
    rintro h ⟨g, hg, hh⟩
    refine ⟨g⁻¹, 𝒢.inv_mem hg, fun y => ?_⟩
    change h.symm (V.mkQ y) = V.mkQ (g.symm y)
    rw [LinearIsometryEquiv.symm_apply_eq, hh, g.apply_symm_apply]

variable {V}

/-- Every element of `𝒢` induces an isometry of the quotient by an invariant subspace. -/
theorem exists_mem_quotientGroup {𝒢 : Subgroup (E ≃ₗᵢ[𝕜] E)} (hinv : ∀ g ∈ 𝒢, ∀ v ∈ V, g v ∈ V)
    {g : E ≃ₗᵢ[𝕜] E} (hg : g ∈ 𝒢) :
    ∃ h ∈ quotientGroup V 𝒢, ∀ x : E, h (V.mkQ x) = V.mkQ (g x) :=
  ⟨quotientIsometry V g (hinv g hg) (hinv g⁻¹ (𝒢.inv_mem hg)), ⟨g, hg, fun _ => rfl⟩, fun _ => rfl⟩

theorem isFiniteRankIsometry_of_mem_quotientGroup {V : Submodule 𝕜 E} [IsClosed (V : Set E)]
    {𝒢 : Subgroup (E ≃ₗᵢ[𝕜] E)} (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) :
    ∀ h ∈ quotientGroup V 𝒢, IsFiniteRankIsometry h := by
  rintro h ⟨g, hg, hh⟩
  obtain ⟨N, hNfin, hN⟩ := hfin g hg
  refine ⟨N.map V.mkQ, inferInstance, fun q => ?_⟩
  obtain ⟨x, rfl⟩ := V.mkQ_surjective q
  rw [hh, ← map_sub]
  exact ⟨_, hN x, rfl⟩

end Quotient

end TruthMines.Core.Analysis.FiniteDimensionalIsometry
