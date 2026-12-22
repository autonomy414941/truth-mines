module

public import TruthMines.HereditarilyIndecomposableIsometries.FiniteMovedSpace

/-!
# Isometry groups of hereditarily indecomposable spaces

The isometry group of a hereditarily indecomposable complex Banach space acts nearly trivially: the
space is the direct sum of a finite-dimensional subspace `F` and a closed subspace `H`, both
invariant under all surjective linear isometries, and every such isometry is a unimodular scalar on
`H`. This is Conjecture 8.1 of V. Ferenczi and C. Rosendal, *On isometry groups and maximal
symmetry*, Duke Math. J. 162 (2013), 1771–1831.

Let `𝒢` be the group of isometries that are finite-rank perturbations of the identity. The space `F`
is the span of the vectors `g y - y` with `g ∈ 𝒢`, and `H` is the space of vectors fixed by `𝒢`.
Every isometry is a unimodular scalar multiple of an element of `𝒢`.
-/

@[expose] public section

open Module Set TruthMines.MazurRotationFiniteRankIsometry

namespace TruthMines.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The group of surjective linear isometries that are finite-rank perturbations of the identity. -/
def finitaryGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Subgroup (X ≃ₗᵢ[ℂ] X) where
  carrier := {g | IsFinitary g}
  one_mem' := ⟨⊥, inferInstance, fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨M, hMfin, hM⟩ ⟨N, hNfin, hN⟩
    refine ⟨M ⊔ N, inferInstance, ?_⟩
    exact (movingSubgroup (M ⊔ N)).mul_mem (fun x => Submodule.mem_sup_left (hM x))
      fun x => Submodule.mem_sup_right (hN x)
  inv_mem' := by
    rintro g ⟨M, hMfin, hM⟩
    exact ⟨M, hMfin, (movingSubgroup M).inv_mem hM⟩

/-- The closed subspace of vectors fixed by a group of isometries. -/
def fixedSpace (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)) : Submodule ℂ X where
  carrier := {x | ∀ g ∈ 𝒢, g x = x}
  zero_mem' g _ := map_zero g
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  smul_mem' c x hx g hg := by rw [map_smul, hx g hg]

theorem isClosed_fixedSpace (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)) : IsClosed (fixedSpace 𝒢 : Set X) := by
  have h : (fixedSpace 𝒢 : Set X) = ⋂ g ∈ 𝒢, {x | g x = x} := by
    ext x
    simp [fixedSpace]
  rw [h]
  exact isClosed_biInter fun g _ => isClosed_eq g.continuous continuous_id

/-- If the moved space of a group of isometries is finite-dimensional, then every vector is the sum
of a moved vector and a fixed one: a group of isometries of a finite-dimensional affine space with a
bounded orbit has a fixed point. -/
theorem codisjoint_movedSpace_fixedSpace (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X))
    [hF : FiniteDimensional ℂ (movedSpace 𝒢)] : Codisjoint (movedSpace 𝒢) (fixedSpace 𝒢) := by
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  let F := movedSpace 𝒢
  let L : Submodule ℝ X := (Submodule.span ℂ {x} ⊔ F).restrictScalars ℝ
  have hLfin : FiniteDimensional ℝ L :=
    Module.Finite.trans (R := ℝ) ℂ (Submodule.span ℂ {x} ⊔ F : Submodule ℂ X)
  have hxL : x ∈ L := Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
  have hFL : ∀ z ∈ F, z ∈ L := fun z hz => Submodule.mem_sup_right hz
  have hgL : ∀ g ∈ 𝒢, ∀ y, realIsometry g y - y ∈ L := fun g hg y =>
    hFL _ (sub_mem_movedSpace hg y)
  have hxgL : ∀ g ∈ 𝒢, g x ∈ L := fun g hg => by
    have h := L.add_mem (hgL g hg x) hxL
    rwa [sub_add_cancel] at h
  let O : Set L := {z | ∃ g ∈ 𝒢, (z : X) = g x}
  have hOb : Bornology.IsBounded O := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖x‖, ?_⟩
    rintro z ⟨g, -, hz⟩
    change ‖(z : X)‖ ≤ ‖x‖
    rw [hz, g.norm_map]
  obtain ⟨Z, hZ, hZfix⟩ := exists_fixed_mem_closure_convexHull O
    ⟨⟨x, hxL⟩, 1, 𝒢.one_mem, rfl⟩ hOb
  have hZH : (Z : X) ∈ fixedSpace 𝒢 := by
    intro g hg
    have h := hZfix (restrictIsometry L (realIsometry g) (hgL g hg)) (by
      rintro z ⟨g', hg', hz⟩
      refine ⟨g * g', 𝒢.mul_mem hg hg', ?_⟩
      change g (z : X) = g (g' x)
      rw [hz])
    exact congrArg Subtype.val h
  have hZF : (Z : X) - x ∈ F := by
    let C : Set L := {z | (z : X) - x ∈ F}
    have hC : IsClosed C := F.closed_of_finiteDimensional.preimage
      (continuous_subtype_val.sub continuous_const)
    have hCc : Convex ℝ C := by
      intro a ha b hb s t _ _ hst
      have h1 : ((s • a + t • b : L) : X) - x = s • ((a : X) - x) + t • ((b : X) - x) := by
        have h2 : s • x + t • x = x := by rw [← add_smul, hst, one_smul]
        calc s • (a : X) + t • (b : X) - x
            = s • (a : X) + t • (b : X) - (s • x + t • x) := by rw [h2]
          _ = s • ((a : X) - x) + t • ((b : X) - x) := by rw [smul_sub, smul_sub]; abel
      change ((s • a + t • b : L) : X) - x ∈ F.restrictScalars ℝ
      rw [h1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ s ha) (Submodule.smul_mem _ t hb)
    refine closure_minimal (convexHull_min ?_ hCc) hC hZ
    rintro z ⟨g, hg, hz⟩
    change (z : X) - x ∈ F
    rw [hz]
    exact sub_mem_movedSpace hg x
  have h1 : x = -((Z : X) - x) + Z := by abel
  rw [h1]
  exact Submodule.add_mem_sup (F.neg_mem hZF) hZH

/-- **Main theorem** (the conjecture of Ferenczi and Rosendal). The isometry group of a hereditarily
indecomposable complex Banach space `X` acts nearly trivially on `X`: there is a decomposition
`X = F ⊕ H`, invariant under all surjective linear isometries, with `F` finite-dimensional and `H`
closed, such that every surjective linear isometry of `X` acts on `H` as a unimodular scalar. -/
theorem IsHereditarilyIndecomposable.isometryGroup_acts_nearly_trivially [CompleteSpace X]
    (hX : IsHereditarilyIndecomposable X) :
    ∃ F H : Submodule ℂ X, FiniteDimensional ℂ F ∧ IsClosed (H : Set X) ∧ IsCompl F H ∧
      ∀ T : X ≃ₗᵢ[ℂ] X, (∀ x ∈ F, T x ∈ F) ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ H, T x = c • x := by
  let 𝒢 := finitaryGroup X
  have hfin : ∀ g ∈ 𝒢, IsFinitary g := fun g hg => hg
  have hF : FiniteDimensional ℂ (movedSpace 𝒢) := hX.finiteDimensional_movedSpace 𝒢 hfin
  refine ⟨movedSpace 𝒢, fixedSpace 𝒢, hF, isClosed_fixedSpace 𝒢,
    ⟨Submodule.disjoint_def.mpr fun x hx hx' => eq_zero_of_mem_movedSpace_of_fixed hfin hx hx',
      codisjoint_movedSpace_fixedSpace 𝒢⟩, fun T => ?_⟩
  obtain ⟨c, hc, M, hMfin, hM⟩ := hX.exists_scalar_add_finiteRank T
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  let S : X ≃ₗᵢ[ℂ] X := scaleIsometry T c⁻¹ (by rw [norm_inv, hc, inv_one])
  have hTS : ∀ x, T x = c • S x := fun x => by
    rw [scaleIsometry_apply, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hS : S ∈ 𝒢 := by
    refine ⟨M, hMfin, fun x => ?_⟩
    have h1 : S x - x = c⁻¹ • (T x - c • x) := by
      rw [scaleIsometry_apply, smul_sub, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [h1]
    exact M.smul_mem _ (hM x)
  refine ⟨fun x hx => ?_, c, hc, fun x hx => ?_⟩
  · rw [hTS]
    exact Submodule.smul_mem _ c (apply_mem_movedSpace hS hx)
  · rw [hTS, hx S hS]

end TruthMines.HereditarilyIndecomposableIsometries
