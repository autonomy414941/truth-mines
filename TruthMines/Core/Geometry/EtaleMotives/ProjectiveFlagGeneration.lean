/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveFlagOperators
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveHyperplaneGeneration

/-! # Completeness of the standard projective flag over any finite-type base -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace.StandardFlag
universe u

section
variable {k : Type u} [Field k] {Z Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y]
  [AlgebraicGeometry.IsNoetherian Z]

private theorem closed_image_same (i : Z ⟶ Y) [IsClosedImmersion i]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (ε : CycleDimensionFunction Z) (h : CycleDimensionFunction.ofField (i ≫ s) = ε) (p : ℤ)
    (b : ChowGroup (.ofField (i ≫ s)) p) :
    ∃ c : ChowGroup ε p, fieldClosedChowPush s i p b =
      closedChowPushCompatible i ε (.ofField s) p
        (fun z ↦ congrArg (fun δ ↦ CycleDimensionFunction.dim δ z) ((ofField_onClosed i s).trans h)) c := by
  subst ε; exact ⟨b,rfl⟩
end

variable (k : Type u) [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
  [AlgebraicGeometry.IsNoetherian X]
local instance noethGenerationFlag (I : Type u) [Fintype I] :
    AlgebraicGeometry.IsNoetherian (over I k s) := noetherianOverField (overProjection I k s ≫ s)

private theorem zero_surj (p : ℤ) : Function.Surjective (flatAt k s 0 p p (by simp)) := by
  let π := overProjection (Index.{u} 0) k s
  change Function.Surjective (fieldFlatChowPull π s _ rfl _ p p _)
  have hr : Fintype.card (Index.{u} 0)-1 = 0 := by rw [card_index]
  apply (fieldFlatChowPull_surjective_iff (j := π) s _ rfl _ p p _).mpr
  apply (chowGenerated_iff_surjective π s _).mp _ p
  rw [hr]
  exact ChowGenerated.iso (asIso π) s

theorem flat_zero_surjective : Function.Surjective (flat k s 0) := by
  intro z
  choose a ha using fun p ↦ zero_surj k s p (z p)
  exact ⟨a,funext fun p ↦ (flat_apply k s 0 a p p (by simp)).trans (ha p)⟩

private theorem generatedFiber (J : Type u) [Fintype J] [DecidableEq J] [Nonempty J]
    (q p : ℤ) (hp : p = q+((Fintype.card (Option J)-1 : ℕ) : ℤ))
    (z : ChowGroup (.ofField (baseStructure (Option J) k s)) p) :
    ∃ (b : ChowGroup (.ofField (baseStructure J k s)) p) (a : Base k s q),
      z = hyperplanePush J k s p b + fieldFlatChowPull (overProjection (Option J) k s) s
        (baseStructure (Option J) k s) rfl (overPureDimension (Option J) k s) q p hp a := by
  subst p
  let i := overHyperplane J k s
  let t := baseStructure (Option J) k s
  obtain ⟨a,b,h⟩ := affine_hyperplane_generation J k s q z
  have eq : i ≫ t = baseStructure J k s := overHyperplane_snd_assoc J k s s
  obtain ⟨b',hb'⟩ := closed_image_same i t _ (ofField_congr eq) _ b
  refine ⟨b',a,?_⟩
  rw [h,hb']
  exact add_comm _ _

private theorem generation_at (n : ℕ) (q p : ℤ) (e : p = q+(n+1 : ℕ)) (z : Group k s (n+1) p) :
    ∃ (b : Group k s n p) (a : Base k s q), z =
      (show Group k s (n+1) p from hyperplanePush (Index n) k s p b) + flatAt k s (n+1) q p e a :=
  generatedFiber k s (Index n) q p (by simpa only [Fintype.card_option,Nat.add_sub_cancel,card_index] using e) z

theorem flag_generation (n : ℕ) (z : ∀ p, Group k s (n+1) p) :
    ∃ b a, z = closed k s n b + flat k s (n+1) a := by
  choose b a h using fun p ↦ generation_at k s n (p-(n+1 : ℕ)) p (by omega) (z p)
  let e : ℤ ≃ ℤ := ⟨fun p ↦ p-(n+1 : ℕ),fun q ↦ q+(n+1 : ℕ),fun _ ↦ sub_add_cancel _ _,fun _ ↦ add_sub_cancel_right _ _⟩
  let A := Equiv.piCongrLeft (Base k s) e a
  refine ⟨b,A,funext fun p ↦ ?_⟩
  change z p = (show Group k s (n+1) p from hyperplanePush (Index n) k s p (b p)) + flat k s (n+1) A p
  rw [flat_apply k s (n+1) A p (p-(n+1 : ℕ)) (by omega),h]
  rw [show A (p-(n+1 : ℕ)) = a p from Equiv.piCongrLeft_apply_apply (Base k s) e a p]

/-- Simultaneously in all degrees the actual closed flag and flat pull
give every Chow class in a unique way. -/
theorem familyExpansion_bijective [IsSeparated s] (n : ℕ) :
    Function.Bijective (Flag.expansion (flat k s) (closed k s) n) :=
  Flag.expansion_bijective _ _ (cap k s) (push k s) (push_flat_zero k s) (push_flat_succ k s)
    (cap_flat k s) (push_closed k s) (cap_closed k s) (flat_zero_surjective k s) (flag_generation k s) n

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace.StandardFlag
