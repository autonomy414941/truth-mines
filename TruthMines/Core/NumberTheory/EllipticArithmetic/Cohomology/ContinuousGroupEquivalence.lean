/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Continuous cohomology under a topological group isomorphism

The existing restriction maps on native continuous cohomology are
mutually inverse under a continuous multiplicative equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation _root_.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
variable {k G H : Type u} [CommRing k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

private theorem nativeMap_id_of_apply (X : TopRep.{u,u,u} k G)
    (φ : G →ₜ* G) (f : TopRep.res φ X ⟶ X) (n : ℕ)
    (hφ : φ = ContinuousMonoidHom.id G) (hf : ∀ a : X, f.hom a = a) :
    _root_.ContinuousCohomology.map φ f n = 𝟙 _ := by
  subst φ
  have he : f = 𝟙 X := by ext a; exact hf a
  rw [he,_root_.ContinuousCohomology.map_id]

variable (e : H ≃ₜ* G) (X : TopRep.{u,u,u} k G)

local notation "fwd" => ContinuousMonoidHom.toContinuousMonoidHom e
local notation "bwd" => ContinuousMonoidHom.toContinuousMonoidHom e.symm

/-- The transport back along the inverse group equivalence is identity
on coefficient vectors. -/
def continuousGroupRestrictReturn :
    TopRep.res (bwd : G →ₜ* H).toMonoidHom (TopRep.res (fwd : H →ₜ* G).toMonoidHom X) ⟶ X :=
  TopRep.ofHom {
    toContinuousLinearMap := ContinuousLinearMap.id k X
    isIntertwining' := fun g => by
      ext a
      change X.ρ (e (e.symm g)) a = X.ρ g a
      rw [e.apply_symm_apply] }

set_option backward.isDefEq.respectTransparency false in
/-- The native continuous restriction along a topological group
equivalence is an isomorphism in every degree. -/
def continuousGroupRestrictIso (n : ℕ) :
    continuousCohomology n X ≅ continuousCohomology n (TopRep.res (fwd : H →ₜ* G).toMonoidHom X) where
  hom := _root_.ContinuousCohomology.map (fwd : H →ₜ* G) (𝟙 _) n
  inv := _root_.ContinuousCohomology.map (bwd : G →ₜ* H) (continuousGroupRestrictReturn e X) n
  hom_inv_id := by
    rw [← _root_.ContinuousCohomology.map_comp]
    apply nativeMap_id_of_apply
    · ext g; exact e.apply_symm_apply g
    · intro a; rfl
  inv_hom_id := by
    rw [← _root_.ContinuousCohomology.map_comp]
    apply nativeMap_id_of_apply
    · ext h; exact e.symm_apply_apply h
    · intro a; rfl

/-- The linear form of the actual continuous-cohomology restriction
isomorphism, without a hypothesis on the coefficient topology. -/
def continuousGroupRestrictEquiv (n : ℕ) :
    (continuousCohomology n X : Type u) ≃ₗ[k]
      (continuousCohomology n (TopRep.res (fwd : H →ₜ* G).toMonoidHom X) : Type u) :=
  (((forget₂ (TopModuleCat k) (ModuleCat k)).mapIso
        (continuousGroupRestrictIso e X n)).toLinearEquiv)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
