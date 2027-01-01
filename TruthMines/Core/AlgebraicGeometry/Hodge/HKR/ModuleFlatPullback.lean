module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ModulePullbackFiber
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ClosedDirectImage
public import Mathlib.Algebra.Category.ModuleCat.Descent

/-! # Exact pullback of arbitrary modules under a stalkwise flat map

No algebraicity condition is imposed on the coefficient module. The proof
uses the actual module-stalk comparison followed by exact extension of
scalars over each stalk ring. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : TopCat.{u}} (R : X.Sheaf CommRingCat.{u})

instance moduleFiber_isLeftAdjoint (x : X) : (moduleFiberFunctor R x).IsLeftAdjoint :=
  (moduleFiberPointAdjunction R x).isLeftAdjoint

/-- A sequence of arbitrary modules is exact if and only if its true
stalk modules are exact at every point. -/
theorem exact_iff_moduleFiber (K : ShortComplex (ringModules R)) :
    K.Exact ↔ ∀ x : X, (K.map (moduleFiberFunctor R x)).Exact := by
  let U := SheafOfModules.toSheaf.{u} ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ _ RingCat)).obj R)
  have : (SheafOfModules.toSheaf.{u} ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat RingCat)).obj R)).Additive := { map_add := rfl }
  have := forgetModuleSheaf_preservesFiniteColimits ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ _ RingCat)).obj R)
  rw [← K.exact_map_iff_of_faithful U, TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  apply forall_congr'
  intro x
  let G := forget₂ (ModuleCat.{u} (stalk (X := X) (C := CommRingCat) R.obj x)) Ab.{u}
  have := Functor.preservesZeroMorphisms_of_iso (underlyingModuleFiberIso R x)
  rw [← (K.map (moduleFiberFunctor R x)).exact_map_iff_of_faithful G]
  exact ⟨ShortComplex.exact_of_iso (K.mapNatIso (underlyingModuleFiberIso R x).symm),
    ShortComplex.exact_of_iso (K.mapNatIso (underlyingModuleFiberIso R x))⟩

/-- Pullback of all sheaves of modules along any morphism of ringed
spaces whose stalk maps are flat preserves homology. -/
theorem flatModulePullback_preservesHomology (f : X ⟶ Y) {S : Y.Sheaf CommRingCat.{u}}
    (φ : S ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj R)
    (hf : ∀ x : X, (coefficientStalkMap f φ x).hom.Flat) :
    (coefficientPullback f φ).PreservesHomology := by
  let P := coefficientPullback f φ
  have : P.Additive := rightExactFunctor_le_additiveFunctor _ _ P (by
    rw [rightExactFunctor_iff]; infer_instance)
  apply (P.exact_tfae.out 2 3).mp
  intro K he
  apply (exact_iff_moduleFiber R _).2
  intro x
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (hf x)
  exact ShortComplex.exact_of_iso (K.mapNatIso (modulePullbackFiberIso f φ x).symm)
    (((exact_iff_moduleFiber S K).1 he (f x)).map
      (ModuleCat.extendScalars (coefficientStalkMap f φ x).hom))

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
