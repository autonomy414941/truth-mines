module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ModuleEmbeddedFiber
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AdjunctionFiberComparison
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-! # The module counit on a subspace with inverse-image coefficients

This is a proof on arbitrary modules, rather than an affine or
quasi-coherent equivalence. Both the topology and the actual morphism
on coefficient stalks are accounted for. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : TopCat.{u}}

theorem isIso_of_moduleFiber {R : X.Sheaf CommRingCat.{u}} {M N : ringModules R} (v : M ⟶ N)
    (hv : ∀ x : X, IsIso ((moduleFiberFunctor R x).map v)) : IsIso v := by
  let U := SheafOfModules.toSheaf.{u} ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ _ RingCat)).obj R)
  have : IsIso (U.map v) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (U.map v)).2
    intro x
    have := hv x
    exact (NatIso.isIso_map_iff (underlyingModuleFiberIso R x) v).1 (by
      change IsIso ((forget₂ _ Ab).map ((moduleFiberFunctor R x).map v))
      infer_instance)
  exact isIso_of_reflects_iso v U

theorem moduleFiberPointAdjunction_homEquiv (R : X.Sheaf CommRingCat.{u}) (x : X)
    (M : ringModules R) (N : ModuleCat.{u} (stalk (X := X) (C := CommRingCat) R.obj x)) :
    (moduleFiberPointAdjunction R x).homEquiv M N = sheafFiberPointEquiv R x M N := by
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) M) N

/-- Pullback of pushforward back to an embedded subspace recovers every
module there if restriction of the coefficient scalars is full on each stalk. -/
theorem moduleEmbeddedCounit_isIso (f : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj S)
    (hf : Topology.IsInducing f) (hφ : ∀ x : X, (ModuleCat.restrictScalars.{u} (coefficientStalkMap f φ x).hom).Full)
    (M : ringModules S) :
    let A : coefficientPullback f φ ⊣ coefficientPushforward f φ :=
      SheafOfModules.pullbackPushforwardAdjunction _
    IsIso (A.counit.app M) := by
  intro A
  apply isIso_of_moduleFiber
  intro x
  have := hφ x
  have := modulePushFiberMap_isIso f φ x hf M
  apply isIso_fiber_counit_of_mate A (moduleFiberPointAdjunction R (f x))
    (moduleFiberPointAdjunction S x) (modulePointPushIso f φ x) M (modulePushFiberMap f φ x M)
  rw [moduleFiberPointAdjunction_homEquiv,
    ← (moduleFiberPointAdjunction S x).homEquiv_id, moduleFiberPointAdjunction_homEquiv]
  exact Equiv.apply_symm_apply _ _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
