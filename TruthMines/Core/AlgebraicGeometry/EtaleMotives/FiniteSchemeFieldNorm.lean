/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenPrincipalDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteNormAtPrime
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.Norm.Basic

/-! # Function-field norms and restriction to affine charts
The algebra on the source function field is induced by the dominant morphism,
not independently supplied. Restriction commutes with the field norm.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

theorem fraction_pull_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f (genericPoint X) = genericPoint Y) (hg : g (genericPoint Y) = genericPoint Z) :
    functionFieldMapOfGeneric (f ≫ g) (by simpa [Scheme.Hom.comp_apply,hf] using hg) =
      functionFieldMapOfGeneric g hg ≫ functionFieldMapOfGeneric f hf := by
  let x := genericPoint X
  apply CommRingCat.hom_ext
  apply IsFractionRing.ringHom_ext (A := Z.presheaf.stalk (g (f x)))
  intro a
  change functionFieldMapOfGeneric (f ≫ g) _ (algebraMap (Z.presheaf.stalk ((f ≫ g) x)) Z.functionField a) =
    functionFieldMapOfGeneric f hf
      (functionFieldMapOfGeneric g hg (algebraMap (Z.presheaf.stalk (g (f x))) Z.functionField a))
  rw [functionFieldMapOfGeneric_algebraMap (f ≫ g) _ x a,
    functionFieldMapOfGeneric_algebraMap g hg (f x) a,functionFieldMapOfGeneric_algebraMap f hf x,
    Scheme.Hom.stalkMap_comp]
  rfl

theorem field_map_congr {f g : X ⟶ Y} (h : f = g)
    (hf : f (genericPoint X) = genericPoint Y) (hg : g (genericPoint X) = genericPoint Y) :
    functionFieldMapOfGeneric f hf = functionFieldMapOfGeneric g hg := by subst g; rfl

/-- The norm on actual generic stalks along a dominant morphism. For a
finite dominant morphism these are finite field extensions. -/
def schemeFieldNorm (f : X ⟶ Y) [IsDominant f] : X.functionField →* Y.functionField :=
  letI := (functionFieldMapOfGeneric f (map_generic_of_dominant f)).hom.toAlgebra
  Algebra.norm Y.functionField

/-- A nonzero rational function has nonzero norm. -/
theorem schemeFieldNorm_ne_zero (f : X ⟶ Y) [IsDominant f] {z : X.functionField} (hz : z ≠ 0) :
    schemeFieldNorm f z ≠ 0 :=
  (IsUnit.map (schemeFieldNorm f) (isUnit_iff_ne_zero.mpr hz)).ne_zero

/-- The generic pullback of a section is the generic germ of its actual
pullback as a section of the structure sheaf. -/
theorem fraction_pull_section (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y)
    (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (s : Γ(Y,U)) :
    functionFieldMapOfGeneric f hf (Y.germToFunctionField U s) =
      X.germToFunctionField (f ⁻¹ᵁ U) (f.app U s) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (f ⁻¹ᵁ U))
  have hx : f x.1 ∈ U := x.2
  rw [← Y.algebraMap_germ_eq_germToFunctionField hx,
    functionFieldMapOfGeneric_algebraMap,f.germ_stalkMap_apply]
  exact X.algebraMap_germ_eq_germToFunctionField (U := f ⁻¹ᵁ U) (x := x.1) x.2 _

/-- A restriction square whose horizontal maps are open immersions induces
a commuting square of function fields and transports the norm. -/
theorem schemeFieldNorm_open_square {X' Y' : Scheme.{u}} [IsIntegral X'] [IsIntegral Y']
    (f : X ⟶ Y) (f' : X' ⟶ Y') [IsDominant f] [IsDominant f']
    (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : f' ≫ j = i ≫ f) (z : X.functionField) :
    (openFunctionFieldIso j).hom (schemeFieldNorm f z) =
      schemeFieldNorm f' ((openFunctionFieldIso i).hom z) := by
  let F := functionFieldMapOfGeneric f (map_generic_of_dominant f)
  let G := functionFieldMapOfGeneric f' (map_generic_of_dominant f')
  let e := (openFunctionFieldIso j).commRingCatIsoToRingEquiv
  let d := (openFunctionFieldIso i).commRingCatIsoToRingEquiv
  let : Algebra Y.functionField X.functionField := F.hom.toAlgebra
  let : Algebra Y'.functionField X'.functionField := G.hom.toAlgebra
  have hc : (algebraMap Y'.functionField X'.functionField).comp e.toRingHom =
      d.toRingHom.comp (algebraMap Y.functionField X.functionField) := by
    change CommRingCat.Hom.hom (functionFieldMapOfGeneric j (genericPoint_eq_of_isOpenImmersion j) ≫ G) =
      CommRingCat.Hom.hom (F ≫ functionFieldMapOfGeneric i (genericPoint_eq_of_isOpenImmersion i))
    congr 1
    dsimp [F,G]
    rw [← fraction_pull_comp f' j (map_generic_of_dominant f') (genericPoint_eq_of_isOpenImmersion j),
      ← fraction_pull_comp i f (genericPoint_eq_of_isOpenImmersion i) (map_generic_of_dominant f)]
    exact field_map_congr h _ _
  exact (e.eq_symm_apply.mp (Algebra.norm_eq_of_equiv_equiv e d hc z))

/-- A finite dominant map induces a finite extension of the native generic
stalks. This excludes the default value of the determinant on an infinite
module when the scheme norm is used in the finite-map formula. -/
theorem finite_functionField (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    letI := (functionFieldMapOfGeneric f (map_generic_of_dominant f)).hom.toAlgebra
    FiniteDimensional Y.functionField X.functionField := by
  obtain ⟨_, ⟨U,hU,rfl⟩,hη,-⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show genericPoint Y ∈ (⊤ : Y.Opens) from trivial) isOpen_univ
  let V := f ⁻¹ᵁ U
  let : Nonempty U := ⟨⟨_,hη⟩⟩
  let : Nonempty V := ⟨⟨genericPoint X,show f (genericPoint X) ∈ U from map_generic_of_dominant f ▸ hη⟩⟩
  let A := Γ(Y,U)
  let B := Γ(X,V)
  let F := functionFieldMapOfGeneric f (map_generic_of_dominant f)
  let : Algebra Y.functionField X.functionField := F.hom.toAlgebra
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Module.Finite A B := f.finite_app U hU
  let : Algebra A X.functionField := ((algebraMap B X.functionField).comp (f.app U).hom).toAlgebra
  let : IsScalarTower A B X.functionField := .of_algebraMap_eq' rfl
  let : IsFractionRing A Y.functionField := functionField_isFractionRing_of_isAffineOpen Y U hU
  let : IsFractionRing B X.functionField := functionField_isFractionRing_of_isAffineOpen X V (hU.preimage f)
  let : IsScalarTower A Y.functionField X.functionField := .of_algebraMap_eq fun a ↦
    (fraction_pull_section f (map_generic_of_dominant f) U a).symm
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr (by
    intro a b h
    apply (IsFractionRing.injective A Y.functionField)
    apply F.hom.injective
    change F (Y.germToFunctionField U a) = F (Y.germToFunctionField U b)
    rw [fraction_pull_section,fraction_pull_section]
    exact congrArg (fun c ↦ X.germToFunctionField V c) h)
  exact Module.Finite.of_isLocalization A B (nonZeroDivisors A)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
