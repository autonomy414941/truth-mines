module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahConormalKernel

/-! # The universal geometric first jet extension on the product scheme

The conormal morphism on the product uses diagonal restriction of forms.
Its linearity over the product structure sheaf uses square-zero, not an
equality of the two maps from the ambient ring to the thickening.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

private theorem reductionApp_triangle {T Z Y : Scheme.{u}} (s : T ⟶ Z) (i : Z ⟶ Y)
    (d : T ⟶ Y) (h : s ≫ i = d) (U : Y.Opens) (j : d ⁻¹ᵁ U ≤ s ⁻¹ᵁ (i ⁻¹ᵁ U))
    (x : Γ(Z, i ⁻¹ᵁ U)) :
    (((Scheme.Modules.pushforward i).map (ambientToStructure s) ≫
        (Scheme.Modules.pushforwardComp s i).hom.app _ ≫
        eqToHom (congrArg (fun g : T ⟶ Y =>
          (Scheme.Modules.pushforward g).obj (SheafOfModules.unit T.ringCatSheaf)) h)).val.app
            (op U)) x = s.appLE _ _ j x := by
  subst d
  change s.app (i ⁻¹ᵁ U) x = s.appLE (i ⁻¹ᵁ U) ((s ≫ i) ⁻¹ᵁ U) j x
  exact (ConcreteCategory.congr_hom s.appLE_eq_app x).symm

/-- The actual geometric augmentation on the product is the explicit map of
sections to the reduced diagonal on each arbitrary open of the product. -/
theorem geometricJetAugmentation_apply (U : (pullback f f).Opens)
    (x : Γ(geometricFirstNeighborhood f, firstNeighborhoodι f ⁻¹ᵁ U)) :
    (geometricJetAugmentation f).val.app (op U) x = ambientJetReduction f U x :=
  reductionApp_triangle _ _ _ (diagonalToFirstNeighborhood_ι f) U (ambientJetOpens f U).ge x

theorem sourceToAmbientJets_natural {V U : (pullback f f).Opens} (i : V ≤ U) :
    jetRes f (show pullback.diagonal f ⁻¹ᵁ V ≤ pullback.diagonal f ⁻¹ᵁ U from
      fun _ hx => i hx) ≫ (sourceToAmbientJets f V).hom =
      (sourceToAmbientJets f U).hom ≫ (geometricFirstNeighborhood f).presheaf.map
        (homOfLE (show firstNeighborhoodι f ⁻¹ᵁ V ≤ firstNeighborhoodι f ⁻¹ᵁ U from
          fun _ hx => i hx)).op := by
  change (geometricFirstNeighborhood f).presheaf.map _ ≫ (geometricFirstNeighborhood f).presheaf.map _ =
    (geometricFirstNeighborhood f).presheaf.map _ ≫ (geometricFirstNeighborhood f).presheaf.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

variable [IsAffine S] [Smooth f]

abbrev diagonalOneForms : (pullback f f).Modules :=
  (GlobalHKR.diagonalPushforward f).obj (ordinaryForms f 1)

theorem conormalReduction_zero_apply (V : X.Opens) (v : (ordinaryForms f 1).val.obj (op V)) :
    jetReduction f V ((ordinaryConormalToRightJets f).val.app (op V) v) = 0 := by
  exact congrArg (fun t : ordinaryForms f 1 ⟶ sourceUnit X => t.val.app (op V) v)
    (ordinaryConormal_reduction f)

/-- The conormal injection on an ambient open, linear over the ambient ring. -/
def ambientConormalApp (U : (pullback f f).Opens) :
    (diagonalOneForms f).val.obj (op U) ⟶ (geometricPrincipalParts f).val.obj (op U) := by
  let V := pullback.diagonal f ⁻¹ᵁ U
  let a := (ordinaryConormalToRightJets f).val.app (op V)
  let t := sourceToAmbientJets f U
  exact ModuleCat.ofHom (X := (diagonalOneForms f).val.obj (op U))
    (Y := (geometricPrincipalParts f).val.obj (op U))
    { toFun := fun x => t.hom (a x)
      map_add' := fun x y => (congrArg (fun z => t.hom z) (a.hom.map_add x y)).trans
        (t.hom.hom.map_add _ _)
      map_smul' := fun b x => by
        let v : (ordinaryForms f 1).val.obj (op V) := x
        let c : Γ(X,V) := (pullback.diagonal f).app U b
        have h := a.hom.map_smul c v
        exact (congrArg (fun z => t.hom z) h).trans
          (ambientScalars_agree_on_kernel f U b (a v) (conormalReduction_zero_apply f V v)).symm }

/-- The ambient map is built from actual restrictions of sections on the
support and commutes with restrictions before passing to Ext. -/
def geometricConormal : diagonalOneForms f ⟶ geometricPrincipalParts f := by
  refine ⟨{ app := fun U => ambientConormalApp f U.unop
            naturality := ?_ }⟩
  intro U V e
  let i := leOfHom e.unop
  let i' : pullback.diagonal f ⁻¹ᵁ V.unop ≤ pullback.diagonal f ⁻¹ᵁ U.unop := fun _ hx => i hx
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h₁ := PresheafOfModules.naturality_apply (ordinaryConormalToRightJets f).val
    (homOfLE i').op x
  have h₂ := ConcreteCategory.congr_hom (sourceToAmbientJets_natural f i)
    ((ordinaryConormalToRightJets f).val.app (op (pullback.diagonal f ⁻¹ᵁ U.unop)) x)
  exact (congrArg (fun y => (sourceToAmbientJets f V.unop).hom y) h₁).trans h₂

@[reassoc, simp] theorem geometricConormal_aug_zero :
    geometricConormal f ≫ geometricJetAugmentation f = 0 := by
  apply SheafOfModules.Hom.ext
  ext U x
  let V := pullback.diagonal f ⁻¹ᵁ U.unop
  let t := (ordinaryConormalToRightJets f).val.app (op V) x
  let y := (sourceToAmbientJets f U.unop).hom t
  change (geometricJetAugmentation f).val.app U y = 0
  exact (geometricJetAugmentation_apply f U.unop y).trans
    ((ConcreteCategory.congr_hom (sourceToAmbientJets_reduction f U.unop) t).trans
      (conormalReduction_zero_apply f V x))

/-- The map to the actual categorical kernel on the geometric fiber product. -/
def geometricConormalToKernel : diagonalOneForms f ⟶ kernel (geometricJetAugmentation f) :=
  kernel.lift _ (geometricConormal f) (geometricConormal_aug_zero f)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
