module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahJetSections
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahSquareZero

/-! # Transport from the source to the support of the diagonal jets

The first neighborhood and its reduction have the same topological support,
but the two ambient scalar actions need not agree on the jet ring. They
agree on its augmentation ideal precisely because this ideal is square-zero.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

theorem ambientJetSupport (U : (pullback f f).Opens) :
    firstNeighborhoodι f ⁻¹ᵁ U = firstJetRight f ⁻¹ᵁ (pullback.diagonal f ⁻¹ᵁ U) := by
  ext z
  obtain ⟨x, rfl⟩ := diagonalToFirstNeighborhood_surjective f z
  have h := congrArg (fun t : X ⟶ pullback f f => t x) (diagonalToFirstNeighborhood_ι f)
  have k := congrArg (fun t : X ⟶ X => t x) (diagonalToFirstNeighborhood_right f)
  change firstNeighborhoodι f (diagonalToFirstNeighborhood f x) = pullback.diagonal f x at h
  change firstJetRight f (diagonalToFirstNeighborhood f x) = x at k
  exact iff_of_eq (congrArg U.1 (h.trans (congrArg (pullback.diagonal f) k).symm))

/-- The identification of section rings here uses only equality of opens
inside the thickening; it does not identify scheme morphisms. -/
def sourceToAmbientJets (U : (pullback f f).Opens) :
    jetsOver f (pullback.diagonal f ⁻¹ᵁ U) ≅
      Γ(geometricFirstNeighborhood f, firstNeighborhoodι f ⁻¹ᵁ U) :=
  (geometricFirstNeighborhood f).presheaf.mapIso (eqToIso (ambientJetSupport f U)).op

@[reassoc] theorem sourceToAmbientJets_reduction (U : (pullback f f).Opens) :
    (sourceToAmbientJets f U).hom ≫ ambientJetReduction f U =
      jetReduction f (pullback.diagonal f ⁻¹ᵁ U) := by
  change (geometricFirstNeighborhood f).presheaf.map (eqToHom (ambientJetSupport f U)).op ≫
    (diagonalToFirstNeighborhood f).appLE _ _ _ = _
  rw [Scheme.Hom.map_appLE]
  rfl

/-- An ambient ring element acting directly on jets, or through its
diagonal restriction and the right endpoint, differs by an element of the
square-zero augmentation ideal. -/
theorem ambientScalarDifference_in_kernel (U : (pullback f f).Opens)
    (a : Γ(pullback f f, U)) :
    ambientJetReduction f U ((firstNeighborhoodι f).app U a -
      (sourceToAmbientJets f U).hom
        (rightScalars f _ ((pullback.diagonal f).app U a))) = 0 := by
  rw [map_sub, sub_eq_zero]
  exact (ConcreteCategory.congr_hom (ambientJetReduction_comp f U) a).trans
    ((ConcreteCategory.congr_hom (rightScalars_reduction f _) ((pullback.diagonal f).app U a)).symm.trans
      (ConcreteCategory.congr_hom (sourceToAmbientJets_reduction f U)
        (rightScalars f _ ((pullback.diagonal f).app U a))).symm)

/-- On the actual kernel the two scalar actions agree on every ambient open.
This is the linearity needed to push source one-forms into ambient jets. -/
theorem ambientScalars_agree_on_kernel (U : (pullback f f).Opens)
    (a : Γ(pullback f f, U)) (x : jetsOver f (pullback.diagonal f ⁻¹ᵁ U))
    (hx : jetReduction f _ x = 0) :
    (firstNeighborhoodι f).app U a * (sourceToAmbientJets f U).hom x =
      (sourceToAmbientJets f U).hom
        (rightScalars f _ ((pullback.diagonal f).app U a) * x) := by
  rw [map_mul, ← sub_eq_zero, ← sub_mul]
  exact ambientJetKernel_mul_eq_zero_on_open f U _ _ (ambientScalarDifference_in_kernel f U a)
    ((ConcreteCategory.congr_hom (sourceToAmbientJets_reduction f U) x).trans hx)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
