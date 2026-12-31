module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahGeometricJetIteration
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ScalarPrincipalPartsCoordinates

/-! # The two arrows of the actual scalar jet sequence over the ambient germs
Reduction and conormal are the prescribed maps on every source open. Their
ambient linearity uses the diagonal ring triangle and the square-zero ideal.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restriction of a first-neighborhood section to the reduced diagonal. -/
def sourceJetReduction : sourceJetRing f ⟶ X.sheaf :=
  ⟨{app := fun U => jetReduction f U.unop
    naturality := fun {_ _} e => jetReduction_res f (leOfHom e.unop)}⟩

theorem germJetReduction_triangle :
    germToSourceJetRing f ≫ sourceJetReduction f = inverseImageToStructure (pullback.diagonal f) := by
  let s := pullback.diagonal f
  let A := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base
  apply (A.homEquiv _ _).injective
  rw [A.homEquiv_unit, A.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    germToSourceJetRing_triangle, inverseImageToStructure_triangle]
  apply (fullyFaithfulSheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext U
  let W := U.unop
  let i := sourceToAmbientJets f W
  change ((firstNeighborhoodι f).app W ≫ i.inv) ≫ jetReduction f _ = (pullback.diagonal f).app W
  rw [← sourceToAmbientJets_reduction f W, Category.assoc, Iso.inv_hom_id_assoc,
    ambientJetReduction_comp]

/-- The actual germ quotient is linear for the entire ambient germ ring,
not just for the ring of the reduced diagonal. -/
def germJetReduction : geometricGermJetModule f ⟶
    (germRestriction (pullback.diagonal f)).obj (sourceUnit X) := by
  refine ⟨{app := fun U => ModuleCat.ofHom (X := (geometricGermJetModule f).val.obj U)
            (Y := ((germRestriction (pullback.diagonal f)).obj (sourceUnit X)).val.obj U)
            {toFun := fun x => jetReduction f U.unop x
             map_add' := fun x y => map_add (jetReduction f U.unop).hom x y
             map_smul' := ?_}
           naturality := ?_}⟩
  · rename_i U
    intro r x
    let j : jetsOver f U.unop := x
    let b : jetsOver f U.unop := (germToSourceJetRing f).hom.app U r
    let c : Γ(X,U.unop) := (inverseImageToStructure (pullback.diagonal f)).hom.app U r
    change jetReduction f U.unop (b * j) = c * jetReduction f U.unop j
    rw [map_mul]
    exact congrArg (· * jetReduction f U.unop j) (ConcreteCategory.congr_hom
      (congrArg (fun t => (show inverseImageStructureRing (pullback.diagonal f) ⟶ X.sheaf from t).hom.app U)
        (germJetReduction_triangle f)) r)
  · intro U V e
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (jetReduction_res f (leOfHom e.unop)) x

variable [Smooth f]

/-- The prescribed geometric conormal map is ambient-germ linear: the
difference of a germ and its reduced scalar lies in the square-zero ideal. -/
def germJetConormal : (germRestriction (pullback.diagonal f)).obj (ordinaryForms f 1) ⟶
    geometricGermJetModule f := by
  refine ⟨{app := fun U => ModuleCat.ofHom (X := ((germRestriction (pullback.diagonal f)).obj (ordinaryForms f 1)).val.obj U)
            (Y := (geometricGermJetModule f).val.obj U)
            {toFun := fun x => (ordinaryConormalToRightJets f).val.app U x
             map_add' := fun x y => ((ordinaryConormalToRightJets f).val.app U).hom.map_add x y
             map_smul' := ?_}
           naturality := ?_}⟩
  · rename_i U
    intro r x
    let c : Γ(X,U.unop) := (inverseImageToStructure (pullback.diagonal f)).hom.app U r
    let b : jetsOver f U.unop := (germToSourceJetRing f).hom.app U r
    let y := (ordinaryConormalToRightJets f).val.app U x
    have hb : jetReduction f U.unop b = c := ConcreteCategory.congr_hom
      (congrArg (fun t => (show inverseImageStructureRing (pullback.diagonal f) ⟶ X.sheaf from t).hom.app U)
        (germJetReduction_triangle f)) r
    have hz : b - rightScalars f U.unop c ∈ RingHom.ker (jetReduction f U.unop).hom := by
      change jetReduction f U.unop (b - rightScalars f U.unop c) = 0
      rw [map_sub, hb, sub_eq_zero]
      exact (ConcreteCategory.congr_hom (rightScalars_reduction f U.unop) c).symm
    have hy : y ∈ RingHom.ker (jetReduction f U.unop).hom := conormalReduction_zero_apply f U.unop x
    have hp := Ideal.mul_mem_mul hz hy
    rw [← pow_two, jetReduction_kernel_square f, Ideal.mem_bot, sub_mul, sub_eq_zero] at hp
    exact (((ordinaryConormalToRightJets f).val.app U).hom.map_smul c x).trans hp.symm
  · intro U V e
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact PresheafOfModules.naturality_apply (ordinaryConormalToRightJets f).val e x

theorem pushGermJetReduction :
    (pushAmbientGerms f).map (germJetReduction f) ≫
      ((schemeGermPushIso (pullback.diagonal f)).app (sourceUnit X)).hom =
      (geometricGermJetPushIso f).hom ≫ geometricJetAugmentation f := by
  apply SheafOfModules.Hom.ext
  ext U x
  change jetReduction f _ x = (geometricJetAugmentation f).val.app U ((sourceToAmbientJets f U.unop).hom x)
  rw [geometricJetAugmentation_apply]
  exact (ConcreteCategory.congr_hom (sourceToAmbientJets_reduction f U.unop) x).symm

theorem pushGermJetConormal :
    (pushAmbientGerms f).map (germJetConormal f) ≫ (geometricGermJetPushIso f).hom =
      ((schemeGermPushIso (pullback.diagonal f)).app (ordinaryForms f 1)).hom ≫ geometricConormal f := by
  apply SheafOfModules.Hom.ext
  ext U x
  rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
