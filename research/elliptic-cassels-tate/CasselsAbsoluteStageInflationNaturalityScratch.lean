import CasselsAbsoluteFiniteH2InflationScratch

open CategoryTheory Rep groupCohomology
open CasselsFiniteNativeGlueScratch CasselsAbsoluteFiniteTwoCocyclesScratch
open CasselsAbsoluteFiniteH2RepresentationScratch CasselsAbsoluteFiniteH2InflationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsAbsoluteStageInflationNaturalityScratch

variable {B : Type} [Field B] [CharZero B]

abbrev stageInclusion {E F : Stage B} (h : E.toIntermediateField ≤ F.toIntermediateField) :
    E →ₐ[B] F :=
  IntermediateField.inclusion h

def relativeStageRestriction {E F : Stage B} (h : E.toIntermediateField ≤ F.toIntermediateField) :
    Gal(F/B) →* Gal(E/B) :=
  letI : Algebra E F := (stageInclusion h).toAlgebra
  letI : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  AlgEquiv.restrictNormalHom E

def relativeStageCoefficient {E F : Stage B} (h : E.toIntermediateField ≤ F.toIntermediateField) :
    res (relativeStageRestriction h) (finiteStageUnitRep E) ⟶ finiteStageUnitRep F := by
  let : Algebra E F := (stageInclusion h).toAlgebra
  let : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine Rep.ofHom ⟨(Units.map (stageInclusion h).toRingHom.toMonoidHom).toAdditive.toIntLinearMap,?_⟩
  intro s
  apply LinearMap.ext
  intro a
  apply congrArg Additive.ofMul
  apply Units.ext
  exact s.restrictNormal_commutes E a.toMul.val

/-- Actual inflation between finite Galois stages of the fixed closure. -/
abbrev relativeStageH2Inflation {E F : Stage B}
    (h : E.toIntermediateField ≤ F.toIntermediateField) :
    H2 (finiteStageUnitRep E) ⟶ H2 (finiteStageUnitRep F) :=
  groupCohomology.map (relativeStageRestriction h) (relativeStageCoefficient h) 2

omit [CharZero B] in
theorem restrictStage_comp_actual {E F : Stage B} (h : E.toIntermediateField ≤ F.toIntermediateField)
    (s : GA B) : relativeStageRestriction h (stageRestriction F s) = stageRestriction E s := by
  let : Algebra E F := (stageInclusion h).toAlgebra
  let : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower E F (AlgebraicClosure B) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E F s).symm

theorem inflateStageTwo_naturality {E F : Stage B}
    (h : E.toIntermediateField ≤ F.toIntermediateField) (z : cocycles₂ (finiteStageUnitRep E))
    (s t : GA B) :
    inflateStageTwo F (mapCocycles₂ (relativeStageRestriction h) (relativeStageCoefficient h) z) s t =
      inflateStageTwo E z s t := by
  let f := relativeStageRestriction h
  let c := relativeStageCoefficient h
  let a : Additive Eˣ := z (f (stageRestriction F s), f (stageRestriction F t))
  let b : Additive Eˣ := z (stageRestriction E s, stageRestriction E t)
  have hab : a = b := congrArg (fun w : Gal(E/B) × Gal(E/B) => z w)
    (Prod.ext (restrictStage_comp_actual h s) (restrictStage_comp_actual h t))
  have hc : finiteStageUnitIncl F (c.hom a) = finiteStageUnitIncl E a := by
    apply congrArg Additive.ofMul
    apply Units.ext
    rfl
  exact hc.trans (congrArg (finiteStageUnitIncl E) hab)

private theorem finiteStageH2Class_naturality {E F : Stage B}
    (h : E.toIntermediateField ≤ F.toIntermediateField) (z : cocycles₂ (finiteStageUnitRep E)) :
    finiteStageH2Class F (mapCocycles₂ (relativeStageRestriction h) (relativeStageCoefficient h) z) =
      finiteStageH2Class E z := by
  let r := inflateStageTwo F (mapCocycles₂ (relativeStageRestriction h) (relativeStageCoefficient h) z)
  let s := inflateStageTwo E z
  have he : r = s := funext fun a => funext fun b => inflateStageTwo_naturality h z a b
  have hCongr (a b : GA B → GA B → AbsoluteUnitTop B)
      (ha : IsLocallyConstant (fun p : GA B × GA B => a p.1 p.2))
      (hb : IsLocallyConstant (fun p : GA B × GA B => b p.1 p.2))
      (hA : ∀ g h k : GA B, (AbsoluteUnitTop B).ρ g (a h k) - a (g*h) k +
        a g (h*k) - a g h = 0)
      (hB : ∀ g h k : GA B, (AbsoluteUnitTop B).ρ g (b h k) - b (g*h) k +
        b g (h*k) - b g h = 0)
      (hab : a = b) : nativeAbsoluteUnitClass a ha hA = nativeAbsoluteUnitClass b hb hB := by
    cases hab
    rfl
  exact hCongr r s _ _ _ _ he

/-- The injective native inflation into absolute H² factors through the
actual inflation to every larger finite Galois intermediate field. -/
theorem stageH2Inflation_naturality {E F : Stage B}
    (h : E.toIntermediateField ≤ F.toIntermediateField) (x : H2 (finiteStageUnitRep E)) :
    stageH2Inflation F (relativeStageH2Inflation h x) = stageH2Inflation E x := by
  induction x using H2_induction_on with
  | _ z =>
    change stageH2Inflation F ((groupCohomology.map (relativeStageRestriction h)
      (relativeStageCoefficient h) 2) (H2π (finiteStageUnitRep E) z)) =
      stageH2Inflation E (H2π (finiteStageUnitRep E) z)
    rw [H2π_comp_map_apply,stageH2Inflation_apply,stageH2Inflation_apply]
    exact finiteStageH2Class_naturality h z

#print axioms stageH2Inflation_naturality

end CasselsAbsoluteStageInflationNaturalityScratch
