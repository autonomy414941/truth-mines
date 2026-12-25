module

public import TruthMines.Core.Geometry.EtaleMotives.AdicRingCohomology

/-!
# Compatibility with ordinary global functions

The degree-zero Yoneda product on the actual coefficient cohomology is
the pointwise product of continuous functions under the already existing
global-sections comparison. This also determines the unit.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
universe u
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable [Module.IsTorsionFree ℤ R]
variable (X : Scheme.{u})

theorem adicRingCohomologyEquiv_degreeZero
    (f : adicRingUnit R X ⟶ adicRingUnit R X) :
    cohomZeroEquiv R X (adicRingCohomologyEquiv R X 0 (Ext.mk₀ f)) =
      (show ULift.{u+1} C(X,R) from
        f.val.app (op (terminalProEt X))
          (1 : (asRingSheaf (adicCommRingSheaf R X)).obj.obj (op (terminalProEt X)))).down := by
  let S := adicCommRingSheaf R X
  let hV := isTerminalProEt X
  let e := adicUnitAbIso R X
  let z := moduleCohomologyEquiv S hV (adicRingUnit R X) 0 (Ext.mk₀ f)
  change (Sheaf.H.equiv₀ (adicCoeff R X) hV (Sheaf.H.map e.hom 0 z)).down = _
  rw [← Sheaf.H.equiv₀_naturality (hT := hV) (f := e.hom) z]
  have hw := moduleCohomologyEquiv_degreeZero S hV f
  change (e.hom.hom.app (op (terminalProEt X)) (Sheaf.H.equiv₀ _ hV z)).down = _
  exact congrArg (fun x : (adicRingUnit R X).val.obj (op (terminalProEt X)) =>
    (show ULift.{u+1} C(X,R) from x).down) hw

@[simp]
theorem cohomZeroEquiv_cupUnit :
    cohomZeroEquiv R X (adicCupUnit R X) = 1 := by
  rw [adicCupUnit, adicRingCohomologyEquiv_degreeZero]
  rfl

/-- In degree zero the product is exactly the pointwise ring operation. -/
theorem cohomZeroEquiv_cup (x y : CoeffCohomology R X 0) :
    cohomZeroEquiv R X (adicCup R X x y) =
      cohomZeroEquiv R X x * cohomZeroEquiv R X y := by
  obtain ⟨a, rfl⟩ := (adicRingCohomologyEquiv R X 0).surjective x
  obtain ⟨b, rfl⟩ := (adicRingCohomologyEquiv R X 0).surjective y
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
  simp only [adicCup, adicCupAt, AddEquiv.symm_apply_apply, Ext.mk₀_comp_mk₀]
  change cohomZeroEquiv R X (adicRingCohomologyEquiv R X 0 (Ext.mk₀ (f ≫ g))) =
    cohomZeroEquiv R X (adicRingCohomologyEquiv R X 0 (Ext.mk₀ f)) *
      cohomZeroEquiv R X (adicRingCohomologyEquiv R X 0 (Ext.mk₀ g))
  rw [adicRingCohomologyEquiv_degreeZero, adicRingCohomologyEquiv_degreeZero,
    adicRingCohomologyEquiv_degreeZero]
  let U := op (terminalProEt X)
  let one : (asRingSheaf (adicCommRingSheaf R X)).obj.obj U := 1
  let z : (asRingSheaf (adicCommRingSheaf R X)).obj.obj U := f.val.app U one
  have hw : g.val.app U z = z • g.val.app U one := by
    rw [← map_smul]
    change g.val.app U z = g.val.app U (z * 1)
    rw [mul_one]
  change (show ULift.{u+1} C(X,R) from g.val.app U z).down = _
  exact congrArg (fun t : (adicRingUnit R X).val.obj U =>
    (show ULift.{u+1} C(X,R) from t).down) hw

/-- Every scheme pullback preserves the global cohomological unit. -/
@[simp] theorem cohomPullback_adicCupUnit {Y : Scheme.{u}} (f : X ⟶ Y) :
    cohomPullback R f 0 (adicCupUnit R Y) = adicCupUnit R X := by
  apply (cohomZeroEquiv R X).injective
  rw [cohomZeroEquiv_natural, cohomZeroEquiv_cupUnit, cohomZeroEquiv_cupUnit]
  rfl

end TruthMines.Core.Geometry.EtaleMotives
