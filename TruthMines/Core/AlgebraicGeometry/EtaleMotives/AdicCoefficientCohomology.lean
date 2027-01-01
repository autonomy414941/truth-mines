module
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

/-!
# Topological coefficient sheaves and their cohomology

The sheaf of continuous functions into a topological coefficient ring is
the one on Mathlib's small pro-étale site. Scalar multiplication on its
sections induces scalar multiplication on each Ext cohomology group.
For integral adic coefficients this is definitionally the Mathlib sheaf
and cohomology; rational coefficients use the actual adic field.

Reference: Bhatt–Scholze, The pro-étale topology for schemes, §6.8.
-/

@[expose] public section
open CategoryTheory Limits Opposite
open _root_.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

section
variable (R : Type) [AddCommGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R]

/-- Topological coefficients on the native small pro-étale site. -/
abbrev topologicalCoeff (X : Scheme.{u}) : Sheaf (Scheme.ProEt.topology X) Ab.{u} :=
  ((Scheme.ProEt.forget X ⋙ Over.forget _).sheafPushforwardContinuous _ _ Scheme.proetaleTopology).obj
    ⟨continuousMapPresheafAb R,
      .of_le Scheme.proetaleTopology_le_fpqcTopology
        (isSheaf_fpqcTopology_continuousMapPresheafAb R)⟩

abbrev adicCoeff (X : Scheme.{u}) : Sheaf (Scheme.ProEt.topology X) Ab.{u+1} :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{u+1}).obj (topologicalCoeff R X)
end

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Sheaf cohomology with topological coefficients. -/
abbrev CoeffCohomology (X : Scheme.{u}) (n : ℕ) : Type (u+1) := (adicCoeff R X).H n

def coefficientScalar (X : Scheme.{u}) (r : R) : adicCoeff R X ⟶ adicCoeff R X :=
  ⟨{
    app := fun U => by
      change AddCommGrpCat.of (ULift.{u+1} C(U.unop.left, R)) ⟶
        AddCommGrpCat.of (ULift.{u+1} C(U.unop.left, R))
      exact AddCommGrpCat.ofHom
        { toFun := fun a => ⟨r • a.down⟩
          map_zero' := by change ULift.up (r • (0 : C(U.unop.left, R))) = _; rw [smul_zero]; rfl
          map_add' := fun a b => by
            change ULift.up (r • (a.down + b.down)) = ULift.up (r • a.down + r • b.down)
            rw [smul_add] }
    naturality := by
      intro U V f
      ext x
      rfl
  }⟩

lemma coefficientScalar_one (X : Scheme.{u}) :
    coefficientScalar R X 1 = 𝟙 _ := by
  ext U x
  change ULift.{u+1} C(U.unop.left, R) at x
  change ULift.up (1 • (x.down : C(U.unop.left, R))) = x
  rw [one_smul]

lemma coefficientScalar_zero (X : Scheme.{u}) :
    coefficientScalar R X 0 = 0 := by
  ext U x
  change ULift.{u+1} C(U.unop.left, R) at x
  change ULift.up (0 • (x.down : C(U.unop.left, R))) = ULift.up 0
  rw [zero_smul]

lemma coefficientScalar_add (X : Scheme.{u}) (r s : R) :
    coefficientScalar R X (r+s) = coefficientScalar R X r + coefficientScalar R X s := by
  ext U x
  change ULift.{u+1} C(U.unop.left, R) at x
  change ULift.up ((r+s) • (x.down : C(U.unop.left, R))) = ULift.up (r • (x.down : C(U.unop.left, R)) + s • (x.down : C(U.unop.left, R)))
  rw [add_smul]

lemma coefficientScalar_mul (X : Scheme.{u}) (r s : R) :
    coefficientScalar R X (r*s) = coefficientScalar R X s ≫ coefficientScalar R X r := by
  ext U x
  change ULift.{u+1} C(U.unop.left, R) at x
  change ULift.up ((r*s) • (x.down : C(U.unop.left, R))) = ULift.up (r • (s • (x.down : C(U.unop.left, R))))
  rw [mul_smul]

noncomputable instance (X : Scheme.{u}) (n : ℕ) : Module R (CoeffCohomology R X n) where
  smul r x := Sheaf.H.map (coefficientScalar R X r) n x
  one_smul x := by change Sheaf.H.map (coefficientScalar R X 1) n x = x; simp [coefficientScalar_one]
  mul_smul r s x := by change Sheaf.H.map (coefficientScalar R X (r*s)) n x = _; rw [coefficientScalar_mul, Sheaf.H.map_comp_apply]; rfl
  smul_zero r := map_zero _
  smul_add r x y := map_add _ _ _
  add_smul r s x := by change Sheaf.H.map (coefficientScalar R X (r+s)) n x = _; rw [coefficientScalar_add, Sheaf.H.map_add_apply]; rfl
  zero_smul x := by
    change Sheaf.H.map (coefficientScalar R X 0) n x = 0
    rw [coefficientScalar_zero, Sheaf.H.map_apply, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime] (n : ℕ)
theorem integralCoefficient_eq_native : topologicalCoeff ℤ_[l] X = X.ellAdicSheaf l := rfl
theorem integralCohomology_eq_native : CoeffCohomology ℤ_[l] X n = X.EllAdicCohomology l n := rfl

/-- Integral adic cohomology carries its scalar action induced by the native coefficient sheaf. -/
instance nativeIntegralModule : Module ℤ_[l] (X.EllAdicCohomology l n) :=
  inferInstanceAs (Module ℤ_[l] (CoeffCohomology ℤ_[l] X n))

/-- Rational adic cohomology is computed with the actual topological field coefficient sheaf. -/
abbrev RationalEllAdicCohomology := CoeffCohomology ℚ_[l] X n
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
