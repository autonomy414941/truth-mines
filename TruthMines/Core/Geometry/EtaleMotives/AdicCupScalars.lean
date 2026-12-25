module

public import TruthMines.Core.Geometry.EtaleMotives.AdicRingCohomology

/-!
# Coefficient-linearity and degree-zero normalization

Scalar multiplication is performed by the constant section of the actual
coefficient ring, on every sheaf of modules. Its naturality makes the two
scalar actions on Ext agree. In degree zero the comparison evaluates a
unit endomorphism on one, so Yoneda composition is ordinary multiplication
of continuous functions.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
universe u
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable (X : Scheme.{u})

/-- The constant section of the coefficient ring on an actual object. -/
def adicScalarSection (r : R) (U : X.ProEtᵒᵖ) :
    (asRingSheaf (adicCommRingSheaf R X)).obj.obj U :=
  ULift.up (ContinuousMap.const U.unop.left r)

lemma adicScalarSection_map (r : R) {U V : X.ProEtᵒᵖ} (f : U ⟶ V) :
    (asRingSheaf (adicCommRingSheaf R X)).obj.map f (adicScalarSection R X r U) =
      adicScalarSection R X r V := by
  rfl

/-- Multiplication by a constant coefficient on all actual ringed-site modules. -/
def adicScalarModuleNat (r : R) :
    𝟭 (SheafOfModules.{u+1} (asRingSheaf (adicCommRingSheaf R X))) ⟶
    𝟭 (SheafOfModules.{u+1} (asRingSheaf (adicCommRingSheaf R X))) where
  app M := ⟨{
    app := fun U => ModuleCat.ofHom {
      toFun := fun x => adicScalarSection R X r U • x
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun a x => by
        change adicScalarSection R X r U • (a • x) = a • (adicScalarSection R X r U • x)
        have h : adicScalarSection R X r U * a = a * adicScalarSection R X r U := by
          let c : ULift.{u+1} C(U.unop.left,R) := adicScalarSection R X r U
          let b : ULift.{u+1} C(U.unop.left,R) := a
          exact @mul_comm (ULift.{u+1} C(U.unop.left,R)) _ c b
        rw [← mul_smul, ← mul_smul, h] }
    naturality := by
      intro U V f
      ext x
      change adicScalarSection R X r V • (M.val.map f x : M.val.obj V) =
        M.val.map f (adicScalarSection R X r U • x)
      rw [M.val.map_smul]
      rw [adicScalarSection_map] }⟩
  naturality := by
    intro M N f
    ext U x
    change adicScalarSection R X r U • f.val.app U x =
      f.val.app U (adicScalarSection R X r U • x)
    exact (map_smul _ _ _).symm

lemma adicScalar_forget (r : R) :
    (SheafOfModules.toSheaf (asRingSheaf (adicCommRingSheaf R X))).map
      ((adicScalarModuleNat R X r).app (adicRingUnit R X)) ≫ (adicUnitAbIso R X).hom =
    (adicUnitAbIso R X).hom ≫ coefficientScalar R X r := by
  ext U x
  let v : ULift.{u+1} C(U.unop.left,R) := x
  let c : ULift.{u+1} C(U.unop.left,R) := adicScalarSection R X r U
  change c * v = ULift.up (r • v.down)
  apply ULift.ext
  ext p
  rfl

variable [Module.IsTorsionFree ℤ R]

lemma adicRingCohomologyEquiv_scalar (r : R) (n : ℕ)
    (x : Ext.{u+2} (adicRingUnit R X) (adicRingUnit R X) n) :
    adicRingCohomologyEquiv R X n
      (x.comp (Ext.mk₀ ((adicScalarModuleNat R X r).app (adicRingUnit R X))) (add_zero n)) =
      r • adicRingCohomologyEquiv R X n x := by
  change Sheaf.H.map (adicUnitAbIso R X).hom n
    (moduleCohomologyEquiv (adicCommRingSheaf R X) (isTerminalProEt X) (adicRingUnit R X) n
      (x.comp (Ext.mk₀ ((adicScalarModuleNat R X r).app (adicRingUnit R X))) (add_zero n))) =
    Sheaf.H.map (coefficientScalar R X r) n
      (Sheaf.H.map (adicUnitAbIso R X).hom n
        (moduleCohomologyEquiv (adicCommRingSheaf R X) (isTerminalProEt X) (adicRingUnit R X) n x))
  rw [moduleCohomologyEquiv_postcomp, ← Sheaf.H.map_comp_apply,
    adicScalar_forget, Sheaf.H.map_comp_apply]

private lemma adicRingCohomologyEquiv_symm_scalar (r : R) (n : ℕ)
    (x : CoeffCohomology R X n) :
    (adicRingCohomologyEquiv R X n).symm (r • x) =
      ((adicRingCohomologyEquiv R X n).symm x).comp
        (Ext.mk₀ ((adicScalarModuleNat R X r).app (adicRingUnit R X))) (add_zero n) := by
  apply (adicRingCohomologyEquiv R X n).injective
  rw [AddEquiv.apply_symm_apply, adicRingCohomologyEquiv_scalar, AddEquiv.apply_symm_apply]

theorem adicCup_smul_right {m n k : ℕ} (h : m+n=k) (r : R)
    (x : CoeffCohomology R X m) (y : CoeffCohomology R X n) :
    adicCupAt R X h x (r • y) = r • adicCupAt R X h x y := by
  rw [adicCupAt, adicRingCohomologyEquiv_symm_scalar,
    ← Ext.comp_assoc_of_third_deg_zero, adicRingCohomologyEquiv_scalar]
  rfl

theorem adicCup_smul_left {m n k : ℕ} (h : m+n=k) (r : R)
    (x : CoeffCohomology R X m) (y : CoeffCohomology R X n) :
    adicCupAt R X h (r • x) y = r • adicCupAt R X h x y := by
  let e := (adicRingCohomologyEquiv R X m).symm x
  let e' := (adicRingCohomologyEquiv R X n).symm y
  let s := Ext.mk₀ ((adicScalarModuleNat R X r).app (adicRingUnit R X))
  have hs : e'.comp s (add_zero n) = s.comp e' (zero_add n) := by
    simpa only [Ext.id_mapExactFunctor] using
      Ext.mapExactFunctor_comp_mk₀_natTransApp e' (adicScalarModuleNat R X r)
  rw [adicCupAt, adicRingCohomologyEquiv_symm_scalar]
  change adicRingCohomologyEquiv R X k ((e.comp s (add_zero m)).comp e' h) = _
  rw [Ext.comp_assoc_of_second_deg_zero, ← hs, ← Ext.comp_assoc_of_third_deg_zero,
    adicRingCohomologyEquiv_scalar]
  rfl

/-- The canonical bilinear map on genuine cohomology. -/
def adicCupLinear {m n k : ℕ} (h : m+n=k) :
    CoeffCohomology R X m →ₗ[R] CoeffCohomology R X n →ₗ[R] CoeffCohomology R X k where
  toFun x := {
    toFun := adicCupAt R X h x
    map_add' := adicCup_add_right R X h x
    map_smul' := fun r y => adicCup_smul_right R X h r x y }
  map_add' := by
    intro x y
    ext z
    exact adicCup_add_left R X h x y z
  map_smul' := by
    intro r x
    ext y
    exact adicCup_smul_left R X h r x y

end TruthMines.Core.Geometry.EtaleMotives
