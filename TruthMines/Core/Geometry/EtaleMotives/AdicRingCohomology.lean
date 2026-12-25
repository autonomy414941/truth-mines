module

public import TruthMines.Core.Geometry.EtaleMotives.RingedSiteCohomology
public import TruthMines.Core.Geometry.EtaleMotives.AdicDegreeZero
public import Mathlib.Algebra.Category.Ring.Limits

/-!
# Ringed-site comparison on genuine adic cohomology

The actual continuous coefficient functions form a sheaf of rings. Its
underlying abelian sheaf is the existing coefficient sheaf, not a second
model of cohomology. Apply the general ringed-site comparison in every
degree, including finite torsion and integral or rational adic coefficients.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry Abelian
open TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
universe u v w a b
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
def adicCommRingPresheaf (X : Scheme.{u}) : X.ProEtᵒᵖ ⥤ CommRingCat.{u+1} where
  obj U := CommRingCat.of (ULift.{u+1} C(U.unop.left,R))
  map f := CommRingCat.ofHom {
    toFun := fun a => ⟨a.down.comp f.unop.left.base.hom⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl }
  map_id U := by ext a x; rfl
  map_comp f g := by ext a x; rfl

def adicCommRingPresheafIso (X : Scheme.{u}) :
    adicCommRingPresheaf R X ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab ≅
      (adicCoeff R X).obj :=
  NatIso.ofComponents (fun U => Iso.refl _) (by intro U V f; ext x; rfl)

/-- The actual sheaf of continuous commutative-ring-valued functions on the pro-étale site. -/
def adicCommRingSheaf (X : Scheme.{u}) : Sheaf (Scheme.ProEt.topology X) CommRingCat.{u+1} :=
  ⟨adicCommRingPresheaf R X, by
    have h : Presheaf.IsSheaf (Scheme.ProEt.topology X)
        ((adicCommRingPresheaf R X ⋙ forget₂ CommRingCat RingCat) ⋙ forget₂ RingCat Ab) :=
      (Presheaf.isSheaf_of_iso_iff (adicCommRingPresheafIso R X)).2 (adicCoeff R X).property
    apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).2
    exact (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)).1 h⟩

section Adic
variable (X : Scheme.{u})

abbrev adicRingUnit := SheafOfModules.unit (asRingSheaf (adicCommRingSheaf R X))

def adicUnitAbIso :
    (SheafOfModules.toSheaf (asRingSheaf (adicCommRingSheaf R X))).obj (adicRingUnit R X) ≅
      adicCoeff R X :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (adicCommRingPresheafIso R X)

instance : HasExt.{u+2} (SheafOfModules.{u+1} (asRingSheaf (adicCommRingSheaf R X))) :=
  HasExt.standard _


/-- All-degree comparison for genuine pro-étale coefficient cohomology. -/
def adicRingCohomologyEquiv (n : ℕ) :
    Ext.{u+2} (adicRingUnit R X) (adicRingUnit R X) n ≃+ CoeffCohomology R X n :=
  (moduleCohomologyEquiv (adicCommRingSheaf R X) (adicRingUnit R X) n).trans
    { toFun := Sheaf.H.map (adicUnitAbIso R X).hom n
      invFun := Sheaf.H.map (adicUnitAbIso R X).inv n
      left_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
      right_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
      map_add' := by intros; apply _root_.map_add }

end Adic
end TruthMines.Core.Geometry.EtaleMotives
