module

public import TruthMines.Core.Geometry.EtaleMotives.RingedSiteCohomology
public import TruthMines.Core.Geometry.EtaleMotives.AdicDegreeZero
public import Mathlib.Algebra.Category.Ring.Limits

/-!
# Yoneda cup product on genuine adic cohomology

The actual continuous coefficient functions form a sheaf of rings. Its
underlying abelian sheaf is the existing coefficient sheaf, not a second
model of cohomology. Transport the Yoneda product using the exact
ringed-site comparison.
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

instance [Module.IsTorsionFree ℤ R] (U : X.ProEtᵒᵖ) :
    Module.IsTorsionFree ℤ ((adicCommRingSheaf R X).obj.obj U) := by
  change Module.IsTorsionFree ℤ (ULift.{u+1} C(U.unop.left,R))
  exact ⟨fun r hr x y eq => by
    ext p
    exact hr.isSMulRegular (show r • x.down p = r • y.down p from congrArg (fun a => a.down p) eq)⟩

instance : HasExt.{u+2} (SheafOfModules.{u+1} (asRingSheaf (adicCommRingSheaf R X))) :=
  HasExt.standard _

variable [Module.IsTorsionFree ℤ R]

def adicRingCohomologyEquiv (n : ℕ) :
    Ext.{u+2} (adicRingUnit R X) (adicRingUnit R X) n ≃+ CoeffCohomology R X n :=
  (moduleCohomologyEquiv (adicCommRingSheaf R X) (isTerminalProEt X) (adicRingUnit R X) n).trans
    { toFun := Sheaf.H.map (adicUnitAbIso R X).hom n
      invFun := Sheaf.H.map (adicUnitAbIso R X).inv n
      left_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
      right_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
      map_add' := by intros; apply _root_.map_add }

def adicCupAt {m n k : ℕ} (h : m+n=k) (x : CoeffCohomology R X m)
    (y : CoeffCohomology R X n) : CoeffCohomology R X k :=
  adicRingCohomologyEquiv R X k
    (((adicRingCohomologyEquiv R X m).symm x).comp ((adicRingCohomologyEquiv R X n).symm y) h)

abbrev adicCup {m n : ℕ} (x : CoeffCohomology R X m) (y : CoeffCohomology R X n) :=
  adicCupAt R X rfl x y

theorem adicCup_add_left {m n k : ℕ} (h : m+n=k) (x x' : CoeffCohomology R X m)
    (y : CoeffCohomology R X n) :
    adicCupAt R X h (x+x') y = adicCupAt R X h x y + adicCupAt R X h x' y := by
  simp [adicCupAt]

theorem adicCup_add_right {m n k : ℕ} (h : m+n=k) (x : CoeffCohomology R X m)
    (y y' : CoeffCohomology R X n) :
    adicCupAt R X h x (y+y') = adicCupAt R X h x y + adicCupAt R X h x y' := by
  simp [adicCupAt]

theorem adicCup_assoc {m n k mn nk t : ℕ} (hmn : m+n=mn) (hnk : n+k=nk)
    (ht : m+n+k=t) (x : CoeffCohomology R X m) (y : CoeffCohomology R X n)
    (z : CoeffCohomology R X k) :
    adicCupAt R X (show mn+k=t by omega) (adicCupAt R X hmn x y) z =
      adicCupAt R X (show m+nk=t by omega) x (adicCupAt R X hnk y z) := by
  simp only [adicCupAt, AddEquiv.symm_apply_apply]
  exact congrArg (adicRingCohomologyEquiv R X t) (Ext.comp_assoc _ _ _ hmn hnk ht)

def adicCupUnit : CoeffCohomology R X 0 :=
  adicRingCohomologyEquiv R X 0 (Ext.mk₀ (𝟙 (adicRingUnit R X)))

theorem adicCup_one_left {n : ℕ} (x : CoeffCohomology R X n) :
    adicCupAt R X (zero_add n) (adicCupUnit R X) x = x := by
  simp [adicCupAt, adicCupUnit]

theorem adicCup_one_right {n : ℕ} (x : CoeffCohomology R X n) :
    adicCupAt R X (add_zero n) x (adicCupUnit R X) = x := by
  simp [adicCupAt, adicCupUnit]

end Adic
end TruthMines.Core.Geometry.EtaleMotives
