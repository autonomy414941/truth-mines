module

public import TruthMines.Core.Geometry.EtaleMotives.IntegerModuleExtension
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Ringed-site cohomology as Ext

For a sheaf of commutative rings with torsion-free sections, induction
of integers followed by module sheafification is exact. The resulting
adjunction identifies the actual abelian-sheaf cohomology of a module
with Ext from the ringed-site unit, naturally in the module argument.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Functor Limits Opposite Abelian
open TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
universe u v w a b
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Ringed
variable {D : Type (u+1)} [Category.{u} D] {J : GrothendieckTopology D}
variable [HasSheafify J Ab.{u+1}] [J.WEqualsLocallyBijective Ab.{u+1}]
variable (T : Sheaf J RingCat.{u+1})

abbrev moduleSheafify :=
  PresheafOfModules.sheafification.{u+1} (𝟙 T.obj)

abbrev moduleSheafifyAdj : moduleSheafify T ⊣ SheafOfModules.forget.{u+1} T :=
  PresheafOfModules.sheafificationAdjunction (𝟙 T.obj)

local instance moduleSheafify_additive : (moduleSheafify T).Additive :=
  (moduleSheafifyAdj T).left_adjoint_additive

/-- Forgetting module structure commutes with finite colimits of sheaves.
Unlike the topological-space case, the site here need not be a category of opens. -/
theorem ringedSite_toAb_finiteColimits : PreservesFiniteColimits (SheafOfModules.toSheaf.{u+1} T) where
  preservesFiniteColimits K _ _ := by
    constructor
    intro F
    let G := SheafOfModules.toSheaf.{u+1} T
    let E := SheafOfModules.forget.{u+1} T
    let L := moduleSheafify T
    have : PreservesFiniteColimits (L ⋙ G) :=
      preservesFiniteColimits_of_natIso (PresheafOfModules.sheafificationCompToSheaf (𝟙 T.obj)).symm
    have : PreservesColimit ((F ⋙ E) ⋙ L) G :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit (F ⋙ E)))
        (isColimitOfPreserves (L ⋙ G) (colimit.isColimit (F ⋙ E)))
    let e : ((F ⋙ E) ⋙ L) ≅ F :=
      Functor.isoWhiskerLeft F (asIso (moduleSheafifyAdj T).counit) ≪≫ Functor.rightUnitor F
    exact preservesColimit_of_iso_diagram G e

attribute [local instance] ringedSite_toAb_finiteColimits

variable (S : Sheaf J CommRingCat.{u+1}) [J.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]

abbrev asRingSheaf := (sheafCompose J (forget₂ CommRingCat RingCat)).obj S

def sheafInduced : Sheaf J Ab.{u+1} ⥤ SheafOfModules.{u+1} (asRingSheaf S) :=
  sheafToPresheaf J Ab ⋙ lowExtension S.obj ⋙ moduleSheafify (asRingSheaf S)

def sheafInducedAdj : sheafInduced S ⊣ SheafOfModules.toSheaf.{u+1} (asRingSheaf S) :=
  ((lowExtensionAdj S.obj).comp (moduleSheafifyAdj (asRingSheaf S))).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J Ab) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

instance : (sheafInduced S).IsLeftAdjoint := (sheafInducedAdj S).isLeftAdjoint

instance [∀ U : Dᵒᵖ, Module.IsTorsionFree ℤ (S.obj.obj U)] :
    PreservesFiniteLimits (sheafInduced S) := by
  unfold sheafInduced
  infer_instance

instance : (sheafInduced S).Additive := (sheafInducedAdj S).left_adjoint_additive

variable {V : D} (hV : IsTerminal V)

def moduleSectionsAtEquiv (M : SheafOfModules.{u+1} (asRingSheaf S)) :
    M.sections ≃ M.val.obj (op V) where
  toFun s := s.val (op V)
  invFun x := M.val.sectionsMk (fun U => M.val.map (hV.from U.unop).op x) (by
    intro U W f
    rw [← M.val.map_comp_apply]
    have h : (hV.from U.unop).op ≫ f = (hV.from W.unop).op := by
      apply Quiver.Hom.unop_inj
      exact hV.hom_ext _ _
    rw [h])
  left_inv s := by
    apply PresheafOfModules.sections_ext
    intro U
    exact PresheafOfModules.sections_property s _
  right_inv x := by
    change M.val.map (hV.from V).op x = x
    rw [hV.from_self, op_id, M.val.map_id]
    rfl

def moduleUnitHomAt (M : SheafOfModules.{u+1} (asRingSheaf S)) :
    (SheafOfModules.unit (asRingSheaf S) ⟶ M) ≃ M.val.obj (op V) :=
  M.unitHomEquiv.trans (moduleSectionsAtEquiv S hV M)

abbrev constantIntegerSheaf :=
  (constantSheaf J Ab.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))

def inducedGeneratorHomAt (M : SheafOfModules.{u+1} (asRingSheaf S)) :
    ((sheafInduced S).obj (constantIntegerSheaf (J := J)) ⟶ M) ≃ M.val.obj (op V) :=
  ((sheafInducedAdj S).homEquiv _ M).trans
    (((constantSheafAdj J Ab.{u+1} hV).homEquiv _ _).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv)

theorem inducedGeneratorHomAt_natural {M N : SheafOfModules.{u+1} (asRingSheaf S)}
    (f : (sheafInduced S).obj (constantIntegerSheaf (J := J)) ⟶ M) (g : M ⟶ N) :
    inducedGeneratorHomAt S hV N (f ≫ g) =
      g.val.app (op V) (inducedGeneratorHomAt S hV M f) := by
  have h := congrArg ((constantSheafAdj J Ab.{u+1} hV).homEquiv _ _)
    ((sheafInducedAdj S).homEquiv_naturality_right f g)
  have h' := (constantSheafAdj J Ab.{u+1} hV).homEquiv_naturality_right
    ((sheafInducedAdj S).homEquiv _ _ f) ((SheafOfModules.toSheaf (asRingSheaf S)).map g)
  exact congr($(h.trans h') (ULift.up 1))

theorem moduleUnitHomAt_natural {M N : SheafOfModules.{u+1} (asRingSheaf S)}
    (f : SheafOfModules.unit (asRingSheaf S) ⟶ M) (g : M ⟶ N) :
    moduleUnitHomAt S hV N (f ≫ g) =
      g.val.app (op V) (moduleUnitHomAt S hV M f) := rfl

def inducedGeneratorHomEquiv (M : SheafOfModules.{u+1} (asRingSheaf S)) :
    ((sheafInduced S).obj (constantIntegerSheaf (J := J)) ⟶ M) ≃
      (SheafOfModules.unit (asRingSheaf S) ⟶ M) :=
  (inducedGeneratorHomAt S hV M).trans (moduleUnitHomAt S hV M).symm

theorem inducedGeneratorHomEquiv_natural {M N : SheafOfModules.{u+1} (asRingSheaf S)}
    (f : (sheafInduced S).obj (constantIntegerSheaf (J := J)) ⟶ M) (g : M ⟶ N) :
    inducedGeneratorHomEquiv S hV N (f ≫ g) = inducedGeneratorHomEquiv S hV M f ≫ g := by
  apply (moduleUnitHomAt S hV N).injective
  rw [moduleUnitHomAt_natural]
  simp only [inducedGeneratorHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact inducedGeneratorHomAt_natural S hV f g

def inducedGeneratorIso :
    (sheafInduced S).obj (constantIntegerSheaf (J := J)) ≅ SheafOfModules.unit (asRingSheaf S) where
  hom := (inducedGeneratorHomEquiv S hV _).symm (𝟙 _)
  inv := inducedGeneratorHomEquiv S hV _ (𝟙 _)
  hom_inv_id := by
    apply (inducedGeneratorHomEquiv S hV _).injective
    rw [inducedGeneratorHomEquiv_natural]
    simp
  inv_hom_id := by
    have h := inducedGeneratorHomEquiv_natural S hV
      (𝟙 ((sheafInduced S).obj (constantIntegerSheaf (J := J))))
      ((inducedGeneratorHomEquiv S hV _).symm (𝟙 (SheafOfModules.unit (asRingSheaf S))))
    simpa only [Category.id_comp, Equiv.apply_symm_apply] using h.symm

/-- The canonical integer-to-unit morphism whose adjoint identifies the
induced constant generator with the rank-one free module sheaf. -/
def moduleGeneratorToAb :
    constantIntegerSheaf (J := J) ⟶ (SheafOfModules.toSheaf (asRingSheaf S)).obj
      (SheafOfModules.unit (asRingSheaf S)) :=
  (sheafInducedAdj S).homEquiv _ _ (inducedGeneratorIso S hV).hom

theorem moduleGeneratorToAb_one :
    ((constantSheafAdj J Ab.{u+1} hV).homEquiv _ _ (moduleGeneratorToAb S hV)) (ULift.up 1) =
      (1 : (asRingSheaf S).obj.obj (op V)) := by
  have h := (inducedGeneratorHomEquiv S hV
    (SheafOfModules.unit (asRingSheaf S))).apply_symm_apply (𝟙 _)
  change inducedGeneratorHomEquiv S hV _ (inducedGeneratorIso S hV).hom = 𝟙 _ at h
  have h' := congrArg (moduleUnitHomAt S hV _) h
  simp only [inducedGeneratorHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at h'
  change inducedGeneratorHomAt S hV _ (inducedGeneratorIso S hV).hom =
    moduleUnitHomAt S hV _ (𝟙 (SheafOfModules.unit (asRingSheaf S)))
  exact h'

section ExtComparison
variable [∀ U : Dᵒᵖ, Module.IsTorsionFree ℤ (S.obj.obj U)]
variable [HasExt.{a} (Sheaf J Ab.{u+1})] [HasExt.{b} (SheafOfModules.{u+1} (asRingSheaf S))]

def moduleCohomologyEquiv (M : SheafOfModules.{u+1} (asRingSheaf S)) (n : ℕ) :
    Ext.{b} (SheafOfModules.unit (asRingSheaf S)) M n ≃+
      ((SheafOfModules.toSheaf (asRingSheaf S)).obj M).H n :=
  (({
    toFun := fun x => (Ext.mk₀ (inducedGeneratorIso S hV).hom).comp x (zero_add n)
    invFun := fun x => (Ext.mk₀ (inducedGeneratorIso S hV).inv).comp x (zero_add n)
    left_inv := by intro x; simp [Ext.mk₀_comp_mk₀_assoc]
    right_inv := by intro x; simp [Ext.mk₀_comp_mk₀_assoc]
    map_add' := by intro x y; rw [Ext.comp_add]
  } : Ext.{b} (SheafOfModules.unit (asRingSheaf S)) M n ≃+
      Ext.{b} ((sheafInduced S).obj (constantIntegerSheaf (J := J))) M n)).trans
        (sheafInducedAdj S).extEquiv
theorem moduleCohomologyEquiv_postcomp {M N : SheafOfModules.{u+1} (asRingSheaf S)}
    (g : M ⟶ N) (n : ℕ) (x : Ext.{b} (SheafOfModules.unit (asRingSheaf S)) M n) :
    moduleCohomologyEquiv S hV N n (x.comp (Ext.mk₀ g) (add_zero n)) =
      Sheaf.H.map ((SheafOfModules.toSheaf (asRingSheaf S)).map g) n
        (moduleCohomologyEquiv S hV M n x) := by
  change (sheafInducedAdj S).extEquiv
    ((Ext.mk₀ (inducedGeneratorIso S hV).hom).comp (x.comp (Ext.mk₀ g) (add_zero n)) (zero_add n)) =
    ((sheafInducedAdj S).extEquiv
      ((Ext.mk₀ (inducedGeneratorIso S hV).hom).comp x (zero_add n))).comp
        (Ext.mk₀ ((SheafOfModules.toSheaf (asRingSheaf S)).map g)) (add_zero n)
  rw [← Ext.comp_assoc_of_third_deg_zero, Adjunction.extEquiv_naturality_right₀]

/-- The comparison is exactly the forgetful Ext map, normalized by the
genuine integer-to-unit morphism. -/
theorem moduleCohomologyEquiv_apply (M : SheafOfModules.{u+1} (asRingSheaf S)) (n : ℕ)
    (x : Ext.{b} (SheafOfModules.unit (asRingSheaf S)) M n) :
    moduleCohomologyEquiv S hV M n x =
      (Ext.mk₀ (moduleGeneratorToAb S hV)).comp
        (x.mapExactFunctor (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add n) := by
  change (sheafInducedAdj S).extEquiv
    ((Ext.mk₀ (inducedGeneratorIso S hV).hom).comp x (zero_add n)) = _
  rw [Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

/-- In degree zero, the cohomology comparison is evaluation on one. -/
theorem moduleCohomologyEquiv_degreeZero {M : SheafOfModules.{u+1} (asRingSheaf S)}
    (f : SheafOfModules.unit (asRingSheaf S) ⟶ M) :
    Sheaf.H.equiv₀ ((SheafOfModules.toSheaf (asRingSheaf S)).obj M) hV
      (moduleCohomologyEquiv S hV M 0 (Ext.mk₀ f)) =
      f.val.app (op V) (1 : (asRingSheaf S).obj.obj (op V)) := by
  rw [moduleCohomologyEquiv_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  rw [Sheaf.H.equiv₀]
  simp only [AddEquiv.trans_apply, ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]
  change ((constantSheafAdj J Ab.{u+1} hV).homEquiv _ _
    (moduleGeneratorToAb S hV ≫ (SheafOfModules.toSheaf (asRingSheaf S)).map f))
      (ULift.up 1) = _
  rw [Adjunction.homEquiv_naturality_right]
  change f.val.app _ _ = _
  exact congrArg (fun x : (SheafOfModules.unit (asRingSheaf S)).val.obj (op V) =>
    f.val.app (op V) x) (moduleGeneratorToAb_one S hV)

end ExtComparison
end Ringed


end TruthMines.Core.Geometry.EtaleMotives
