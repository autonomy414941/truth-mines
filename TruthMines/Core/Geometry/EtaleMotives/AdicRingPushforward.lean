module

public import TruthMines.Core.Geometry.EtaleMotives.AdicRingCohomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Actual ringed-site transport along a scheme isomorphism

Under a scheme isomorphism, the native base-change functor on the
pro-étale site has inverse base change. The continuous coefficient maps
are isomorphisms on each object, so the corresponding module direct
image is exact and transports the unit and its Yoneda powers.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
universe u
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The actual ringed-site morphism on sections, with the same underlying
coefficient comparison as the existing abelian sheaf. -/
def adicRingToPush :
    asRingSheaf (adicCommRingSheaf R Y) ⟶
      ((proBase f).sheafPushforwardContinuous RingCat.{u+1} _ _).obj
        (asRingSheaf (adicCommRingSheaf R X)) :=
  ⟨{
    app U := RingCat.ofHom {
      toFun := fun a => ⟨a.down.comp (pullback.fst U.unop.hom f).base.hom⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
    naturality := by
      intro U V g
      ext a
      have h := (coefficientToPush R f).hom.naturality g
      exact congr($(h) a) }⟩

abbrev adicModulePush :=
  SheafOfModules.pushforward.{u+1} (adicRingToPush R f)

instance : (adicModulePush R f).Additive where
  map_add := rfl

local instance : ∀ Z : Scheme.{u}, PreservesFiniteColimits
    (SheafOfModules.toSheaf.{u+1} (asRingSheaf (adicCommRingSheaf R Z))) :=
  fun Z => ringedSite_toAb_finiteColimits _

local instance : ∀ Z : Scheme.{u},
    (SheafOfModules.toSheaf.{u+1} (asRingSheaf (adicCommRingSheaf R Z))).Additive :=
  fun Z => ⟨fun {_ _} _ _ => rfl⟩

variable [IsIso f]

/-- Base change by the inverse scheme isomorphism supplies an actual
inverse on the abelian-sheaf category. -/
def proEtalePushEquivalence : proAb X ≌ proAb Y :=
  CategoryTheory.Equivalence.mk (pushImage f) (pushImage (inv f))
    ((pushComp f (inv f)) ≪≫
      eqToIso (congrArg pushImage (IsIso.hom_inv_id f)) ≪≫ pushId X).symm
    ((pushComp (inv f) f) ≪≫
      eqToIso (congrArg pushImage (IsIso.inv_hom_id f)) ≪≫ pushId Y)

local instance pushImage_equiv : (pushImage f).IsEquivalence :=
  (proEtalePushEquivalence f).isEquivalence_functor

local instance pushImage_additive : (pushImage f).Additive where
  map_add := rfl

instance coefficientToPush_iso : IsIso (coefficientToPush R f) := by
  let G := sheafToPresheaf (Scheme.ProEt.topology Y) Ab.{u+1}
  have : IsIso (G.map (coefficientToPush R f)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    change IsIso ((continuousMapPresheafAb R ⋙ AddCommGrpCat.uliftFunctor.{u+1}).map
      (pullback.fst U.unop.hom f).op)
    infer_instance
  exact isIso_of_reflects_iso _ G

/-- The ringed-site direct image for an isomorphism of schemes is exact,
since the exact underlying abelian direct image is an equivalence and
the faithful module forgetful functors are exact. -/
theorem adicModulePush_preservesHomology : (adicModulePush R f).PreservesHomology := by
  let U := SheafOfModules.toSheaf (asRingSheaf (adicCommRingSheaf R X))
  let V := SheafOfModules.toSheaf (asRingSheaf (adicCommRingSheaf R Y))
  let G := adicModulePush R f
  apply (G.exact_tfae.out 2 3).mp
  intro K hex
  apply ((K.map G).exact_map_iff_of_faithful V).mp
  change ((K.map U).map (pushImage f)).Exact
  exact (hex.map U).map (pushImage f)

instance : PreservesFiniteLimits (adicModulePush R f) :=
  letI := adicModulePush_preservesHomology R f
  (adicModulePush R f).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits (adicModulePush R f) :=
  letI := adicModulePush_preservesHomology R f
  (adicModulePush R f).preservesFiniteColimits_of_preservesHomology

lemma adicUnitToPush_forget :
    (SheafOfModules.toSheaf (asRingSheaf (adicCommRingSheaf R Y))).map
      (SheafOfModules.unitToPushforwardObjUnit (F := proBase f) (adicRingToPush R f)) ≫
      (pushImage f).map (adicUnitAbIso R X).hom =
    (adicUnitAbIso R Y).hom ≫ coefficientToPush R f := by
  ext U a
  rfl

instance : IsIso (SheafOfModules.unitToPushforwardObjUnit (F := proBase f) (adicRingToPush R f)) := by
  let V := SheafOfModules.toSheaf (asRingSheaf (adicCommRingSheaf R Y))
  have h := adicUnitToPush_forget R f
  have he : V.map (SheafOfModules.unitToPushforwardObjUnit (F := proBase f) (adicRingToPush R f)) =
      (adicUnitAbIso R Y).hom ≫ coefficientToPush R f ≫ (pushImage f).map (adicUnitAbIso R X).inv := by
    rw [← reassoc_of% h]
    simp [V] <;> exact (Category.comp_id _).symm
  have : IsIso (V.map (SheafOfModules.unitToPushforwardObjUnit (F := proBase f) (adicRingToPush R f))) := by
    rw [he]
    infer_instance
  exact isIso_of_reflects_iso _ V

/-- The unit comparison is an actual isomorphism, not a formal assumption. -/
def adicUnitPushIso : adicRingUnit R Y ≅ (adicModulePush R f).obj (adicRingUnit R X) :=
  asIso (SheafOfModules.unitToPushforwardObjUnit (F := proBase f) (adicRingToPush R f))

/-- Yoneda transport with the actual unit isomorphism. -/
def adicRingCohomPush (n : ℕ) :
    Ext.{u+2} (adicRingUnit R X) (adicRingUnit R X) n →+
      Ext.{u+2} (adicRingUnit R Y) (adicRingUnit R Y) n :=
  extMapEndpoints (adicModulePush R f) (adicUnitPushIso R f).hom (adicUnitPushIso R f).inv n

theorem adicRingCohomPush_comp {m n k : ℕ} (h : m+n=k)
    (x : Ext.{u+2} (adicRingUnit R X) (adicRingUnit R X) m)
    (y : Ext.{u+2} (adicRingUnit R X) (adicRingUnit R X) n) :
    adicRingCohomPush R f k (x.comp y h) =
      (adicRingCohomPush R f m x).comp (adicRingCohomPush R f n y) h := by
  let a := Ext.mk₀ (adicUnitPushIso R f).hom
  let b := Ext.mk₀ (adicUnitPushIso R f).inv
  let p := x.mapExactFunctor (adicModulePush R f)
  let q := y.mapExactFunctor (adicModulePush R f)
  simp only [adicRingCohomPush, extMapEndpoints_apply, Ext.mapExactFunctor_comp]
  change (a.comp (p.comp q h) (zero_add k)).comp b (add_zero k) =
    ((a.comp p (zero_add m)).comp b (add_zero m)).comp
      ((a.comp q (zero_add n)).comp b (add_zero n)) h
  rw [Ext.comp_assoc_of_third_deg_zero a (p.comp q h) b (zero_add k),
    Ext.comp_assoc_of_third_deg_zero p q b h,
    Ext.comp_assoc_of_third_deg_zero a p b (zero_add m),
    Ext.comp_assoc_of_third_deg_zero a q b (zero_add n)]
  rw [Ext.comp_assoc a (p.comp b (add_zero m)) (a.comp (q.comp b (add_zero n)) (zero_add n))
    (zero_add m) h (by omega),
    Ext.comp_assoc_of_second_deg_zero p b (a.comp (q.comp b (add_zero n)) (zero_add n)) h,
    ← Ext.comp_assoc_of_second_deg_zero b a (q.comp b (add_zero n)) (zero_add n)]
  have hb : b.comp a (zero_add 0) = Ext.mk₀ (𝟙 _) := by
    change (Ext.mk₀ (adicUnitPushIso R f).inv).comp (Ext.mk₀ (adicUnitPushIso R f).hom) _ = _
    rw [Ext.mk₀_comp_mk₀, Iso.inv_hom_id]
  rw [hb, Ext.mk₀_id_comp]

end TruthMines.Core.Geometry.EtaleMotives
