module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-!
# Module sheaves on a dense subsite

The genuine restriction of modules over a ring sheaf along a locally full,
cover-dense, dense subsite is an equivalence. The comparison of additive
sheaves is Mathlib's dense-subsite comparison; scalar actions and linearity
are reconstructed and checked on the basis. In the Zariski HKR comparison
this permits transport over the structure sheaf, not just as abelian sheaves.

See SGA 4 III, 4.1 and Stacks Project, Lemma 7.29.1 (Tag 03A0), for the
site comparison. The opening discussion of Stacks Project, §36.41
(Tag 0GZY), identifies the affine and ordinary ringed Zariski topoi.
-/

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite

namespace ScalarAction

variable {C D : Type v} [Category.{u} C] [Category.{u} D]
variable {K : GrothendieckTopology D}
variable (G : C ⥤ D) [G.IsLocallyFull K] [G.IsCoverDense K]
variable (R : Sheaf K RingCat.{u}) (M : Sheaf K AddCommGrpCat.{u})

/-- The underlying sheaf of types of an additive sheaf. -/
def typeModuleSheaf : Sheaf K (Type u) :=
  (sheafCompose K (forget AddCommGrpCat.{u})).obj M

abbrev pairs {A : Type v} [Category.{u} A] (F H : A ⥤ Type u) : A ⥤ Type u :=
  F.prod' H ⋙ Functor.uncurry.obj Limits.Types.binaryProductFunctor

abbrev scalarPairs : Dᵒᵖ ⥤ Type u :=
  pairs (R.obj ⋙ forget RingCat.{u}) (typeModuleSheaf M).obj

variable [localModule : ∀ U : Cᵒᵖ, Module (R.obj.obj (G.op.obj U)) (M.obj.obj (G.op.obj U))]
variable (linear :
  ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (r : R.obj.obj (G.op.obj U)) (x : M.obj.obj (G.op.obj U)),
    M.obj.map (G.op.map f) (r • x) = R.obj.map (G.op.map f) r • M.obj.map (G.op.map f) x)

set_option backward.isDefEq.respectTransparency false in
def smallAction : G.op ⋙ scalarPairs R M ⟶ G.op ⋙ (typeModuleSheaf M).obj where
  app U := ↾fun p => (show R.obj.obj (G.op.obj U) from p.1) •
    (show M.obj.obj (G.op.obj U) from p.2)
  naturality U V f := by
    ext p
    exact (linear f p.1 p.2).symm

set_option backward.isDefEq.respectTransparency false in
def action : scalarPairs R M ⟶ (typeModuleSheaf M).obj :=
  Functor.IsCoverDense.restrictHomEquivHom (G := G) (smallAction G R M linear)

set_option backward.isDefEq.respectTransparency false in
theorem action_on_image (A : Cᵒᵖ) (r : R.obj.obj (G.op.obj A)) (x : M.obj.obj (G.op.obj A)) :
    (action G R M linear).app (G.op.obj A) (r,x) = r • x := by
  exact congrArg (fun k : G.op ⋙ scalarPairs R M ⟶ G.op ⋙ (typeModuleSheaf M).obj =>
    k.app A (r,x)) ((Functor.IsCoverDense.restrictHomEquivHom (G := G)).symm_apply_apply
        (smallAction G R M linear))

set_option backward.isDefEq.respectTransparency false in
theorem action_restrict {U V : Dᵒᵖ} (f : U ⟶ V) (r : R.obj.obj U) (x : M.obj.obj U) :
    M.obj.map f ((action G R M linear).app U (r,x)) =
      (action G R M linear).app V (R.obj.map f r, M.obj.map f x) :=
  (congrArg (fun k : (scalarPairs R M).obj U ⟶ (typeModuleSheaf M).obj.obj V => k (r,x))
    ((action G R M linear).naturality f)).symm

def actAt (U : Dᵒᵖ) (r : R.obj.obj U) (x : M.obj.obj U) : M.obj.obj U :=
  (action G R M linear).app U (r,x)

theorem actAt_on_image (A : Cᵒᵖ) (r : R.obj.obj (G.op.obj A))
    (x : M.obj.obj (G.op.obj A)) :
    actAt G R M linear (G.op.obj A) r x = r • x :=
  action_on_image G R M linear A r x

set_option backward.isDefEq.respectTransparency false in
theorem actAt_on_affine (A : C) (r : R.obj.obj (op (G.obj A))) (x : M.obj.obj (op (G.obj A))) :
    let : Module (R.obj.obj (op (G.obj A))) (M.obj.obj (op (G.obj A))) := localModule (op A)
    actAt G R M linear (op (G.obj A)) r x = r • x :=
  actAt_on_image G R M linear (op A) r x

theorem actAt_restrict {U V : Dᵒᵖ} (f : U ⟶ V) (r : R.obj.obj U) (x : M.obj.obj U) :
    M.obj.map f (actAt G R M linear U r x) =
      actAt G R M linear V (R.obj.map f r) (M.obj.map f x) :=
  action_restrict G R M linear f r x

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible] def liftModuleInstance (U : Dᵒᵖ) : Module (R.obj.obj U) (M.obj.obj U) := by
  let : SMul (R.obj.obj U) (M.obj.obj U) := ⟨actAt G R M linear U⟩
  refine Module.ofMinimalAxioms ?_ ?_ ?_ ?_
  · intro r x y
    apply Functor.IsCoverDense.ext G (typeModuleSheaf M) U.unop
    intro A f
    change M.obj.map f.op (actAt G R M linear U r (x+y)) =
      M.obj.map f.op (actAt G R M linear U r x + actAt G R M linear U r y)
    simp only [actAt_restrict, actAt_on_affine G R M linear A, map_add, smul_add]
  · intro r s x
    apply Functor.IsCoverDense.ext G (typeModuleSheaf M) U.unop
    intro A f
    change M.obj.map f.op (actAt G R M linear U (r+s) x) =
      M.obj.map f.op (actAt G R M linear U r x + actAt G R M linear U s x)
    simp only [actAt_restrict, actAt_on_affine G R M linear A, map_add, add_smul]
  · intro r s x
    apply Functor.IsCoverDense.ext G (typeModuleSheaf M) U.unop
    intro A f
    change M.obj.map f.op (actAt G R M linear U (r*s) x) =
      M.obj.map f.op (actAt G R M linear U r (actAt G R M linear U s x))
    simp only [actAt_restrict, actAt_on_affine G R M linear A, map_mul, mul_smul]
  · intro x
    apply Functor.IsCoverDense.ext G (typeModuleSheaf M) U.unop
    intro A f
    change M.obj.map f.op (actAt G R M linear U 1 x) = M.obj.map f.op x
    simp only [actAt_restrict, actAt_on_affine G R M linear A, map_one, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The reference additive sheaf equipped with its descended scalar action. -/
def liftedSheaf : SheafOfModules.{u} R :=
  ⟨@PresheafOfModules.ofPresheaf D _ R.obj M.obj (liftModuleInstance G R M linear)
    (fun {_ _} f r x => actAt_restrict G R M linear f r x), M.property⟩

end ScalarAction

section Restriction

variable {C D : Type v} [Category.{u} C] [Category.{u} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (G : C ⥤ D) [G.IsContinuous J K]
variable (R : Sheaf K RingCat.{u})

abbrev smallRing : Sheaf J RingCat.{u} :=
  (G.sheafPushforwardContinuous RingCat J K).obj R

abbrev restriction : SheafOfModules.{u} R ⥤ SheafOfModules.{u} (smallRing (J := J) G R) :=
  SheafOfModules.pushforward (F := G) (𝟙 (smallRing (J := J) G R))

end Restriction

section Extension

variable {C D : Type v} [Category.{u} C] [Category.{u} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (G : C ⥤ D) [G.IsLocallyFull K] [G.IsCoverDense K] [G.IsDenseSubsite J K]
variable [(G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsEquivalence]
variable (R : Sheaf K RingCat.{u})

variable (P : SheafOfModules.{u} (smallRing (J := J) G R))

abbrev addEquivalence : Sheaf J AddCommGrpCat.{u} ≌ Sheaf K AddCommGrpCat.{u} :=
  Functor.IsDenseSubsite.sheafEquiv J K G AddCommGrpCat

abbrev largeAdditive : Sheaf K AddCommGrpCat.{u} :=
  (addEquivalence (J := J) G).functor.obj ((SheafOfModules.toSheaf (smallRing (J := J) G R)).obj P)

set_option backward.isDefEq.respectTransparency false in
def compareRestricted : G.op ⋙ (largeAdditive (J := J) G R P).obj ≅ P.val.presheaf :=
  (sheafToPresheaf J AddCommGrpCat).mapIso
    ((addEquivalence (J := J) G).unitIso.app ((SheafOfModules.toSheaf (smallRing (J := J) G R)).obj P)).symm

set_option backward.isDefEq.respectTransparency false in
def restrictedAddEquiv (U : Cᵒᵖ) : (largeAdditive (J := J) G R P).obj.obj (G.op.obj U) ≃+ P.val.obj U :=
  CategoryTheory.Iso.addCommGroupIsoToAddEquiv ((compareRestricted (J := J) G R P).app U)

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible] def transportedModule (U : Cᵒᵖ) :
    Module (R.obj.obj (G.op.obj U)) ((largeAdditive (J := J) G R P).obj.obj (G.op.obj U)) :=
  (restrictedAddEquiv (J := J) G R P U).module (R.obj.obj (G.op.obj U))

set_option backward.isDefEq.respectTransparency false in
omit [G.IsLocallyFull K] [G.IsCoverDense K] in
theorem transferred_linear {U V : Cᵒᵖ} (f : U ⟶ V)
    (r : R.obj.obj (G.op.obj U)) (x : (largeAdditive (J := J) G R P).obj.obj (G.op.obj U)) :
    let (W : Cᵒᵖ) := transportedModule (J := J) G R P W
    (largeAdditive (J := J) G R P).obj.map (G.op.map f) (r • x) =
      R.obj.map (G.op.map f) r • (largeAdditive (J := J) G R P).obj.map (G.op.map f) x := by
  let (W : Cᵒᵖ) := transportedModule (J := J) G R P W
  let e (W : Cᵒᵖ) := restrictedAddEquiv (J := J) G R P W
  have nat (z : (largeAdditive (J := J) G R P).obj.obj (G.op.obj U)) :
      e V ((largeAdditive (J := J) G R P).obj.map (G.op.map f) z) =
        P.val.map f (e U z) :=
    congrArg (fun k : (largeAdditive (J := J) G R P).obj.obj (G.op.obj U) ⟶ P.val.presheaf.obj V => k z)
      ((compareRestricted (J := J) G R P).hom.naturality f)
  apply (e V).injective
  calc
    _ = P.val.map f (e U (r • x)) := nat (r • x)
    _ = P.val.map f (r • e U x) := congrArg (fun z : P.val.obj U => P.val.map f z)
      (((e U).linearEquiv (R.obj.obj (G.op.obj U))).map_smul r x)
    _ = R.obj.map (G.op.map f) r • P.val.map f (e U x) := P.val.map_smul f r (e U x)
    _ = R.obj.map (G.op.map f) r • e V ((largeAdditive (J := J) G R P).obj.map (G.op.map f) x) :=
      congrArg (fun z : P.val.obj V => R.obj.map (G.op.map f) r • z) (nat x).symm
    _ = _ := (((e V).linearEquiv (R.obj.obj (G.op.obj V))).map_smul
      (R.obj.map (G.op.map f) r) ((largeAdditive (J := J) G R P).obj.map (G.op.map f) x)).symm

def largeModule : SheafOfModules.{u} R :=
  @ScalarAction.liftedSheaf C D _ _ K G _ _ R (largeAdditive (J := J) G R P)
    (transportedModule (J := J) G R P) (fun {_ _} f r x => transferred_linear (J := J) G R P f r x)

set_option backward.isDefEq.respectTransparency false in
theorem restrictedLarge_smul (U : Cᵒᵖ)
    (r : (smallRing (J := J) G R).obj.obj U)
    (x : ((restriction (J := J) G R).obj (largeModule (J := J) G R P)).val.obj U) :
    (restrictedAddEquiv (J := J) G R P U) (r • x) =
      r • (restrictedAddEquiv (J := J) G R P U) x := by
  let M := largeAdditive (J := J) G R P
  let oldModule := transportedModule (J := J) G R P
  let (A : Cᵒᵖ) := oldModule A
  let h {A B : Cᵒᵖ} (g : A ⟶ B) := transferred_linear (J := J) G R P g
  let e := restrictedAddEquiv (J := J) G R P U
  change e (ScalarAction.actAt G R M (fun {_ _} f r x => h f r x) (G.op.obj U) r x) = _
  exact (congrArg e (ScalarAction.actAt_on_image G R M (fun {_ _} f r x => h f r x)
    U r x)).trans ((e.linearEquiv (R.obj.obj (G.op.obj U))).map_smul r x)

set_option backward.isDefEq.respectTransparency false in
def restrictedLargeLinear (U : Cᵒᵖ) :
    ((restriction (J := J) G R).obj (largeModule (J := J) G R P)).val.obj U ≃ₗ[
      (smallRing (J := J) G R).obj.obj U] P.val.obj U :=
  { restrictedAddEquiv (J := J) G R P U with
    map_smul' := restrictedLarge_smul (J := J) G R P U }

set_option backward.isDefEq.respectTransparency false in
def restrictedLargeIso : (restriction (J := J) G R).obj (largeModule (J := J) G R P) ≅ P :=
  (SheafOfModules.fullyFaithfulForget (smallRing (J := J) G R)).preimageIso
    (PresheafOfModules.isoMk (fun U => (restrictedLargeLinear (J := J) G R P U).toModuleIso)
      (fun U V f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        let e := (compareRestricted (J := J) G R P).hom
        have h := congrArg (fun k : (largeAdditive (J := J) G R P).obj.obj (G.op.obj U) ⟶
          P.val.presheaf.obj V => k x) (e.naturality f)
        exact h))

omit P

variable (M N : SheafOfModules.{u} R)

set_option backward.isDefEq.respectTransparency false in
omit [G.IsLocallyFull K] in
theorem linear_of_basis (φ : M.val.presheaf ⟶ N.val.presheaf)
    (hφ : ∀ (A : C) (r : R.obj.obj (op (G.obj A))) (x : M.val.obj (op (G.obj A))),
      φ.app (op (G.obj A)) (r • x) = r • φ.app (op (G.obj A)) x)
    (U : Dᵒᵖ) (r : R.obj.obj U) (x : M.val.obj U) :
    φ.app U (r • x) = r • φ.app U x := by
  apply Functor.IsCoverDense.ext G (ScalarAction.typeModuleSheaf ((SheafOfModules.toSheaf R).obj N)) U.unop
  intro A f
  change N.val.map f.op (φ.app U (r • x)) = N.val.map f.op (r • φ.app U x)
  have nat (z : M.val.obj U) :
      N.val.map f.op (φ.app U z) = φ.app (op (G.obj A)) (M.val.map f.op z) :=
    (congrArg (fun k : M.val.presheaf.obj U ⟶ N.val.presheaf.obj (op (G.obj A)) => k z)
      (φ.naturality f.op)).symm
  rw [nat, N.val.map_smul, nat, M.val.map_smul, hφ]

def comparisonOfAdditiveMaps :
    (G.op ⋙ M.val.presheaf ⟶ G.op ⋙ N.val.presheaf) ≃ (M.val.presheaf ⟶ N.val.presheaf) :=
  Functor.IsCoverDense.restrictHomEquivHom (G := G)
    (ℱ' := (SheafOfModules.toSheaf R).obj N)

set_option backward.isDefEq.respectTransparency false in
def extendModuleMap (p : (restriction (J := J) G R).obj M ⟶
    (restriction (J := J) G R).obj N) : M ⟶ N := by
  let α : G.op ⋙ M.val.presheaf ⟶ G.op ⋙ N.val.presheaf :=
    (PresheafOfModules.toPresheaf (smallRing (J := J) G R).obj).map p.val
  let b := comparisonOfAdditiveMaps G R M N
  let φ := b α
  refine ⟨PresheafOfModules.homMk φ (linear_of_basis G R M N φ ?_)⟩
  intro A r x
  have h : φ.app (op (G.obj A)) = α.app (op A) :=
    congrArg (fun k : G.op ⋙ M.val.presheaf ⟶ G.op ⋙ N.val.presheaf => k.app (op A))
      (b.symm_apply_apply α)
  rw [h]
  exact (p.val.app (op A)).hom.map_smul r x

set_option backward.isDefEq.respectTransparency false in
def restrictionFullyFaithful : (restriction (J := J) G R).FullyFaithful where
  preimage p := extendModuleMap (J := J) G R _ _ p
  map_preimage := by
    intro A B p
    apply SheafOfModules.Hom.ext
    apply (PresheafOfModules.toPresheaf (smallRing (J := J) G R).obj).map_injective
    exact (comparisonOfAdditiveMaps G R A B).symm_apply_apply
      ((PresheafOfModules.toPresheaf (smallRing (J := J) G R).obj).map p.val)
  preimage_map := by
    intro A B p
    apply SheafOfModules.Hom.ext
    apply (PresheafOfModules.toPresheaf R.obj).map_injective
    exact (comparisonOfAdditiveMaps G R A B).apply_symm_apply
      ((PresheafOfModules.toPresheaf R.obj).map p.val)

set_option backward.isDefEq.respectTransparency false in
/-- Dense comparison for actual sheaves of modules over a sheaf of rings. -/
def denseModuleSheafEquiv : SheafOfModules.{u} (smallRing (J := J) G R) ≌ SheafOfModules.{u} R := by
  letI := (restrictionFullyFaithful (J := J) G R).full
  letI := (restrictionFullyFaithful (J := J) G R).faithful
  letI : (restriction (J := J) G R).EssSurj :=
    ⟨fun P => ⟨largeModule (J := J) G R P, ⟨restrictedLargeIso (J := J) G R P⟩⟩⟩
  letI : (restriction (J := J) G R).IsEquivalence := {}
  exact (restriction (J := J) G R).asEquivalence.symm

end Extension

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
