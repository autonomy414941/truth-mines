module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldEtaleContinuousCohomology
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.KummerSheaf
public import TruthMines.Core.FieldTheory.C1.UnitCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleTransport

/-!
# Higher étale cohomology of the multiplicative group over a C1 field

Identify the actual multiplicative-group sheaf under the finite Galois-site
equivalence. Units in the descent algebra of equivariant functions are
exactly the equivariant functions into the multiplicative group of the
separable closure; the comparison is natural on native finite étale
neighborhoods. The native all-degree field cohomology comparison then
gives the continuous Galois cohomology of those units.

Combined with C1 vanishing and the general Tsen–Lang theorem, this proves
Stacks Project Lemma 59.67.12 (tag 03RG) for arbitrary fields of
transcendence degree one over algebraically closed constants, without any
finite-generation or characteristic restriction.
-/

public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TopRep
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGmCohomology
variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
local notation "C" => FiniteGaloisAction K Ω
local notation "D" => DiscreteGaloisModule K Ω
local notation "G" => Ω ≃ₐ[K] Ω

/-- The actual discrete Galois representation on the units of the
chosen separable closure. -/
abbrev fieldUnitDiscreteGaloisModule : D :=
  ⟨Rep.ofAlgebraAutOnUnits K Ω, units_rep_orbit_locallyConstant⟩

private abbrev descentRing (X : C) := equivariantFunctions (K:=K) (Ω:=Ω) X.obj.V

private abbrev descentEval (X : C) (x : X.obj.V) : descentRing K Ω X →+* Ω :=
  (Pi.evalRingHom (fun _ : X.obj.V => Ω) x).comp (Subalgebra.val (descentRing K Ω X)).toRingHom

private def unitToSections (X : C) :
    Additive (descentRing K Ω X)ˣ →+ galoisEquivariantSections K Ω (fieldUnitDiscreteGaloisModule K Ω) X where
  toFun u := ⟨fun x => Additive.ofMul (Units.map (descentEval K Ω X x).toMonoidHom u.toMul), by
    intro g x
    apply congrArg Additive.ofMul
    apply Units.ext
    exact equivariantFunctions_apply_smul u.toMul.val g x⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    change Additive.ofMul (Units.map _ 1) = Additive.ofMul 1
    rw [map_one]
  map_add' u v := by
    apply Subtype.ext
    funext x
    change Additive.ofMul (Units.map _ (u.toMul * v.toMul)) =
      Additive.ofMul (Units.map _ u.toMul * Units.map _ v.toMul)
    rw [map_mul]

private def sectionsToUnit (X : C) (a : galoisEquivariantSections K Ω (fieldUnitDiscreteGaloisModule K Ω) X) :
    (descentRing K Ω X)ˣ where
  val := ⟨fun x => (a.val x).toMul.val, by
    intro g x
    exact congrArg (fun z : (fieldUnitDiscreteGaloisModule K Ω).obj => z.toMul.val) (a.property g x)⟩
  inv := ⟨fun x => ((show Ωˣ from (a.val x).toMul)⁻¹).val, by
    intro g x
    have h : (show Ωˣ from (a.val (g • x)).toMul).val =
        g (show Ωˣ from (a.val x).toMul).val :=
      congrArg (fun z : (fieldUnitDiscreteGaloisModule K Ω).obj => (show Ωˣ from z.toMul).val) (a.property g x)
    simpa only [Units.val_inv_eq_inv_val,map_inv₀] using congrArg Inv.inv h⟩
  val_inv := by
    apply Subtype.ext
    funext x
    exact (a.val x).toMul.val_inv
  inv_val := by
    apply Subtype.ext
    funext x
    exact (a.val x).toMul.inv_val

private def equivariantUnitsEquiv (X : C) :
    Additive (descentRing K Ω X)ˣ ≃+ galoisEquivariantSections K Ω (fieldUnitDiscreteGaloisModule K Ω) X :=
  AddEquiv.ofBijective (unitToSections K Ω X) (by
    constructor
    · intro u v h
      apply congrArg Additive.ofMul
      apply Units.ext
      apply Subtype.ext
      funext x
      exact congrArg (fun y : galoisEquivariantSections K Ω (fieldUnitDiscreteGaloisModule K Ω) X => (y.val x).toMul.val) h
    · intro a
      refine ⟨Additive.ofMul (sectionsToUnit K Ω X a),?_⟩
      apply Subtype.ext
      funext x
      apply congrArg Additive.ofMul
      apply Units.ext
      rfl)

local notation "S" => Spec (CommRingCat.of K)
local notation "E1" => affineEtaleFiniteSchemeEquiv K
local notation "E2" => finiteEtaleSchemeGaloisEquivalence K Ω

private abbrev finiteSchemeCarrier : FiniteEtaleScheme K ⥤ Scheme :=
  (finiteEtaleSchemeProperty K).ι ⋙ Over.forget S

private abbrev explicitGaloisScheme : C ⥤ Scheme :=
  galoisDescentFunctor K Ω ⋙ finiteEtaleSpec K ⋙ finiteSchemeCarrier K

private abbrev originalGaloisScheme : C ⥤ Scheme :=
  finiteGaloisEtaleEmbedding K Ω ⋙ Scheme.Etale.forget S ⋙ Over.forget S

private def originalGaloisSchemeIso : originalGaloisScheme K Ω ≅ explicitGaloisScheme K Ω := by
  let F := finiteSchemeCarrier K
  refine NatIso.ofComponents (fun X => F.mapIso ((E1).counitIso.app ((E2).inverse.obj X))) ?_
  intro X Y f
  let a := (E2).inverse.map f
  let b := (E1).counitIso.hom.app ((E2).inverse.obj X)
  let c := (E1).counitIso.hom.app ((E2).inverse.obj Y)
  let d := ((E1).inverse ⋙ (E1).functor).map a
  change F.map d ≫ F.map c = F.map b ≫ F.map a
  exact (F.map_comp d c).symm.trans
    ((congrArg F.map ((E1).counitIso.hom.naturality a)).trans (F.map_comp b a))

private def descentRingFunctor : Cᵒᵖ ⥤ CommRingCat where
  obj X := CommRingCat.of (descentRing K Ω X.unop)
  map f := CommRingCat.ofHom (galoisPullback K Ω f.unop).toRingHom
  map_id := by intro X; ext a x; rfl
  map_comp := by intro X Y Z f g; ext a x; rfl

private def globalSectionsDescentIso :
    (originalGaloisScheme K Ω).op ⋙ Scheme.Γ ≅ descentRingFunctor K Ω := by
  let i := Functor.isoWhiskerRight (NatIso.op (originalGaloisSchemeIso K Ω)).symm Scheme.Γ
  let j := Functor.isoWhiskerLeft (descentRingFunctor K Ω) Scheme.SpecΓIdentity
  exact i ≪≫ j ≪≫ Functor.rightUnitor (descentRingFunctor K Ω)

private abbrev gmUnitsFunctor : CommRingCat ⥤ AddCommGrpCat :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

private def descentUnitsIso :
    descentRingFunctor K Ω ⋙ gmUnitsFunctor ≅
      galoisModulePresheaf K Ω (fieldUnitDiscreteGaloisModule K Ω) :=
  NatIso.ofComponents (fun X => (equivariantUnitsEquiv K Ω X.unop).toAddCommGrpIso) (by
    intro X Y f
    ext a
    apply Subtype.ext
    funext x
    apply congrArg Additive.ofMul
    apply Units.ext
    rfl)

private def gmGaloisSheafIso :
    (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj (gmSheaf S) ≅
      galoisModuleSheaf K Ω (fieldUnitDiscreteGaloisModule K Ω) :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerRight (globalSectionsDescentIso K Ω) gmUnitsFunctor ≪≫
    descentUnitsIso K Ω)

/-- Under the native sheaf equivalence, the multiplicative group has
the discrete Galois representation on units of the separable closure. -/
def gmGaloisModuleIso :
    (fieldEtaleAbelianGaloisEquivalence K Ω).functor.obj (gmSheaf S) ≅ fieldUnitDiscreteGaloisModule K Ω :=
  (finiteGaloisStalkFunctor K Ω).mapIso (gmGaloisSheafIso K Ω) ≪≫
    galoisModuleStalkCounit K Ω (fieldUnitDiscreteGaloisModule K Ω)

/-- All-degree comparison for the actual étale multiplicative group,
with the native continuous cohomology of separable-closure units. -/
def gmEtaleContinuousEquiv (n : ℕ) :
    etaleH S (gmSheaf S) n ≃+
      continuousCohomology n (discreteTopRep (Rep.ofAlgebraAutOnUnits K Ω)) := by
  let M := (fieldEtaleAbelianGaloisEquivalence K Ω).functor.obj (gmSheaf S)
  let i := gmGaloisModuleIso K Ω
  let a : M.obj ≅ (fieldUnitDiscreteGaloisModule K Ω).obj := (ObjectProperty.ι _).mapIso i
  let e : M.obj ≃ₗ[ℤ] (fieldUnitDiscreteGaloisModule K Ω).obj := ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapIso a).toLinearEquiv
  exact (fieldEtaleContinuousCohomologyEquiv K Ω (gmSheaf S) n).trans
    (TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.nativeContinuousCohomologyAddEquiv
      M.obj (fieldUnitDiscreteGaloisModule K Ω).obj (ContinuousMulEquiv.refl G) e.toAddEquiv
      (fun g x => Rep.hom_comm_apply a.hom g x) n)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGmCohomology

open TruthMines.Core.FieldTheory.C1

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGmCohomology
/-- Every positive small étale multiplicative-group cohomology group
of a C1 field vanishes, in arbitrary characteristic. -/
theorem gmEtaleH_subsingleton_of_C1 (K : Type) [Field K]
    (hK : IsC1Field K) (n : ℕ) :
    Subsingleton (etaleH (Spec (.of K)) (gmSheaf (Spec (.of K))) (n+1)) := by
  letI := TruthMines.Core.FieldTheory.C1.nativeUnitCohomology_subsingleton_of_C1 K (SeparableClosure K) hK n
  exact (gmEtaleContinuousEquiv K (SeparableClosure K) (n+1)).injective.subsingleton

/-- Stacks 59.67.12: all positive small étale multiplicative-group
cohomology of a transcendence-degree-one field over algebraically closed
constants vanishes, with no finite-generation assumption. -/
theorem gmEtaleH_subsingleton_of_trdeg_one (k K : Type) [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] (htr : Algebra.trdeg k K = 1) (n : ℕ) :
    Subsingleton (etaleH (Spec (.of K)) (gmSheaf (Spec (.of K))) (n+1)) :=
  gmEtaleH_subsingleton_of_C1 K
    (isCiField_one.mp (isCiField_of_isAlgClosed_trdeg (K:=k) (F:=K) htr)) n

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGmCohomology
