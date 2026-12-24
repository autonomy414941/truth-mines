module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahExtension
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-! # The universal Atiyah class as an actual geometric extension
The product-scheme kernel comparison is tested on all opens using source
forms, support transport, and the linear kernel on sections. It is not
defined by transporting the degree-one HKR projection through HKR.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [IsAffine S] [Smooth f]

/-- The augmentation ideal in sections on *any* source open is the ordinary
sheaf of relative one-forms. The transported object on a nonaffine open
is not identified with Kähler differentials of its ring of functions. -/
def sourceConormalEquiv (V : X.Opens) :
    (ordinaryForms f 1).val.obj (op V) ≃ RingHom.ker (jetReduction f V).hom :=
  (((sectionEval X V).mapIso (asIso (ordinaryConormalToKernel f)) ≪≫
    rightJetKernelSectionIso f V).toLinearEquiv).toEquiv

theorem sourceConormalEquiv_value (V : X.Opens) (x : (ordinaryForms f 1).val.obj (op V)) :
    (sourceConormalEquiv f V x).1 = (ordinaryConormalToRightJets f).val.app (op V) x :=
  conormalToKernel_value f V x

/-- The ambient section kernel identifies with the very same ideal, now
viewed as sections of the first neighborhood above an arbitrary ambient open. -/
def ambientKernelEquiv (U : (pullback f f).Opens) :
    RingHom.ker (jetReduction f (pullback.diagonal f ⁻¹ᵁ U)).hom ≃
      RingHom.ker (ambientJetReduction f U).hom := by
  let t := sourceToAmbientJets f U
  refine
    { toFun := fun x => ⟨t.hom x.1, (ConcreteCategory.congr_hom (sourceToAmbientJets_reduction f U) x.1).trans x.2⟩
      invFun := fun y => ⟨t.inv y.1, ?_⟩
      left_inv := fun x => Subtype.ext (ConcreteCategory.congr_hom t.hom_inv_id x.1)
      right_inv := fun y => Subtype.ext (ConcreteCategory.congr_hom t.inv_hom_id y.1) }
  have h := ConcreteCategory.congr_hom (sourceToAmbientJets_reduction f U) (t.inv y.1)
  change jetReduction f _ (t.inv y.1) = 0
  exact h.symm.trans ((congrArg (fun z => ambientJetReduction f U z)
    (ConcreteCategory.congr_hom t.inv_hom_id y.1)).trans y.2)

/-- Sectionwise product-scheme comparison: its right hand side is the
kernel of the actual, explicitly computed reduction on each ambient open. -/
def ambientFormEquiv (U : (pullback f f).Opens) :
    (diagonalOneForms f).val.obj (op U) ≃ RingHom.ker (ambientJetReduction f U).hom :=
  (sourceConormalEquiv f (pullback.diagonal f ⁻¹ᵁ U)).trans (ambientKernelEquiv f U)

theorem ambientFormEquiv_val (U : (pullback f f).Opens) (x : (diagonalOneForms f).val.obj (op U)) :
    (ambientFormEquiv f U x).1 = (geometricConormal f).val.app (op U) x := by
  exact congrArg (fun y => (sourceToAmbientJets f U).hom y)
    (sourceConormalEquiv_value f (pullback.diagonal f ⁻¹ᵁ U) x)

private theorem ambientToKernel_value (U : (pullback f f).Opens)
    (x : (diagonalOneForms f).val.obj (op U)) :
    ((moduleKernelSections (geometricJetAugmentation f) U).hom
      ((geometricConormalToKernel f).val.app (op U) x)).1 =
      (geometricConormal f).val.app (op U) x := by
  let Q := sectionEval (pullback f f) U
  let g := geometricJetAugmentation f
  let a := geometricConormalToKernel f
  have t : Q.map a ≫ (moduleKernelSections g U).hom ≫ ModuleCat.ofHom (Q.map g).hom.ker.subtype =
      Q.map (geometricConormal f) := by
    rw [moduleKernelSections_ι]
    exact (Q.map_comp _ _).symm.trans (congrArg Q.map (kernel.lift_ι _ _ _))
  exact ConcreteCategory.congr_hom t x

/-- Identification on the ambient scheme, not merely after source
pushforward. The proof tests the map on *all* opens, with no affineness
assumption on the inverse image of the diagonal. -/
instance geometricConormalToKernel_isIso : IsIso (geometricConormalToKernel f) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  let K := (moduleKernelSections (geometricJetAugmentation f) U).toLinearEquiv
  let F := (geometricConormalToKernel f).val.app (op U)
  let A := ambientFormEquiv f U
  have value (x : (diagonalOneForms f).val.obj (op U)) :
      (K (F.hom x)).1 = (A x).1 :=
    (ambientToKernel_value f U x).trans (ambientFormEquiv_val f U x).symm
  constructor
  · intro x y h
    apply A.injective
    apply Subtype.ext
    exact (value x).symm.trans ((congrArg (fun z => (K z).1) h).trans (value y))
  · intro z
    let y := K z
    let y' : RingHom.ker (ambientJetReduction f U).hom :=
      ⟨y.1, (geometricJetAugmentation_apply f U y.1).symm.trans y.2⟩
    obtain ⟨x, hx⟩ := A.surjective y'
    refine ⟨x, K.injective (Subtype.ext ?_)⟩
    change (K (F.hom x)).1 = y.1
    rw [value, hx]

/-- The actual conormal SES of the first geometric infinitesimal
neighborhood of the diagonal, over its product-scheme structure sheaf. -/
def geometricAtiyahSequence : ShortComplex (pullback f f).Modules :=
  ShortComplex.mk (geometricConormal f) (geometricJetAugmentation f) (geometricConormal_aug_zero f)

theorem geometricAtiyahSequence_shortExact : (geometricAtiyahSequence f).ShortExact where
  exact := (geometricAtiyahSequence f).exact_iff_epi_kernel_lift.mpr
    (inferInstanceAs (Epi (geometricConormalToKernel f)))
  mono_f := by
    have h : geometricConormalToKernel f ≫ kernel.ι (geometricJetAugmentation f) =
        geometricConormal f := kernel.lift_ι _ _ _
    change Mono (geometricConormal f)
    rw [← h]
    infer_instance
  epi_g := geometricJetAugmentation_epi f

/-- The universal Atiyah class, independently of any HKR comparison.
This class lives in the actual derived Ext on the geometric square. -/
def geometricUniversalAtiyahClass :
    GlobalHKR.diagonalHochschildExt f (ordinaryForms f 1) 1 :=
  (geometricAtiyahSequence_shortExact f).extClass

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
