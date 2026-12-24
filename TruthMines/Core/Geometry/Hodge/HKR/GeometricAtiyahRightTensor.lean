module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahAmbientKernel

/-! # Right splitting of the geometric first-neighborhood extension

Only after forgetting the first endpoint is the extension split. This
distinction is needed when one tensors along the second projection to
compute the powers of the universal Atiyah class.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR DenseModuleSite
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The right projection supplies a section on the entire source scheme. -/
def rightJetScalarSection : sourceUnit X ⟶ rightJets f := by
  let app (V : X.Opens) : (sourceUnit X).val.obj (op V) ⟶ (rightJets f).val.obj (op V) := by
    let := jetRightAlgebra f V
    change ModuleCat.of Γ(X,V) Γ(X,V) ⟶ ModuleCat.of Γ(X,V) (jetsOver f V)
    exact ModuleCat.ofHom (Algebra.linearMap Γ(X,V) (jetsOver f V))
  refine ⟨{ app := fun U => app U.unop, naturality := ?_ }⟩
  intro U V e
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  exact (ConcreteCategory.congr_hom (rightScalars_res f (leOfHom e.unop)) a).symm

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
theorem rightJetScalarSection_reduction :
    rightJetScalarSection f ≫ rightJetsReduction f = 𝟙 _ := by
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  exact ConcreteCategory.congr_hom (rightScalars_reduction f U.unop) a

variable [IsSeparated f] [IsAffine S] [Smooth f]

/-- The actual geometric At sequence, viewed just as ordinary right modules
on the source. Its splitting is never transported as a splitting on the square. -/
def geometricRightSequence : ShortComplex X.Modules :=
  ShortComplex.mk (ordinaryConormalToRightJets f) (rightJetsReduction f)
    (ordinaryConormal_reduction f)

/-- The right-hand splitting is defined globally, hence the later tensor
power sequences are not assembled by gluing classes in Ext. -/
def geometricRightJetSplitting : (geometricRightSequence f).Splitting := by
  apply ShortComplex.Splitting.ofExactOfSection _ _ (rightJetScalarSection f)
  · exact rightJetScalarSection_reduction f
  · have h : ordinaryConormalToKernel f ≫ kernel.ι (rightJetsReduction f) =
        ordinaryConormalToRightJets f := kernel.lift_ι _ _ _
    change Mono (ordinaryConormalToRightJets f)
    rw [← h]
    infer_instance
  · exact (geometricRightSequence f).exact_iff_epi_kernel_lift.mpr
      (inferInstanceAs (Epi (ordinaryConormalToKernel f)))

/-- Tensor an ordinary module sheaf on the right, including sheafification:
sections of a tensor product are not identified with tensors of sections
on an arbitrary nonaffine open. -/
def ordinaryRightTensorFunctor (X : Scheme.{u}) (M : X.Modules) : X.Modules ⥤ X.Modules :=
  SheafOfModules.forget X.ringCatSheaf ⋙
    MonoidalCategory.tensorRight (C := PresheafOfModulesOfCommRing X.presheaf) M.val ⋙
    moduleSheafification X.sheaf

set_option backward.isDefEq.respectTransparency false in
instance ordinaryRightTensorFunctor_additive (X : Scheme.{u}) (M : X.Modules) :
    (ordinaryRightTensorFunctor X M).Additive where
  map_add {V W} g h := by
    let L := moduleSheafification X.sheaf
    letI : L.Additive := (moduleSheafifyAdj X.sheaf).left_adjoint_additive
    let F := SheafOfModules.forget X.ringCatSheaf ⋙
      MonoidalCategory.tensorRight (C := PresheafOfModulesOfCommRing X.presheaf) M.val
    have hF : F.map (g + h) = F.map g + F.map h := by
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro v m
      exact TensorProduct.add_tmul _ _ _
    exact (congrArg (fun v => L.map v) hF).trans (L.map_add (f := F.map g) (g := F.map h))

/-- Right tensoring the source sequence by any actual module sheaf preserves
short exactness, without requiring global sections to be an exact functor. -/
theorem geometricRightTensor_shortExact (M : X.Modules) :
    ((geometricRightSequence f).map (ordinaryRightTensorFunctor X M)).ShortExact :=
  ((geometricRightJetSplitting f).map _).shortExact

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
