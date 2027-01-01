/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TensorInverseImage
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleSubquotient

/-! # Tensoring locally split vector-bundle extensions

Both genuine sheaf tensor functors are additive. Their commutation with
open restriction transports the local splitting, without any global split. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry Opposite TensorProduct
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.TensorChangeBase
universe u
variable {X Y : Scheme.{u}}
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def rightTensor (F : X.Modules) : X.Modules ⥤ X.Modules :=
  SheafOfModules.forget X.ringCatSheaf ⋙ tensorRight (C:=PresheafOfModulesOfCommRing.{u} X.sheaf.obj) F.val ⋙
    moduleSheafification X.sheaf

def leftTensor (E : X.Modules) : X.Modules ⥤ X.Modules :=
  SheafOfModules.forget X.ringCatSheaf ⋙ tensorLeft (C:=PresheafOfModulesOfCommRing.{u} X.sheaf.obj) E.val ⋙
    moduleSheafification X.sheaf

instance (F : X.Modules) : (rightTensor F).Additive := by
  have : (moduleSheafification X.sheaf).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let T := tensorRight (C:=PresheafOfModulesOfCommRing.{u} X.sheaf.obj) F.val
  have HT : T.Additive := tensorRight_additive (C:=PresheafOfModulesOfCommRing.{u} X.sheaf.obj) F.val
  refine ⟨fun {A B} (a b : A ⟶ B) ↦ ?_⟩
  change (moduleSheafification X.sheaf).map (T.map (a.val+b.val)) = _
  rw [T.map_add,Functor.map_add]
  rfl
instance (E : X.Modules) : (leftTensor E).Additive := by
  have : (moduleSheafification X.sheaf).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let T := tensorLeft (C:=PresheafOfModulesOfCommRing.{u} X.sheaf.obj) E.val
  have HT : T.Additive := tensorLeft_additive (C:=PresheafOfModulesOfCommRing.{u} X.sheaf.obj) E.val
  refine ⟨fun {A B} (a b : A ⟶ B) ↦ ?_⟩
  change (moduleSheafification X.sheaf).map (T.map (a.val+b.val)) = _
  rw [T.map_add,Functor.map_add]
  rfl

theorem rightTensor_map (F : X.Modules) {A B : X.Modules} (a : A ⟶ B) :
    (rightTensor F).map a = sheafTensorMap X.sheaf a (𝟙 F) := by
  apply congrArg (moduleSheafification X.sheaf).map
  exact (tensorHom_id (C:=PresheafOfModulesOfCommRing.{u} X.sheaf.obj) a.val F.val).symm

theorem leftTensor_map (E : X.Modules) {A B : X.Modules} (a : A ⟶ B) :
    (leftTensor E).map a = sheafTensorMap X.sheaf (𝟙 E) a := by
  apply congrArg (moduleSheafification X.sheaf).map
  exact (id_tensorHom (C:=PresheafOfModulesOfCommRing.{u} X.sheaf.obj) E.val a.val).symm

theorem tensorMap_pure {A B A' B' : X.Modules} (a : A ⟶ A') (b : B ⟶ B') (U : X.Opens)
    (x : Γ(A,U)) (y : Γ(B,U)) :
    Scheme.Modules.Hom.app (X:=X) (sheafTensorMap X.sheaf a b) U (pureSection A B U x y) =
      pureSection A' B' U (a.app U x) (b.app U y) := by
  let γ := sectionTensorMap X.sheaf a b
  let η := (moduleSheafifyAdj X.sheaf).unit
  have H := congrArg (fun h ↦ (PresheafOfModules.Hom.app h (op U)) (x ⊗ₜ[Γ(X,U)] y)) (η.naturality γ)
  have e : γ.app (op U) (x ⊗ₜ[Γ(X,U)] y) = a.app U x ⊗ₜ[Γ(X,U)] b.app U y :=
    ModuleCat.MonoidalCategory.tensorHom_tmul (R:=Γ(X,U)) (a.val.app (op U)) (b.val.app (op U)) x y
  change _ = (η.app (sectionTensor X.sheaf A' B')).app (op U) _
  rw [← e]
  exact H.symm

/-- The two adjunctions jointly detect maps after testing tensors of all
pairs of sections on opens of the base. -/
theorem pulledTensor_hom_ext (f : X ⟶ Y) (A B : Y.Modules) {T : X.Modules}
    (g h : (Scheme.Modules.pullback f).obj (sheafTensor Y.sheaf A B) ⟶ T) (e : ∀ (U : Y.Opens) (x : Γ(A,U)) (y : Γ(B,U)),
      g.app (f ⁻¹ᵁ U) (pullModuleSection f (sheafTensor Y.sheaf A B) U (pureSection A B U x y)) =
      h.app (f ⁻¹ᵁ U) (pullModuleSection f (sheafTensor Y.sheaf A B) U (pureSection A B U x y))) : g=h := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply ((moduleSheafifyAdj Y.sheaf).homEquiv _ _).injective
  ext U : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact e U.unop x y
  | add z w hz hw => exact (map_add _ z w).trans ((congrArg₂ (·+·) hz hw).trans (map_add _ z w).symm)

theorem comparison_natural (f : X ⟶ Y) {A B A' B' : Y.Modules} (a : A ⟶ A') (b : B ⟶ B') :
    (Scheme.Modules.pullback f).map (sheafTensorMap Y.sheaf a b) ≫ comparison f A' B' =
      comparison f A B ≫ sheafTensorMap X.sheaf ((Scheme.Modules.pullback f).map a) ((Scheme.Modules.pullback f).map b) := by
  apply pulledTensor_hom_ext
  intro U x y
  change (comparison f A' B').app (f ⁻¹ᵁ U)
    (((Scheme.Modules.pullback f).map (sheafTensorMap Y.sheaf a b)).app _
      (pullModuleSection f (sheafTensor Y.sheaf A B) U (pureSection A B U x y))) =
    Scheme.Modules.Hom.app (X:=X) (sheafTensorMap X.sheaf ((Scheme.Modules.pullback f).map a) ((Scheme.Modules.pullback f).map b)) _
      ((comparison f A B).app _ (pullModuleSection f (sheafTensor Y.sheaf A B) U (pureSection A B U x y)))
  rw [← pullModuleSection_natural f (sheafTensorMap Y.sheaf a b),tensorMap_pure,comparison_pure,
    comparison_pure,tensorMap_pure,← pullModuleSection_natural,← pullModuleSection_natural]

theorem right_sequence (S : ShortComplex X.Modules) (h : LocallySplit S) {m n r b : ℕ}
    (he : HasLocalFrames S.X₁ m) (hg : HasLocalFrames S.X₂ n) (hk : HasLocalFrames S.X₃ r)
    (B : X.Modules) (hB : HasLocalFrames B b) : LocallySplit (S.map (rightTensor B)) := by
  intro x
  obtain ⟨U,hu,⟨split⟩⟩ := h x
  let f := U.ι
  let P := Scheme.Modules.pullback f
  let R := rightTensor (P.obj B)
  let T := (S.map (rightTensor B)).map P
  let V := (S.map P).map R
  let equiv : T ≅ V := ShortComplex.isoMk (comparisonIso f S.X₁ B he hB)
    (comparisonIso f S.X₂ B hg hB) (comparisonIso f S.X₃ B hk hB) (by
      change comparison f S.X₁ B ≫ R.map (P.map S.f) = P.map ((rightTensor B).map S.f) ≫ comparison f S.X₂ B
      dsimp only [R]
      rw [rightTensor_map,rightTensor_map]
      exact (congrArg (fun v : P.obj B ⟶ P.obj B ↦ comparison f S.X₁ B ≫ sheafTensorMap U.toScheme.sheaf (P.map S.f) v)
        (P.map_id B).symm).trans (comparison_natural f S.f (𝟙 B)).symm) (by
      change comparison f S.X₂ B ≫ R.map (P.map S.g) = P.map ((rightTensor B).map S.g) ≫ comparison f S.X₃ B
      dsimp only [R]
      rw [rightTensor_map,rightTensor_map]
      exact (congrArg (fun v : P.obj B ⟶ P.obj B ↦ comparison f S.X₂ B ≫ sheafTensorMap U.toScheme.sheaf (P.map S.g) v)
        (P.map_id B).symm).trans (comparison_natural f S.g (𝟙 B)).symm)
  exact ⟨U,hu,⟨(split.map R).ofIso equiv.symm⟩⟩

theorem left_sequence (S : ShortComplex X.Modules) (h : LocallySplit S) {m n r b : ℕ}
    (he : HasLocalFrames S.X₁ m) (hg : HasLocalFrames S.X₂ n) (hk : HasLocalFrames S.X₃ r)
    (B : X.Modules) (hB : HasLocalFrames B b) : LocallySplit (S.map (leftTensor B)) := by
  intro x
  obtain ⟨U,hu,⟨split⟩⟩ := h x
  let f := U.ι
  let P := Scheme.Modules.pullback f
  let R := leftTensor (P.obj B)
  let T := (S.map (leftTensor B)).map P
  let V := (S.map P).map R
  let equiv : T ≅ V := ShortComplex.isoMk (comparisonIso f B S.X₁ hB he)
    (comparisonIso f B S.X₂ hB hg) (comparisonIso f B S.X₃ hB hk) (by
      change comparison f B S.X₁ ≫ R.map (P.map S.f) = P.map ((leftTensor B).map S.f) ≫ comparison f B S.X₂
      dsimp only [R]
      rw [leftTensor_map,leftTensor_map]
      exact (congrArg (fun v : P.obj B ⟶ P.obj B ↦ comparison f B S.X₁ ≫ sheafTensorMap U.toScheme.sheaf v (P.map S.f))
        (P.map_id B).symm).trans (comparison_natural f (𝟙 B) S.f).symm) (by
      change comparison f B S.X₂ ≫ R.map (P.map S.g) = P.map ((leftTensor B).map S.g) ≫ comparison f B S.X₃
      dsimp only [R]
      rw [leftTensor_map,leftTensor_map]
      exact (congrArg (fun v : P.obj B ⟶ P.obj B ↦ comparison f B S.X₂ ≫ sheafTensorMap U.toScheme.sheaf v (P.map S.g))
        (P.map_id B).symm).trans (comparison_natural f (𝟙 B) S.g).symm)
  exact ⟨U,hu,⟨(split.map R).ofIso equiv.symm⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.TensorChangeBase
