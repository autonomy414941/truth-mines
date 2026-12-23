module

public import TruthMines.Core.Geometry.Hodge.HKR.SignedBarSimplicial
public import TruthMines.Core.Geometry.Hodge.HKR.RelativeHochschild
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# The signed two-sided bar resolution

The augmented chain complex is a quasi-isomorphism before forgetting
scalars, and over a field its terms are projective: they are scalar
extensions of the interior tensor powers. The exact augmentation target
is the existing diagonal module, so scalar extension computes native
relative Hochschild homology. See Weibel, An Introduction to Homological
Algebra, §§9.1.3–9.1.5.
-/

@[expose] public section

noncomputable section

universe u

namespace TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology HomologicalComplex
open scoped TensorProduct ChangeOfRings Simplicial
open TruthMines.Core.Geometry.Hodge.Hochschild

variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k)

/-- The actual bar complex of envelope modules. -/
def barComplex : ChainComplex (ModuleCat.{u} (envelopeRing B)) ℕ :=
  (alternatingFaceMapComplex _).obj (barBimoduleAugmented B).left

/-- The canonical chain augmentation of the signed bar complex. -/
def barEpsilon :
    barComplex B ⟶ (ChainComplex.single₀ _).obj (barBimoduleAugmented B).right :=
  AlternatingFaceMapComplex.ε.app (barBimoduleAugmented B)

def barForgetComplexIso :
    ((envelopeForgetAdd B).mapHomologicalComplex (ComplexShape.down ℕ)).obj (barComplex B) ≅
      AlternatingFaceMapComplex.obj (barBimoduleForgetAugmented B).left :=
  eqToIso (Functor.congr_obj (map_alternatingFaceMapComplex (envelopeForgetAdd B))
    (barBimoduleAugmented B).left)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem barEpsilon_forget_comp :
    ((envelopeForgetAdd B).mapHomologicalComplex (ComplexShape.down ℕ)).map (barEpsilon B) ≫
      (HomologicalComplex.singleMapHomologicalComplex (envelopeForgetAdd B) (ComplexShape.down ℕ) 0).hom.app
        (barBimoduleAugmented B).right =
    (barForgetComplexIso B).hom ≫ (barForgetContraction B).hom := by
  apply HomologicalComplex.to_single_hom_ext
  simp [barEpsilon, barForgetComplexIso, barForgetContraction,
    SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv, HomologicalComplex.eqToHom_f,
    HomologicalComplex.comp_f, AlternatingFaceMapComplex.ε_app_f_zero]
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

set_option linter.style.haveILetI false in
/-- The bar augmentation is a quasi-isomorphism, reflected from its
genuine contracting homotopy after forgetting to additive groups. -/
theorem barEpsilon_quasiIso : QuasiIso (barEpsilon B) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (envelopeForgetAdd B)]
  have h : QuasiIso ((barForgetComplexIso B).hom ≫ (barForgetContraction B).hom) := inferInstance
  rw [← barEpsilon_forget_comp B] at h
  let j := (HomologicalComplex.singleMapHomologicalComplex (envelopeForgetAdd B)
    (ComplexShape.down ℕ) 0).app (barBimoduleAugmented B).right
  letI : QuasiIso j.hom := inferInstance
  change QuasiIso (((envelopeForgetAdd B).mapHomologicalComplex _).map (barEpsilon B) ≫ j.hom) at h
  exact quasiIso_of_comp_right (hφφ' := h)



/-- The coproduct of the interior copies of the algebra in degree n. -/
abbrev interior (n : ℕ) : CommAlgCat.{u} k :=
  (sigmaConst.obj B).obj (ULift.{u} (Fin n))

abbrev interiorIndex (n : ℕ) (j : ULift.{u} (Fin n)) :
    cutIndexFunctor.{u}.obj (op ⦋n⦌) :=
  ⟨j.down.succ.castSucc⟩

def interiorApp (n : ℕ) : interior B n ⟶ (barAlgebra B).obj (op ⦋n⦌) :=
  Limits.Sigma.desc (fun j => barFactor B (op ⦋n⦌) (interiorIndex n j))

@[simp, reassoc (attr := simp)]
theorem interiorApp_factor (n : ℕ) (j : ULift.{u} (Fin n)) :
    Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) j ≫ interiorApp B n =
      barFactor B (op ⦋n⦌) (interiorIndex n j) :=
  Limits.Sigma.ι_comp_desc _ j

abbrev levelCofan (n : ℕ) : BinaryCofan (CommAlgCat.binaryCofan B B).pt (interior B n) :=
  BinaryCofan.mk (endpointApp B (op ⦋n⦌)) (interiorApp B n)

def levelLift (n : ℕ) {Y : CommAlgCat.{u} k} (f : (CommAlgCat.binaryCofan B B).pt ⟶ Y)
    (g : interior B n ⟶ Y) : (barAlgebra B).obj (op ⦋n⦌) ⟶ Y :=
  Limits.Sigma.desc (fun (j : cutIndexFunctor.{u}.obj (op ⦋n⦌)) =>
    if h0 : j.down.val = 0 then (CommAlgCat.binaryCofan B B).inl ≫ f
    else if hl : j.down.val = n + 1 then (CommAlgCat.binaryCofan B B).inr ≫ f
    else Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B)
        ⟨⟨j.down.val - 1, by have hj : j.down.val < n + 2 := j.down.isLt; omega⟩⟩ ≫ g)

@[simp, reassoc (attr := simp)]
theorem levelLift_first (n : ℕ) {Y : CommAlgCat.{u} k}
    (f : (CommAlgCat.binaryCofan B B).pt ⟶ Y) (g : interior B n ⟶ Y) :
    barFactor B (op ⦋n⦌) (firstIndex (op ⦋n⦌)) ≫ levelLift B n f g =
      (CommAlgCat.binaryCofan B B).inl ≫ f := by
  refine (Limits.Sigma.ι_comp_desc _ _).trans ?_
  rfl

@[simp, reassoc (attr := simp)]
theorem levelLift_last (n : ℕ) {Y : CommAlgCat.{u} k}
    (f : (CommAlgCat.binaryCofan B B).pt ⟶ Y) (g : interior B n ⟶ Y) :
    barFactor B (op ⦋n⦌) (lastIndex (op ⦋n⦌)) ≫ levelLift B n f g =
      (CommAlgCat.binaryCofan B B).inr ≫ f := by
  refine (Limits.Sigma.ι_comp_desc _ _).trans ?_
  simp [lastIndex]

@[simp, reassoc (attr := simp)]
theorem levelLift_inside (n : ℕ) {Y : CommAlgCat.{u} k}
    (f : (CommAlgCat.binaryCofan B B).pt ⟶ Y) (g : interior B n ⟶ Y)
    (j : ULift.{u} (Fin n)) :
    barFactor B (op ⦋n⦌) (interiorIndex n j) ≫ levelLift B n f g =
      Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) j ≫ g := by
  have hj := j.down.isLt
  have h0 : j.down.val + 1 ≠ 0 := by omega
  have hl : j.down.val + 1 ≠ n + 1 := by omega
  refine (Limits.Sigma.ι_comp_desc _ _).trans ?_
  dsimp only [interiorIndex, Fin.val_castSucc, Fin.val_succ]
  rw [dite_eq_right h0, dite_eq_right hl]
  have e : (ULift.up (⟨j.down.val + 1 - 1, by simp⟩ : Fin n)) = j :=
    ULift.ext (Fin.ext (Nat.add_sub_cancel _ _))
  rw [e]

theorem levelLift_inl (n : ℕ) {Y : CommAlgCat.{u} k}
    (f : (CommAlgCat.binaryCofan B B).pt ⟶ Y) (g : interior B n ⟶ Y) :
    endpointApp B (op ⦋n⦌) ≫ levelLift B n f g = f := by
  apply (CommAlgCat.binaryCofanIsColimit B B).hom_ext
  rintro ⟨i⟩
  cases i
  · change (CommAlgCat.binaryCofan B B).inl ≫ endpointApp B _ ≫ _ = _
    rw [endpointApp_inl_assoc, levelLift_first]
  · change (CommAlgCat.binaryCofan B B).inr ≫ endpointApp B _ ≫ _ = _
    rw [endpointApp_inr_assoc, levelLift_last]

theorem levelLift_inr (n : ℕ) {Y : CommAlgCat.{u} k}
    (f : (CommAlgCat.binaryCofan B B).pt ⟶ Y) (g : interior B n ⟶ Y) :
    interiorApp B n ≫ levelLift B n f g = g := by
  apply Limits.Sigma.hom_ext _ _
  intro i
  rw [interiorApp_factor_assoc, levelLift_inside]

theorem barFactor_cases (n : ℕ) (j : cutIndexFunctor.{u}.obj (op ⦋n⦌)) :
    j = firstIndex (op ⦋n⦌) ∨ j = lastIndex (op ⦋n⦌) ∨
      ∃ i : ULift.{u} (Fin n), j = interiorIndex n i := by
  by_cases h0 : j.down.val = 0
  · exact Or.inl (ULift.ext (Fin.ext h0))
  by_cases hl : j.down.val = n + 1
  · exact Or.inr (Or.inl (ULift.ext (Fin.ext hl)))
  have hj : j.down.val < n + 2 := j.down.isLt
  refine Or.inr (Or.inr ⟨⟨⟨j.down.val - 1, by omega⟩⟩, ULift.ext (Fin.ext ?_)⟩)
  change j.down.val = j.down.val - 1 + 1
  omega

/-- The two endpoint factors and all interior factors give the bar level
as an actual binary coproduct of commutative algebras. -/
def levelCofanIsColimit (n : ℕ) : IsColimit (levelCofan B n) :=
  BinaryCofan.IsColimit.mk _ (fun f g => levelLift B n f g)
    (fun f g => levelLift_inl B n f g) (fun f g => levelLift_inr B n f g)
    (fun f g t hl hr => by
      change endpointApp B _ ≫ t = f at hl
      change interiorApp B n ≫ t = g at hr
      exact Limits.Sigma.hom_ext t (levelLift B n f g) (fun j => by
        change barFactor B _ j ≫ t = barFactor B _ j ≫ levelLift B n f g
        rcases barFactor_cases n j with (rfl | rfl | ⟨i, rfl⟩)
        · rw [levelLift_first, ← endpointApp_inl, Category.assoc, hl]
        · rw [levelLift_last, ← endpointApp_inr, Category.assoc, hl]
        · rw [levelLift_inside, ← interiorApp_factor, Category.assoc, hr]) )

def levelTensorIso (n : ℕ) : (barAlgebra B).obj (op ⦋n⦌) ≅
    (CommAlgCat.binaryCofan (CommAlgCat.binaryCofan B B).pt (interior B n)).pt :=
  (levelCofanIsColimit B n).coconePointUniqueUpToIso
    (CommAlgCat.binaryCofanIsColimit (CommAlgCat.binaryCofan B B).pt (interior B n))

theorem endpoint_comp_levelTensorIso (n : ℕ) :
    endpointApp B (op ⦋n⦌) ≫ (levelTensorIso B n).hom =
      (CommAlgCat.binaryCofan (CommAlgCat.binaryCofan B B).pt (interior B n)).inl :=
  (levelCofanIsColimit B n).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.left⟩


open scoped TensorProduct ChangeOfRings
open TruthMines.Core.Geometry.Hodge.Hochschild

section TensorModule

variable (C D : CommAlgCat.{u} k)

abbrev leftTensorModule : ModuleCat.{u} C :=
  (underModuleFunctor C).obj (Under.mk (CommAlgCat.binaryCofan C D).inl)

abbrev extendedModule : ModuleCat.{u} C :=
  (ModuleCat.extendScalars (algebraMap k C)).obj (ModuleCat.of k D)

/-- The original ground action and its restriction along the structure
map agree on the actual coefficient algebra. -/
def groundActionIso :
    ((ModuleCat.restrictScalars (algebraMap k C)).obj (ModuleCat.of C C)) ≃ₗ[k] C where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := (Algebra.smul_def r (show C from x)).symm

abbrev groundTensorIso :
    TensorProduct k ((ModuleCat.restrictScalars (algebraMap k C)).obj (ModuleCat.of C C))
      (ModuleCat.of k D) ≃ₗ[k] C ⊗[k] D :=
  TensorProduct.congr (groundActionIso C) (LinearEquiv.refl k D)

set_option backward.isDefEq.respectTransparency false in
theorem groundTensorIso_tmul (c : C) (d : D) :
    groundTensorIso C D (c ⊗ₜ[k,algebraMap k C] d) = c ⊗ₜ[k] d := by
  rw [TensorProduct.congr_tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The module of the tensor algebra via its left inclusion is genuine
extension of scalars of the right factor. -/
def algebraTensorModuleIso : extendedModule C D ≃ₗ[C] leftTensorModule C D where
  toFun := groundTensorIso C D
  invFun := (groundTensorIso C D).symm
  left_inv := (groundTensorIso C D).left_inv
  right_inv := (groundTensorIso C D).right_inv
  map_add' := (groundTensorIso C D).map_add
  map_smul' a t := by
    induction t using TensorProduct.inductionOn with
    | tmul c d =>
      let c' : C := c
      change groundTensorIso C D ((a*c') ⊗ₜ[k,algebraMap k C] d) =
        (a ⊗ₜ[k] (1 : D)) * groundTensorIso C D (c' ⊗ₜ[k,algebraMap k C] d)
      calc
        _ = (a * c') ⊗ₜ[k] (show D from d) := groundTensorIso_tmul C D _ _
        _ = _ := by
          rw [groundTensorIso_tmul C D c' (show D from d)]
          exact (Algebra.TensorProduct.tmul_mul_tmul a c' (1 : D) (show D from d)).trans
            (congrArg (fun x : D => (a * c') ⊗ₜ[k] x) (one_mul d)) |>.symm
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
theorem algebraTensorModuleIso_tmul (c : C) (d : D) :
    (algebraTensorModuleIso C D) (c ⊗ₜ[k,algebraMap k C] d) = c ⊗ₜ[k] d :=
  groundTensorIso_tmul C D c d

end TensorModule

abbrev envelopeAlg := (CommAlgCat.binaryCofan B B).pt

def levelUnderIso (n : ℕ) :
    Under.mk (endpointApp B (op ⦋n⦌)) ≅
      Under.mk (CommAlgCat.binaryCofan (envelopeAlg B) (interior B n)).inl :=
  Under.isoMk (levelTensorIso B n) (endpoint_comp_levelTensorIso B n)

/-- The actual bar module in degree n is the scalar extension of the
interior tensor power of the input algebra. -/
def barLevelModuleIso (n : ℕ) : (barComplex B).X n ≅
    extendedModule (envelopeAlg B) (interior B n) :=
  (envelopeModuleFunctor B).mapIso (levelUnderIso B n) ≪≫
    (algebraTensorModuleIso (envelopeAlg B) (interior B n)).symm.toModuleIso

set_option backward.isDefEq.respectTransparency false in
theorem diagonalMap_ringHom :
    ((forget₂ (CommAlgCat k) CommRingCat).map (diagonalMap B)).hom = multiplication k B := by
  suffices e : (diagonalMap B).hom = Algebra.TensorProduct.lmul' (S := B) k by
    exact congrArg AlgHom.toRingHom e
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change (diagonalMap B).hom (a ⊗ₜ[k] b) = a * b
  have ea : (diagonalMap B).hom (a ⊗ₜ[k] (1 : B)) = a :=
    congrArg (fun f : B ⟶ B => f.hom a) (diagonalMap_inl B)
  have eb : (diagonalMap B).hom ((1 : B) ⊗ₜ[k] b) = b :=
    congrArg (fun f : B ⟶ B => f.hom b) (diagonalMap_inr B)
  have ep : (a ⊗ₜ[k] (1 : B)) * ((1 : B) ⊗ₜ[k] b) = a ⊗ₜ[k] b := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact (congrArg (fun x : B ⊗[k] B => (diagonalMap B).hom x) ep.symm).trans
    ((map_mul (diagonalMap B).hom _ _).trans (congrArg₂ (· * ·) ea eb))

set_option backward.isDefEq.respectTransparency false in
theorem barAugmentationTarget :
    (barBimoduleAugmented B).right = diagonal k B := by
  change (ModuleCat.restrictScalars ((forget₂ (CommAlgCat k) CommRingCat).map
    (diagonalMap B)).hom).obj (ModuleCat.of B B) = diagonal k B
  rw [diagonalMap_ringHom]

section Field

variable {K : Type u} [Field K] (A : CommAlgCat.{u} K)

set_option linter.style.haveILetI false in
theorem barDegreeProjective (n : ℕ) : Projective ((barComplex A).X n) := by
  let E := ModuleCat.extendScalars.{u,u,u} (algebraMap K (envelopeAlg A))
  let M := ModuleCat.of K (interior A n)
  letI : (ModuleCat.restrictScalars.{u} (algebraMap K (envelopeAlg A))).PreservesEpimorphisms :=
    { preserves := fun f h => by
        rw [ModuleCat.epi_iff_surjective] at h ⊢
        exact h }
  letI : E.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (algebraMap K (envelopeAlg A)))
  have hM : Projective M := ModuleCat.projective_of_free (Module.Free.chooseBasis K M)
  exact Projective.of_iso (barLevelModuleIso A n).symm (E.projective_obj_of_projective hM)

set_option linter.style.haveILetI false in
/-- Weibel's two-sided bar resolution, on the actual diagonal module. -/
def signedBarResolution : ProjectiveResolution (diagonal K A) where
  complex := barComplex A
  projective := barDegreeProjective A
  π := barEpsilon A ≫ (ChainComplex.single₀ _).map (eqToHom (barAugmentationTarget A))
  quasiIso := by
    letI : QuasiIso (barEpsilon A) := barEpsilon_quasiIso A
    let e := (ChainComplex.single₀ (ModuleCat.{u} (envelopeRing A))).mapIso
      (eqToIso (barAugmentationTarget A))
    change QuasiIso (barEpsilon A ≫ e.hom)
    infer_instance

/-- Scalar extension of the signed two-sided bar computes actual native
diagonal Tor, as a module over the algebra in every degree. -/
def signedBarHomology (n : ℕ) : relative K A n ≅
    (((ModuleCat.extendScalars (multiplication K A)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (signedBarResolution A).complex).homology n :=
  (signedBarResolution A).isoLeftDerivedObj (ModuleCat.extendScalars (multiplication K A)) n


end Field

end TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
