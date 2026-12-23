module

public import TruthMines.Core.Geometry.Hodge.HKR.ExplicitHKRWord

/-!
# Naturality of the explicit Hochschild-to-forms map

An algebra map acts on every position of the signed Hochschild word and
by the genuine universal map of Kähler differentials on each exterior
factor. Taking the scalar-extension adjoint expresses this as a square
of chain maps over the target algebra. No smoothness, flatness or
étaleness of the algebra map is needed for the square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct ChangeOfRings TruthMines.Core.Geometry.Hodge.Hochschild KaehlerDifferential

namespace TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar

universe u

section Classical

variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : A ⟶ B)

def interiorMap (n : ℕ) : interior A n ⟶ interior B n :=
  Limits.Sigma.desc (fun j : ULift.{u} (Fin n) =>
    f ≫ Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) j)

theorem interiorMap_word (n : ℕ) (a : Fin n → A) :
    (interiorMap f n).hom (interiorWord A n a) = interiorWord B n (fun j => f.hom (a j)) := by
  unfold interiorWord
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (fun h : A ⟶ interior B n => h.hom (a j))
    (Limits.Sigma.ι_comp_desc (fun q : ULift.{u} (Fin n) =>
      f ≫ Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) q) (ULift.up j))

abbrev rf : A →+* B := f.hom.toRingHom

theorem structureMapAlong : (rf f).comp (algebraMap k A) = algebraMap k B :=
  RingHom.ext fun x => f.hom.commutes x

def classicalLevelBaseChange (n : ℕ) :
    (ModuleCat.extendScalars (rf f)).obj ((classicalHochschildComplex A).X n) ≅
      leftTensorModule B (interior A n) :=
  (ModuleCat.extendScalars (rf f)).mapIso
      (algebraTensorModuleIso A (interior A n)).symm.toModuleIso ≪≫
    (underivedCompOfCompEq (algebraMap k A) (rf f) (structureMapAlong f)).symm.app
      (ModuleCat.of k (interior A n)) ≪≫
    (algebraTensorModuleIso B (interior A n)).toModuleIso

def nextClassicalLevel (n : ℕ) :
    (ModuleCat.extendScalars (rf f)).obj ((classicalHochschildComplex A).X n) ⟶
      (classicalHochschildComplex B).X n :=
  (classicalLevelBaseChange f n).hom ≫
    (algebraTensorModuleIso B (interior A n)).symm.toModuleIso.hom ≫
    (ModuleCat.extendScalars (algebraMap k B)).map
      ((algebraGroundModule (k := k)).map (interiorMap f n)) ≫
    (algebraTensorModuleIso B (interior B n)).toModuleIso.hom

set_option backward.isDefEq.respectTransparency false in
theorem classicalLevelBaseChange_word (n : ℕ) (b : B) (a : Fin (n + 1) → A) :
    (classicalLevelBaseChange f n).hom (b ⊗ₜ[A,rf f] hochschildWord A n a) =
      (b * f.hom (a 0)) ⊗ₜ[k] interiorWord A n (fun j => a j.succ) := by
  let e := algebraTensorModuleIso A (interior A n)
  let e' := algebraTensorModuleIso B (interior A n)
  let j := (underivedCompOfCompEq (algebraMap k A) (rf f) (structureMapAlong f)).symm.app
    (ModuleCat.of k (interior A n))
  let w := interiorWord A n (fun i => a i.succ)
  have h : e.symm (hochschildWord A n a) = (a 0) ⊗ₜ[k,algebraMap k A] w :=
    e.symm_apply_eq.mpr (algebraTensorModuleIso_tmul A (interior A n) _ w).symm
  change e' (j.hom ((ModuleCat.extendScalars (rf f)).map e.symm.toModuleIso.hom
    (b ⊗ₜ[A,rf f] hochschildWord A n a))) = _
  rw [ModuleCat.ExtendScalars.map_tmul]
  change e' (j.hom (b ⊗ₜ[A,rf f] e.symm (hochschildWord A n a))) = _
  rw [h]
  exact (congrArg e' (underivedCompOfCompEq_inv_tmul _ _ _ _ b (a 0) w)).trans
    (algebraTensorModuleIso_tmul B (interior A n) _ w)

set_option backward.isDefEq.respectTransparency false in
theorem nextClassicalLevel_word (n : ℕ) (b : B) (a : Fin (n + 1) → A) :
    nextClassicalLevel f n (b ⊗ₜ[A,rf f] hochschildWord A n a) =
      b • hochschildWord B n (fun j => f.hom (a j)) := by
  let e := algebraTensorModuleIso B (interior A n)
  let e' := algebraTensorModuleIso B (interior B n)
  let i := (algebraGroundModule (k := k)).map (interiorMap f n)
  let w := interiorWord A n (fun j => a j.succ)
  change e' ((ModuleCat.extendScalars (algebraMap k B)).map i
    (e.symm ((classicalLevelBaseChange f n).hom (b ⊗ₜ[A,rf f] hochschildWord A n a)))) = _
  have h : e.symm ((b * f.hom (a 0)) ⊗ₜ[k] w) =
      (b * f.hom (a 0)) ⊗ₜ[k,algebraMap k B] w :=
    e.symm_apply_eq.mpr (algebraTensorModuleIso_tmul B (interior A n) _ w).symm
  rw [classicalLevelBaseChange_word f n, h, ModuleCat.ExtendScalars.map_tmul]
  have wh : i w = interiorWord B n (fun j => f.hom (a j.succ)) :=
    interiorMap_word f n (fun j => a j.succ)
  rw [wh]
  refine (algebraTensorModuleIso_tmul B (interior B n) _ _).trans ?_
  change (b * f.hom (a 0)) ⊗ₜ[k] _ =
    (b ⊗ₜ[k] (1 : interior B n)) * (f.hom (a 0) ⊗ₜ[k] _)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]



set_option backward.isDefEq.respectTransparency false in
theorem nextClassicalLevel_ext (n : ℕ) {M : ModuleCat.{u} B}
    {g h : (ModuleCat.extendScalars (rf f)).obj ((classicalHochschildComplex A).X n) ⟶ M}
    (e : ∀ a : Fin (n + 1) → A,
      g ((1 : B) ⊗ₜ[A,rf f] hochschildWord A n a) =
      h ((1 : B) ⊗ₜ[A,rf f] hochschildWord A n a)) : g = h := by
  let E := ModuleCat.extendRestrictScalarsAdj (rf f)
  apply (E.homEquiv _ _).injective
  apply classicalHochschild_word_ext A n
  exact e

/-- Adjacent and cyclic products commute with a map of commutative algebras. -/
theorem standardFaceWord_commutes (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 2) → A) :
    standardFaceWord B n i (fun j => f.hom (a j)) = fun j => f.hom (standardFaceWord A n i a j) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [standardFaceWord, standardFaceWord, Fin.lastCases_last, Fin.lastCases_last]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [cyclicFaceWord, Fin.cons_zero, map_mul]
    · rfl
  · rw [standardFaceWord, standardFaceWord, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    exact (Fin.comp_contractNth (· * ·) (· * ·) (map_mul f.hom) j.castSucc a).symm

local instance extendNextAdditive : (ModuleCat.extendScalars.{u,u,u} (rf f)).Additive :=
  (ModuleCat.extendRestrictScalarsAdj (rf f)).left_adjoint_additive

def classicalChangeSource : ChainComplex (ModuleCat.{u} B) ℕ :=
  ((ModuleCat.extendScalars (rf f)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (classicalHochschildComplex A)

set_option backward.isDefEq.respectTransparency false in
theorem nextClassicalLevel_comm (n : ℕ) :
    nextClassicalLevel f (n+1) ≫ (classicalHochschildComplex B).d (n+1) n =
      (classicalChangeSource f).d (n+1) n ≫ nextClassicalLevel f n := by
  apply nextClassicalLevel_ext f (n + 1)
  intro a
  change (classicalHochschildComplex B).d (n+1) n
    (nextClassicalLevel f (n+1) ((1 : B) ⊗ₜ[A,rf f] hochschildWord A (n+1) a)) =
      nextClassicalLevel f n ((ModuleCat.extendScalars (rf f)).map
        ((classicalHochschildComplex A).d (n+1) n)
        ((1 : B) ⊗ₜ[A,rf f] hochschildWord A (n+1) a))
  rw [nextClassicalLevel_word, one_smul, classicalHochschild_d_word,
    ModuleCat.ExtendScalars.map_tmul, classicalHochschild_d_word]
  let U := ((ModuleCat.restrictScalars (rf f)).obj (ModuleCat.of B B))
  let t := TensorProduct.mk A U ((classicalHochschildComplex A).X n) (show U from (1 : B))
  change _ = (nextClassicalLevel f n).hom (t (∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
    hochschildWord A n (standardFaceWord A n i a)))
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [standardFaceWord_commutes f n i a]
  exact (one_smul B _).symm.trans (nextClassicalLevel_word f n 1 _).symm

def classicalChangeMap : classicalChangeSource f ⟶ classicalHochschildComplex B :=
  ChainComplex.ofHom (nextClassicalLevel f) (nextClassicalLevel_comm f)


end Classical

section Differential

variable {K : Type u} [Field K] {A B : CommAlgCat.{u} K} (f : A ⟶ B)

local instance extendFormsAdditive : (ModuleCat.extendScalars.{u,u,u} (rf f)).Additive :=
  (ModuleCat.extendRestrictScalarsAdj (rf f)).left_adjoint_additive

/-- Scalar extension of the genuine map of Kähler differentials. -/
abbrev kahlerTensorChange :
    let : Algebra A B := (rf f).toAlgebra
    B ⊗[A] Ω[A⁄K] →ₗ[B] Ω[B⁄K] := by
  let : Algebra A B := (rf f).toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq'
    (show algebraMap K B = (algebraMap A B).comp (algebraMap K A) from (structureMapAlong f).symm)
  exact KaehlerDifferential.mapBaseChange K A B

theorem kahlerTensorChange_one_D (a : A) :
    let : Algebra A B := (rf f).toAlgebra
    kahlerTensorChange f ((1 : B) ⊗ₜ[A] KaehlerDifferential.D K A a) =
      KaehlerDifferential.D K B (f.hom a) := by
  let : Algebra A B := (rf f).toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq'
    (show algebraMap K B = (algebraMap A B).comp (algebraMap K A) from (structureMapAlong f).symm)
  change KaehlerDifferential.mapBaseChange K A B ((1 : B) ⊗ₜ[A] KaehlerDifferential.D K A a) =
    KaehlerDifferential.D K B (algebraMap A B a)
  rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

/-- The ordinary exterior map on forms after extension of coefficients. -/
def formsChangeLevel (n : ℕ) :
    (ModuleCat.extendScalars (rf f)).obj ((affineKahlerFormsComplex A).X n) ⟶
      (affineKahlerFormsComplex B).X n := by
  let : Algebra A B := (rf f).toAlgebra
  exact (extendScalarsTensorIso (B := B) (ModuleCat.of A (⋀[A]^n Ω[A⁄K]))).hom ≫
    (exteriorBaseChange A B Ω[A⁄K] n).toModuleIso.hom ≫
    ModuleCat.ofHom (exteriorPower.map n (kahlerTensorChange f))

set_option backward.isDefEq.respectTransparency false in
theorem formsChangeLevel_tmul_D (n : ℕ) (b : B) (v : Fin n → A) :
    formsChangeLevel f n
      (b ⊗ₜ[A,rf f] exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D K A (v j))) =
      b • exteriorPower.ιMulti B n (fun j => KaehlerDifferential.D K B (f.hom (v j))) := by
  let : Algebra A B := (rf f).toAlgebra
  let w := exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D K A (v j))
  change exteriorPower.map n (kahlerTensorChange f) (exteriorBaseChange A B Ω[A⁄K] n
    ((extendScalarsTensorIso (B := B) (ModuleCat.of A (⋀[A]^n Ω[A⁄K]))).hom (b ⊗ₜ[A,rf f] w))) = _
  have h := extendScalarsTensorIso_tmul (ModuleCat.of A (⋀[A]^n Ω[A⁄K])) b w
  rw [h]
  unfold w
  rw [exteriorBaseChange_tmul_ιMulti, map_smul, exteriorPower.map_apply_ιMulti]
  exact congrArg (fun t => b • exteriorPower.ιMulti B n t)
    (funext fun j => kahlerTensorChange_one_D f (v j))

/-- Exterior pullback as a chain map for the zero-differential complexes. -/
def formsChangeMap :
    ((ModuleCat.extendScalars (rf f)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (affineKahlerFormsComplex A) ⟶ affineKahlerFormsComplex B := by
  refine ChainComplex.ofHom (formsChangeLevel f) (fun n => ?_)
  change formsChangeLevel f (n + 1) ≫ 0 = (ModuleCat.extendScalars (rf f)).map 0 ≫ formsChangeLevel f n
  rw [Functor.map_zero, comp_zero, zero_comp]

private theorem unitTensor_moveScalar (n : ℕ) (a : A) (z : (affineKahlerFormsComplex A).X n) :
    ((1 : B) ⊗ₜ[A,rf f] (a • z)) =
      f.hom a ⊗ₜ[A,rf f] z := by
  let U := (ModuleCat.restrictScalars (rf f)).obj (ModuleCat.of B B)
  let b : U := (1 : B)
  change b ⊗ₜ[A] (a • z) = (show U from f.hom a) ⊗ₜ[A] z
  have h : a • b = (show U from f.hom a) := by
    change (f.hom a : B) * 1 = f.hom a
    exact mul_one _
  exact (TensorProduct.tmul_smul a b z).trans (congrArg (fun x : U => x ⊗ₜ[A] z) h)

set_option backward.isDefEq.respectTransparency false in
private theorem explicitHKR_natural_term [CharZero K] (n : ℕ) :
    nextClassicalLevel f n ≫ (explicitHKRChainMap B).f n =
      (ModuleCat.extendScalars (rf f)).map ((explicitHKRChainMap A).f n) ≫ formsChangeLevel f n := by
  apply nextClassicalLevel_ext f n
  intro a
  change (explicitHKRChainMap B).f n (nextClassicalLevel f n
    ((1 : B) ⊗ₜ[A,rf f] hochschildWord A n a)) =
      formsChangeLevel f n ((ModuleCat.extendScalars (rf f)).map ((explicitHKRChainMap A).f n)
        ((1 : B) ⊗ₜ[A,rf f] hochschildWord A n a))
  rw [nextClassicalLevel_word, one_smul, explicitHKRChainMap_f_word,
    ModuleCat.ExtendScalars.map_tmul, explicitHKRChainMap_f_word]
  simp only [smul_smul]
  rw [unitTensor_moveScalar, formsChangeLevel_tmul_D, map_mul, f.hom.commutes]

/-- The factorial-normalized ordinary HKR comparison commutes with every
actual map of algebras over the same characteristic-zero ground field. -/
theorem explicitHKRChainMap_natural [CharZero K] :
    classicalChangeMap f ≫ explicitHKRChainMap B =
      ((ModuleCat.extendScalars (rf f)).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (explicitHKRChainMap A) ≫ formsChangeMap f := by
  ext n : 1
  exact explicitHKR_natural_term f n

end Differential

end TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
