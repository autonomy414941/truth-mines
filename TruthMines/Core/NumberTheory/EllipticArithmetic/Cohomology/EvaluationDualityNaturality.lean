/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TateEvaluationDuality

/-! Coefficient functoriality of the ordinary and Tate evaluation dualities. -/

@[expose] public noncomputable section

open CategoryTheory Opposite HomologicalComplex groupCohomology groupHomology
open scoped MonoidalCategory TensorProduct

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {A B : Rep ℤ G}

/-- Contravariant coefficient change is the existing internal-Hom
precomposition morphism. -/
def rationalCircleCharacterMap (φ : A ⟶ B) :
    rationalCircleCharacterRep B ⟶ rationalCircleCharacterRep A :=
  (MonoidalClosed.pre φ).app (Rep.trivial ℤ G (AddCircle (1:ℚ)))

theorem characterValue_map (φ : A ⟶ B) (χ : rationalCircleCharacterRep B) (a : A) :
    characterValue A ((rationalCircleCharacterMap φ).hom χ) a =
      characterValue B χ (φ.hom a) := by
  have h := congrArg
    (fun f : A ⊗ rationalCircleCharacterRep B ⟶ Rep.trivial ℤ G (AddCircle (1:ℚ)) =>
      f.hom (a ⊗ₜ[ℤ] χ))
    (MonoidalClosed.id_tensor_pre_app_comp_ev φ (Rep.trivial ℤ G (AddCircle (1:ℚ))))
  exact h

/-- The ordinary bar pairing commutes with actual covariant chain
coefficient change and contravariant cochain coefficient change. -/
theorem ordinaryBarEvaluation_naturality (φ : A ⟶ B) (n : ℕ)
    (f : (inhomogeneousCochains (rationalCircleCharacterRep B)).X n)
    (z : (inhomogeneousChains A).X n) :
    (ordinaryBarEvaluation A n
      ((cochainsMap (MonoidHom.id G) (rationalCircleCharacterMap φ)).f n f)).hom z =
    (ordinaryBarEvaluation B n f).hom ((chainsMap (MonoidHom.id G) φ).f n z) := by
  suffices h :
      (ordinaryBarEvaluation A n
        ((cochainsMap (MonoidHom.id G) (rationalCircleCharacterMap φ)).f n f)).hom =
      (ordinaryBarEvaluation B n f).hom.comp ((chainsMap (MonoidHom.id G) φ).f n).hom by
    exact congrArg (fun L => L z) h
  apply Finsupp.lhom_ext
  intro g a
  rw [LinearMap.comp_apply, chainsMap_f_single,
    ordinaryBarEvaluation_single, ordinaryBarEvaluation_single]
  exact characterValue_map φ (f g) a

/-- The canonical ordinary isomorphism is natural in every integral
coefficient representation. -/
theorem ordinaryGroupEvaluationDuality_naturality (φ : A ⟶ B) (n : ℕ)
    (x : groupCohomology (rationalCircleCharacterRep B) n) (z : groupHomology A n) :
    ordinaryGroupEvaluationDuality A n
      ((groupCohomology.functor ℤ G n).map (rationalCircleCharacterMap φ) x) z =
    ordinaryGroupEvaluationDuality B n x ((groupHomology.functor ℤ G n).map φ z) := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    (groupCohomology.π (rationalCircleCharacterRep B) n)).mp inferInstance x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    (groupHomology.π A n)).mp inferInstance z
  let U : inhomogeneousCochains (rationalCircleCharacterRep B) ⟶
      inhomogeneousCochains (rationalCircleCharacterRep A) :=
    cochainsMap (MonoidHom.id G) (rationalCircleCharacterMap φ)
  let V : inhomogeneousChains A ⟶ inhomogeneousChains B := chainsMap (MonoidHom.id G) φ
  have hx :
      (groupCohomology.functor ℤ G n).map (rationalCircleCharacterMap φ)
        (groupCohomology.π (rationalCircleCharacterRep B) n x) =
      groupCohomology.π (rationalCircleCharacterRep A) n (cyclesMap U n x) :=
    congrArg (fun m => m x) (homologyπ_naturality U n)
  have hz :
      (groupHomology.functor ℤ G n).map φ (groupHomology.π A n z) =
      groupHomology.π B n (cyclesMap V n z) :=
    congrArg (fun m => m z) (homologyπ_naturality V n)
  rw [hx, hz, ordinaryGroupEvaluationDuality_classes, ordinaryGroupEvaluationDuality_classes]
  have hix :
      groupCohomology.iCocycles (rationalCircleCharacterRep A) n (cyclesMap U n x) =
      U.f n (groupCohomology.iCocycles (rationalCircleCharacterRep B) n x) :=
    congrArg (fun m => m x) (cyclesMap_i U n)
  have hiz :
      groupHomology.iCycles B n (cyclesMap V n z) =
      V.f n (groupHomology.iCycles A n z) :=
    congrArg (fun m => m z) (cyclesMap_i V n)
  rw [hix,hiz]
  exact ordinaryBarEvaluation_naturality φ n _ _

variable [Fintype G]

/-- The finite bar pairing has the complementary naturality square
on chains of the dual coefficients and ordinary cochains. -/
theorem finiteBarEvaluation_naturality (φ : A ⟶ B) (n : ℕ)
    (w : (inhomogeneousChains (rationalCircleCharacterRep B)).X n)
    (f : (inhomogeneousCochains A).X n) :
    (finiteBarEvaluation A n
      ((chainsMap (MonoidHom.id G) (rationalCircleCharacterMap φ)).f n w)).hom f =
    (finiteBarEvaluation B n w).hom ((cochainsMap (MonoidHom.id G) φ).f n f) := by
  change finiteBarPair A n ((chainsMap (MonoidHom.id G) (rationalCircleCharacterMap φ)).f n w) f =
    finiteBarPair B n w ((cochainsMap (MonoidHom.id G) φ).f n f)
  induction w using Finsupp.induction_linear with
  | zero => simp; rfl
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add,map_add,map_add]
    exact congrArg₂ (·+·) h₁ h₂
  | single g χ =>
    rw [chainsMap_f_single, finiteBarPair_single, finiteBarPair_single]
    exact characterValue_map φ χ (f g)

/-- On every actual Tate term, the degreewise evaluation commutes
with the maps of Mathlib's Tate-complex functor. -/
theorem tateBarEvaluation_naturality (φ : A ⟶ B) (n : ℤ)
    (w : (tateComplex (rationalCircleCharacterRep B)).X (tateEvaluationReflect n))
    (f : (tateComplex A).X n) :
    (tateBarEvaluation A n
      ((tateComplex.map (rationalCircleCharacterMap φ)).f (tateEvaluationReflect n) w)).hom f =
    (tateBarEvaluation B n w).hom ((tateComplex.map φ).f n f) := by
  cases n with
  | ofNat n => exact finiteBarEvaluation_naturality φ n w f
  | negSucc n => exact ordinaryBarEvaluation_naturality φ n w f

/-- The evaluation character-duality is natural in the coefficients
in every integer degree of the genuine Tate cohomology. The degree
reflection is arithmetically -n-1. -/
theorem tateGroupEvaluationDuality_naturality (φ : A ⟶ B) (n : ℤ)
    (x : tateCohomology (rationalCircleCharacterRep B) (tateEvaluationReflect n))
    (z : tateCohomology A n) :
    tateGroupEvaluationDualityReflected A n
      ((tateCohomologyFunctor (tateEvaluationReflect n)).map (rationalCircleCharacterMap φ) x) z =
    tateGroupEvaluationDualityReflected B n x ((tateCohomologyFunctor n).map φ z) := by
  let U := tateComplex.map (rationalCircleCharacterMap φ)
  let V := tateComplex.map φ
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((tateComplex (rationalCircleCharacterRep B)).homologyπ (tateEvaluationReflect n))).mp
      inferInstance x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((tateComplex A).homologyπ n)).mp inferInstance z
  have hx :
      (tateCohomologyFunctor (tateEvaluationReflect n)).map (rationalCircleCharacterMap φ)
        ((tateComplex (rationalCircleCharacterRep B)).homologyπ (tateEvaluationReflect n) x) =
      (tateComplex (rationalCircleCharacterRep A)).homologyπ (tateEvaluationReflect n)
        (cyclesMap U (tateEvaluationReflect n) x) :=
    congrArg (fun m => m x) (homologyπ_naturality U (tateEvaluationReflect n))
  have hz :
      (tateCohomologyFunctor n).map φ ((tateComplex A).homologyπ n z) =
      (tateComplex B).homologyπ n (cyclesMap V n z) :=
    congrArg (fun m => m z) (homologyπ_naturality V n)
  rw [hx,hz,tateGroupEvaluationDuality_classes,tateGroupEvaluationDuality_classes]
  have hix :
      (tateComplex (rationalCircleCharacterRep A)).iCycles (tateEvaluationReflect n)
        (cyclesMap U (tateEvaluationReflect n) x) =
      U.f (tateEvaluationReflect n)
        ((tateComplex (rationalCircleCharacterRep B)).iCycles (tateEvaluationReflect n) x) :=
    congrArg (fun m => m x) (cyclesMap_i U (tateEvaluationReflect n))
  have hiz :
      (tateComplex B).iCycles n (cyclesMap V n z) = V.f n ((tateComplex A).iCycles n z) :=
    congrArg (fun m => m z) (cyclesMap_i V n)
  rw [hix,hiz]
  exact tateBarEvaluation_naturality φ n _ _

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
