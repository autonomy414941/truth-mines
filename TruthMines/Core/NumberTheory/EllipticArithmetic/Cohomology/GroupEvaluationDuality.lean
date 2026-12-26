/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.Opposite

/-! The ordinary evaluation duality of group homology and cohomology
(Brown, Cohomology of Groups, VI Proposition 7.1), using the actual
inhomogeneous bar complexes and the injective rational-circle module. -/

@[expose] public noncomputable section

open CategoryTheory Opposite HomologicalComplex groupCohomology groupHomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

/-- The rational-circle coefficient object. -/
abbrev rationalCircleModule : ModuleCat ℤ := ModuleCat.of ℤ (AddCircle (1:ℚ))

/-- The linear Yoneda functor with values in the injective rational
circle, i.e. the contravariant character functor. -/
abbrev rationalCircleDualFunctor : (ModuleCat ℤ)ᵒᵖ ⥤ ModuleCat ℤ :=
  (linearYoneda ℤ (ModuleCat ℤ)).obj rationalCircleModule

instance rationalCircleDualFunctor_preservesHomology : rationalCircleDualFunctor.PreservesHomology := by
  let : Injective rationalCircleModule :=
    Module.injective_object_of_injective_module ℤ (AddCircle (1:ℚ))
      (inj := (Module.Baer.of_divisible (AddCircle (1:ℚ))).injective)
  let U := forget₂ (ModuleCat ℤ) AddCommGrpCat
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply ((S.map rationalCircleDualFunctor).exact_map_iff_of_faithful U).1
  change ((S.map (preadditiveYonedaObj rationalCircleModule)).map
    (forget₂ _ AddCommGrpCat)).Exact
  exact (hS.map (preadditiveYonedaObj rationalCircleModule)).map (forget₂ _ AddCommGrpCat)

-- This local comparison uses the chosen integral module structure,
-- not a second choice of the module structure on an underlying group.
def rationalCircleLinearCharacterEquiv (M : Type) [AddCommGroup M] [m : Module ℤ M] :
    (M →ₗ[ℤ] AddCircle (1:ℚ)) ≃+ CharacterModule M where
  toFun f := f.toAddMonoidHom
  invFun f := {
    toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro n x
      change f (m.smul n x) = n • f x
      rw [int_smul_eq_zsmul m]
      exact f.map_zsmul n x }
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  map_add' _ _ := rfl

/-- Linear module morphisms into the rational circle are exactly the
standard Mathlib character module. -/
def rationalCircleDualCharacterEquiv (M : ModuleCat ℤ) :
    (rationalCircleDualFunctor.obj (op M) : Type) ≃ₗ[ℤ] CharacterModule M :=
  ( (ModuleCat.homAddEquiv (M := M) (N := rationalCircleModule)).trans
      (@rationalCircleLinearCharacterEquiv M M.isAddCommGroup M.isModule)).toIntLinearEquiv

/-- Regard the actual chosen homology of a short complex as the kernel
inside its cokernel. This expresses the same homology using the right
homology data, with no change of the represented homology object. -/
def evaluationRightHomologyData (S : ShortComplex (ModuleCat ℤ)) :
    S.RightHomologyData where
  Q := S.opcycles
  H := S.homology
  p := S.pOpcycles
  ι := S.homologyι
  wp := S.f_pOpcycles
  hp := S.opcyclesIsCokernel
  wι := S.homologyι_comp_fromOpcycles
  hι := S.homologyIsKernel

/-- Homology of the actual opposite character complex, canonically
identified with the character object of the original homology. -/
def rationalCircleDualHomologyIso (S : ShortComplex (ModuleCat ℤ)) :
    (S.op.map rationalCircleDualFunctor).homology ≅
      rationalCircleDualFunctor.obj (op S.homology) :=
  ((evaluationRightHomologyData S).op.map rationalCircleDualFunctor).homologyIso

/-- The canonical dual-homology isomorphism evaluates on the actual
cycle representatives, not a chosen abstract isomorphism of groups. -/
theorem rationalCircleDualHomologyIso_evaluation (S : ShortComplex (ModuleCat ℤ)) :
    (S.op.map rationalCircleDualFunctor).homologyπ ≫
      (rationalCircleDualHomologyIso S).hom ≫ rationalCircleDualFunctor.map S.homologyπ.op =
    (S.op.map rationalCircleDualFunctor).iCycles ≫ rationalCircleDualFunctor.map S.iCycles.op := by
  let h := (evaluationRightHomologyData S).op.map rationalCircleDualFunctor
  change _ ≫ h.homologyIso.hom ≫ _ = _
  rw [h.homologyπ_comp_homologyIso_hom_assoc]
  change h.cyclesIso.hom ≫ rationalCircleDualFunctor.map S.homologyι.op ≫
    rationalCircleDualFunctor.map S.homologyπ.op = _
  rw [← Functor.map_comp, ← op_comp, S.homology_π_ι, op_comp, Functor.map_comp,
    ← Category.assoc]
  change (h.cyclesIso.hom ≫ h.i) ≫ _ = _
  rw [h.cyclesIso_hom_comp_i]

/-- With an explicit pairing isomorphism of short complexes, character
evaluation of two homology classes is the pairing of their cycles. -/
theorem shortComplexCharacterEvaluation
    (S T : ShortComplex (ModuleCat ℤ)) (e : T ≅ S.op.map rationalCircleDualFunctor)
    (x : T.cycles) (z : S.cycles) :
    ((ShortComplex.homologyMapIso e ≪≫ rationalCircleDualHomologyIso S).hom
      (T.homologyπ x)).hom (S.homologyπ z) =
      (e.hom.τ₂ (T.iCycles x)).hom (S.iCycles z) := by
  let F := rationalCircleDualFunctor
  have h : T.homologyπ ≫ ShortComplex.homologyMap e.hom ≫
      (rationalCircleDualHomologyIso S).hom ≫ F.map S.homologyπ.op =
      T.iCycles ≫ e.hom.τ₂ ≫ F.map S.iCycles.op := by
    rw [ShortComplex.homologyπ_naturality_assoc, rationalCircleDualHomologyIso_evaluation,
      ← Category.assoc, ShortComplex.cyclesMap_i, Category.assoc]
  exact congrArg (fun f => (f x).hom z) h

variable {G : Type} [Group G] (A : Rep ℤ G)

/-- The actual internal Hom from a representation to the trivial
rational-circle representation, with its contragredient action. -/
abbrev rationalCircleCharacterRep : Rep ℤ G :=
  (Rep.ihom A).obj (Rep.trivial ℤ G (AddCircle (1:ℚ)))

/-- Evaluation on the bar chains, the universal property of finitely
supported tuples, as a degreewise linear equivalence. -/
def ordinaryBarEvaluation (n : ℕ) :
    ((inhomogeneousCochains (rationalCircleCharacterRep A)).X n : Type) ≃ₗ[ℤ]
      (rationalCircleDualFunctor.obj (op ((inhomogeneousChains A).X n)) : Type) :=
  ((AddEquiv.arrowCongr (Equiv.refl (Fin n → G))
      (show (rationalCircleCharacterRep A : Type) ≃+ CharacterModule A from
        @rationalCircleLinearCharacterEquiv A A.hV1 A.hV2)).trans
      (Finsupp.liftAddHom.trans
        (rationalCircleDualCharacterEquiv ((inhomogeneousChains A).X n)).toAddEquiv.symm
        )).toIntLinearEquiv

/-- The character representation is evaluated on an element of its
original coefficient representation. -/
abbrev characterValue (χ : rationalCircleCharacterRep A) : A →ₗ[ℤ] AddCircle (1:ℚ) := χ

/-- Value of the evaluation pairing on an individual bar simplex. -/
theorem ordinaryBarEvaluation_single (n : ℕ)
    (f : (inhomogeneousCochains (rationalCircleCharacterRep A)).X n)
    (g : Fin n → G) (a : A) :
    (ordinaryBarEvaluation A n f).hom (Finsupp.single g a) = characterValue A (f g) a := by
  change Finsupp.liftAddHom (fun t => (characterValue A (f t)).toAddMonoidHom)
    (Finsupp.single g a) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

/-- The bar differentials are adjoint under the actual evaluation
pairing, with the contragredient action accounting for the inverse in
the first term of the chain differential. -/
theorem ordinaryBarEvaluation_adjoint (n : ℕ)
    (f : (inhomogeneousCochains (rationalCircleCharacterRep A)).X n)
    (z : (inhomogeneousChains A).X (n+1)) :
    (ordinaryBarEvaluation A (n+1)
      ((inhomogeneousCochains (rationalCircleCharacterRep A)).d n (n+1) f)).hom z =
      (ordinaryBarEvaluation A n f).hom ((inhomogeneousChains A).d (n+1) n z) := by
  suffices h : (ordinaryBarEvaluation A (n+1)
      ((inhomogeneousCochains (rationalCircleCharacterRep A)).d n (n+1) f)).hom =
    (ordinaryBarEvaluation A n f).hom.comp ((inhomogeneousChains A).d (n+1) n).hom by
    exact congrArg (fun L => L z) h
  apply Finsupp.lhom_ext
  intro g a
  calc
    _ = characterValue A (((inhomogeneousCochains (rationalCircleCharacterRep A)).d n (n+1) f) g) a :=
      ordinaryBarEvaluation_single A (n+1) _ g a
    _ = characterValue A (f fun i => g i.succ) (A.ρ (g 0)⁻¹ a) +
        ∑ j : Fin (n+1), (-1 : ℤ)^((j : ℕ)+1) •
          characterValue A (f (Fin.contractNth j (·*·) g)) a := by
      have hd : (((inhomogeneousCochains (rationalCircleCharacterRep A)).d n (n+1) f) g) =
          (rationalCircleCharacterRep A).ρ (g 0) (f fun i => g i.succ) +
          ∑ j : Fin (n+1), (-1 : ℤ)^((j : ℕ)+1) •
            f (Fin.contractNth j (·*·) g) := by
        rw [inhomogeneousCochains.d_def]
        rfl
      rw [hd]
      have hcadd (x y : rationalCircleCharacterRep A) :
          characterValue A (x+y) a = characterValue A x a + characterValue A y a := rfl
      have hcsum :
          characterValue A (∑ j : Fin (n+1), (-1 : ℤ)^((j : ℕ)+1) •
            f (Fin.contractNth j (·*·) g)) a =
          ∑ j : Fin (n+1), characterValue A ((-1 : ℤ)^((j : ℕ)+1) •
            f (Fin.contractNth j (·*·) g)) a := by
        classical
        induction (Finset.univ : Finset (Fin (n+1))) using Finset.induction_on with
        | empty => simp
        | insert j t hj ih =>
          rw [Finset.sum_insert hj, hcadd, Finset.sum_insert hj, ih]
      rw [hcadd, hcsum]
      congr 1
    _ = _ := by
      rw [LinearMap.comp_apply, inhomogeneousChains.d_def, inhomogeneousChains.d_single,
        map_add, map_sum]
      rw [ordinaryBarEvaluation_single]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [← ordinaryBarEvaluation_single A n f (Fin.contractNth j (·*·) g) a]
      rcases neg_one_pow_eq_or ℤ ((j : ℕ)+1) with h | h
      · simp only [h, one_smul]
        congr 1
        apply Finsupp.ext
        intro t
        change _ = A.hV2.smul 1 _
        rw [int_smul_eq_zsmul A.hV2, one_zsmul]
      · simp only [h, neg_one_smul]
        rw [← (ordinaryBarEvaluation A n f).hom.map_neg]
        congr 1
        apply Finsupp.ext
        intro t
        change _ = A.hV2.smul (-1) _
        rw [int_smul_eq_zsmul A.hV2, neg_one_zsmul]
        rfl

/-- The native inhomogeneous cochain complex of the character
representation is the rational-circle dual of the native chain
complex, with its opposite differential. -/
def ordinaryBarDualComplexIso :
    inhomogeneousCochains (rationalCircleCharacterRep A) ≅
      (rationalCircleDualFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (inhomogeneousChains A).op :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (ordinaryBarEvaluation A n).toModuleIso) (by
    intro i j hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (ordinaryBarEvaluation_adjoint A i f z).symm)

/-- Brown VI.7.1: ordinary group cohomology of the rational-circle
character representation is naturally the rational-circle dual of
ordinary group homology in every degree, for every discrete group
and every integral coefficient representation. -/
def ordinaryGroupEvaluationDuality (n : ℕ) :
    (groupCohomology (rationalCircleCharacterRep A) n : Type) ≃ₗ[ℤ]
      CharacterModule (groupHomology A n) :=
  ((homologyMapIso (ordinaryBarDualComplexIso A) n).toLinearEquiv.trans
    (rationalCircleDualHomologyIso ((inhomogeneousChains A).sc n)).toLinearEquiv).trans
      (rationalCircleDualCharacterEquiv ((inhomogeneousChains A).homology n))

/-- The ordinary evaluation duality on homology classes has exactly
the standard bar evaluation on a cocycle and a cycle. -/
theorem ordinaryGroupEvaluationDuality_classes (n : ℕ)
    (x : groupCohomology.cocycles (rationalCircleCharacterRep A) n)
    (z : groupHomology.cycles A n) :
    ordinaryGroupEvaluationDuality A n
      (groupCohomology.π (rationalCircleCharacterRep A) n x) (groupHomology.π A n z) =
    (ordinaryBarEvaluation A n (groupCohomology.iCocycles (rationalCircleCharacterRep A) n x)).hom
      (groupHomology.iCycles A n z) := by
  exact shortComplexCharacterEvaluation ((inhomogeneousChains A).sc n)
    ((inhomogeneousCochains (rationalCircleCharacterRep A)).sc n)
    ((shortComplexFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) n).mapIso
      (ordinaryBarDualComplexIso A)) x z

/-- Vanishing against every homology class detects the zero
cohomology class. -/
theorem ordinaryGroupEvaluationDuality_left_nondegenerate (n : ℕ)
    (x : groupCohomology (rationalCircleCharacterRep A) n)
    (h : ∀ z : groupHomology A n, ordinaryGroupEvaluationDuality A n x z = 0) : x = 0 := by
  apply (ordinaryGroupEvaluationDuality A n).injective
  rw [map_zero]
  ext z
  change _ = 0
  exact h z

/-- Vanishing against every dual-coefficient cohomology class detects
the zero homology class. -/
theorem ordinaryGroupEvaluationDuality_right_nondegenerate (n : ℕ)
    (z : groupHomology A n)
    (h : ∀ x : groupCohomology (rationalCircleCharacterRep A) n,
      ordinaryGroupEvaluationDuality A n x z = 0) : z = 0 := by
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  obtain ⟨x, rfl⟩ := (ordinaryGroupEvaluationDuality A n).surjective c
  exact h x

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
