module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteGaloisSets
public import Mathlib.Topology.Category.FinTopCat
import Mathlib.CategoryTheory.Galois.ContAction

/-!
# The finite étale Galois equivalence over a field

For any field and any separable closure, the actual geometric fibre functor
induces an anti-equivalence of the native category of finite étale algebras with
finite continuous sets for the Krull Galois group.

The inverse sends a finite Galois set to its algebra of equivariant functions
and an equivariant morphism to pullback. Both comparison isomorphisms come
from evaluation. This proves the finite part of Stacks Project, Lemma 58.2.2
(03QR), the same equivalence as the finite-set assertion of Lemma 58.6.3 (0BNE).
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped FintypeCatDiscrete

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]

attribute [local instance] algHomPostcompositionAction

/-- The finite-set geometric fibre functor with its Galois action. -/
def galoisFiberAction :
    (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ ⥤ Action FintypeCat.{u} (Ω ≃ₐ[K] Ω) where
  obj A := by
    let : MulAction (Ω ≃ₐ[K] Ω) ((CommAlgCat.FiniteEtale.fiber K Ω).obj A).obj :=
      algHomPostcompositionAction A.unop
    exact Action.FintypeCat.ofMulAction _ ((CommAlgCat.FiniteEtale.fiber K Ω).obj A)
  map f :=
    { hom := (CommAlgCat.FiniteEtale.fiber K Ω).map f
      comm := by
        intro g
        ext ψ
        rfl }
  map_id A := by
    ext ψ
    rfl
  map_comp f g := by
    ext ψ
    rfl

/-- The category of finite continuous sets for the Krull Galois group. -/
abbrev FiniteGaloisAction := ContAction FintypeCat.{u} (Ω ≃ₐ[K] Ω)

/-- The genuine geometric fibre, with its continuous Galois action. -/
def galoisFiber :
    (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ ⥤ FiniteGaloisAction K Ω :=
  ObjectProperty.lift _ (galoisFiberAction K Ω) (fun A ↦ by
    let : MulAction (Ω ≃ₐ[K] Ω) ((CommAlgCat.FiniteEtale.fiber K Ω).obj A).obj :=
      algHomPostcompositionAction A.unop
    change ContinuousSMul (Ω ≃ₐ[K] Ω) ((CommAlgCat.FiniteEtale.fiber K Ω).obj A)
    exact (continuousSMul_iff_stabilizer_isOpen).mpr (fun f ↦ isOpen_algHom_stabilizer f))

/-- The underlying finite-set functor is exactly Mathlib's geometric fibre. -/
theorem galoisFiber_forget :
    galoisFiber K Ω ⋙ forget₂ (FiniteGaloisAction K Ω) FintypeCat =
      CommAlgCat.FiniteEtale.fiber K Ω :=
  rfl

/-- The action on the underlying finite set of a continuous action. -/
instance finiteGaloisActionMulAction (X : FiniteGaloisAction K Ω) :
    MulAction (Ω ≃ₐ[K] Ω) X.obj.V :=
  inferInstanceAs (MulAction (Ω ≃ₐ[K] Ω) ((forget₂ _ TopCat).obj X.obj))

instance finiteGaloisActionContinuous (X : FiniteGaloisAction K Ω) :
    ContinuousSMul (Ω ≃ₐ[K] Ω) X.obj.V :=
  X.property

/-- A morphism of finite continuous Galois sets commutes with the group action. -/
theorem finiteGaloisAction_map_smul {X Y : FiniteGaloisAction K Ω} (f : X ⟶ Y)
    (g : Ω ≃ₐ[K] Ω) (x : X.obj.V) :
    f.hom.hom (g • x) = g • f.hom.hom x :=
  congrArg (fun m : X.obj.V ⟶ Y.obj.V ↦ m x) (f.hom.comm g)

/-- Pullback of equivariant functions along a morphism of finite Galois sets. -/
def galoisPullback {X Y : FiniteGaloisAction K Ω} (f : X ⟶ Y) :
    equivariantFunctions (K := K) (Ω := Ω) Y.obj.V →ₐ[K]
      equivariantFunctions (K := K) (Ω := Ω) X.obj.V where
  toFun a := ⟨a.val ∘ f.hom.hom, by
    intro g x
    change a.val (f.hom.hom (g • x)) = g (a.val (f.hom.hom x))
    rw [finiteGaloisAction_map_smul K Ω f, equivariantFunctions_apply_smul]⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl

@[simp] theorem galoisPullback_apply {X Y : FiniteGaloisAction K Ω} (f : X ⟶ Y)
    (a : equivariantFunctions (K := K) (Ω := Ω) Y.obj.V) (x : X.obj.V) :
    (galoisPullback K Ω f a).val x = a.val (f.hom.hom x) :=
  rfl

variable [IsSepClosure K Ω]

/-- The inverse construction sends a finite continuous Galois set to the
finite étale algebra of equivariant functions. -/
def galoisDescentFunctor :
    FiniteGaloisAction K Ω ⥤ (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ where
  obj X := .op (CommAlgCat.FiniteEtale.of K
    (equivariantFunctions (K := K) (Ω := Ω) X.obj.V))
  map f := (CommAlgCat.FiniteEtale.ofHom (galoisPullback K Ω f)).op

/-- The reconstructed algebra is naturally isomorphic to the original
finite étale algebra. -/
def galoisDescentUnit :
    𝟭 (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ ≅ galoisFiber K Ω ⋙ galoisDescentFunctor K Ω :=
  (NatIso.ofComponents
    (fun A ↦ (CommAlgCat.FiniteEtale.isoMk
      (descentEvaluationEquiv (K := K) (Ω := Ω) A.unop)).op)
    (fun f ↦ by
      apply Quiver.Hom.unop_inj
      ext a
      rfl)).symm

/-- The reconstructed geometric fibre is naturally isomorphic to the original
finite Galois set. -/
def galoisDescentCounit :
    galoisDescentFunctor K Ω ⋙ galoisFiber K Ω ≅ 𝟭 (FiniteGaloisAction K Ω) := by
  let i (X : FiniteGaloisAction K Ω) :
      X ≅ (galoisDescentFunctor K Ω ⋙ galoisFiber K Ω).obj X :=
    ObjectProperty.isoMk _ (Action.mkIso
      (FintypeCat.equivEquivIso (setEvaluationEquiv K Ω X.obj.V))
      (by
        intro g
        ext x
        exact setEvaluationEquiv_smul K Ω X.obj.V g x))
  refine (NatIso.ofComponents i (fun {X Y} f ↦ ?_)).symm
  ext x
  change setEvaluation K Ω Y.obj.V (f.hom.hom x) =
    (setEvaluation K Ω X.obj.V x).comp (galoisPullback K Ω f)
  ext a
  rfl

/-- The full finite étale Galois anti-equivalence over any field, with an
explicit inverse by equivariant functions and the canonical evaluations. -/
def finiteEtaleGaloisEquivalence :
    (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ ≌ FiniteGaloisAction K Ω :=
  { functor := galoisFiber K Ω
    inverse := galoisDescentFunctor K Ω
    unitIso := galoisDescentUnit K Ω
    counitIso := galoisDescentCounit K Ω
    functor_unitIso_comp A := by
      ext ψ
      let X := (galoisFiber K Ω).obj A
      apply (setEvaluationEquiv K Ω X.obj.V).injective
      change (setEvaluationEquiv K Ω X.obj.V)
        ((setEvaluationEquiv K Ω X.obj.V).symm
          (ψ.comp (descentEvaluationEquiv (K := K) (Ω := Ω) A.unop).symm.toAlgHom)) =
        setEvaluationEquiv K Ω X.obj.V ψ
      rw [Equiv.apply_symm_apply]
      ext f
      exact congrArg (fun z ↦ z.val ψ)
        ((descentEvaluationEquiv (K := K) (Ω := Ω) A.unop).apply_symm_apply f) }

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
