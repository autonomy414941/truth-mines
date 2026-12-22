module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

set_option autoImplicit false

/-!
# Polynomial coordinates at the relative diagonal

The multiplication action of the commutative polynomial algebra on itself is
used on both factors of Mathlib's left-derived tensor product. Centering the
right tensor variables at the left ones identifies multiplication with
evaluation at zero, with actual diagonal differences mapping to variables.
-/

open scoped TensorProduct
open CategoryTheory

@[expose] public section

noncomputable section

namespace TruthMines.Core.Geometry.Hodge.PolynomialHKR

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

/-- Polynomials in the fixed finite set of coordinates. -/
abbrev Poly := MvPolynomial (Fin m) R

/-- The enveloping algebra of the commutative polynomial algebra over the base. -/
abbrev Envelope := Poly R m ⊗[R] Poly R m

/-- The polynomial chart over the left copy of the polynomial algebra. -/
abbrev DiagonalChart := MvPolynomial (Fin m) (Poly R m)

/-- Restrict along actual multiplication in the enveloping algebra. -/
abbrev alongDiagonal : ModuleCat.{u} (Poly R m) ⥤ ModuleCat.{u} (Envelope R m) :=
  ModuleCat.restrictScalars (Algebra.TensorProduct.lmul'' (S := Poly R m) R).toRingHom

/-- The diagonal module in the derived tensor product. -/
abbrev diagonalModule : ModuleCat.{u} (Envelope R m) :=
  (alongDiagonal R m).obj (ModuleCat.of (Poly R m) (Poly R m))

/-- Relative Hochschild homology of the flat polynomial algebra, defined by actual Tor. -/
abbrev hochschild (n : ℕ) : ModuleCat.{u} (Envelope R m) :=
  (((CategoryTheory.Tor (ModuleCat.{u} (Envelope R m))) n).obj (diagonalModule R m)).obj
    (diagonalModule R m)

/-- The degree-`n` exterior power of the actual module of Kähler differentials. -/
abbrev differentialForms (n : ℕ) : ModuleCat.{u} (Envelope R m) :=
  (alongDiagonal R m).obj
    (ModuleCat.of (Poly R m) (⋀[Poly R m]^n (KaehlerDifferential R (Poly R m))))

/-- The polynomial HKR comparison in degree `n`; the goal, not a proved declaration. -/
def Comparison (n : ℕ) : Prop :=
  Nonempty (hochschild R m n ≅ differentialForms R m n)

/-- The right generator minus the corresponding left generator. -/
def difference (i : Fin m) : Envelope R m :=
  (1 ⊗ₜ[R] MvPolynomial.X i) - (MvPolynomial.X i ⊗ₜ[R] 1)

variable {R m}

/-- Translation of the polynomial variables by coefficient-ring elements. -/
def translateVariables (a : Fin m → Poly R m) :
    DiagonalChart R m →ₐ[Poly R m] DiagonalChart R m :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i)

@[simp] private lemma translateVariables_X (a : Fin m → Poly R m) (i : Fin m) :
    translateVariables a (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (a i) := by
  simp [translateVariables]

@[simp] private lemma translateVariables_C (a : Fin m → Poly R m) (c : Poly R m) :
    translateVariables a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [translateVariables]

/-- Translation of variables is inverted by the opposite translation. -/
def translationEquivalence (a : Fin m → Poly R m) :
    DiagonalChart R m ≃ₐ[Poly R m] DiagonalChart R m :=
  AlgEquiv.ofAlgHom (translateVariables a) (translateVariables fun i => -a i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, translateVariables_X, map_add, translateVariables_C, map_neg, AlgHom.id_apply]
      abel_nf)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, translateVariables_X, map_add, translateVariables_C, map_neg, AlgHom.id_apply]
      abel_nf)

variable (R m)

/-- The standard diagonal chart, with the ordinary multivariate variables at
the differences of the original tensor coordinates. -/
def coordinates : Envelope R m ≃ₐ[Poly R m] DiagonalChart R m :=
  (MvPolynomial.algebraTensorAlgEquiv R (Poly R m)).trans
    (translationEquivalence (R := R) (m := m) fun i => MvPolynomial.X i)

@[simp] theorem coordinates_difference (i : Fin m) :
    coordinates R m (difference R m i) = MvPolynomial.X i := by
  have left : (MvPolynomial.X i ⊗ₜ[R] (1 : Poly R m) : Envelope R m) =
      algebraMap (Poly R m) (Envelope R m) (MvPolynomial.X i) := rfl
  simp only [difference, left, coordinates, map_sub, AlgEquiv.trans_apply,
    MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X,
    AlgEquiv.commutes, MvPolynomial.algebraMap_eq, translationEquivalence, AlgEquiv.ofAlgHom_apply,
    translateVariables_X]
  abel_nf

@[simp] theorem coordinates_symm_X (i : Fin m) :
    (coordinates R m).symm (MvPolynomial.X i) = difference R m i := by
  rw [← coordinates_difference R m i, AlgEquiv.symm_apply_apply]

/-- Evaluation on the actual diagonal in centered coordinates. -/
def evaluateZero : DiagonalChart R m →ₐ[Poly R m] Poly R m :=
  MvPolynomial.aeval fun _ => 0

@[simp] theorem multiplication_difference (i : Fin m) :
    (Algebra.TensorProduct.lmul'' (S := Poly R m) R) (difference R m i) = 0 := by
  simp only [difference, map_sub]
  change Algebra.TensorProduct.lmul' R (1 ⊗ₜ[R] MvPolynomial.X i) -
    Algebra.TensorProduct.lmul' R (MvPolynomial.X i ⊗ₜ[R] 1) = (0 : Poly R m)
  simp

theorem evaluateZero_coordinates (z : Envelope R m) :
    evaluateZero R m (coordinates R m z) =
      (Algebra.TensorProduct.lmul'' (S := Poly R m) R) z := by
  have h : evaluateZero R m =
      (Algebra.TensorProduct.lmul'' (S := Poly R m) R).comp
        (coordinates R m).symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [evaluateZero]
  conv_lhs => rw [h]
  simp

end TruthMines.Core.Geometry.Hodge.PolynomialHKR
