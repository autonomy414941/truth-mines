module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Relation

/-!
# Definitions and Claims for Quadratic Permutation Equivalence and Fiberwise-Linear Shears

This module defines polynomial systems, base-change evaluation, `IsQuadraticSystem`, `PaperEquiv`,
`TameEquiv`, `IsUniversallyBijective`, `fiberShear`, and `PangLiYuanZengQuadraticPermutationConjecture`,
and declares all six headline claims refuting the Section 4 Conjecture of Xuan Pang, Yangcheng Li,
Pingzhi Yuan, and Yuanpeng Zeng (`arXiv:2508.01143`) and classifying 3-variable fiberwise-linear
quadratic shears over arbitrary fields.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.QuadraticPermutationEquivalence

universe u v

/-- An `n`-variate polynomial system over `K`. -/
abbrev PolySystem (K : Type u) [CommSemiring K] (n : ℕ) :=
  Fin n → MvPolynomial (Fin n) K

/-- Evaluation of a polynomial system `sys` on `R^n` for any commutative `K`-algebra `R`. -/
noncomputable def evalSystem {K : Type u} [CommSemiring K] {n : ℕ}
    (sys : PolySystem K n) {R : Type v} [CommRing R] [Algebra K R]
    (pt : Fin n → R) : Fin n → R :=
  fun idx => MvPolynomial.aeval pt (sys idx)

/-- Evaluation of a polynomial system `sys` over its base field `K`. -/
noncomputable abbrev evalOverField {K : Type u} [Field K] {n : ℕ}
    (sys : PolySystem K n) : (Fin n → K) → (Fin n → K) :=
  evalSystem sys (R := K)

/-- A polynomial system is quadratic when every coordinate has total degree at most `2`. -/
def IsQuadraticSystem {K : Type u} [CommSemiring K] {n : ℕ}
    (sys : PolySystem K n) : Prop :=
  ∀ idx : Fin n, (sys idx).totalDegree ≤ 2

/-- The identity polynomial system `(X_0, ..., X_{n-1})`. -/
noncomputable def idSystem (K : Type u) [CommSemiring K] (n : ℕ) : PolySystem K n :=
  fun idx => MvPolynomial.X idx

/-- Composition `outer ∘ inner` of polynomial systems by polynomial substitution. -/
noncomputable def compSystem {K : Type u} [CommSemiring K] {n : ℕ}
    (outer inner : PolySystem K n) : PolySystem K n :=
  fun idx => MvPolynomial.bind₁ inner (outer idx)

/-- The polynomial system representing a `K`-linear endomorphism of `K^n`. -/
noncomputable def linearPolySystem {K : Type u} [CommSemiring K] {n : ℕ}
    (lin : (Fin n → K) →ₗ[K] (Fin n → K)) : PolySystem K n :=
  fun row => ∑ col : Fin n, MvPolynomial.C (lin (Pi.single col 1) row) * MvPolynomial.X col

/-- The polynomial system representing an affine endomorphism `x ↦ lin x + shiftVec` of `K^n`. -/
noncomputable def affinePolySystem {K : Type u} [CommSemiring K] {n : ℕ}
    (lin : (Fin n → K) →ₗ[K] (Fin n → K)) (shiftVec : Fin n → K) : PolySystem K n :=
  fun row => linearPolySystem lin row + MvPolynomial.C (shiftVec row)

/-- A polynomial system is universally bijective over `K : Type u` if it induces a bijection on
`R^n` for every commutative `K`-algebra `R` in the same universe `Type u` as `K`. -/
def IsUniversallyBijective {K : Type u} [Field K] {n : ℕ}
    (sys : PolySystem K n) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra K R],
    Function.Bijective (evalSystem sys (R := R))

/-- Two-sided linear equivalence relation `dst = outEquiv ∘ src ∘ inEquiv`. -/
def LinearEquivRel {K : Type u} [Field K] {n : ℕ}
    (src dst : PolySystem K n) : Prop :=
  ∃ (outEquiv inEquiv : (Fin n → K) ≃ₗ[K] (Fin n → K)),
    dst =
      compSystem (linearPolySystem outEquiv.toLinearMap)
        (compSystem src (linearPolySystem inEquiv.toLinearMap))

/-- Two-sided affine equivalence relation `dst = (outEquiv ∘ · + outShift) ∘ src ∘ (inEquiv ∘ · + inShift)`. -/
def AffineEquivRel {K : Type u} [Field K] {n : ℕ}
    (src dst : PolySystem K n) : Prop :=
  ∃ (outEquiv inEquiv : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (outShift inShift : Fin n → K),
    dst =
      compSystem (affinePolySystem outEquiv.toLinearMap outShift)
        (compSystem src (affinePolySystem inEquiv.toLinearMap inShift))

/-- Coordinate relabeling relation permuting inputs and outputs by `Equiv.Perm (Fin n)`. -/
def CoordPermRel {K : Type u} [Field K] {n : ℕ}
    (src dst : PolySystem K n) : Prop :=
  ∃ (outPerm inPerm : Equiv.Perm (Fin n)),
    ∀ idx : Fin n, dst idx = MvPolynomial.rename inPerm (src (outPerm idx))

/-- Triangular coordinate shift relation (`arXiv:2508.01143`, Definition 3.2). -/
def CoordShiftRel {K : Type u} [Field K] {n : ℕ}
    (src dst : PolySystem K n) : Prop :=
  ∃ (cut : ℕ) (shift : Fin n → MvPolynomial (Fin n) K),
    cut ≤ n ∧
    (∀ idx : Fin n, idx.val < cut →
      src idx = dst idx ∧ ∀ var ∈ (src idx).vars, var.val < cut) ∧
    (∀ idx : Fin n, cut ≤ idx.val →
      src idx = MvPolynomial.X idx ∧
      dst idx = MvPolynomial.X idx + shift idx ∧
      (idx.val = 0 → shift idx = 0) ∧
      ∀ var ∈ (shift idx).vars, var.val < idx.val)

/-- Generating relation of the equivalence in `arXiv:2508.01143`, Section 3. -/
def PaperRel {K : Type u} [Field K] {n : ℕ}
    (src dst : PolySystem K n) : Prop :=
  LinearEquivRel src dst ∨ CoordPermRel src dst ∨ CoordShiftRel src dst

/-- Generating relation of the strictly larger affine-tame equivalence. -/
def TameRel {K : Type u} [Field K] {n : ℕ}
    (src dst : PolySystem K n) : Prop :=
  AffineEquivRel src dst ∨ CoordPermRel src dst ∨ CoordShiftRel src dst

/-- Exact equivalence relation of `arXiv:2508.01143`, Section 3 (generated by linear equivalences,
coordinate permutations, and triangular coordinate shifts). -/
def PaperEquiv {K : Type u} [Field K] {n : ℕ}
    (src dst : PolySystem K n) : Prop :=
  Relation.EqvGen PaperRel src dst

/-- Strictly larger tame equivalence relation generated by affine equivalences, coordinate
permutations, and triangular coordinate shifts. -/
def TameEquiv {K : Type u} [Field K] {n : ℕ}
    (src dst : PolySystem K n) : Prop :=
  Relation.EqvGen TameRel src dst

/-- The 3-variable fiberwise-linear quadratic shear associated with a `2 × 2` matrix `mat`. -/
noncomputable def fiberShear {K : Type u} [CommRing K]
    (mat : Matrix (Fin 2) (Fin 2) K) : PolySystem K 3 :=
  ![MvPolynomial.X 0,
    MvPolynomial.X 1 + MvPolynomial.X 0 *
      (MvPolynomial.C (mat 0 0) * MvPolynomial.X 1 +
       MvPolynomial.C (mat 0 1) * MvPolynomial.X 2),
    MvPolynomial.X 2 + MvPolynomial.X 0 *
      (MvPolynomial.C (mat 1 0) * MvPolynomial.X 1 +
       MvPolynomial.C (mat 1 1) * MvPolynomial.X 2)]

/-- Section 4 Conjecture of Xuan Pang, Yangcheng Li, Pingzhi Yuan, and Yuanpeng Zeng
(`arXiv:2508.01143`). -/
def PangLiYuanZengQuadraticPermutationConjecture : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    Odd (Fintype.card K) →
    ∀ (n : ℕ), 3 ≤ n →
    ∀ sys : PolySystem K n,
      IsQuadraticSystem sys →
      (Function.Bijective (evalSystem sys (R := K)) ↔ PaperEquiv sys (idSystem K n))

/-! ## Claims -/

/-- Master Base-Change Invariance (Tame Equivalence). -/
def Claim.baseChange_bijectivity_of_tameEquiv : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (sys : PolySystem K n),
    TameEquiv sys (idSystem K n) → IsUniversallyBijective sys

/-- Master Base-Change Invariance (Paper Equivalence). -/
def Claim.baseChange_bijectivity_of_paperEquiv : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (sys : PolySystem K n),
    PaperEquiv sys (idSystem K n) → IsUniversallyBijective sys

/-- Formal refutation of `PangLiYuanZengQuadraticPermutationConjecture`. -/
def Claim.pangLiYuanZengQuadraticPermutationConjecture_refuted : Prop :=
  ¬ PangLiYuanZengQuadraticPermutationConjecture

/-- Universal refutation of the Section 4 Conjecture of `arXiv:2508.01143` for every finite field
`K : Type u` of odd order and every `n ≥ 3`. -/
def Claim.universal_disproof_pangLiYuanZeng_conjecture : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K],
    Odd (Fintype.card K) →
    ∀ (n : ℕ), 3 ≤ n →
      ∃ sys : PolySystem K n,
        IsQuadraticSystem sys ∧
        Function.Bijective (evalSystem sys (R := K)) ∧
        ¬ TameEquiv sys (idSystem K n) ∧
        ¬ PaperEquiv sys (idSystem K n)

/-- Complete if-and-only-if classification of 3-variable fiberwise-linear quadratic shears over
every field `K : Type u`. -/
def Claim.fiberwiseLinear_quadraticShear_classification : Prop :=
  ∀ (K : Type u) [Field K] (mat : Matrix (Fin 2) (Fin 2) K),
    IsQuadraticSystem (fiberShear mat) ∧
    (Function.Bijective (evalSystem (fiberShear mat) (R := K)) ↔
      ∀ scalar : K, (1 + scalar • mat).det ≠ 0) ∧
    (Function.Bijective (evalSystem (fiberShear mat) (R := K)) ↔
      ∀ eigenVal : K, eigenVal ≠ 0 → (mat - eigenVal • 1).det ≠ 0) ∧
    (PaperEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0) ∧
    (TameEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0)

/-- All-characteristic finite-field counterexample in dimension `3` (including characteristic `2`). -/
def Claim.universal_disproof_all_finiteFields_fiberShear : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K],
    ∃ mat : Matrix (Fin 2) (Fin 2) K,
      IsQuadraticSystem (fiberShear mat) ∧
      Function.Bijective (evalSystem (fiberShear mat) (R := K)) ∧
      ¬ TameEquiv (fiberShear mat) (idSystem K 3) ∧
      ¬ PaperEquiv (fiberShear mat) (idSystem K 3)

end TruthMines.Results.QuadraticPermutationEquivalence
