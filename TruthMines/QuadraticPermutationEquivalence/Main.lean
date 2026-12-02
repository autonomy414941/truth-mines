import TruthMines.QuadraticPermutationEquivalence.ShearClassification

/-!
# Quadratic Permutation Equivalence: Main Bundled Results

This module exports the universe-polymorphic headline theorems of
`TruthMines.QuadraticPermutationEquivalence`:

1. **Master Base-Change Invariance** (`baseChange_bijectivity_of_tameEquiv`,
   `baseChange_bijectivity_of_paperEquiv`):
   every polynomial system tame-equivalent (in particular paper-equivalent under the relation of
   `arXiv:2508.01143`, Section 3) to `idSystem K n` is `IsUniversallyBijective`, meaning it induces
   a bijection on `R^n` for every commutative `K`-algebra `R` in the same universe `Type u` as `K`.
2. **Universal Refutation of the Section 4 Conjecture of `arXiv:2508.01143`**
   (`universal_disproof_pangLiYuanZeng_conjecture`):
   for every finite field `K : Type u` of odd order (`Odd (Fintype.card K)`) and every `n ≥ 3`,
   there exists a quadratic polynomial system `sys : PolySystem K n` inducing a bijection on `K^n`
   that is neither tame-equivalent nor paper-equivalent to `idSystem K n`.
3. **Complete Fiberwise-Linear Quadratic Shear Classification**
   (`fiberwiseLinear_quadraticShear_classification`):
   over every field `K : Type u` (finite or infinite, of arbitrary characteristic including
   characteristic `2`) and every `mat : Matrix (Fin 2) (Fin 2) K`, `fiberShear mat` is quadratic,
   induces a bijection on `K^3` iff `∀ scalar : K, (1 + scalar • mat).det ≠ 0` (equivalently `mat`
   has no nonzero eigenvalue in `K`), and is paper-equivalent (equivalently tame-equivalent) to
   `idSystem K 3` iff `mat * mat = 0`.
4. **All-Characteristic Finite-Field Counterexample (Extension Beyond Odd Characteristic)**
   (`universal_disproof_all_finiteFields_fiberShear`):
   as an extension beyond the odd-characteristic Section 4 Conjecture of `arXiv:2508.01143`, over
   every finite field `K : Type u` (even or odd characteristic, including characteristic `2`),
   there exists a `2 × 2` matrix `mat` whose `fiberShear mat` is a quadratic bijection on `K^3`
   that is neither tame-equivalent nor paper-equivalent to `idSystem K 3`.
-/

set_option autoImplicit false

namespace QuadraticPermutationEquivalence

universe u

/-- **Master Base-Change Invariance (Tame Equivalence)**: every polynomial system tame-equivalent
to `idSystem K n` is `IsUniversallyBijective`, i.e., induces a bijection on `R^n` for every
commutative `K`-algebra `R` in the same universe `Type u` as `K`. -/
theorem baseChange_bijectivity_of_tameEquiv {K : Type u} [Field K] {n : ℕ}
    {sys : PolySystem K n} (hEquiv : TameEquiv sys (idSystem K n)) :
    IsUniversallyBijective sys :=
  bijective_over_algebra_of_tameEquiv hEquiv

/-- **Master Base-Change Invariance (Paper Equivalence)**: every polynomial system paper-equivalent
(`arXiv:2508.01143`, Section 3) to `idSystem K n` is `IsUniversallyBijective`, i.e., induces a
bijection on `R^n` for every commutative `K`-algebra `R` in the same universe `Type u` as `K`. -/
theorem baseChange_bijectivity_of_paperEquiv {K : Type u} [Field K] {n : ℕ}
    {sys : PolySystem K n} (hEquiv : PaperEquiv sys (idSystem K n)) :
    IsUniversallyBijective sys :=
  bijective_over_algebra_of_paperEquiv hEquiv

/-- **Universal Refutation of the Section 4 Conjecture of `arXiv:2508.01143`**: for every finite
field `K : Type u` of odd order and every `n ≥ 3`, there exists a quadratic polynomial system over
`K` inducing a bijection on `K^n` that is neither tame-equivalent nor paper-equivalent to
`idSystem K n`. -/
theorem universal_disproof_pangLiYuanZeng_conjecture {K : Type u} [Field K] [Fintype K]
    (hOdd : Odd (Fintype.card K)) {n : ℕ} (hDim : 3 ≤ n) :
    ∃ sys : PolySystem K n,
      IsQuadraticSystem sys ∧
      Function.Bijective (evalSystem sys (R := K)) ∧
      ¬ TameEquiv sys (idSystem K n) ∧
      ¬ PaperEquiv sys (idSystem K n) :=
  exists_quadratic_bijection_not_tameEquiv_id hOdd hDim

/-- **Complete Fiberwise-Linear Quadratic Shear Classification**: for every field `K : Type u`
(finite or infinite, of arbitrary characteristic) and every `2 × 2` matrix `mat`, `fiberShear mat`
is quadratic, bijective on `K^3` iff `∀ scalar : K, (1 + scalar • mat).det ≠ 0` (equivalently `mat`
has no nonzero eigenvalue in `K`), and paper-equivalent (equivalently tame-equivalent) to
`idSystem K 3` iff `mat * mat = 0`. -/
theorem fiberwiseLinear_quadraticShear_classification {K : Type u} [Field K]
    (mat : Matrix (Fin 2) (Fin 2) K) :
    IsQuadraticSystem (fiberShear mat) ∧
    (Function.Bijective (evalSystem (fiberShear mat) (R := K)) ↔
      ∀ scalar : K, (1 + scalar • mat).det ≠ 0) ∧
    (Function.Bijective (evalSystem (fiberShear mat) (R := K)) ↔
      ∀ eigenVal : K, eigenVal ≠ 0 → (mat - eigenVal • 1).det ≠ 0) ∧
    (PaperEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0) ∧
    (TameEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0) :=
  ⟨fiberShear_isQuadratic mat,
   fiberShear_bijective_iff mat,
   (fiberShear_bijective_iff mat).trans
     (forall_det_one_add_smul_ne_zero_iff_no_nonzero_eigenvalue mat),
   fiberShear_paperEquiv_id_iff mat,
   fiberShear_tameEquiv_id_iff mat⟩

/-- **All-Characteristic Finite-Field Counterexample (Extension Beyond Odd Characteristic)**:
extending beyond the odd-characteristic Section 4 Conjecture of `arXiv:2508.01143`, for every
finite field `K : Type u` (even or odd characteristic, including characteristic `2`), there exists
a `2 × 2` matrix `mat` whose `fiberShear mat` is a quadratic bijection on `K^3` that is neither
tame-equivalent nor paper-equivalent to `idSystem K 3`. -/
theorem universal_disproof_all_finiteFields_fiberShear {K : Type u} [Field K] [Fintype K] :
    ∃ mat : Matrix (Fin 2) (Fin 2) K,
      IsQuadraticSystem (fiberShear mat) ∧
      Function.Bijective (evalSystem (fiberShear mat) (R := K)) ∧
      ¬ TameEquiv (fiberShear mat) (idSystem K 3) ∧
      ¬ PaperEquiv (fiberShear mat) (idSystem K 3) :=
  exists_fiberShear_bijection_not_tameEquiv_id_of_finiteField

end QuadraticPermutationEquivalence
