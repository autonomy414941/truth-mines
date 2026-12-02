import Mathlib.FieldTheory.Finite.Basic
import TruthMines.Frontier
import TruthMines.QuadraticPermutationEquivalence.Main

/-!
# Named Questions and Frontier for Quadratic Permutation Equivalence

This module registers the formal refutation of the Section 4 Conjecture of Xuan Pang, Yangcheng Li,
Pingzhi Yuan, and Yuanpeng Zeng, *Determination of Some Types of Permutations over `F_q^2` with
Low-Degree* (`arXiv:2508.01143`), together with the complete if-and-only-if classification of
3-variable fiberwise-linear quadratic shears over arbitrary fields.

Note: `Main.lean` proves all universal theorems universe-polymorphically (`K : Type u`, where
`IsUniversallyBijective` quantifies over commutative `K`-algebras `R` in the same universe `Type u`
as `K`); the frontier propositions below instantiate `K : Type` (`Type 0`).

## Settled
* `PangLiYuanZengQuadraticPermutationConjecture` (**refuted**): refuted by
  `pangLiYuanZengQuadraticPermutationConjecture_refuted`, and strengthened to a universal
  refutation for every finite field of odd order and every `n ≥ 3`
  (`pangLiYuanZengQuadraticPermutationConjecture_universal_refutation`). As an extension beyond the
  odd-characteristic Section 4 Conjecture of `arXiv:2508.01143`, `Main.lean` also proves an
  all-characteristic finite-field refutation in dimension `3` (including characteristic `2`) via
  `universal_disproof_all_finiteFields_fiberShear`.
* `FiberwiseLinearQuadraticShearClassification` (**proved**): complete if-and-only-if
  classification of `fiberShear mat` over every field `K : Type` (bijective on `K^3` iff
  `∀ scalar : K, (1 + scalar • mat).det ≠ 0` iff no nonzero eigenvalue in `K`; `PaperEquiv` to
  `idSystem K 3` iff `TameEquiv` to `idSystem K 3` iff `mat * mat = 0`).
-/

set_option autoImplicit false

namespace TruthMines.QuadraticPermutationEquivalence

open _root_.QuadraticPermutationEquivalence

/-! ## Settled questions -/

/-- Section 4 Conjecture of Xuan Pang, Yangcheng Li, Pingzhi Yuan, and Yuanpeng Zeng
(`arXiv:2508.01143`): over every finite field `K` of odd order and every `n ≥ 3`, a quadratic
polynomial system induces a bijection on `K^n` if and only if it is paper-equivalent (via linear
equivalences, coordinate permutations, and triangular coordinate shifts) to `idSystem K n`. -/
@[open_question, search_keys "2508.01143" "Pang" "Li" "Yuan" "Zeng" "quadratic permutation" "coordinate shift"]
def PangLiYuanZengQuadraticPermutationConjecture : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    Odd (Fintype.card K) →
    ∀ (n : ℕ), 3 ≤ n →
    ∀ sys : PolySystem K n,
      IsQuadraticSystem sys →
      (Function.Bijective (evalSystem sys (R := K)) ↔ PaperEquiv sys (idSystem K n))

/-- Formal refutation of `PangLiYuanZengQuadraticPermutationConjecture`. -/
theorem pangLiYuanZengQuadraticPermutationConjecture_refuted :
    ¬ PangLiYuanZengQuadraticPermutationConjecture := by
  intro hConj
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hOdd : Odd (Fintype.card (ZMod 3)) := by
    rw [ZMod.card]
    exact ⟨1, rfl⟩
  rcases universal_disproof_pangLiYuanZeng_conjecture (K := ZMod 3) hOdd (n := 3) (le_refl 3) with
    ⟨sys, hQuad, hBij, _, hNotPaper⟩
  exact hNotPaper ((hConj (ZMod 3) hOdd 3 (le_refl 3) sys hQuad).mp hBij)

/-- Stronger universal refutation: for every finite field `K : Type` of odd order and every `n ≥ 3`,
there exists a quadratic bijection on `K^n` that is neither tame-equivalent nor paper-equivalent
to `idSystem K n`. -/
theorem pangLiYuanZengQuadraticPermutationConjecture_universal_refutation :
    ∀ (K : Type) [Field K] [Fintype K],
      Odd (Fintype.card K) →
      ∀ (n : ℕ), 3 ≤ n →
        ∃ sys : PolySystem K n,
          IsQuadraticSystem sys ∧
          Function.Bijective (evalSystem sys (R := K)) ∧
          ¬ TameEquiv sys (idSystem K n) ∧
          ¬ PaperEquiv sys (idSystem K n) :=
  fun _ _ _ hOdd _ hDim => universal_disproof_pangLiYuanZeng_conjecture hOdd hDim

/-- Complete if-and-only-if classification of 3-variable fiberwise-linear quadratic shears
`fiberShear mat` over every field `K : Type` (finite or infinite, of arbitrary characteristic):
1. `fiberShear mat` is quadratic;
2. `fiberShear mat` induces a bijection on `K^3` iff `∀ scalar : K, (1 + scalar • mat).det ≠ 0`
   iff `mat` has no nonzero eigenvalue in `K`;
3. `fiberShear mat` is paper-equivalent to `idSystem K 3` iff `mat * mat = 0`;
4. `fiberShear mat` is tame-equivalent to `idSystem K 3` iff `mat * mat = 0`. -/
@[open_question, search_keys "2508.01143" "Pang" "Li" "Yuan" "Zeng" "quadratic permutation" "coordinate shift"]
def FiberwiseLinearQuadraticShearClassification : Prop :=
  ∀ (K : Type) [Field K] (mat : Matrix (Fin 2) (Fin 2) K),
    IsQuadraticSystem (fiberShear mat) ∧
    (Function.Bijective (evalSystem (fiberShear mat) (R := K)) ↔
      ∀ scalar : K, (1 + scalar • mat).det ≠ 0) ∧
    (Function.Bijective (evalSystem (fiberShear mat) (R := K)) ↔
      ∀ eigenVal : K, eigenVal ≠ 0 → (mat - eigenVal • 1).det ≠ 0) ∧
    (PaperEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0) ∧
    (TameEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0)

/-- Proof of `FiberwiseLinearQuadraticShearClassification`. -/
theorem fiberwiseLinearQuadraticShearClassification_proved :
    FiberwiseLinearQuadraticShearClassification :=
  fun _ _ mat => fiberwiseLinear_quadraticShear_classification mat

end TruthMines.QuadraticPermutationEquivalence
