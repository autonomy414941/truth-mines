import TruthMines.Frontier
import TruthMines.SidonDistinctDistanceConstant.MainBounds

/-!
# Named Questions and Frontier for the Sidon Reciprocal Sum (Distinct Distance Constant)

The **Distinct Distance Constant** (`distinctDistanceConstant`, also denoted `DDC` or `S(B₂)` in
R. K. Guy *Unsolved Problems in Number Theory* §E28 and S. R. Finch *Mathematical Constants* §2.20)
is the supremum
`DDC = sup { ∑'_{s ∈ S} 1 / s : S ⊆ ℕ⁺ is a Sidon set }`
over all positive Sidon sets (`B₂`-sequences).

### Prior Record History

* **Lower bounds**: Mian and Chowla (*Proc. Nat. Acad. Sci. India* A14, 1944, `OEIS A005282`)
  obtained `≥ 2.158435` via the greedy `B₂`-sequence; Zhang (*Math. Comp.* 60, 1993, pp. 835–839)
  exceeded Mian–Chowla; Lewis (`OEIS A046185`) reached `> 2.16086`; and Riblet and Schehr
  extended L. J. Kleinwaks’s sequence (`OEIS A384729`) to prove `DDC > 2.1615001` in Theorem 5.1.
* **Upper bounds**: E. Levine (1961) proved `DDC < 2.37366`; G. S. Yovanof and H. Taylor
  (*Comput. Math. Appl.* 39, 2000, pp. 37–42) lowered this to `DDC < 2.24732646`; and R. Riblet and
  T. Schehr (`arXiv:2505.20851v2`) proved attainment of the supremum (Theorem 1.2) and
  improved the upper bound to `DDC ≤ 2.247307` (Theorem 5.1).

This module registers our unconditionally verified upper bound
`distinctDistanceConstant < 219 / 100 = 2.19` (lowering Riblet–Schehr's `2.247307` by `> 0.0573`
and closing `66.79%` of the open gap), our certified two-sided enclosure
`43201 / 20000 < distinctDistanceConstant < 219 / 100`, the Riblet–Schehr infinite doubling
completion theorem, and open next questions on the exact value and uniqueness of extremal Sidon
sets for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.SidonDistinctDistanceConstant

/-! ## Settled questions -/

/-- **Sub-`2.19` Upper Bound on the Distinct Distance Constant (`DDC < 219 / 100`)**:
The supremum of `∑'_{s ∈ S} 1 / s` over all positive Sidon sets `S ⊆ ℕ⁺` satisfies
`distinctDistanceConstant < 219 / 100 = 2.19`, strictly improving Riblet and Schehr
(`arXiv:2505.20851v2`, April 2026, `≤ 2.247307`) and Yovanof and Taylor (2000, `< 2.24732646`)
by more than `0.0573`. -/
@[open_question, search_keys "distinct distance constant" "Sidon set reciprocal sum" "B2 sequence reciprocal sum" "219/100" "Guy Problem E28"]
def DistinctDistanceConstantSubTwoPointOneNine : Prop :=
  distinctDistanceConstant < (219 : ℝ) / 100

/-- Proof of `DistinctDistanceConstantSubTwoPointOneNine`. -/
theorem distinctDistanceConstantSubTwoPointOneNine_proved :
    DistinctDistanceConstantSubTwoPointOneNine :=
  distinctDistanceConstant_lt_two_hundred_nineteen_div_hundred

/-- **Two-Sided Certified Enclosure for the Distinct Distance Constant**:
Every positive Sidon set `S ⊆ ℕ⁺` has summable reciprocals, and the supremum satisfies
`43201 / 20000 < distinctDistanceConstant ∧ distinctDistanceConstant ≤ 2189998999999 / 10^{12}`. -/
@[open_question, search_keys "distinct distance constant bounds" "Erdos reciprocal sum constant" "Finch 2.20" "Riblet Schehr 2026" "Sidon sequence"]
def DistinctDistanceConstantCertifiedEnclosure : Prop :=
  (43201 : ℝ) / 20000 < distinctDistanceConstant ∧
    distinctDistanceConstant ≤ (2189998999999 : ℝ) / (1000000000000 : ℝ)

/-- Proof of `DistinctDistanceConstantCertifiedEnclosure`. -/
theorem distinctDistanceConstantCertifiedEnclosure_proved :
    DistinctDistanceConstantCertifiedEnclosure :=
  ⟨distinctDistanceConstant_gt_lower_bound.1, distinctDistanceConstant_le_certified_bound⟩

/-- **Infinite Doubling Completion of Arbitrary Finite Positive Sidon Sets**:
Every nonempty finite positive Sidon set `K` extends via `{ 2^m * K.max' | m ≥ 1 }` to an infinite
positive Sidon set. -/
@[open_question, search_keys "Sidon set completion" "infinite B2 sequence extension" "doubling completion" "Riblet Schehr"]
def SidonInfiniteDoublingCompletion : Prop :=
  ∀ (K : Finset ℕ), IsPositiveSidonFinset K → ∀ (hne : K.Nonempty),
    IsPositiveSidonSet (doublingCompletion K (K.max' hne)) ∧
      (doublingCompletion K (K.max' hne)).Infinite

/-- Proof of `SidonInfiniteDoublingCompletion`. -/
theorem sidonInfiniteDoublingCompletion_proved : SidonInfiniteDoublingCompletion :=
  fun _ hK hne => isPositiveSidonSet_doublingCompletion hK hne

/-! ## Open next questions in the vein -/

/-- **Sub-`2.17` Upper Bound Toward the `2.1615...` Conjectured Regime**:
Does the Distinct Distance Constant satisfy `distinctDistanceConstant < 217 / 100 = 2.17`?
(Closing the remaining gap between the published lower bound `> 2.1615001` and our new upper bound
`< 219 / 100 = 2.19` below `2.17`.) -/
@[open_question, search_keys "distinct distance constant 2.17" "Sidon reciprocal sum upper bound" "B2 sequence supremum" "Guy E28"]
def DistinctDistanceConstantSubTwoPointOneSeven : Prop :=
  distinctDistanceConstant < (217 : ℝ) / 100

/-- **Riblet–Schehr Uniqueness Question for Reciprocal-Sum-Maximizing Sidon Sets**:
Riblet and Schehr (`arXiv:2505.20851v2`, §2, Question) proved via compactness of Sidon generating
functions that at least one positive Sidon set attains `distinctDistanceConstant`, and asked
whether this maximizing Sidon set is unique. -/
@[open_question, search_keys "Riblet Schehr uniqueness question" "maximal reciprocal sum Sidon set" "distinct distance constant attainment" "arXiv 2505.20851"]
def MaximizingSidonSetUniquenessQuestion : Prop :=
  ∃! S : Set ℕ, IsPositiveSidonSet S ∧ sidonReciprocalSum S = distinctDistanceConstant

end TruthMines.SidonDistinctDistanceConstant
