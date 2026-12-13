import TruthMines.Frontier
import TruthMines.SumFreeSequenceReciprocalSum.MainBounds

/-!
# Named Questions and Frontier for Erdős's Sum-Free Sequence (`A`-Sequence) Reciprocal Sum

A set of positive integers `A ⊆ ℕ⁺` (or strictly increasing sequence `1 ≤ a₁ < a₂ < ⋯`) is a
**sum-free sequence** (**`A`-sequence**, Erdős 1962) if no element of `A` is the sum of two or
more distinct elements of `A`. Erdős (*Matematikai Lapok* 13, 1962, pp. 28–38; R. K. Guy
*Unsolved Problems in Number Theory* §E28; S. R. Finch *Mathematical Constants* §2.20) asked for
the supremum of reciprocal sums
`R = sup { ∑'_{a ∈ A} 1 / a : A ⊆ ℕ⁺ is sum-free }` (`sumFreeReciprocalConstant`), together with
its restricted variant `R_{a₁ ≥ 2}` (`sumFreeReciprocalConstantGe2`) over sum-free sets with
minimum element `a₁ ≥ 2`.

### Prior Record History

* **Lower bounds (global `R`, `a₁ ≥ 1`)**: `{2^k | k ≥ 0}` gives `R ≥ 2`; E. Levine and
  J. O'Sullivan (*Acta Arithmetica* 34(1), 1977, pp. 9–24) constructed a sum-free sequence with
  `a₁ = 1` achieving `R > 2.035`; H. L. Abbott (*Acta Arithmetica* 48(1), 1987, pp. 93–96)
  constructed a sum-free sequence starting from `{1, 2, 4, 8}` (`a₁ = 1`) achieving `R > 2.0648`
  (with Z. X. Zhang, 1992, cited in S. R. Finch *Mathematical Constants* §2.20, noting
  `R > 2.0649`); and Shi-Chun Yang (*J. Math. Res. Exposition* 29(4), 2009, pp. 753–755) improved
  this to `R > 2.0654`. Because these `> 2` constructions all start with `a₁ = 1`, they do not
  provide lower bounds for `R_{a₁ ≥ 2}`.
* **Upper bounds**:
  * P. Erdős (*Matematikai Lapok* 13, 1962, pp. 28–38): `R < 103`.
  * E. Levine and J. O'Sullivan (*Acta Arithmetica* 34(1), 1977, pp. 9–24): `R < 3.9998 < 4`.
  * Y.-G. Chen (*Science China Mathematics* 56(5), 2013, pp. 951–966): `R < 3.0752`.
  * J.-D. Wu (*Scientia Sinica Mathematica* 44(2), 2014, pp. 117–126): `R_{a₁ ≥ 2} < 2.526`
    (for sum-free sequences with `a₁ ≥ 2`).
  * Shi-Chun Yang (*Scientia Sinica Mathematica* 45(3), 2015, pp. 213–232): `R < 2.8570`
    (standing 11-year global record).

This module registers our unconditionally verified upper bounds
`sumFreeReciprocalConstant ≤ 67 / 25 = 2.68` (strict `< 67 / 25` on all finite sum-free sets,
lowering Yang's `2.8570` by `0.177`) and `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15`
(strict `< 43 / 20` on all finite `a₁ ≥ 2` sum-free sets, lowering Wu's `2.526` by `0.376`),
together with open next questions for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-! ## Settled questions -/

/-- **Upper Bound `R ≤ 67 / 25 = 2.68` on Erdős's Sum-Free Sequence Reciprocal Sum Constant**:
The supremum of `∑'_{a ∈ A} 1 / a` over all positive sum-free sets `A ⊆ ℕ⁺` satisfies
`sumFreeReciprocalConstant ≤ 67 / 25 = 2.68`, strictly improving Shi-Chun Yang
(*Scientia Sinica Mathematica* 45(3), 2015, pp. 213–232, `R < 2.8570`) by `0.177`,
Y.-G. Chen (*Science China Mathematics* 56(5), 2013, pp. 951–966, `R < 3.0752`),
Levine–O'Sullivan (*Acta Arithmetica* 34(1), 1977, pp. 9–24, `R < 3.9998 < 4`), and
Erdős (*Matematikai Lapok* 13, 1962, pp. 28–38, `R < 103`). -/
@[open_question, search_keys "sum-free sequence reciprocal sum" "Erdos A-sequence reciprocal sum" "Shi-Chun Yang 2015 2.8570" "Guy Problem E28" "Finch 2.20"]
def SumFreeReciprocalConstantAtMost2_68 : Prop :=
  sumFreeReciprocalConstant ≤ (67 : ℝ) / 25

/-- Proof of `SumFreeReciprocalConstantAtMost2_68`. -/
theorem sumFreeReciprocalConstantAtMost2_68_proved :
    SumFreeReciprocalConstantAtMost2_68 :=
  sumFreeReciprocalConstant_le_67_div_25

/-- **Strict Finite Sum-Free Reciprocal Bound `< 67 / 25 = 2.68`**:
Every finite positive sum-free set `F ⊆ ℕ⁺` satisfies `∑_{x ∈ F} 1 / x < 67 / 25 = 2.68`. -/
@[open_question, search_keys "finite sum-free set reciprocal sum 2.68" "A-sequence finite reciprocal upper bound" "Levine O'Sullivan sum-free"]
def FiniteSumFreeReciprocalSumSub2_68 : Prop :=
  ∀ F : Finset ℕ, IsPositiveSumFreeFinset F → finsetReciprocalSum F < (67 : ℝ) / 25

/-- Proof of `FiniteSumFreeReciprocalSumSub2_68`. -/
theorem finiteSumFreeReciprocalSumSub2_68_proved :
    FiniteSumFreeReciprocalSumSub2_68 :=
  fun _ hF => finsetReciprocalSum_lt_67_div_25 hF

/-- **Upper Bound `R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15` for Sum-Free Sequences with `a₁ ≥ 2`**:
The supremum of `∑'_{a ∈ A} 1 / a` over all positive sum-free sets `A ⊆ ℕ` with minimum element
at least `2` satisfies `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15`, strictly improving
J.-D. Wu (*Scientia Sinica Mathematica* 44(2), 2014, pp. 117–126, `R_{a₁ ≥ 2} < 2.526`)
by `0.376`. -/
@[open_question, search_keys "sum-free sequence reciprocal sum a1 >= 2" "Wu 2014 2.526 sum-free" "restricted A-sequence reciprocal sum 2.15"]
def RestrictedSumFreeReciprocalConstantAtMost2_15 : Prop :=
  sumFreeReciprocalConstantGe2 ≤ (43 : ℝ) / 20

/-- Proof of `RestrictedSumFreeReciprocalConstantAtMost2_15`. -/
theorem restrictedSumFreeReciprocalConstantAtMost2_15_proved :
    RestrictedSumFreeReciprocalConstantAtMost2_15 :=
  sumFreeReciprocalConstantGe2_le_43_div_20

/-! ## Open next questions in the vein -/

/-- **Sub-`2.5` Global Upper Bound on Erdős's Sum-Free Sequence Reciprocal Sum Constant**:
Does `sumFreeReciprocalConstant < 5 / 2 = 2.5` hold? With `2.0654 < R ≤ 67 / 25 = 2.68`
(combining Yang's 2009 construction and `sumFreeReciprocalConstant_le_67_div_25`), pushing the
global bound below `5 / 2` requires sharper density control on the `1 ∈ A` branch. -/
@[open_question, search_keys "sum-free sequence reciprocal sum 2.5" "Erdos A-sequence upper bound" "Guy E28 sum-free"]
def SumFreeReciprocalConstantSub2_5 : Prop :=
  sumFreeReciprocalConstant < (5 : ℝ) / 2

/-- **Does Every Sum-Free Sequence with `a₁ ≥ 2` Have Reciprocal Sum at Most `2`?**:
Does `sumFreeReciprocalConstantGe2 ≤ 2` hold? Both `{2^k | k ≥ 0}` (achieving `2`) and the
published `> 2` constructions of Levine–O'Sullivan (1977), Abbott (1987), and Yang (2009) start
with `a₁ = 1`, whereas our certified upper bound `R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15` leaves open
whether any sum-free set with minimum element `a₁ ≥ 2` can exceed `2`. -/
@[open_question, search_keys "restricted sum-free sequence reciprocal sum at most 2" "sumFreeReciprocalConstantGe2 <= 2" "A-sequence a1 >= 2 reciprocal constant"]
def RestrictedSumFreeReciprocalConstantAtMost2 : Prop :=
  sumFreeReciprocalConstantGe2 ≤ (2 : ℝ)

end TruthMines.SumFreeSequenceReciprocalSum
