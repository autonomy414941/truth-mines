import TruthMines.Frontier
import TruthMines.EffectiveRothFullThueAndQuadraticNoIntPairing.LiouvilleDerivativeAndFullEffectiveThue
import TruthMines.EffectiveRothFullThueAndQuadraticNoIntPairing.FueterPolyaQuadraticNoIntPairing

/-!
# Named Questions and Frontier for Hypothesis-Free Full Effective Thue Bounds and Quadratic `NoIntPairing` / `NotOntoNat`

Registers the machine-checked unconditional Liouville complex-root derivative and separation bounds,
the hypothesis-free full-coordinate `(x, y)` effective Roth-to-Thue theorem, the complete
unconditional resolution of `NoIntPairing` for all binary rational polynomials of total degree
`≤ 2` (collapsing `NoIntPairing` equivalently to `3 ≤ f.totalDegree`), the unconditional elimination
of all non-positive-definite quadratics from `NotOntoNat`, and the remaining open Diophantine
frontier targets from Levent Alpöge's `EffectiveRoth.lean` and `FueterPolyaConjecture.lean`.
-/

set_option autoImplicit false

namespace TruthMines.EffectiveRothFullThueAndQuadraticNoIntPairing

open scoped BigOperators
open Polynomial

/-- **Unconditional Liouville Complex-Root Derivative & Separation Lower Bounds and Hypothesis-Free
Full-Coordinate `(x, y)` Effective Thue Theorem from `EffectiveRothStatement` Alone**:
For every `ℚ`-irreducible `f ∈ ℤ[X]` of degree `d ≥ 2`, every complex root `ζ ∈ ℂ` satisfies
`0 < liouvilleDerivLowerBound f ≤ ‖Polynomial.aeval ζ f.derivative‖` and every complex linear
factorization of `f` has pairwise distinct roots separated by at least
`0 < liouvilleRootSeparation f ≤ ‖α i - α j‖`; moreover, assuming **only**
`EffectiveRothStatement` (with zero externally supplied factorization, residual-factor lower bound,
or root-separation constant), every `ℚ`-irreducible `f ∈ ℤ[X]` of degree `d ≥ 3`, every `m : ℕ`,
and **every** integer pair `(x, y) ∈ ℤ × ℤ` satisfying `|thueBinaryForm f x y| ≤ m` obeys
`max |(x : ℝ)| |(y : ℝ)| ≤ explicitFullThueCoordBound f m`, confining the full integer solution
set to `[-⌊explicitFullThueCoordBound f m⌋₊, ⌊explicitFullThueCoordBound f m⌋₊]²`. -/
@[open_question, search_keys "EffectiveRoth" "Liouville root separation" "thueBinaryForm" "explicitFullThueCoordBound"]
def UnconditionalLiouvilleComplexSeparationAndFullEffectiveThue : Prop :=
  (∀ (f : Polynomial ℤ), 2 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ ζ : ℂ, Polynomial.aeval ζ f = 0 →
      0 < liouvilleDerivLowerBound f ∧
        liouvilleDerivLowerBound f ≤ ‖Polynomial.aeval ζ f.derivative‖) ∧
  (∀ (f : Polynomial ℤ), 2 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : Fin f.natDegree → ℂ,
      f.map (Int.castRingHom ℂ) =
        Polynomial.C (f.leadingCoeff : ℂ) *
          ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i)) →
      0 < liouvilleRootSeparation f ∧ Function.Injective α ∧
        ∀ i j : Fin f.natDegree, i ≠ j → liouvilleRootSeparation f ≤ ‖α i - α j‖) ∧
  (EffectiveRothStatement →
    ∀ (f : Polynomial ℤ), 3 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ (m : ℕ) (x y : ℤ), |thueBinaryForm f x y| ≤ (m : ℤ) →
        max |(x : ℝ)| |(y : ℝ)| ≤ explicitFullThueCoordBound f m) ∧
  (EffectiveRothStatement →
    ∀ (f : Polynomial ℤ), 3 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ m : ℕ,
        {p : ℤ × ℤ | |thueBinaryForm f p.1 p.2| ≤ (m : ℤ)}.Finite)

theorem unconditionalLiouvilleComplexSeparationAndFullEffectiveThue_proved :
    UnconditionalLiouvilleComplexSeparationAndFullEffectiveThue :=
  ⟨fun _ hf hirr _ hζ => liouville_complex_root_deriv_lower_bound hf hirr hζ,
   fun _ hf hirr _ hfac => liouville_complex_root_separation hf hirr hfac,
   effectiveRoth_implies_full_thue_coordinate_bound,
   fun hRoth f hf hirr m => (effectiveRoth_implies_finite_thue_solutions hRoth f hf hirr m).2⟩

/-- **Unconditional Resolution of Quadratic `NoIntPairing` Across All Five Discriminant Regimes and
Exact Degree-3 Frontier Collapse**:
Every `f : BinaryPolynomial` with `f.totalDegree ≤ 2` (affine/degenerate bilinear, elliptic
`Δ < 0`, parabolic `Δ = 0`, split hyperbolic `Δ = r² > 0`, and non-square hyperbolic
`Δ > 0, ¬ IsSquare Δ`) fails to biject `ℤ × ℤ` onto `ℤ`, reducing Alpöge's full `NoIntPairing`
conjecture equivalently to polynomials of total degree `≥ 3`. -/
@[open_question, search_keys "FueterPolyaConjecture" "NoIntPairing" "totalDegree le 2" "Pell automorphism"]
def UnconditionalQuadraticNoIntPairingAndDegreeThreeCollapse : Prop :=
  (∀ f : BinaryPolynomial, f.totalDegree ≤ 2 →
    ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))) ∧
  (NoIntPairing ↔
    ∀ f : BinaryPolynomial, 3 ≤ f.totalDegree →
      ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ)))

theorem unconditionalQuadraticNoIntPairingAndDegreeThreeCollapse_proved :
    UnconditionalQuadraticNoIntPairingAndDegreeThreeCollapse :=
  ⟨noIntPairing_of_totalDegree_le_two, noIntPairing_iff_totalDegree_ge_three⟩

/-- **Unconditional Elimination of Non-Positive-Definite Quadratics from `NotOntoNat`**:
Every `f : BinaryPolynomial` with `f.totalDegree ≤ 2` that is not strictly positive definite
elliptic (`0 < f_{2,0}`, `0 < f_{0,2}`, `f_{1,1}² < 4 f_{2,0} f_{0,2}`) satisfies
`Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)`, reducing `NotOntoNat`
equivalently to positive definite elliptic quadratics and polynomials of total degree `≥ 3`. -/
@[open_question, search_keys "FueterPolyaConjecture" "NotOntoNat" "positive definite quadratic" "parabolic square gap"]
def UnconditionalNonPosDefQuadraticNotOntoNatCollapse : Prop :=
  (∀ f : BinaryPolynomial, f.totalDegree ≤ 2 →
    ¬ (0 < f.coeff m20 ∧ 0 < f.coeff m02 ∧
      f.coeff m11 ^ 2 < 4 * f.coeff m20 * f.coeff m02) →
    Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)) ∧
  (NotOntoNat ↔
    (∀ f : BinaryPolynomial, f.totalDegree ≤ 2 →
      0 < f.coeff m20 → 0 < f.coeff m02 →
      f.coeff m11 ^ 2 < 4 * f.coeff m20 * f.coeff m02 →
      Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)) ∧
    (∀ f : BinaryPolynomial, 3 ≤ f.totalDegree →
      Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)))

theorem unconditionalNonPosDefQuadraticNotOntoNatCollapse_proved :
    UnconditionalNonPosDefQuadraticNotOntoNatCollapse :=
  ⟨notOntoNat_of_totalDegree_le_two_nonPosDef,
   notOntoNat_iff_posDef_quadratic_and_totalDegree_ge_three⟩

/-- **Open Frontier — Alpöge's Explicit Double-Exponential Effective Roth Threshold
(`EffectiveRoth.lean`)**:
Does `rpow_lt_abs_sub_of_rothExplicitThreshold` (`EffectiveRothStatement`) hold unconditionally
for all `n : ℕ`, all `ℚ`-irreducible `f ∈ ℤ[X]` of degree `≥ 2`, all real roots `α` of `f`, and
all rationals `x / y` above the explicit threshold `rothExplicitThreshold f.natDegree n`? -/
@[open_question, search_keys "EffectiveRoth" "rothExplicitThreshold" "rpow_lt_abs_sub_of_rothExplicitThreshold"]
def AlpogeExplicitEffectiveRothThresholdQuestion : Prop :=
  EffectiveRothStatement

/-- **Open Frontier — Degree-`≥ 3` `NoIntPairing` and Positive-Definite Quadratic `NotOntoNat`
(`FueterPolyaConjecture.lean`)**:
Do `¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))` for all
`f : BinaryPolynomial` with `3 ≤ f.totalDegree` and
`Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)` for all positive definite
elliptic quadratics (`f.totalDegree ≤ 2`, `0 < f_{2,0}`, `0 < f_{0,2}`,
`f_{1,1}² < 4 f_{2,0} f_{0,2}`) hold unconditionally? -/
@[open_question, search_keys "FueterPolyaConjecture" "NoIntPairing degree 3" "positive definite NotOntoNat"]
def DegreeGeThreeNoIntPairingAndPosDefQuadraticNotOntoNatQuestion : Prop :=
  (∀ f : BinaryPolynomial, 3 ≤ f.totalDegree →
    ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))) ∧
  (∀ f : BinaryPolynomial, f.totalDegree ≤ 2 →
    0 < f.coeff m20 → 0 < f.coeff m02 →
    f.coeff m11 ^ 2 < 4 * f.coeff m20 * f.coeff m02 →
    Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ))

end TruthMines.EffectiveRothFullThueAndQuadraticNoIntPairing
