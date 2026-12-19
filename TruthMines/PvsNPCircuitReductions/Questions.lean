import TruthMines.PvsNPCircuitReductions.ParameterSpaceGateElimination
import TruthMines.PvsNPCircuitReductions.FiveInputsShortEquations

/-!
# Named Questions and Frontier for General Boolean Circuit Lower Bounds via Parameter-Space Gate Elimination

This module registers our improved unconditional `(4n - 9d + 5 u₀ + 5)` general Boolean circuit
size lower bound over the complete sixteen-operation binary basis `B₂` (`FullBinaryCircuit n`),
alongside two open circuit-complexity frontier questions:

* **Open frontier questions**:
  - `NonUniformSuperpolynomialCircuitSeparationQuestion`: existence of a **non-uniform**
    polynomial-size verifier circuit family `V n` over `B₂` whose existential witness language
    cannot be computed by any polynomial-size family of unrestricted `FullBinaryCircuit n`
    circuits (`NP/poly ⊈ P/poly`; polynomial-time uniformity of `V` is not assumed in the
    non-uniform circuit model).
  - `FiveInputsGeneralCircuitLowerBoundForAffineDispersersQuestion`: existence of an absolute
    constant `cDim : ℕ` such that every unrestricted `FullBinaryCircuit n` over `B₂` computing a
    dimension-`d` affine disperser (`d + 1 ≤ n`) has at least `5 * n - cDim * d` gates (the
    `5n - O(d)` open barrier highlighted in Mishra–Santhanam `ECCC TR26-260` §1.2).
* **Settled advance**:
  - `FourInputsMinusNineDimGeneralCircuitLowerBoundForAffineDispersers`:
    every unrestricted `C : FullBinaryCircuit n` over `B₂` computing a dimension-`d` affine
    disperser `f : (Fin n → ZMod 2) → ZMod 2` (`d + 1 ≤ n`) satisfies
    `4 * n + 5 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 9 * d` (in particular
    `4 * n + 5 ≤ C.numGates + 9 * d`), lowering the dimension-penalty coefficient of
    Mishra–Santhanam (`ECCC TR26-260` Rev 1, Nov 3, 2026, Theorem 4.1: `|C| ≥ 4n - 10d`) from
    `10d` to `9d` via the Third-Gate Elimination Dichotomy (`Δs ≤ -3`) in `Case 5 (k = 2)` and
    tightened potential `W = s + 3q + 5I`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PvsNPCircuitReductions

/-! ## Open frontier questions -/

/-- **Non-Uniform Superpolynomial Unrestricted Boolean Circuit Separation (`NP/poly ⊈ P/poly`)**:
Does there exist a non-uniform polynomial-size verifier circuit family
`V : (n : ℕ) → FullBinaryCircuit (n + witLen n)` over the full sixteen-operation binary basis `B₂`
(with witness length and verifier gate count bounded by polynomials in `n`) whose existential
witness language `x ↦ (∃ y, (V n).eval (appendZModVec x y) = 1)` cannot be computed by any
polynomial-size family of unrestricted `FullBinaryCircuit n` circuits? -/
def NonUniformSuperpolynomialCircuitSeparationQuestion : Prop :=
  ∃ (witLen : ℕ → ℕ) (V : (n : ℕ) → FullBinaryCircuit (n + witLen n))
    (cWit dWit cVer dVer : ℕ),
    (∀ n : ℕ, witLen n ≤ cWit * n ^ dWit + cWit) ∧
    (∀ n : ℕ, (V n).numGates ≤ cVer * n ^ dVer + cVer) ∧
    ∀ (cPoly dPoly : ℕ), ∃ n : ℕ,
      ∀ D : FullBinaryCircuit n,
        (∀ x : Fin n → ZMod 2,
          D.eval x = 1 ↔ ∃ y : Fin (witLen n) → ZMod 2, (V n).eval (appendZModVec x y) = 1) →
        cPoly * n ^ dPoly + cPoly < D.numGates

/-- **The `5n - O(d)` General `B₂` Circuit Lower Bound Question for Affine Dispersers**:
Does there exist an absolute constant `cDim : ℕ` such that for every `d + 1 ≤ n` and every
dimension-`d` affine disperser `f : (Fin n → ZMod 2) → ZMod 2`, every unrestricted
`C : FullBinaryCircuit n` over `B₂` computing `f` satisfies `5 * n ≤ C.numGates + cDim * d`? -/
def FiveInputsGeneralCircuitLowerBoundForAffineDispersersQuestion : Prop :=
  ∃ cDim : ℕ, ∀ (n d : ℕ), d + 1 ≤ n →
    ∀ (C : FullBinaryCircuit n) (f : (Fin n → ZMod 2) → ZMod 2),
      IsAffineDisperser d f →
      (∀ x : Fin n → ZMod 2, C.eval x = f x) →
      5 * n ≤ C.numGates + cDim * d

/-- **Strengthened `(5n - 12d + 7 u₀ + 5)` Unrestricted General `B₂` Circuit Lower Bound for
Affine Dispersers (`cDim = 12`)**:
For every `d + 1 ≤ n`, every dimension-`d` affine disperser `f : (Fin n → ZMod 2) → ZMod 2`, and
every unrestricted `C : FullBinaryCircuit n` over `B₂` computing `f`,
`5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d`
(resolving `FiveInputsGeneralCircuitLowerBoundForAffineDispersersQuestion` with `cDim = 12` via the
basis-free `(12, 8, 5)` live-rank quotient potential `psiPotential`, cheap-coordinate impulse
independence `CheapSpanIndep`, and multi-pair zero-cost / flip / two-matching discharging). -/
def FiveInputsMinusTwelveDimGeneralCircuitLowerBoundForAffineDispersers : Prop :=
  ∀ (n d : ℕ), d + 1 ≤ n →
    ∀ (C : FullBinaryCircuit n) (f : (Fin n → ZMod 2) → ZMod 2),
      IsAffineDisperser d f →
      (∀ x : Fin n → ZMod 2, C.eval x = f x) →
      5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d

/-- Establishing `FiveInputsMinusTwelveDimGeneralCircuitLowerBoundForAffineDispersers` resolves
`FiveInputsGeneralCircuitLowerBoundForAffineDispersersQuestion` affirmatively with `cDim = 12`. -/
theorem fiveInputsGeneralCircuitLowerBoundForAffineDispersersQuestion_of_minusTwelveDim
    (h : FiveInputsMinusTwelveDimGeneralCircuitLowerBoundForAffineDispersers) :
    FiveInputsGeneralCircuitLowerBoundForAffineDispersersQuestion :=
  ⟨12, fun n d hd C f hdisp hcomp => by
    have h0 := h n d hd C f hdisp hcomp
    omega⟩

/-! ## Settled advance -/

/-- **Improved `(4n - 9d + 5 u₀ + 5)` Unrestricted General `B₂` Circuit Lower Bound for Affine
Dispersers**:
For every `d + 1 ≤ n`, every dimension-`d` affine disperser `f : (Fin n → ZMod 2) → ZMod 2`, and
every unrestricted `C : FullBinaryCircuit n` over `B₂` computing `f`,
`4 * n + 5 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 9 * d`
(improving Mishra–Santhanam `ECCC TR26-260` Rev 1 Theorem 4.1's `4n - 10d` bound by `+ d + 5`
gates via the Third-Gate Elimination Dichotomy and tightened integer potential `W = s + 3q + 5I`,
and expanding the non-trivial lower-bound regime from `d < (2/5) n` to `d < (4/9) n`). -/
def FourInputsMinusNineDimGeneralCircuitLowerBoundForAffineDispersers : Prop :=
  ∀ (n d : ℕ), d + 1 ≤ n →
    ∀ (C : FullBinaryCircuit n) (f : (Fin n → ZMod 2) → ZMod 2),
      IsAffineDisperser d f →
      (∀ x : Fin n → ZMod 2, C.eval x = f x) →
      4 * n + 5 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 9 * d

/-- Unconditional pure-kernel proof of
`FourInputsMinusNineDimGeneralCircuitLowerBoundForAffineDispersers`. -/
theorem fourInputsMinusNineDimGeneralCircuitLowerBoundForAffineDispersers_proved :
    FourInputsMinusNineDimGeneralCircuitLowerBoundForAffineDispersers :=
  fun _ _ hd C _ hdisp hcomp =>
    four_mul_inputs_add_five_unused_add_five_le_of_affineDisperser hd C hdisp hcomp

end TruthMines.PvsNPCircuitReductions
