module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TruthMines.Results.GeneralHyperellipticShafarevichAndBinaryForms.Statement.GeneralCurveModel

set_option autoImplicit false

/-!
# Statements: Binary-Form `SL₂(𝓞 K)` Reduction and General Hyperelliptic Shafarevich

Public definitions and claim statements for `TruthMines.Results.GeneralHyperellipticShafarevichAndBinaryForms`.
-/

@[expose] public section

namespace TruthMines.GeneralHyperellipticShafarevichAndBinaryForms

/-- Klein-four (`V₄`) cross-ratio Galois orbit degree bound
`r_n := n * (n - 1) * (n - 2) * (n - 3) / 4 = 6 * Nat.choose n 4` (`r_4 = 6`, `r_6 = 90`). -/
def crossRatioOrbitBound (n : ℕ) : ℕ :=
  n * (n - 1) * (n - 2) * (n - 3) / 4

end TruthMines.GeneralHyperellipticShafarevichAndBinaryForms

namespace TruthMines.Results.GeneralHyperellipticShafarevichAndBinaryForms.Claim

open scoped NumberField Polynomial
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.GeneralHyperellipticShafarevichAndBinaryForms

/-- **Unconditional Class-Number-Free Polynomial `SL₂(𝓞 K)` Binary-Form Discriminant Reduction
Theorem Over Bounded-Degree Number Fields** (improving von Känel 2014, Proposition 5.1(ii), p. 520,
and Evertse–Győry 1991 / 2024):
For every degree `n ≥ 4`, field-degree bound `d_max : ℕ`, and `ε > 0`
(`r_n = crossRatioOrbitBound n = n * (n - 1) * (n - 2) * (n - 3) / 4`), there exists `C > 0`
(depending only on `n`, `d_max`, and `ε`, independent of `h_K`, `h_S`, `R_K`, and `|S|`) such that
for every number field `K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`), every finite
set of places `S : Finset (FinitePlace K)`, and every `𝓞 K`-integral polynomial `f : K[X]` with
`f.natDegree ≤ n` and `IsSUnit S (binaryFormDiscr n f)`, there exists
`φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)` satisfying
`∀ j : ℕ, h_K(((binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) f).coeff j)) ≤ (1 / (n - 2)) * h_K(binaryFormDiscr n f) + C * |discr K|^{r_n + ε} * (∏ v ∈ S, N(v))^{r_n - 1 + ε}`. -/
def binaryFormSUnitDiscriminantSL2ReductionBound : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
      let r_n : ℕ := crossRatioOrbitBound n
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (f : K[X]),
            f.natDegree ≤ n →
            (∀ j : ℕ, IsSIntegral ∅ (f.coeff j)) →
            IsSUnit S (binaryFormDiscr n f) →
            ∃ φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K),
              ∀ j : ℕ,
                absoluteLogHeight
                    ((binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) f).coeff j) ≤
                  (1 / ((n : ℝ) - 2)) * absoluteLogHeight (binaryFormDiscr n f) +
                    C * |(NumberField.discr K : ℝ)| ^ ((r_n : ℝ) + ε) *
                      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                        (((r_n - 1 : ℕ) : ℝ) + ε)

/-- **Unconditional Class-Number-Free Polynomial Effective Hyperelliptic Shafarevich Theorem for
All Genera Without Rational Weierstrass Points** (improving von Känel 2014 JTNB, Theorem (ii),
p. 511, and von Känel 2014 IMRN):
For every genus `g ≥ 1`, field-degree bound `d_max : ℕ`, and `ε > 0`
(`r_g = crossRatioOrbitBound (2 * g + 2) = g * (g + 1) * (2 * g - 1) * (2 * g + 1)`), there exists
`C > 0` (depending only on `g`, `d_max`, and `ε`, independent of `h_K`, `h_S`, `R_K`, and `|S|`)
such that for every number field `K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`), every
finite set of places `S : Finset (FinitePlace K)`, and every general genus-`g` hyperelliptic curve
`W : GeneralHyperellipticCurve K g` satisfying `W.HasGoodReductionOutside S`, there exists an
explicit Weierstrass isomorphism `chg : GeneralHyperellipticChange K g` such that `chg • W` is
globally `𝓞 K`-integral (`(chg • W).IsGlobalIntegral`), has full completed degree
`(chg • W).completedBinaryForm.natDegree = 2 * g + 2`, and satisfies
`∀ i : ℕ, max (max (h_K(((chg • W).P).coeff i)) (h_K(((chg • W).Q).coeff i))) W.logMinDiscr ≤ C * |discr K|^{r_g + ε} * (∏ v ∈ S, N(v))^{r_g - 1 + ε}`. -/
def generalHyperellipticEffectiveShafarevich : Prop :=
  ∀ (g : ℕ), 1 ≤ g →
    ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
      let r_g : ℕ := crossRatioOrbitBound (2 * g + 2)
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (W : GeneralHyperellipticCurve K g),
            W.HasGoodReductionOutside S →
            ∃ chg : GeneralHyperellipticChange K g,
              (chg • W).IsGlobalIntegral ∧
              (chg • W).completedBinaryForm.natDegree = 2 * g + 2 ∧
              ∀ i : ℕ,
                max (max (absoluteLogHeight ((chg • W).P.coeff i))
                    (absoluteLogHeight ((chg • W).Q.coeff i)))
                  W.logMinDiscr ≤
                C * |(NumberField.discr K : ℝ)| ^ ((r_g : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((r_g - 1 : ℕ) : ℝ) + ε)

end TruthMines.Results.GeneralHyperellipticShafarevichAndBinaryForms.Claim
