import TruthMines.Frontier
import TruthMines.GeneralHyperellipticShafarevichAndBinaryForms.EffectiveBinaryFormAndGeneralHyperellipticShafarevich

/-!
# Named Questions and Frontier for Binary-Form `SL₂(𝓞 K)` Reduction and General Hyperelliptic Shafarevich

This module registers the two settled unconditional class-number-free polynomial height theorems of
`TruthMines.GeneralHyperellipticShafarevichAndBinaryForms` together with the open linear-exponent
`SL₂(𝓞 K)` binary-form discriminant reduction conjecture of Evertse and Győry.

## Settled Questions

* `BinaryFormSUnitDiscriminantSL2ReductionBound`:
  Unconditional class-number-free polynomial `SL₂(𝓞 K)` discriminant reduction bound
  `h_K(((binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) f).coeff j)) ≤ (1 / (n - 2)) * h_K(binaryFormDiscr n f) + C(n, d_max, ε) * |discr K|^{r_n + ε} * (∏_{v ∈ S} N(v))^{r_n - 1 + ε}`
  (`r_n = crossRatioOrbitBound n = n(n - 1)(n - 2)(n - 3) / 4`, `φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)`)
  for `𝓞 K`-integral inhomogeneous binary forms `f : K[X]` (`f.natDegree ≤ n`, `n ≥ 4`) whose
  degree-`n` binary-form discriminant `binaryFormDiscr n f` is an `S`-unit over bounded-degree
  number fields `[K : ℚ] ≤ d_max`, improving von Känel (*J. Théor. Nombres Bordeaux* 26, 2014,
  Proposition 5.1(ii), p. 520; cf. Birch–Merriman, *Proc. London Math. Soc.* (3) 24, 1972, and
  Evertse–Győry, *Publ. Math. Debrecen* 39, 1991 / arXiv:2409.02627, 2024) by achieving genuine
  `SL₂(𝓞 K)` equivalence without enlarging `S` to a principal-ideal-domain set `T ⊇ S`, eliminating
  all class-number and unit-regulator dependence, removing the super-exponential factor in `|S|`,
  improving the leading discriminant factor from `32` to `1 / (n - 2)`, and lowering the exponents
  on `N_S = ∏_{v ∈ S} N(v)` and `|discr K|` to `r_n - 1 + ε` and `r_n + ε`.
* `GeneralHyperellipticEffectiveShafarevich`:
  Unconditional class-number-free polynomial Effective Shafarevich bound
  `max (max (h_K(W'.P.coeff i)) (h_K(W'.Q.coeff i))) W.logMinDiscr ≤ C(g, d_max, ε) * |discr K|^{r_g + ε} * (∏_{v ∈ S} N(v))^{r_g - 1 + ε}`
  (`r_g = crossRatioOrbitBound (2g + 2) = g(g + 1)(2g - 1)(2g + 1)`, `W' = chg • W`) producing a
  globally `𝓞 K`-integral full-degree Weierstrass model `W'` (`W'.IsGlobalIntegral`,
  `W'.completedBinaryForm.natDegree = 2g + 2`) for every general genus-`g` hyperelliptic curve
  `W : GeneralHyperellipticCurve K g` (`g ≥ 1`) with good reduction outside `S` over
  `[K : ℚ] ≤ d_max` (with no `K`-rational Weierstrass point assumed), improving von Känel
  (*J. Théor. Nombres Bordeaux* 26, 2014, Theorem (ii), p. 511, and *IMRN* 2014(16), 4457–4491) by
  eliminating all class-number, `S`-class-number, and unit-regulator dependence, removing the
  super-exponential `(ν σ)^{c (2ν)^3 σ^4}` factor in `|S|`, and extending polynomial-in-`N_S`
  logarithmic minimal discriminant bounds from `g ≤ 2` to all genera `g ≥ 1`.

## Open Next Question in the Vein

* `LinearExponentBinaryFormDiscriminantReductionConjecture`:
  The binary-form `SL₂(𝓞 K)` counterpart of Conjecture 4.7 of Evertse and Győry
  (arXiv:2409.02627, 2024), asking whether every `𝓞 K`-integral degree-`≤ n` (`n ≥ 4`) polynomial
  `f : K[X]` with `binaryFormDiscr n f ≠ 0` over `[K : ℚ] ≤ d_max` admits
  `φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)` such that every coefficient of
  `binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) f` has absolute logarithmic Weil height at most
  `C(n, d_max) * (h_K(binaryFormDiscr n f) + log |discr K| + 1)`, with logarithmic height linear in
  `h_K(binaryFormDiscr n f) + log |discr K|` independent of `r_n = n(n - 1)(n - 2)(n - 3) / 4`.
-/

set_option autoImplicit false

namespace TruthMines.GeneralHyperellipticShafarevichAndBinaryForms

open scoped Classical BigOperators NumberField Polynomial Matrix
open NumberField Polynomial
open TruthMines.Core

/-! ## Settled questions -/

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
@[open_question, search_keys "binary forms of given discriminant" "SL2 reduction" "Birch Merriman" "Evertse Gyory" "von Kanel"]
def BinaryFormSUnitDiscriminantSL2ReductionBound : Prop :=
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

/-- Proof of `BinaryFormSUnitDiscriminantSL2ReductionBound` from
`binary_form_sunit_discriminant_sl2_reduction_bound`. -/
theorem binaryFormSUnitDiscriminantSL2ReductionBound_proved :
    BinaryFormSUnitDiscriminantSL2ReductionBound := fun n hn4 d_max _ hε =>
  binary_form_sunit_discriminant_sl2_reduction_bound.{0} n hn4 d_max hε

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
@[open_question, search_keys "effective Shafarevich conjecture" "general hyperelliptic curves" "no rational Weierstrass point" "minimal Lockhart discriminant" "von Kanel"]
def GeneralHyperellipticEffectiveShafarevich : Prop :=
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

/-- Proof of `GeneralHyperellipticEffectiveShafarevich` from
`general_hyperelliptic_effective_shafarevich`. -/
theorem generalHyperellipticEffectiveShafarevich_proved :
    GeneralHyperellipticEffectiveShafarevich := fun g hg d_max _ hε =>
  general_hyperelliptic_effective_shafarevich.{0} g hg d_max hε

/-! ## Open next question -/

/-- **Linear-Logarithmic Height Conjecture for `SL₂(𝓞 K)` Reduction of Integral Binary Forms of
Nonzero Discriminant** (binary-form counterpart of Evertse–Győry, arXiv:2409.02627, 2024,
Conjecture 4.7):
Asks whether for every degree `n ≥ 4` and field-degree bound `d_max : ℕ`, there exists `C > 0` such
that for every algebraic number field `K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`)
and every `𝓞 K`-integral polynomial `f : K[X]` with `f.natDegree ≤ n` and
`binaryFormDiscr n f ≠ 0`, there exists `φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)` such that
`∀ j : ℕ, h_K(((binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) f).coeff j)) ≤ C * (h_K(binaryFormDiscr n f) + Real.log |(NumberField.discr K : ℝ)| + 1)`. -/
@[open_question, search_keys "Evertse Gyory Conjecture 4.7" "binary forms of given discriminant" "SL2 reduction" "linear height bound"]
def LinearExponentBinaryFormDiscriminantReductionConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (d_max : ℕ),
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (f : K[X]),
            f.natDegree ≤ n →
            (∀ j : ℕ, IsSIntegral ∅ (f.coeff j)) →
            binaryFormDiscr n f ≠ 0 →
            ∃ φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K),
              ∀ j : ℕ,
                absoluteLogHeight
                    ((binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) f).coeff j) ≤
                  C * (absoluteLogHeight (binaryFormDiscr n f) +
                    Real.log |(NumberField.discr K : ℝ)| + 1)

end TruthMines.GeneralHyperellipticShafarevichAndBinaryForms
