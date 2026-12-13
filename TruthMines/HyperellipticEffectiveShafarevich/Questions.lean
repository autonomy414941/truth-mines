import TruthMines.Frontier
import TruthMines.HyperellipticEffectiveShafarevich.MonicPolynomialDiscriminantReduction

/-!
# Named Questions and Frontier for Effective Hyperelliptic Shafarevich and Monic Discriminant Bounds

This module registers the two settled unconditional class-number-free polynomial height theorems of
`TruthMines.HyperellipticEffectiveShafarevich` together with the open linear-exponent monic
polynomial discriminant conjecture of Evertse and Győry.

## Settled Questions

* `MonicSeparableSUnitDiscriminantTranslationBound`:
  Unconditional class-number-free polynomial translation height bound
  `h_K((f.comp (X + C τ)).coeff i) ≤ h_K(f.discr) + C(n, d_max, ε) * |discr K|^{m_n + ε} * (∏_{v ∈ S} N(v))^{m_n - 1 + ε}`
  (`m_n = n(n - 1)(n - 2)`, `IsSIntegral S₀ τ`) for monic separable polynomials `f : K[X]` of degree
  `n ≥ 3` with `S₀`-integral coefficients (`S₀ ⊆ S`) and `S`-unit discriminant over bounded-degree
  number fields `[K : ℚ] ≤ d_max`, improving von Känel (*J. Théor. Nombres Bordeaux* 26, 2014,
  Proposition 5.1(i), p. 520; cf. Győry, *J. Reine Angew. Math.* 346, 1984, Theorem 7) by removing
  the `(μ(|S| + 1))^{4 μ(|S| + 1)}` factor (`μ = 3 m_n d`) and lowering the exponents on
  `N_S = ∏_{v ∈ S} N(v)` (`3 m_n d → m_n - 1 + ε`) and `|discr K|` (`m_n d → m_n + ε`) while
  preserving the sharp leading coefficient `1` on `h_K(f.discr)`.
* `OddWeierstrassHyperellipticEffectiveShafarevich`:
  Unconditional class-number-free polynomial Effective Shafarevich bound
  `h_K(((chg • W).P).coeff i) ≤ C(g, d_max, ε) * |discr K|^{m_g + ε} * (∏_{v ∈ S} N(v))^{m_g - 1 + ε}`
  (`m_g = (2g + 1)(2g)(2g - 1)`) producing a globally `𝓞 K`-integral depressed odd-degree
  Weierstrass model `chg • W` (`(chg • W).IsDepressed`, `(chg • W).IsGlobalIntegral`) for every
  hyperelliptic curve `W : OddHyperellipticCurve K g` of genus `g ≥ 1` with a `K`-rational
  Weierstrass point and good reduction outside `S` over `[K : ℚ] ≤ d_max`, improving von Känel
  (*J. Théor. Nombres Bordeaux* 26, 2014, Theorem (i), p. 511) by eliminating the
  `(ν σ)^{5 ν σ}` factor (`ν = 6 m_g d²`, `σ = |S| + log₂ h_S + 1`) and all class-number/regulator
  dependence while lowering the exponents on `N_S` (`3 m_g d² → m_g - 1 + ε`) and `|discr K|`
  (`(3/2) m_g d² (log₂ h_S + 1) → m_g + ε`).

## Open Next Question in the Vein

* `LinearExponentMonicDiscriminantReductionConjecture`:
  Conjecture 4.7 of Evertse and Győry (arXiv:2409.02627, 2024), asking whether every monic separable
  polynomial `f ∈ 𝓞_K[X]` of degree `n ≥ 3` over `[K : ℚ] ≤ d_max` admits `τ ∈ 𝓞_K` such that
  `h_K((f.comp (X + C τ)).coeff i) ≤ C(n, d_max) * (h_K(f.discr) + log |discr K| + 1)`
  with logarithmic height linear in `h_K(f.discr) + log |discr K|` (multiplicative height polynomial
  in the discriminant, independent of `m_n = n(n - 1)(n - 2)` splitting-field degree growth).
-/

set_option autoImplicit false

namespace TruthMines.HyperellipticEffectiveShafarevich

open scoped Classical BigOperators NumberField Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Settled questions -/

/-- **Unconditional Class-Number-Free Polynomial Monic Discriminant Translation Theorem Over
Bounded-Degree Number Fields** (improving von Känel 2014, Proposition 5.1(i), p. 520, and Győry
1984, Theorem 7):
For every degree `n ≥ 3`, degree bound `d_max : ℕ`, and `ε > 0` (`m_n = n(n - 1)(n - 2)`), there
exists `C > 0` (depending only on `n`, `d_max`, and `ε`, independent of `h_K`, `R_K`, and `|S|`)
such that for every number field `K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`), every
pair of finite place sets `S₀ ⊆ S`, and every monic separable polynomial `f : K[X]` of degree `n`
with `∀ i, IsSIntegral S₀ (f.coeff i)` and `IsSUnit S f.discr`, there exists `τ : K` with
`IsSIntegral S₀ τ` satisfying
`∀ i : ℕ, h_K((f.comp (X + C τ)).coeff i) ≤ h_K(f.discr) + C * |discr K|^{m_n + ε} * (∏ v ∈ S, N(v))^{m_n - 1 + ε}`. -/
@[open_question, search_keys "monic polynomial discriminant" "effective discriminant equations" "Gyory" "von Kanel" "S-unit discriminant"]
def MonicSeparableSUnitDiscriminantTranslationBound : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
      let m_n : ℕ := n * (n - 1) * (n - 2)
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S₀ S : Finset (FinitePlace K)),
            S₀ ⊆ S →
            ∀ (f : K[X]),
              f.Monic →
              f.Separable →
              f.natDegree = n →
              (∀ i : ℕ, IsSIntegral S₀ (f.coeff i)) →
              IsSUnit S f.discr →
              ∃ τ : K,
                IsSIntegral S₀ τ ∧
                ∀ i : ℕ,
                  absoluteLogHeight ((f.comp (X + Polynomial.C τ)).coeff i) ≤
                    absoluteLogHeight f.discr +
                      C * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
                        (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                          (((m_n - 1 : ℕ) : ℝ) + ε)

/-- Proof of `MonicSeparableSUnitDiscriminantTranslationBound` from
`monic_separable_sunit_discriminant_translation_bound`. -/
theorem monicSeparableSUnitDiscriminantTranslationBound_proved :
    MonicSeparableSUnitDiscriminantTranslationBound := fun n hn3 d_max _ hε =>
  monic_separable_sunit_discriminant_translation_bound.{0} n hn3 d_max hε

/-- **Unconditional Class-Number-Free Polynomial Effective Hyperelliptic Shafarevich Theorem for
All Genera With a Rational Weierstrass Point** (improving von Känel 2014, Theorem (i), p. 511):
For every genus `g ≥ 1`, degree bound `d_max : ℕ`, and `ε > 0`
(`m_g = (2g + 1)(2g)(2g - 1)`), there exists `C > 0` (depending only on `g`, `d_max`, and `ε`,
independent of `h_K`, `h_S`, `R_K`, and `|S|`) such that for every number field `K : Type`
(`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`), every finite set of places
`S : Finset (FinitePlace K)`, and every odd-degree Weierstrass hyperelliptic curve
`W : OddHyperellipticCurve K g` satisfying `W.HasGoodReductionOutside S`, there exists an explicit
variable change `chg : OddHyperellipticChange K g` such that `chg • W` is depressed
(`(chg • W).IsDepressed`) and globally `𝓞 K`-integral (`(chg • W).IsGlobalIntegral`) with
`∀ i : ℕ, h_K(((chg • W).P).coeff i) ≤ C * |discr K|^{m_g + ε} * (∏ v ∈ S, N(v))^{m_g - 1 + ε}`. -/
@[open_question, search_keys "effective Shafarevich conjecture" "hyperelliptic curves" "von Kanel" "Lockhart discriminant" "all genera"]
def OddWeierstrassHyperellipticEffectiveShafarevich : Prop :=
  ∀ (g : ℕ), 1 ≤ g →
    ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
      let m_g : ℕ := (2 * g + 1) * (2 * g) * (2 * g - 1)
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (W : OddHyperellipticCurve K g),
            W.HasGoodReductionOutside S →
            ∃ chg : OddHyperellipticChange K g,
              (chg • W).IsDepressed ∧
              (chg • W).IsGlobalIntegral ∧
              ∀ i : ℕ,
                absoluteLogHeight (((chg • W).P).coeff i) ≤
                  C * |(NumberField.discr K : ℝ)| ^ ((m_g : ℝ) + ε) *
                    (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                      (((m_g - 1 : ℕ) : ℝ) + ε)

/-- Proof of `OddWeierstrassHyperellipticEffectiveShafarevich` from
`odd_weierstrass_hyperelliptic_effective_shafarevich`. -/
theorem oddWeierstrassHyperellipticEffectiveShafarevich_proved :
    OddWeierstrassHyperellipticEffectiveShafarevich := fun g hg d_max _ hε =>
  odd_weierstrass_hyperelliptic_effective_shafarevich.{0} g hg d_max hε

/-! ## Open next question -/

/-- **Evertse–Győry Linear-Logarithmic Height Conjecture for Monic Integral Polynomials of
Nonzero Discriminant** (Evertse–Győry, arXiv:2409.02627, 2024, Conjecture 4.7):
Asks whether for every degree `n ≥ 3` and field-degree bound `d_max : ℕ`, there exists `C > 0` such
that for every algebraic number field `K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`)
and every monic separable polynomial `f : K[X]` of degree `n` with `𝓞_K`-integral coefficients
(`∀ i, IsSIntegral ∅ (f.coeff i)`), there exists `q : 𝓞 K` such that
`∀ i : ℕ, absoluteLogHeight ((f.comp (X + C (q : K))).coeff i) ≤ C * (absoluteLogHeight f.discr + Real.log |(NumberField.discr K : ℝ)| + 1)`. -/
@[open_question, search_keys "Evertse Gyory Conjecture 4.7" "polynomials of given discriminant" "effective reduction theory" "linear abc"]
def LinearExponentMonicDiscriminantReductionConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (d_max : ℕ),
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (f : K[X]),
            f.Monic →
            f.Separable →
            f.natDegree = n →
            (∀ i : ℕ, IsSIntegral ∅ (f.coeff i)) →
            ∃ q : 𝓞 K,
              ∀ i : ℕ,
                absoluteLogHeight ((f.comp (X + Polynomial.C (q : K))).coeff i) ≤
                  C * (absoluteLogHeight f.discr +
                    Real.log |(NumberField.discr K : ℝ)| + 1)

end TruthMines.HyperellipticEffectiveShafarevich
