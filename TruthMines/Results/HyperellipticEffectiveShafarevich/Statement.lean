module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TruthMines.Results.HyperellipticEffectiveShafarevich.Statement.OddCurveModel

set_option autoImplicit false

/-!
# Statements: Effective Shafarevich Bounds for Odd-Degree Hyperelliptic Curves

Public claim statements for `TruthMines.Results.HyperellipticEffectiveShafarevich`.
-/

@[expose] public section

namespace TruthMines.Results.HyperellipticEffectiveShafarevich.Claim

open scoped NumberField Polynomial
open NumberField Polynomial
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.HyperellipticEffectiveShafarevich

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
def monicSeparableSUnitDiscriminantTranslationBound : Prop :=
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
def oddWeierstrassHyperellipticEffectiveShafarevich : Prop :=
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

end TruthMines.Results.HyperellipticEffectiveShafarevich.Claim
