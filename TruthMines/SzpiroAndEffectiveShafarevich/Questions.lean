import TruthMines.Frontier
import TruthMines.SzpiroAndEffectiveShafarevich.PolynomialSzpiroAndEffectiveShafarevich

/-!
# Named Questions and Frontier for Class-Number-Free Polynomial Szpiro and Effective Shafarevich Bounds

This module registers the settled unconditional polynomial Szpiro and Effective Shafarevich theorem
of `TruthMines.SzpiroAndEffectiveShafarevich` together with the open uniform linear Szpiro–Frey
conjecture over bounded-degree algebraic number fields.

## Settled Question

* `GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich`:
  Unconditional, modularity-free, class-number-free polynomial Szpiro and Effective Shafarevich
  bound `C(d_max, ε) * |discr K|^{6 + ε} * (∏_{v ∈ S} N(v))^{5 + ε}` for general elliptic curves
  over bounded-degree number fields `[K : ℚ] ≤ d_max` with good reduction outside `S`, improving
  Fuchs–von Känel–Wüstholz (*Acta Arithmetica* 148, 2011) and von Känel (*J. Théor. Nombres
  Bordeaux* 26, 2014, Theorem (i)) by removing the `(ν σ)^{5 ν σ}` factor in
  `σ = |S| + log₂ h_S + 1` and all class-number/regulator dependence while lowering the exponents on
  `N_S = ∏_{v ∈ S} N(v)` (`18 d² → 5 + ε`) and `|discr K|` (`9 d² (λ_S + 1) → 6 + ε`).

## Open Next Question in the Vein

* `UniformNumberFieldLinearSzpiroConjecture`:
  The uniform linear Szpiro / Frey height conjecture across bounded-degree number fields
  `[K : ℚ] ≤ d_max` (Szpiro 1987; Hindry–Silverman 1988).
-/

set_option autoImplicit false

namespace TruthMines.SzpiroAndEffectiveShafarevich

open scoped Classical BigOperators NumberField
open NumberField
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Settled question -/

/-- **Unconditional Class-Number-Free Polynomial Szpiro & Effective Shafarevich Theorem for
General Elliptic Curves Over Bounded-Degree Number Fields**:
For every `d_max : ℕ` and `ε > 0`, there exists `C > 0` (depending only on `d_max` and `ε`,
independent of class number `h_K`, regulator `R_K`, and `|S|`) such that for every number field
`K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`), every elliptic curve
`W : WeierstrassCurve K` (`[W.IsElliptic]`), and every finite set `S : Finset (FinitePlace K)` with
`ellipticBadPlaces W ⊆ S`, there exists an explicit isomorphic `𝓞 K`-integral short Weierstrass
model `W' = chg • W` (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`) satisfying
`max (max (h_K(W.j)) (ellipticLogMinDiscr W)) (max (h_K(W'.a₄)) (h_K(W'.a₆))) ≤ C * |discr K|^{6 + ε} * (∏ v ∈ S, N(v))^{5 + ε}`. -/
@[open_question, search_keys "effective Shafarevich theorem" "elliptic curves" "polynomial Szpiro bound" "von Kanel" "class number free"]
def GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (W : WeierstrassCurve K) [W.IsElliptic]
          (S : Finset (FinitePlace K)),
          ellipticBadPlaces W ⊆ S →
          ∃ (chg : WeierstrassCurve.VariableChange K) (W' : WeierstrassCurve K),
            chg • W = W' ∧
            W'.IsShortNF ∧
            W'.IsIntegral (𝓞 K) ∧
            max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
              (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
                C * |(NumberField.discr K : ℝ)| ^ (6 + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (5 + ε)

/-- Proof of `GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich` from
`general_elliptic_polynomial_szpiro_and_effective_shafarevich`. -/
theorem generalEllipticPolynomialSzpiroAndEffectiveShafarevich_proved :
    GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich := fun d_max _ hε =>
  general_elliptic_polynomial_szpiro_and_effective_shafarevich.{0} d_max hε

/-! ## Open next question -/

/-- **Uniform Linear Szpiro & Frey Height Conjecture Over Bounded-Degree Number Fields**:
Asks whether for every degree bound `d_max : ℕ` and every `ε > 0`, there exists `C > 0` such that
for every algebraic number field `K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`) and
every elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`),
`max (absoluteLogHeight W.j) (ellipticLogMinDiscr W) ≤ (6 + ε) * (ellipticLogRadConductor W + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) + C`
(Szpiro 1987; Hindry–Silverman 1988). -/
@[open_question, search_keys "Szpiro conjecture" "uniform Szpiro conjecture" "Hindry Silverman" "Frey height conjecture" "number field"]
def UniformNumberFieldLinearSzpiroConjecture : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (W : WeierstrassCurve K) [W.IsElliptic],
          max (absoluteLogHeight W.j) (ellipticLogMinDiscr W) ≤
            (6 + ε) *
              (ellipticLogRadConductor W +
                Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) + C

end TruthMines.SzpiroAndEffectiveShafarevich
