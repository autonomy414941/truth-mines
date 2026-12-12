import TruthMines.Frontier
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.HyperellipticAndSuperellipticSiegelSubexponential

/-!
# Named Questions and Frontier for Field-Uniform Sub-Exponential `abc` and Hyperbolic Siegel Bounds

This module registers the settled Diophantine theorems and remaining open frontier questions of
`TruthMines.UniformAbcAndHyperbolicSiegelSubexponential`: field-uniform sub-exponential `abc` bounds
across bounded-degree algebraic number fields (`[K : ℚ] ≤ d_max`), multipunctured `ℙ¹` Siegel
bounds, Thue–Mahler equations, monic polynomials of prescribed discriminant, and general Weierstrass
hyperelliptic and superelliptic `S`-integral curves.

## Settled Questions

* `FieldUniformNumberFieldAbcDiscriminantPolynomial`:
  Field-uniform, class-number-free and regulator-free sub-exponential `abc` bound across all
  number fields `[K : ℚ] ≤ d_max` with polynomial discriminant dependence
  `|discr K|^{C / [K : ℚ]}`.
* `MultipuncturedProjectiveLineSiegelSubexponential`:
  Unconditional sub-exponential Siegel height bound in `siegelLogConductor S` on `ℙ¹ \ D` for
  every separable divisor polynomial `D ∈ K[X]` (`3 ≤ D.natDegree`).
* `ThueMahlerSubexponentialHeightBound`:
  Unconditional height bound for general Thue–Mahler equations `F_hom(X, Y) = δ ≠ 0`
  (`3 ≤ F.natDegree`, `F` separable) over arbitrary number fields `K`, lowering the dependence on
  `siegelLogConductor S` from exponential in Győry–Le Fourn (*Acta Arithmetica* 214, 2024,
  Theorem D) to sub-exponential `exp(C₁ * subexpPsi (max (siegelLogConductor S + 2 * h_K(δ)) 16))`.
* `MonicPolynomialDiscriminantSubexponentialBound`:
  Field-uniform sub-exponential root-difference and trace-centered height bounds for monic
  separable `S`-integral polynomials of nonzero discriminant (`3 ≤ P.natDegree`), exponentially
  improving Győry–Le Fourn (*Acta Arithmetica* 214, 2024, Theorem 3.1).
* `WeierstrassHyperellipticSiegelSubexponential`:
  Unconditional sub-exponential Siegel height bound for general Weierstrass hyperelliptic curves
  `y^2 + P(x) y = Q(x)` (`P^2 + 4 Q` separable of degree `≥ 3`, all genera `g ≥ 1`) over any
  number field `K`.
* `SuperellipticSiegelSubexponential`:
  Unconditional sub-exponential Siegel height bound for all superelliptic curves `y^N = f(x)`
  (`N ≥ 3`, `f ∈ K[X]` separable of degree `≥ 2`) over any number field `K`.

## Open Next Questions in the Vein

* `FieldUniformLinearAbcConjecture`:
  The uniform number-field `abc` conjecture across `[K : ℚ] ≤ d_max` with linear dependence on
  both `logarithmicRadical x` and `(1 / [K : ℚ]) * log |discr K|` (cf. Vojta 1987; Masser 1988;
  Cheng `arXiv:2610.27231v1`, Oct 2026).
* `FieldUniformAbcPureLogDenominatorQuestion`:
  Removing the `log log W` factor in the field-uniform exponent across all `[K : ℚ] ≤ d_max`.
* `SublinearLogDiscriminantUniformAbcQuestion`:
  Intermediate tightening of `FieldUniformNumberFieldAbcDiscriminantPolynomial` asking whether the
  linear `log |discr K|` coefficient in `Real.posLog (absoluteLogHeight x)` can be made arbitrarily
  small (`ε * log |discr K| + C * subexpPsi W`, i.e., `|discr K|^ε` multiplicatively). Note that for
  ramified covers with `log |discr M_p| ≤ c * H` and affine height recovery `H ≤ A * h(u) + B`, even
  an affirmative answer to `SublinearLogDiscriminantUniformAbcQuestion` only gives
  `H ≤ A * exp(ε * c * H + O_ε(1)) + B`, which does not bound `H`; contracting `H` in the ramified
  setting instead requires additive linear control of `absoluteLogHeight x` itself in
  `log |discr K| / [K : ℚ]` (as in `FieldUniformLinearAbcConjecture`).
-/

set_option autoImplicit false

namespace TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

open scoped Classical Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Settled questions -/

/-- **Field-Uniform, Discriminant-Polynomial Sub-Exponential `abc` Theorem**:
For every degree bound `d_max : ℕ`, there exists an explicit constant `C > 0` depending **only on
`d_max`** (with zero dependence on class number `h_K` or regulator `R_K`) such that for every
algebraic number field `K : Type` (`[Field K] [NumberField K]`) with `[K : ℚ] ≤ d_max` and every
`x ∈ K \ {0, 1}`, setting `W = max (logarithmicRadical x) 16`,
`absoluteLogHeight x ≤ |discr K| ^ (C / [K : ℚ]) * exp (C * (W * log (log W) / log W))`. -/
@[open_question, search_keys "uniform abc conjecture" "number field" "discriminant polynomial" "subexponential" "class number free" "regulator free"]
def FieldUniformNumberFieldAbcDiscriminantPolynomial : Prop :=
  ∀ d_max : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          let W := max (logarithmicRadical x) 16
          absoluteLogHeight x ≤
            |(NumberField.discr K : ℝ)| ^ (C / (Module.finrank ℚ K : ℝ)) *
              Real.exp (C * (W * Real.log (Real.log W) / Real.log W))

/-- Proof of `FieldUniformNumberFieldAbcDiscriminantPolynomial` from
`uniform_number_field_abc_discriminant_polynomial`. -/
theorem fieldUniformNumberFieldAbcDiscriminantPolynomial_proved :
    FieldUniformNumberFieldAbcDiscriminantPolynomial := fun d_max =>
  ⟨uniformAbcConst d_max, uniformAbcConst_pos d_max, fun _ _ _ hdeg _ hx0 hx1 =>
    uniform_number_field_abc_discriminant_polynomial d_max hdeg hx0 hx1⟩

/-- **Unconditional Sub-Exponential Siegel Theorem on `ℙ¹ \ D` (`3 ≤ D.natDegree`)**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and every separable
polynomial `D : K[X]` with `3 ≤ D.natDegree`, there exist `C₀, C₁ > 0` (independent of `S` and `x`)
such that every `S`-integral `x ∈ K` with `IsSUnit S (D.eval x)` satisfies
`absoluteLogHeight x ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
@[open_question, search_keys "Siegel theorem" "multipunctured projective line" "S-integral points" "subexponential" "number field"]
def MultipuncturedProjectiveLineSiegelSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (D : K[X]),
    D.Separable → 3 ≤ D.natDegree →
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x : K),
        IsSIntegral S x →
        IsSUnit S (D.eval x) →
        absoluteLogHeight x ≤
          C₀ * Real.exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))

/-- Proof of `MultipuncturedProjectiveLineSiegelSubexponential` from
`multipunctured_p1_siegel_subexponential`. -/
theorem multipuncturedProjectiveLineSiegelSubexponential_proved :
    MultipuncturedProjectiveLineSiegelSubexponential :=
  fun _ _ _ D hsep hdeg => multipunctured_p1_siegel_subexponential D hsep hdeg

/-- **Unconditional Sub-Exponential Height Bound for General Thue–Mahler Equations**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and every separable
polynomial `F : K[X]` with `3 ≤ F.natDegree`, there exist `C₀, C₁ > 0` (independent of `S`, `δ`,
`X`, and `Y`) such that every `S`-integral solution `(X, Y) ∈ K × K` to `homogenizeEval F X Y = δ`
(`δ ≠ 0`) satisfies
`max (absoluteLogHeight X) (absoluteLogHeight Y) ≤ C₀ * (1 + absoluteLogHeight δ) * exp (C₁ * subexpPsi (max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16))`. -/
@[open_question, search_keys "Thue Mahler equation" "Gyory Le Fourn 2024" "subexponential" "S-integral" "number field"]
def ThueMahlerSubexponentialHeightBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : K[X]),
    F.Separable → 3 ≤ F.natDegree →
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 → ∀ (X Y : K),
        IsSIntegral S X →
        IsSIntegral S Y →
        homogenizeEval F X Y = δ →
        max (absoluteLogHeight X) (absoluteLogHeight Y) ≤
          C₀ * (1 + absoluteLogHeight δ) *
            Real.exp (C₁ * subexpPsi (max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16))

/-- Proof of `ThueMahlerSubexponentialHeightBound` from `thue_mahler_subexponential_bound`. -/
theorem thueMahlerSubexponentialHeightBound_proved :
    ThueMahlerSubexponentialHeightBound :=
  fun _ _ _ F hsep hdeg => thue_mahler_subexponential_bound F hsep hdeg

/-- **Field-Uniform Sub-Exponential Height Bound for Monic Polynomials of Prescribed Discriminant**:
Across all number fields `K` and splitting extensions `L` with `[L : ℚ] ≤ d_max`, every monic
separable `S`-integral polynomial `P : K[X]` (`3 ≤ P.natDegree`, `P.discr ≠ 0`) splitting over `L`
has all root differences and trace-centered shifted roots bounded sub-exponentially in
`siegelLogConductor S + 2 * absoluteLogHeight P.discr` and polynomially in `|discr L|`. -/
@[open_question, search_keys "monic polynomial discriminant" "Gyory Le Fourn 2024" "root differences" "subexponential" "number field"]
def MonicPolynomialDiscriminantSubexponentialBound : Prop :=
  ∀ d_max : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
        Module.finrank ℚ L ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (P : K[X]),
          P.Monic → P.Separable → 3 ≤ P.natDegree →
          (∀ i : ℕ, IsSIntegral S (P.coeff i)) →
          P.discr ≠ 0 →
          (P.map (algebraMap K L)).Splits →
          let R := (P.map (algebraMap K L)).roots.toFinset
          let W_L := max ((Module.finrank ℚ K : ℝ) *
            (siegelLogConductor S + 2 * absoluteLogHeight P.discr)) 16
          let B_diff :=
            2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr +
              2 * |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
                Real.exp (C * subexpPsi W_L)
          (∀ α ∈ R, ∀ β ∈ R, absoluteLogHeight (α - β) ≤ B_diff) ∧
          (∀ α ∈ R,
            absoluteLogHeight (α - (1 / (P.natDegree : L)) * (∑ β ∈ R, β)) ≤
              2 * Real.log (P.natDegree : ℝ) + (P.natDegree : ℝ) * B_diff)

/-- Proof of `MonicPolynomialDiscriminantSubexponentialBound` from
`monic_polynomial_discriminant_field_uniform_in_splitting_field`. -/
theorem monicPolynomialDiscriminantSubexponentialBound_proved :
    MonicPolynomialDiscriminantSubexponentialBound := fun d_max =>
  ⟨uniformAbcConst d_max, uniformAbcConst_pos d_max,
    fun _ _ _ _ _ _ _ hdeg S _ hmon hsep hdeg3 hcoeff hdiscr hsp =>
      monic_polynomial_discriminant_field_uniform_in_splitting_field d_max hdeg S hmon hsep hdeg3
        hcoeff hdiscr hsp⟩

/-- **Unconditional Sub-Exponential Siegel Theorem on General Weierstrass Hyperelliptic Curves**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and all polynomials
`P, Q : K[X]` such that `P ^ 2 + C 4 * Q` is separable of degree `≥ 3` (all genera `g ≥ 1`, both
odd and even Weierstrass degree), there exist `C₀, C₁ > 0` (independent of `S`, `x`, and `y`) such
that every `S`-integral solution `(x, y)` to `y ^ 2 + P.eval x * y = Q.eval x` satisfies
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
@[open_question, search_keys "hyperelliptic curve" "Siegel theorem" "S-integral points" "Weierstrass equation" "subexponential" "Baker 1969"]
def WeierstrassHyperellipticSiegelSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P Q : K[X]),
    (P ^ 2 + C (4 : K) * Q).Separable →
    3 ≤ (P ^ 2 + C (4 : K) * Q).natDegree →
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        y ^ 2 + P.eval x * y = Q.eval x →
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))

/-- Proof of `WeierstrassHyperellipticSiegelSubexponential` from
`weierstrass_hyperelliptic_siegel_subexponential`. -/
theorem weierstrassHyperellipticSiegelSubexponential_proved :
    WeierstrassHyperellipticSiegelSubexponential :=
  fun _ _ _ P Q hsep hdeg => weierstrass_hyperelliptic_siegel_subexponential P Q hsep hdeg

/-- **Unconditional Sub-Exponential Siegel Theorem on Superelliptic Curves (`y^N = f(x)`, `N ≥ 3`)**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`), every `N ≥ 3`, and every
separable polynomial `f : K[X]` with `2 ≤ f.natDegree`, there exist `C₀, C₁ > 0` (independent of
`S`, `x`, and `y`) such that every solution `(x, y)` with `IsSIntegral S x` and `y ^ N = f.eval x`
satisfies
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
@[open_question, search_keys "superelliptic curve" "Siegel theorem" "Baker Coates 1970" "Berczes Bugeaud Gyory Sha 2024" "subexponential"]
def SuperellipticSiegelSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ),
    3 ≤ N →
    ∀ f : K[X], f.Separable → 2 ≤ f.natDegree →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          y ^ N = f.eval x →
          max (absoluteLogHeight x) (absoluteLogHeight y) ≤
            C₀ * Real.exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))

/-- Proof of `SuperellipticSiegelSubexponential` from `superelliptic_siegel_subexponential`. -/
theorem superellipticSiegelSubexponential_proved :
    SuperellipticSiegelSubexponential :=
  fun _ _ _ _ hN3 f hsep hdeg2 => superelliptic_siegel_subexponential hN3 f hsep hdeg2

/-! ## Open next questions in the vein -/

/-- **Field-Uniform Linear `abc` Conjecture over Bounded-Degree Number Fields (Vojta–Masser)**:
For every degree bound `d_max : ℕ` and every `ε > 0`, does there exist `C > 0` depending only on
`(d_max, ε)` such that for every algebraic number field `K : Type` (`[Field K] [NumberField K]`)
with `[K : ℚ] ≤ d_max` and every `x ∈ K \ {0, 1}`,
`absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) + C`? -/
@[open_question, search_keys "uniform abc conjecture" "number field" "Vojta conjecture" "log discriminant" "EffectiveMordell"]
def FieldUniformLinearAbcConjecture : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤
            (1 + ε) * (logarithmicRadical x +
              Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) + C

/-- **Field-Uniform Pure `W / log W` Sub-Exponential `abc` Question**:
Across all algebraic number fields `K : Type` (`[Field K] [NumberField K]`) with `[K : ℚ] ≤ d_max`,
can the `Real.log (Real.log W)` factor in `FieldUniformNumberFieldAbcDiscriminantPolynomial` be
removed to yield `absoluteLogHeight x ≤ |discr K| ^ (C / [K : ℚ]) * exp (C * (W / Real.log W))`? -/
@[open_question, search_keys "uniform abc inequality" "W / log W" "Shimura curve" "Pasten 2026" "number field"]
def FieldUniformAbcPureLogDenominatorQuestion : Prop :=
  ∀ d_max : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          let W := max (logarithmicRadical x) 16
          absoluteLogHeight x ≤
            |(NumberField.discr K : ℝ)| ^ (C / (Module.finrank ℚ K : ℝ)) *
              Real.exp (C * (W / Real.log W))

/-- **Arbitrarily Small Discriminant-Exponent Field-Uniform `abc` Question**:
Asks whether the polynomial discriminant exponent `C / [K : ℚ]` in
`FieldUniformNumberFieldAbcDiscriminantPolynomial` can be lowered to any `ε > 0`, i.e.,
`Real.posLog (absoluteLogHeight x) ≤ ε * Real.log |(NumberField.discr K : ℝ)| + C * subexpPsi W`
across `[K : ℚ] ≤ d_max`.

Note the distinction from `parshin_cover_height_reduction_from_uniform_abc` (which assumes a
*uniform* discriminant upper bound `|discr M_p| ≤ D_max`): when covers instead ramify with
`log |discr M_p| ≤ c * H` under affine height recovery `H ≤ A * h(u_p) + B`, even this `|discr|^ε`
strengthening yields only `H ≤ A * exp(ε * c * H + O_ε(1)) + B` and therefore does **not** by itself
imply an upper bound on `H` (which requires additive linear dependence of `absoluteLogHeight` itself
on `log |discr K| / [K : ℚ]`, as in `FieldUniformLinearAbcConjecture`). -/
@[open_question, search_keys "Effective Mordell" "Effective Faltings" "Parshin cover" "sublinear log discriminant" "Vojta conjecture"]
def SublinearLogDiscriminantUniformAbcQuestion : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          let W := max (logarithmicRadical x) 16
          Real.posLog (absoluteLogHeight x) ≤
            ε * Real.log |(NumberField.discr K : ℝ)| + C * subexpPsi W

end TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
