import TruthMines.Frontier
import TruthMines.PicardAndSuperellipticEffectiveShafarevich.DiscriminantOnlyAndShafarevichSiegelBounds

/-!
# Named Questions and Frontier for Effective Picard & Superelliptic Shafarevich and Discriminant-Only Bounds

This module registers the three settled unconditional class-number-free polynomial and
sub-exponential Diophantine height theorems of
`TruthMines.PicardAndSuperellipticEffectiveShafarevich` together with the open linear-logarithmic
(Szpiro-type polynomial multiplicative height) Effective Shafarevich conjecture for coprime pointed
superelliptic and nonspecial Picard curves.

## Settled Questions

* `CoprimeSuperellipticEffectiveShafarevich`:
  Unconditional class-number-free polynomial Effective Shafarevich theorem and non-PID
  discriminant-radical defect bound over `𝓞_K` for all coprime pointed superelliptic curves
  `W : CoprimeSuperellipticCurve K m n` (`2 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`, `[K : ℚ] ≤ d_max`),
  simultaneously covering all odd-degree Weierstrass hyperelliptic curves (`m = 2, n = 2g + 1`) and
  all nonspecial Picard curves of genus `3` (`m = 3, n = 4`, universal exponents `24 + ε` and
  `23 + ε`, Bouw–Koutsianas–Sijsling–Wewers, *J. London Math. Soc.* (2) **102**, 2020, Theorem 1.18),
  resolving the global `𝓞_K`-integral curve-model gap beyond Jacobian Faltings height bounds in
  de Jong–Rémond (*Algebra Number Theory* **5**, 2011, 1133–1143) and von Känel (*J. Théor. Nombres
  Bordeaux* **26**, 2014, p. 513 & Proposition 6.1).
* `SuperellipticSIntegralPointsDiscriminantOnlyBound`:
  Trelina–Győry–Pintér coefficient-height-free sub-exponential height bound on `S`-integral points
  of `y^m = f(x)` (`2 ≤ m`, `3 ≤ r`, monic separable `S₀`-integral `f : K[X]`, `S₀ ⊆ S`),
  eliminating the naive coefficient height `∑_j h_K(f_j)` in favor of `C_0 * h_K(f.discr)` via an
  `S₀`-integral center `τ_f` while preserving decoupled sub-exponential dependence
  `exp(C_1 * subexpPsi (max (siegelLogConductor S) 16))` on `S` (modernizing Trelina 1978, Győry
  1984, Brindza 1984, and Bérczes–Evertse–Győry 2013).
* `ShafarevichUniformSuperellipticSiegelBound`:
  Moduli-uniform Shafarevich–Siegel height bound for `S`-integral points across all coprime pointed
  superelliptic and nonspecial Picard curves `W : CoprimeSuperellipticCurve K m n` having good
  reduction outside `S₀`: on the canonical depressed `𝓞_K`-integral model `W' = chg • W`, every
  `S`-integral point `(x', y')` satisfies
  `max(h_K(x'), h_K(y')) ≤ C_0 * |discr K|^{(3 n_{m, n} - 1)/2 + ε} * (∏_{v ∈ S₀} N(v))^{n_{m, n} - 1 + ε} * exp(C_1 * subexpPsi (max (siegelLogConductor S) 16))`
  with **zero** dependence on the individual curve `W`, its coefficients, `h_K`, or `R_K`.

## Open Next Question in the Vein

* `LinearLogarithmicCoprimeSuperellipticShafarevichConjecture`:
  Szpiro / Javanpeykar–von Känel linear-logarithmic (polynomial multiplicative height) Effective
  Shafarevich Conjecture (cf. Javanpeykar, *Duke Math. J.* **163**, 2014, Conjecture 1.4;
  Javanpeykar–von Känel, arXiv:1311.0043, §1), asking whether every coprime pointed superelliptic
  curve `W : CoprimeSuperellipticCurve K m n` (`[K : ℚ] ≤ d_max`) with good reduction outside `S` is
  `K`-isomorphic to a depressed globally `𝓞_K`-integral model `chg • W` whose logarithmic Weil
  heights satisfy `h_K(((chg • W).P).coeff i) ≤ C * (log |discr K| + ∑_{v ∈ S} log N(v) + 1)`.
-/

set_option autoImplicit false

namespace TruthMines.PicardAndSuperellipticEffectiveShafarevich

open scoped Classical BigOperators NumberField Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Settled questions -/

/-- **Unconditional Class-Number-Free Polynomial Effective Shafarevich & Non-PID Radical Defect
Theorem for Coprime Pointed Superelliptic and Nonspecial Picard Curves**
(resolving the global `𝓞_K`-integral curve-model bound beyond Jacobian Faltings height bounds in
de Jong–Rémond 2011 and von Känel 2014, p. 513 & Proposition 6.1):
For every coprime pair `(m, n)` (`2 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`), field-degree bound
`d_max : ℕ`, and `ε > 0` (`m_n = n(n - 1)(n - 2)`), there exists `C > 0` (independent of `K`,
`h_K`, `h_S`, `R_K`, `S`, and `|S|`) such that every `W : CoprimeSuperellipticCurve K m n`
(`[K : ℚ] ≤ d_max`) with good reduction outside `S` admits `chg : CoprimeSuperellipticChange K m n`
with `W' = chg • W` depressed and globally `𝓞_K`-integral satisfying both
`∏_{v ∈ supp(W'.P.discr)} N(v) ≤ (3 m n)^{[K : ℚ]} √|discr K| (∏_{v ∈ S} N(v))` and
`∀ i : ℕ, h_K(W'.P.coeff i) ≤ C * |discr K|^{m_n + ε} * (∏_{v ∈ S} N(v))^{m_n - 1 + ε}`. -/
@[open_question, search_keys "effective Shafarevich conjecture" "Picard curves" "superelliptic curves" "de Jong Remond" "Bouw Wewers" "von Kanel"]
def CoprimeSuperellipticEffectiveShafarevich : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 3 ≤ n → Nat.Coprime m n →
    ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
      let m_n : ℕ := n * (n - 1) * (n - 2)
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (W : CoprimeSuperellipticCurve K m n),
            W.HasGoodReductionOutside S →
            ∃ chg : CoprimeSuperellipticChange K m n,
              (chg • W).IsDepressed ∧
              (chg • W).IsGlobalIntegral ∧
              (∀ hΔ' : (chg • W).P.discr ≠ 0,
                (∏ v ∈ sUnitSupport (chg • W).P.discr hΔ',
                    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
                  ((3 * m * n : ℕ) : ℝ) ^ (Module.finrank ℚ K) *
                    Real.sqrt |(NumberField.discr K : ℝ)| *
                    (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) ∧
              ∀ i : ℕ,
                absoluteLogHeight ((chg • W).P.coeff i) ≤
                  C * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
                    (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                      (((m_n - 1 : ℕ) : ℝ) + ε)

/-- Proof of `CoprimeSuperellipticEffectiveShafarevich` from
`coprime_superelliptic_effective_shafarevich`. -/
theorem coprimeSuperellipticEffectiveShafarevich_proved :
    CoprimeSuperellipticEffectiveShafarevich := by
  intro m n hm hn hcop d_max ε hε
  obtain ⟨C, hC, hthm⟩ :=
    coprime_superelliptic_effective_shafarevich.{0} m n hm hn hcop d_max hε
  exact ⟨C, hC, fun K _ _ hdeg => hthm (K := K) hdeg⟩

/-- **Trelina–Győry–Pintér Coefficient-Height-Free Superelliptic & Hyperelliptic `S`-Integral Point
Bound** (modernizing Trelina 1978, Győry 1984, Brindza 1984, and Bérczes–Evertse–Győry 2013):
For every `m ≥ 2`, `r ≥ 3`, `d_max : ℕ`, and `ε > 0` (`n_{m, r} = superellipticExponent m r`),
there exist `C_0 > 0` and `C_1 > 0` such that for every number field `K : Type` (`[K : ℚ] ≤ d_max`),
every `S₀ : Finset (FinitePlace K)`, and every monic separable `S₀`-integral polynomial `f : K[X]`
of degree `r`, there exists `τ_f : K` (`IsSIntegral S₀ τ_f`) such that for every `S` (`S₀ ⊆ S`) and
every `S`-integral point `(x, y)` on `y^m = f(x)`,
`max(h_K(x - τ_f), h_K(y)) ≤ C_0 * h_K(f.discr) + C_0 * |discr K|^{n_{m, r} + ε} * (monicDiscrRadicalNorm S₀ f)^{n_{m, r} - 1 + ε} * exp(C_1 * subexpPsi (max (siegelLogConductor S) 16))`
with zero dependence on `∑_j h_K(f_j)`. -/
@[open_question, search_keys "superelliptic equation" "Trelina" "Gyory" "discriminant-only bound" "Siegel theorem"]
def SuperellipticSIntegralPointsDiscriminantOnlyBound : Prop :=
  ∀ (d_max m r : ℕ), 2 ≤ m → 3 ≤ r →
    ∀ (ε : ℝ), 0 < ε →
      let n_mr : ℕ := superellipticExponent m r
      ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S₀ : Finset (FinitePlace K)) (f : K[X]),
            f.Monic →
            f.Separable →
            f.natDegree = r →
            (∀ i : ℕ, IsSIntegral S₀ (f.coeff i)) →
            ∃ τ_f : K,
              IsSIntegral S₀ τ_f ∧
              (∀ i : ℕ,
                absoluteLogHeight ((f.comp (X + Polynomial.C τ_f)).coeff i) ≤
                  absoluteLogHeight f.discr +
                    C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
                      (monicDiscrRadicalNorm S₀ f) ^ (((n_mr - 1 : ℕ) : ℝ) + ε)) ∧
              ∀ (S : Finset (FinitePlace K)),
                S₀ ⊆ S →
                ∀ (x y : K),
                  IsSIntegral S x →
                  y ^ m = f.eval x →
                  max (absoluteLogHeight (x - τ_f)) (absoluteLogHeight y) ≤
                    C_0 * absoluteLogHeight f.discr +
                      C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
                        (monicDiscrRadicalNorm S₀ f) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) *
                        Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))

/-- Proof of `SuperellipticSIntegralPointsDiscriminantOnlyBound` from
`superelliptic_sIntegral_points_discriminant_only_bound`. -/
theorem superellipticSIntegralPointsDiscriminantOnlyBound_proved :
    SuperellipticSIntegralPointsDiscriminantOnlyBound := fun d_max m r hm2 hr3 _ hε =>
  superelliptic_sIntegral_points_discriminant_only_bound.{0} d_max m r hm2 hr3 hε

/-- **Moduli-Uniform Shafarevich–Siegel Height Bound Across Good-Reduction Families of Coprime
Superelliptic and Nonspecial Picard Curves**:
For every coprime pair `(m, n)` (`2 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`), `d_max : ℕ`, and `ε > 0`
(`n_{m, n} = superellipticExponent m n`), there exist `C_0 > 0` and `C_1 > 0` (independent of `K`,
`h_K`, `R_K`, `S₀`, `S`, and the curve `W`) such that every `W : CoprimeSuperellipticCurve K m n`
(`[K : ℚ] ≤ d_max`) with good reduction outside `S₀` admits a depressed `𝓞_K`-integral model
`W' = chg • W` on which every `S`-integral point `(x', y')` satisfies
`max(h_K(x'), h_K(y')) ≤ C_0 * |discr K|^{(3 n_{m, n} - 1)/2 + ε} * (∏_{v ∈ S₀} N(v))^{n_{m, n} - 1 + ε} * exp(C_1 * subexpPsi (max (siegelLogConductor S) 16))`. -/
@[open_question, search_keys "Shafarevich Siegel bound" "moduli uniform" "integral points" "Picard curves" "superelliptic curves"]
def ShafarevichUniformSuperellipticSiegelBound : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 3 ≤ n → Nat.Coprime m n →
    ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
      let n_mn : ℕ := superellipticExponent m n
      ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S₀ : Finset (FinitePlace K)) (W : CoprimeSuperellipticCurve K m n),
            W.HasGoodReductionOutside S₀ →
            ∃ chg : CoprimeSuperellipticChange K m n,
              (chg • W).IsDepressed ∧
              (chg • W).IsGlobalIntegral ∧
              ∀ (S : Finset (FinitePlace K)) (x' y' : K),
                IsSIntegral S x' →
                (chg • W).evalLHS x' y' = (chg • W).P.eval x' →
                max (absoluteLogHeight x') (absoluteLogHeight y') ≤
                  C_0 * |(NumberField.discr K : ℝ)| ^ (((3 * (n_mn : ℝ) - 1) / 2) + ε) *
                    (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                      (((n_mn - 1 : ℕ) : ℝ) + ε) *
                    Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))

/-- Proof of `ShafarevichUniformSuperellipticSiegelBound` from
`shafarevich_uniform_superelliptic_siegel_bound`. -/
theorem shafarevichUniformSuperellipticSiegelBound_proved :
    ShafarevichUniformSuperellipticSiegelBound := fun m n hm hn hcop d_max _ hε =>
  shafarevich_uniform_superelliptic_siegel_bound.{0} m n hm hn hcop d_max hε

/-! ## Open next question -/

/-- **Szpiro / Javanpeykar–von Känel Linear-Logarithmic Effective Shafarevich Conjecture for
Coprime Pointed Superelliptic and Nonspecial Picard Curves**
(cf. Javanpeykar, *Duke Math. J.* **163**, 2014, Conjecture 1.4; Javanpeykar–von Känel,
arXiv:1311.0043, §1):
Asks whether for every coprime pair `(m, n)` (`2 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`) and field-degree
bound `d_max : ℕ`, there exists `C > 0` such that every `W : CoprimeSuperellipticCurve K m n`
(`[K : ℚ] ≤ d_max`) having good reduction outside `S` is `K`-isomorphic to a depressed globally
`𝓞_K`-integral model `chg • W` whose logarithmic Weil heights are linear in
`log |discr K| + ∑_{v ∈ S} log N(v) + 1` (multiplicative Weil height polynomial in
`|discr K| · ∏_{v ∈ S} N(v)`). -/
@[open_question, search_keys "polynomial height Shafarevich conjecture" "Javanpeykar" "von Kanel" "Szpiro conjecture" "Picard curves"]
def LinearLogarithmicCoprimeSuperellipticShafarevichConjecture : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 3 ≤ n → Nat.Coprime m n →
    ∀ (d_max : ℕ),
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (W : CoprimeSuperellipticCurve K m n),
            W.HasGoodReductionOutside S →
            ∃ chg : CoprimeSuperellipticChange K m n,
              (chg • W).IsDepressed ∧
              (chg • W).IsGlobalIntegral ∧
              ∀ i : ℕ,
                absoluteLogHeight ((chg • W).P.coeff i) ≤
                  C * (Real.log |(NumberField.discr K : ℝ)| +
                    (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) + 1)

end TruthMines.PicardAndSuperellipticEffectiveShafarevich
