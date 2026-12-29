module

public import TruthMines.Core.NumberTheory.Arith.Place.IdealExponents
public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.Local
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Sub-`N^{5/6}` nonlinear additive twists, sub-linear Hardy first moments, and critical-line zeros for spherical Hecke Größencharaktere of totally real cubic fields

Unconditional power-saving bounds beyond the `N^{5/6}` degree-`3` Hardy barrier for nonlinear
additive twists at exponent `β = 2 / 3`, sub-linear first-moment bounds for the degree-`3` Hardy
`Z`-function, and odd-order zero theorems on the critical line `Re(s) = 1 / 2` across **every**
totally real cubic number field `K` (`[IsTotallyReal K]`, `Module.finrank ℚ K = 3`, unit rank `2`)
and **every** normalized spherical Hecke Größencharakter
`ψ : TruthMines.Core.NumberTheory.Arith.SphericalGrossenchar K` (`∑_{w ∣ ∞} κ_w = 0`), acting
directly on the canonical meromorphic normal-form Hecke `L`-function `ψ.L : ℂ → ℂ` from `Core`
(partial progress toward critical-line zero localization for transcendental `GL₁(K)` Hecke–Maass
Größencharaktere and their cuspidal `GL₃(𝔸_ℚ)` automorphic inductions `Π = Ind_K^ℚ ψ`):

1. **`Claim.cubicHeckeNonlinearTwist` (`N^{81/98 + ε}`, `81 / 98 < 5 / 6`)**:
   For every totally real cubic number field `K`, every `ψ : SphericalGrossenchar K`, every nonzero
   frequency `α ≠ 0`, and every `ε > 0`, the sharp-cutoff nonlinear additive twist of the
   ideal-norm Dirichlet coefficients `a_ψ(n) = ∑_{N𝔞 = n} ψ(𝔞)` satisfies
   `‖∑_{1 ≤ n ≤ N} a_ψ(n) exp(2π i α n^{2/3})‖ ≤ C · N^{81/98 + ε}`
   (power saving `η = 17 / 98 = 1 / 6 + 1 / 147` past `N^{5/6}`).
   Because `ψ : SphericalGrossenchar K` satisfies `∑_{w ∣ ∞} κ_w = 0`, any character `ψ` factoring
   through `N_{K/ℚ}` must have `κ_w = 0` for all `w ∣ ∞` and hence finite order; consequently, for
   every **infinite-order** `ψ : SphericalGrossenchar K` (which form an infinite rank-`2` lattice
   family on every totally real cubic field `K`), `Π = Ind_K^ℚ ψ` is a cuspidal automorphic
   representation of `GL₃(𝔸_ℚ)` with `λ_Π(n) = a_ψ(n)`. Compare I. Kaneko and W. H. Leung,
   `arXiv:2311.13788v1` (Nov 2023), Corollary 1.2 (`N^{17/18 + ε}`), S. Kumar, K. Mallesham, and
   S. K. Singh, *Monatsh. Math.* 199 (2022), 315–361 (`N^{27/28 + ε}`), X. Ren and Y. Ye,
   *Trans. Amer. Math. Soc.* 367 (2015), 2137–2157 (`N log N`), and the linear/`t`-aspect bounds of
   D. R. Heath-Brown, *Acta Arith.* 49 (1988), 323–339, and P. Söhne,
   *J. Number Theory* 66 (1997), 224–250.
2. **`Claim.cubicHeckeHardyFirstMomentAndInfinitude` (`∫₀^T Z_ψ(t) dt ≪ T^{97/98 + ε}` and
   infinitely many odd-order zeros on `Re(s) = 1 / 2`)**:
   For every totally real cubic number field `K` and every `ψ : SphericalGrossenchar K`, `ψ.L` has
   infinitely many zeros of odd analytic multiplicity on the critical line `Re(s) = 1 / 2`; and
   whenever `ψ ≠ 1` (so `ψ.L` is entire on `ℂ` by `SphericalGrossenchar.differentiable_L_of_ne_one`),
   its canonical real-valued Hardy function `Z_ψ` satisfies
   `|∫₀^T Z_ψ(t) dt| ≤ C · T^{97/98 + ε} = o(T)`.
   Compare I. Kaneko and W. H. Leung, `arXiv:2311.13788v1`, Theorem 3.2 and Corollary 3.3
   (`∫₀^T Z(t, π) dt ≪ T^{7/6 + ε}`), K. Rajkumar, Ph.D. thesis (HBNI / IMSc, 2012), A. R. Booker,
   `arXiv:1308.3067`, Corollary 1.8 (infinitely many odd-order zeros in the critical *strip* for
   cuspidal `GL₃`), and the character-averaged `PGL₃` family results of J. B. Conrey, C. H. Kwan,
   Y. Lin, and C. L. Turnage-Butterbaugh, `arXiv:2607.00282`.
3. **`Claim.cubicHeckeShortIntervalZeros` (`H = T^{48/49 + ε}` and `N₀^{odd}(T, ψ) ≫ T^{1/49 - ε}`)**:
   For every totally real cubic number field `K`, every `ψ : SphericalGrossenchar K`, and every
   `ε > 0`, `ψ.L` has at least one odd-order zero on `Re(s) = 1 / 2` in
   `[T - T^{48/49 + ε}, T + T^{48/49 + ε}]` for all sufficiently large `T`, and hence satisfies
   `oddCriticalZeroCount ψ.L T ≥ c · T^{1/49 - ε}`.
   (An arbitrary spherical unitary Größencharakter differs from `ψ : SphericalGrossenchar K` by a
   pure imaginary norm twist `|·|_{𝔸_K}^{i τ₀}`, which shifts `L` vertically by `s ↦ s + i τ₀` and
   preserves all three critical-line zero conclusions.)

**Novelty relative to finite-order Hecke `L`-functions in `Core`**:
For finite-order Hecke characters (`TruthMines.Core.NumberTheory.Arith.CFT.Hecke K`),
`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main` (`dedekindZeta_criticalLine`) together
with class field theory already confines all critical-strip zeros to `Re(s) = 1 / 2` (without
proving short-interval odd-multiplicity sign changes when `ψ.L` factors into multiple `GL₁(ℚ)`
factors). The primary mathematical novelty of the three claims lies in the **infinite-order**
Hecke–Maass subfamily of `SphericalGrossenchar K` (`ψ.archFreq ≠ 0`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.CubicHeckeCriticalLineZeros

open Complex Filter Topology NumberField
open scoped BigOperators ComplexConjugate Classical
open TruthMines.Core.NumberTheory.Arith

section Definitions

variable {K : Type} [Field K] [NumberField K]

/-- Multiplicative Hecke character value `ψ(I)` on integral ideals `I : Ideal (𝓞 K)`, extended
multiplicatively from the `Core` prime-ideal Satake coefficients `ψ.euler v` (vanishing on `⊥` and
on ideals not coprime to the ramified places of `ψ`). -/
def idealCoeff (ψ : SphericalGrossenchar K) (I : Ideal (𝓞 K)) : ℂ :=
  if I = ⊥ then 0 else (idealExponents I).prod fun v k => ψ.euler v ^ k

/-- `n`-th ideal-norm Dirichlet coefficient `a_ψ(n) = ∑_{0 ≠ I ⊆ 𝒪_K, N(I) = n} ψ(I)` of `ψ.L`. -/
def dirichletCoeff (ψ : SphericalGrossenchar K) (n : ℕ) : ℂ :=
  ∑ᶠ I : Ideal (𝓞 K), if I ≠ ⊥ ∧ I.absNorm = n then idealCoeff ψ I else 0

/-- Sharp-cutoff nonlinear additive twist sum
`S_ψ(N; α) = ∑_{1 ≤ n ≤ N} a_ψ(n) exp(2π i α n^{2/3})` at exponent `β = 2 / 3`. -/
def nonlinearTwistSum (ψ : SphericalGrossenchar K) (α : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    dirichletCoeff ψ n *
      Complex.exp (((2 * Real.pi * α * (n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.I)

/-- Local higher unit congruence filtrations `U_v^{(0)} = 𝒪_vˣ` and `U_v^{(e)} = 1 + 𝔭_v^e`
(`e ≥ 1`) inside `(Place.fin v).Completionˣ`. -/
def localUnitLevel (v : FinPlace K) (e : ℕ) : Set (Place.fin v).Completionˣ :=
  {x ∈ (Place.fin v).subgroup |
    ∃ y ∈ (Place.fin v).subring,
      (x : (Place.fin v).Completion) - 1 =
        (v.uniformizer : (Place.fin v).Completion) ^ e * y}

/-- Minimal local conductor exponent tuple `f : FinPlace K →₀ ℕ` of `ψ : SphericalGrossenchar K`,
measured via the `Core` local component `ψ.finComp v`. -/
def IsConductorExponents (ψ : SphericalGrossenchar K) (f : FinPlace K →₀ ℕ) : Prop :=
  ∀ v : FinPlace K,
    (∀ x ∈ localUnitLevel v (f v), ψ.finComp v x = 1) ∧
    ∀ e < f v, ∃ x ∈ localUnitLevel v e, ψ.finComp v x ≠ 1

/-- Global archimedean Gamma factor `γ_∞(s, ψ) = ∏_{w ∣ ∞} ψ.gammaFactor w s` built directly from
`SphericalGrossenchar.gammaFactor`. -/
def archGamma (ψ : SphericalGrossenchar K) (s : ℂ) : ℂ :=
  ∏ w : InfinitePlace K, ψ.gammaFactor w s

/-- Canonical real-valued Hardy `Z`-function `Z : ℝ → ℝ` attached to the entire completed Hecke
`L`-function `Λ_ψ(s) = q_ψ^{s/2} γ_∞(s, ψ) ψ.L(s)` (`q_ψ = |Δ_K| · N(𝔣_ψ)`) of a nontrivial
`ψ : SphericalGrossenchar K` (`ψ ≠ 1`), with global root number `W` (`‖W‖ = 1`) and phase square
root `u` (`‖u‖ = 1`, `u² = conj W`), pinned on the critical line by
`u · Λ_ψ(1/2 + it) = q_ψ^{1/4} ‖γ_∞(1/2 + it, ψ)‖ Z(t)` so that `|Z(t)| = ‖ψ.L(1/2 + it)‖` and
sign changes of `Z` correspond strictly to odd-order critical-line zeros of `ψ.L`. -/
def IsHardyZ (ψ : SphericalGrossenchar K) (Z : ℝ → ℝ) : Prop :=
  ∃ (f : FinPlace K →₀ ℕ) (Λ_ψ : ℂ → ℂ) (W u : ℂ),
    IsConductorExponents ψ f ∧
    Differentiable ℂ Λ_ψ ∧
    ‖W‖ = 1 ∧ ‖u‖ = 1 ∧ u ^ 2 = conj W ∧
    (let q : ℕ := (NumberField.discr K).natAbs * (idealFromExponents f).absNorm
     let qFourth : ℝ := (q : ℝ) ^ ((1 : ℝ) / 4)
     (∀ s : ℂ, 0 < s.re → Λ_ψ s = (q : ℂ) ^ (s / 2) * archGamma ψ s * ψ.L s) ∧
     (∀ s : ℂ, Λ_ψ s = W * conj (Λ_ψ (1 - conj s))) ∧
     (∀ t : ℝ,
       u * Λ_ψ (1 / 2 + (t : ℂ) * Complex.I) =
         (qFourth : ℂ) * (‖archGamma ψ (1 / 2 + (t : ℂ) * Complex.I)‖ : ℂ) * (Z t : ℂ)))

end Definitions

/-- Predicate that `1 / 2 + i t` is a critical-line zero of `f` of odd analytic multiplicity. -/
def IsOddCriticalLineZero (f : ℂ → ℂ) (t : ℝ) : Prop :=
  f (1 / 2 + (t : ℂ) * Complex.I) = 0 ∧
    Odd (analyticOrderNatAt f (1 / 2 + (t : ℂ) * Complex.I))

/-- Count of distinct positive ordinates `0 < t ≤ T` at which `f` has a zero of odd analytic
multiplicity on the critical line `Re(s) = 1 / 2`. -/
def oddCriticalZeroCount (f : ℂ → ℂ) (T : ℝ) : ℝ :=
  ∑ᶠ t : ℝ, if 0 < t ∧ t ≤ T ∧ IsOddCriticalLineZero f t then (1 : ℝ) else 0

/-- Sub-`N^{5/6}` nonlinear additive twist bound (`N^{81/98 + ε}`, `81 / 98 < 5 / 6`) at exponent
`β = 2 / 3` for every normalized spherical Hecke Größencharakter `ψ : SphericalGrossenchar K` of
every totally real cubic number field `K` (`[IsTotallyReal K]`, `Module.finrank ℚ K = 3`). -/
def Claim.cubicHeckeNonlinearTwist : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], Module.finrank ℚ K = 3 →
    ∀ (ψ : SphericalGrossenchar K) (α ε : ℝ), α ≠ 0 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        ‖nonlinearTwistSum ψ α N‖ ≤ C * (N : ℝ) ^ ((81 : ℝ) / 98 + ε)

/-- Unconditional infinitude of odd-order zeros on `Re(s) = 1 / 2` for `ψ.L` across every
`ψ : SphericalGrossenchar K`, together with the sub-linear Hardy `Z`-function first-moment bound
`|∫₀^T Z_ψ(t) dt| ≪ T^{97/98 + ε} = o(T)` for every nontrivial `ψ ≠ 1`, across every totally real
cubic number field `K` (`[IsTotallyReal K]`, `Module.finrank ℚ K = 3`). -/
def Claim.cubicHeckeHardyFirstMomentAndInfinitude : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], Module.finrank ℚ K = 3 →
    ∀ ψ : SphericalGrossenchar K,
      {t : ℝ | 0 < t ∧ IsOddCriticalLineZero ψ.L t}.Infinite ∧
      (ψ ≠ 1 →
        ∃ Z : ℝ → ℝ, Continuous Z ∧ IsHardyZ ψ Z ∧
          ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
            _root_.abs (∫ t in (0 : ℝ)..T, Z t) ≤ C * T ^ ((97 : ℝ) / 98 + ε))

/-- Quantitative short-interval (`H = T^{48/49 + ε}`) and asymptotic
(`oddCriticalZeroCount ψ.L T ≥ c · T^{1/49 - ε}`) odd-order critical-line zero bounds on
`Re(s) = 1 / 2` for `ψ.L`, across every totally real cubic number field `K`
(`[IsTotallyReal K]`, `Module.finrank ℚ K = 3`) and every `ψ : SphericalGrossenchar K`. -/
def Claim.cubicHeckeShortIntervalZeros : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], Module.finrank ℚ K = 3 →
    ∀ (ψ : SphericalGrossenchar K) (ε : ℝ), 0 < ε →
      (∀ᶠ T : ℝ in atTop,
        ∃ t : ℝ, _root_.abs (t - T) ≤ T ^ ((48 : ℝ) / 49 + ε) ∧
          IsOddCriticalLineZero ψ.L t) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
        c * T ^ ((1 : ℝ) / 49 - ε) ≤ oddCriticalZeroCount ψ.L T)

end TruthMines.Results.CubicHeckeCriticalLineZeros
