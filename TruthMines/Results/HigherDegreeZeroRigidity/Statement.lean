module

public import TruthMines.Results.HybridDensity.Statement
public import TruthMines.Results.SubWeyl.Statement
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Distinct-zero and Fourier-crowded multiplicity rigidity for higher-degree L-functions and infinite-order Hecke Größencharaktere

Lower bounds for the asymptotic proportion of distinct nontrivial zeros and for the
asymptotic proportion of nontrivial zeros (counted with multiplicity) that either lie
on the critical line `Re(s) = 1/2` or have analytic multiplicity `≤ k`:

* conditionally on `PrimeBound` and the real-ray Selberg prime-power second-moment
  asymptotic `IsPrimitiveSelberg`, across all higher-degree (`d ≥ 2`) admissible
  entire Euler products in `TruthMines.Results.HybridDensity.Family d`
  (`Claim.higherDegreeDistinctZeros` and `Claim.higherDegreeCrowdedRigidity`); and
* **unconditionally** (with zero external analytic hypotheses, and exhibiting an
  explicit admissible `Family 2` witness pinned to conductor `8`, shifts
  `±i π j / log(1 + √2)`, and the ideal-norm Dirichlet coefficients of `ψ^j`) for
  every nonzero integer power `ψ^j` (`j ≠ 0`) of the canonical infinite-order Hecke
  Größencharakter over `ℤ[√2]` from `TruthMines.Results.SubWeyl.DiscEight`
  (`Claim.discEightHeckeZeroRigidity`).

Note that for any admissible `F : Family d` and `x ∈ F.twists`, `F.a * F.b = 1` with
multiplicativity implies `F.a 1 = 1`, so `F.L x s → 1` as `Re(s) → +∞` via
`F.Admissible.series`; hence `F.Λ x` is not identically zero and `zeroCount (F.Λ x) T`
is finite and eventually positive.

Unconditional automorphic families satisfying both `PrimeBound` and `IsPrimitiveSelberg`
in degrees `d ≥ 2` include unitary cuspidal automorphic representations of `GL₂(𝔸_ℚ)`
and `GL₃(𝔸_ℚ)` (such as non-CM Maass cusp forms, Gelbart–Jacquet `Sym²` lifts, and
`SL₃(ℤ)` Maass forms; Z. Rudnick and P. Sarnak, *Duke Math. J.* 81 (1996), 269–322,
Proposition 2.4), self-contragredient unitary cuspidal representations of `GL₄(𝔸_ℚ)`
(J. Liu, Y. Wang, and Y. Ye, *Forum Math.* 17 (2005), 493–512, Corollary 1.5), and
the real-quadratic infinite-order Hecke family `ψ^j` (`j ≠ 0`) over `ℤ[√2]` proved
unconditionally here (whereas for elliptic-curve L-functions over `ℚ`, critical-line
zero localization is already established independently). By contrast, Q. Gu and
J. Iskander, `hexagon:2612.02573v5`, Theorem 1.3, show that in degrees `d ≥ 5`
algebraic primitivity in the abstract Selberg class alone does not imply
`IsPrimitiveSelberg`, so the prime-power second-moment hypothesis is stated explicitly.

External mathematical comparison for each public claim:
* `Claim.higherDegreeDistinctZeros` combines a fixed-function unconditional sharp-cutoff
  degree-`d` (`d ≥ 2`) Montgomery–BGST pair-correlation upper bound `R_d*` (requiring no
  GRH, zero-free region, or fourth-moment input; compare the degree-one `ζ(s)` bound of
  S. A. C. Baluyot, D. A. Goldston, A. I. Suriajaya, and C. L. Turnage-Butterbaugh,
  *Acta Arith.* 214 (2024), 357–376, `arXiv:2306.04799`, the smoothed compact-support
  correlations of Rudnick–Sarnak, Theorem 1.1, and the character-averaged `PGL₃` family
  bound of J. B. Conrey, C. H. Kwan, Y. Lin, and C. L. Turnage-Butterbaugh,
  `arXiv:2607.00282`) with a rank-free adaptation of the real-operator rank–trace
  inertia argument of L. Alpöge and R. Furman, `arXiv:2608.13637v2` (and Y. Lamzouri,
  `arXiv:2609.02882v2`, for `ζ(s)`), yielding `(2d + 1 - R_d*) / (d(d + 1))`
  (`> 47.23%` at `d = 2`, `> 32.40%` at `d = 3`, and `> 24.58%` at `d = 4`; at `d = 1`
  the same formula recovers `0.8362...`).
* `Claim.higherDegreeCrowdedRigidity` compresses rescaled zeros `-γ log T / (2π) ∈ [-L_T, 0)`
  (`L_T = T log T / (2π) = (1/d + o(1)) N(T)`) onto a real-symmetric Fourier subspace
  of dimension `(1/d + 2ε + o(1)) N(T)` for `d ∈ {2, 3}`, joined with the uncrowded
  tangent bound for `4 ≤ d ≤ 2k + 1`. At `d = 2, k = 1`, Fourier crowding raises the
  uncrowded (`λ = 0`) operator baseline evaluated in this package at `R_2* ≈ 2.165964`
  (adapting the degree-one infinite-dimensional framework of C. Cobeli and A. Zaharescu,
  `arXiv:2610.23467v1`) from `0.599904...` by `+11.203` percentage points to
  `1 - √((R_2* - 2) / 2) = 0.711934...`.
* `Claim.discEightHeckeZeroRigidity` gives an unconditional fixed-function result for
  every non-algebraic infinite-order Hecke power `ψ^j` (`j ≠ 0`) on `ℤ[√2]` (outside
  finite-order `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main` and
  algebraic Weil-parameter scope `hexagon:2612.05362v3`, Open Question 5.1). Compare:
  `hexagon:2612.09714v1` (Dec 2026, unverified manuscript), reporting `> 2.2407%`
  simple critical-line zeros and `> 9.0721%` distinct odd-order critical-line zeros for
  unitary cuspidal `GL₂(𝔸_ℚ)` L-functions; D. W. Farmer, *J. Number Theory* 49 (1994),
  256–265 (positive proportion of multiplicity `≤ 3` for level-one holomorphic Hecke
  eigenforms); A. R. Booker, P. J. Cho, and M. Kim (infinitude of simple zeros without
  positive density); D. Liu, C. Williams, and A. Zaharescu, `arXiv:2407.14656v2`
  (macroscopic shifted products of non-CM newforms); M. R. Murty and A. Perelli,
  *Internat. Math. Res. Notices* 1999, no. 10, 531–545 (conditional on GRH); and
  P. Söhne, *J. Number Theory* 66 (1997), p. 227, and
  `TruthMines.Results.SubWeyl.Statement` (subconvexity without zero-multiplicity bounds).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HigherDegreeZeroRigidity

open Complex Filter Topology
open scoped ComplexConjugate Classical
open TruthMines.Results.HybridDensity
open TruthMines.Results.SubWeyl
open TruthMines.Results.SubWeyl.DiscEight

/-- Optimal degree-`d` Montgomery–Taylor pair-correlation constant
`R_d* = 1 / (2d) + (1 / √2) cot(1 / (d √2))`. -/
def pairConstant (d : ℕ) : ℝ :=
  1 / (2 * (d : ℝ)) + (1 / Real.sqrt 2) / Real.tan (1 / ((d : ℝ) * Real.sqrt 2))

/-- Degree-`d` lower bound `(2d + 1 - R_d*) / (d(d + 1))` for the asymptotic
proportion of distinct nontrivial zeros. -/
def distinctBound (d : ℕ) : ℝ :=
  (2 * (d : ℝ) + 1 - pairConstant d) / ((d : ℝ) * ((d : ℝ) + 1))

/-- Degree-`d`, level-`k` lower bound (`d ≥ 2`, `d ≤ 2k + 1`, strictly positive on
this range; Fourier-crowded for `d ∈ {2, 3}` and uncrowded for `d ≥ 4`) for the
asymptotic proportion of nontrivial zeros (counted with multiplicity) that either lie
on `Re(s) = 1/2` or have analytic multiplicity at most `k`. -/
def crowdedBound (d k : ℕ) : ℝ :=
  if d = 2 then
    1 - ((k : ℝ) + 1) / (k : ℝ) * Real.sqrt ((pairConstant 2 - 2) / 8)
  else if d = 3 then
    1 - ((k : ℝ) + 1) / (k : ℝ) * ((6 * pairConstant 3 - 14) / (9 * pairConstant 3 - 15))
  else
    (2 * ((k : ℝ) + 1) - pairConstant d) / ((k : ℝ) * pairConstant d)

/-- Membership in the open critical strip `0 < Re(s) < 1` at positive ordinate `0 < Im(s) ≤ T`. -/
def InStripUpTo (T : ℝ) (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T

/-- Total count of nontrivial zeros of `Λ` in `0 < Re(s) < 1, 0 < Im(s) ≤ T`,
counted with analytic multiplicity. -/
def zeroCount (Λ : ℂ → ℂ) (T : ℝ) : ℝ :=
  ∑ᶠ s : ℂ, if InStripUpTo T s ∧ Λ s = 0 then (analyticOrderNatAt Λ s : ℝ) else 0

/-- Count of distinct nontrivial zeros of `Λ` in `0 < Re(s) < 1, 0 < Im(s) ≤ T`
(without multiplicity). -/
def distinctZeroCount (Λ : ℂ → ℂ) (T : ℝ) : ℝ :=
  ∑ᶠ s : ℂ, if InStripUpTo T s ∧ Λ s = 0 then (1 : ℝ) else 0

/-- Count (with multiplicity) of nontrivial zeros of `Λ` in `0 < Re(s) < 1, 0 < Im(s) ≤ T`
that either lie on the critical line `Re(s) = 1/2` or have analytic multiplicity `≤ k`. -/
def criticalOrBoundedMultCount (Λ : ℂ → ℂ) (k : ℕ) (T : ℝ) : ℝ :=
  ∑ᶠ s : ℂ, if InStripUpTo T s ∧ Λ s = 0 ∧ (s.re = 1 / 2 ∨ analyticOrderNatAt Λ s ≤ k) then
    (analyticOrderNatAt Λ s : ℝ) else 0

/-- Generalized von Mangoldt arithmetic function `(log · F.a) * F.b` of `F : Family d`,
whose twisted Dirichlet series represents `-deriv (F.L x) s / F.L x s` on `1 < s.re`. -/
def logCoeff {d : ℕ} (F : Family d) : ArithmeticFunction ℂ :=
  ⟨fun n => ∑ uv ∈ n.divisorsAntidiagonal, (Real.log uv.1 : ℂ) * F.a uv.1 * F.b uv.2,
   by simp⟩

/-- Real-ray Selberg prime-power second-moment asymptotic of multiplicity `1` along
`1 + σ` (`σ → 0⁺`, cf. Selberg 1992 (1.4) and Murty–Perelli 1999 Corollary 1):
`σ² ∑'_{n : ℕ} ‖logCoeff F n * x.χ n‖² / n ^ (1 + σ) → 1`. -/
def IsPrimitiveSelberg {d : ℕ} (F : Family d) (x : Twist) : Prop :=
  Tendsto (fun σ : ℝ =>
    σ ^ 2 * ∑' n : ℕ, ‖logCoeff F n * x.χ n‖ ^ 2 / (n : ℝ) ^ (1 + σ))
    (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))

/-- Higher-degree distinct-zero proportion lower bound (`d ≥ 2`), conditional on
`PrimeBound` and `IsPrimitiveSelberg`: the nontrivial zero count satisfies the
Riemann–von Mangoldt asymptotic `(d / (2π)) T log T`, and at least
`distinctBound d = (2d + 1 - R_d*) / (d(d + 1)) > 0` of all nontrivial zeros in
`0 < Re(s) < 1, 0 < Im(s) ≤ T` are distinct. -/
def Claim.higherDegreeDistinctZeros : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (F : Family d), F.Admissible →
    (∃ A : ℝ, 1 ≤ A ∧ PrimeBound F A) →
    ∀ x ∈ F.twists, IsPrimitiveSelberg F x →
      Tendsto (fun T : ℝ => zeroCount (F.Λ x) T / ((d : ℝ) * T * Real.log T / (2 * Real.pi)))
        atTop (𝓝 1) ∧
      0 < distinctBound d ∧
      distinctBound d ≤
        liminf (fun T : ℝ => distinctZeroCount (F.Λ x) T / zeroCount (F.Λ x) T) atTop

/-- Higher-degree critical-line-or-bounded-multiplicity union lower bound (`d ≥ 2`,
`1 ≤ k`, `d ≤ 2k + 1`), conditional on `PrimeBound` and `IsPrimitiveSelberg`:
`crowdedBound d k` is strictly positive throughout this range, and at least
`crowdedBound d k` of all nontrivial zeros (counted with multiplicity) either lie on
`Re(s) = 1/2` or have analytic multiplicity at most `k`. -/
def Claim.higherDegreeCrowdedRigidity : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → 1 ≤ k → d ≤ 2 * k + 1 → ∀ (F : Family d), F.Admissible →
    (∃ A : ℝ, 1 ≤ A ∧ PrimeBound F A) →
    ∀ x ∈ F.twists, IsPrimitiveSelberg F x →
      0 < crowdedBound d k ∧
      crowdedBound d k ≤
        liminf (fun T : ℝ => criticalOrBoundedMultCount (F.Λ x) k T / zeroCount (F.Λ x) T) atTop

/-- Unconditional zero-distinctness, Fourier-crowded union rigidity, and explicit
`Family 2` admissibility/Selberg-norm realization for every nonzero integer power
`ψ^j` (`j ≠ 0`) of the canonical infinite-order Hecke Größencharakter over `ℤ[√2]`
(`DiscEight`): its completed entire Hecke L-function `Λ(s, ψ^j)` realizes an
admissible `Family 2` member at level `1` (conductor `8`, shifts `±beta u₀ j`, and
ideal-norm coefficients of `ψ^j`) satisfying `PrimeBound` and `IsPrimitiveSelberg`,
obeys `N(T) ~ T log T / π`, has asymptotic distinct-zero proportion at least
`distinctBound 2 > 4723 / 10000`, and has asymptotic critical-line-or-multiplicity-`≤ k`
proportion at least `crowdedBound 2 k` (`> 7119 / 10000` simple or on `Re(s) = 1/2`
at `k = 1`). -/
def Claim.discEightHeckeZeroRigidity : Prop :=
  ∃ (ψ : Ideal R →*₀ ℂ) (Λ : ℤ → ℂ → ℂ),
    (∀ z : R, z ≠ 0 → ψ (Ideal.span {z}) =
      absPower (beta u₀ 1) (x₁ z) * absPower (-beta u₀ 1) (x₂ z)) ∧
    (∀ I : Ideal R, I ≠ ⊥ → ‖ψ I‖ = 1) ∧
    (∃ I J : Ideal R, index I = 7 ∧ index J = 7 ∧
      ∀ n : ℕ, n ≠ 0 → ψ I ^ n ≠ ψ J ^ n) ∧
    ∀ j : ℤ, j ≠ 0 →
      Differentiable ℂ (Λ j) ∧
      (∀ s : ℂ, Λ j s = Λ j (1 - s)) ∧
      (∀ s : ℂ, Λ j s = conj (Λ j (1 - conj s))) ∧
      (∀ s : ℂ, 1 < s.re → ∃ L : ℂ,
        HasSum (idealTerm ψ j s) L ∧
        Λ j s = (8 : ℂ) ^ (s / 2) *
          Gammaℝ (s + beta u₀ j) * Gammaℝ (s - beta u₀ j) * L) ∧
      (∃ (F : Family 2) (x : Twist),
        x ∈ F.twists ∧ x.q = 1 ∧ F.Admissible ∧
        F.conductor x = 8 ∧
        F.shift x 0 = beta u₀ j ∧ F.shift x 1 = -beta u₀ j ∧
        (∀ n : ℕ, 1 ≤ n →
          HasSum (fun I : NonzeroIdeal => if index I.val = n then ψ I.val ^ j else 0) (F.a n)) ∧
        (∃ A : ℝ, 1 ≤ A ∧ PrimeBound F A) ∧
        IsPrimitiveSelberg F x ∧ F.Λ x = Λ j) ∧
      Tendsto (fun T : ℝ => zeroCount (Λ j) T / (T * Real.log T / Real.pi)) atTop (𝓝 1) ∧
      (4723 : ℝ) / 10000 < distinctBound 2 ∧
      distinctBound 2 ≤
        liminf (fun T : ℝ => distinctZeroCount (Λ j) T / zeroCount (Λ j) T) atTop ∧
      (7119 : ℝ) / 10000 < crowdedBound 2 1 ∧
      (∀ k : ℕ, 1 ≤ k →
        crowdedBound 2 k ≤
          liminf (fun T : ℝ => criticalOrBoundedMultCount (Λ j) k T / zeroCount (Λ j) T) atTop)

end TruthMines.Results.HigherDegreeZeroRigidity
