import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.Divisors

/-!
# Spectral and Unimodular Divisor-Reflection Structures for the Binary Goldbach Problem

Defines the core algebraic, Markov-ergodic, percolation, and sieve-obstruction objects studied in
`TruthMines.GoldbachSpectralReflection`:

* **Binary Goldbach and Coprime Reflection Loci**:
  `IsBinaryGoldbachSum`, `IsCoprimeGoldbachPair`, `coprimeInteriorLocus`, `coprimePrimeLocus`,
  and the three-zone partition `(leftCoprimeFringe, centralCoprimeBulk, rightCoprimeFringe)` split
  at `m / pMin` where `pMin` is an odd prime lower bound on nontrivial coprime divisors.
* **Unimodular Divisor-Reflection Kernel**:
  `divisorIncidenceEntry`, `properDivisorEntry`, `additiveReflectionEntry`,
  `divisorReflectionKernelEntry`, `leftNilpotentEntry`, `rightNilpotentEntry`,
  `primeIndicatorLogWeight`, and `radicalLogWeight`.
* **Closed Factor-Reflection Markov Operator and Composite-Reflection Percolation Core**:
  `factorReflectionMarkovEntry`, `IsReflectionClosedPrimeSet`, `IsStationaryFactorDistribution`,
  `compositeReflectionInit`, `compositeReflectionStep`, `compositeReflectionIter`, and
  `compositeReflectionCore`.
* **Titchmarsh Hyperbola Defect, Joint-Parity Liouville Spoof Weights, and Adjacent-Shift Ratios**:
  `titchmarshHyperbolaDefect`, `bigOmegaCount`, `liouvilleParitySign`, `jointParitySpoofWeight`,
  `dirichletIntConvolution`, `divisorCountInt`, `squareIndicatorInt`, `truncatedSingularSeries`,
  and `oddPrimorial`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.GoldbachSpectralReflection

/-! ## Binary Goldbach Predicates and Coprime Reflection Loci -/

/-- `IsBinaryGoldbachSum m` holds when `m` is expressible as a sum of two odd primes `p + q = m`. -/
def IsBinaryGoldbachSum (m : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≥ 3 ∧ q ≥ 3 ∧ p + q = m

/-- `IsCoprimeGoldbachPair m p q` holds when `p` and `q` are odd primes not dividing `m` with
`p + q = m`. Whenever `m = 2 * n` and `n` is not an odd prime, every Binary Goldbach representation
of `m` is automatically a coprime Goldbach pair. -/
def IsCoprimeGoldbachPair (m p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ p ≥ 3 ∧ q ≥ 3 ∧ ¬ (p ∣ m) ∧ ¬ (q ∣ m) ∧ p + q = m

/-- Peeled coprime interior locus `{2 ≤ a ≤ m - 2 : gcd(a, m) = 1}` of cardinality `φ(m) - 2`
for `m ≥ 4`, obtained after peeling off the boundary pair `{1, m - 1}`. -/
def coprimeInteriorLocus (m : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (m - 2)).filter (fun a => Nat.Coprime a m)

/-- Active coprime odd prime state space `P_m = {3 ≤ p ≤ m - 3 : Prime p ∧ ¬ (p ∣ m)}`. -/
def coprimePrimeLocus (m : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (m - 3)).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ m))

/-- Left coprime fringe `{a ∈ coprimeInteriorLocus m : pMin * a < m}` strictly below `m / pMin`. -/
def leftCoprimeFringe (m pMin : ℕ) : Finset ℕ :=
  (coprimeInteriorLocus m).filter (fun a => pMin * a < m)

/-- Central coprime bulk `{a ∈ coprimeInteriorLocus m : m ≤ pMin * a ∧ pMin * (m - a) ≥ m}`,
comprising `[⌈m / pMin⌉, m - ⌈m / pMin⌉] ∩ coprimeInteriorLocus m`. -/
def centralCoprimeBulk (m pMin : ℕ) : Finset ℕ :=
  (coprimeInteriorLocus m).filter (fun a => m ≤ pMin * a ∧ m ≤ pMin * (m - a))

/-- Right coprime fringe `{a ∈ coprimeInteriorLocus m : pMin * (m - a) < m}` strictly above
`m - m / pMin`, symmetric to `leftCoprimeFringe m pMin` under `a ↦ m - a`. -/
def rightCoprimeFringe (m pMin : ℕ) : Finset ℕ :=
  (coprimeInteriorLocus m).filter (fun a => pMin * (m - a) < m)

/-! ## Unimodular Divisor-Reflection Kernel and Radical Resolvent Weights -/

/-- Full divisor incidence matrix entry `D_{a, c} = 1` if `c ∣ a` (with `1 ≤ c ≤ a`), else `0`. -/
def divisorIncidenceEntry (a c : ℕ) : ℤ :=
  if c ∈ a.divisors then 1 else 0

/-- Proper-divisor incidence matrix entry `(D_0)_{a, c} = 1` if `c ∣ a` and `c < a` (`c ∈ a.properDivisors`),
else `0`. -/
def properDivisorEntry (a c : ℕ) : ℤ :=
  if c ∈ a.properDivisors then 1 else 0

/-- Additive reflection matrix entry `(J_m)_{a, b} = 1` if `a + b = m`, else `0`. -/
def additiveReflectionEntry (m a b : ℕ) : ℤ :=
  if a + b = m then 1 else 0

/-- Symmetric divisor-reflection kernel `(G_m)_{a, b} = ∑_{c ∈ Icc 1 (m-1)} ∑_{d ∈ Icc 1 (m-1)} D_{a,c} (J_m)_{c,d} D_{b,d}`. -/
def divisorReflectionKernelEntry (m a b : ℕ) : ℤ :=
  ∑ c ∈ Finset.Icc 1 (m - 1),
    ∑ d ∈ Finset.Icc 1 (m - 1),
      divisorIncidenceEntry a c * additiveReflectionEntry m c d * divisorIncidenceEntry b d

/-- Left nilpotent proper-divisor step `L_{a, c} = (D_0)_{a, c}` on `{1, …, m - 1}`. -/
def leftNilpotentEntry (a c : ℕ) : ℤ :=
  properDivisorEntry a c

/-- Right reflected proper-divisor step `R_{a, c} = (J_m D_0^T J_m)_{a, c} = (D_0)_{m - c, m - a}`. -/
def rightNilpotentEntry (m a c : ℕ) : ℤ :=
  properDivisorEntry (m - c) (m - a)

/-- Prime-only logarithmic weight `ũ_c = log c` if `c` is prime, else `0` (excluding higher prime
powers `p^k` with `k ≥ 2`). -/
noncomputable def primeIndicatorLogWeight (c : ℕ) : ℝ :=
  if Nat.Prime c then Real.log (c : ℝ) else 0

/-- Radical logarithmic weight `ℓ̃_a = ∑_{p ∈ a.primeFactors} log p = log(rad(a))`. -/
noncomputable def radicalLogWeight (a : ℕ) : ℝ :=
  ∑ p ∈ a.primeFactors, Real.log (p : ℝ)

/-- Odd primes in `[3, ⌊√(m - 3)⌋]`: the trial-division prime window of length `≤ √(m - 3)`. -/
def sqrtOddPrimeWindow (m : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.sqrt (m - 3))).filter Nat.Prime

/-- Coprime primes strictly below `m / pMin` (`subFringePrimes m pMin ⊆ leftCoprimeFringe m pMin`). -/
def subFringePrimes (m pMin : ℕ) : Finset ℕ :=
  (leftCoprimeFringe m pMin).filter Nat.Prime

/-- Bounded prime-power divisibility multiplicity `#{1 ≤ e ≤ bound : q^e ∣ a}` (queries only
divisibility by powers of `q`, without factoring `a`). -/
def primePowerDivCount (q bound a : ℕ) : ℕ :=
  ((Finset.Icc 1 bound).filter (fun e => q ^ e ∣ a)).card

/-- Pure sub-`m / pMin` logarithmic prime detector
`log a - ∑_{q ∈ subFringePrimes m pMin} #{1 ≤ e ≤ m : q^e ∣ a} · log q`,
which evaluates `log a` and tests divisibility exclusively by primes `< m / pMin`. -/
noncomputable def trueSubFringePrimeLog (m pMin a : ℕ) : ℝ :=
  Real.log (a : ℝ) -
    ∑ q ∈ subFringePrimes m pMin,
      (primePowerDivCount q m a : ℝ) * Real.log (q : ℝ)

/-! ## Factor-Reflection Markov Operator and Composite-Reflection Core -/

/-- Factor-reflection Markov transition weight `(M_m)_{p, q} = v_q(m - p) log q / log(m - p)`. -/
noncomputable def factorReflectionMarkovEntry (m p q : ℕ) : ℝ :=
  (((m - p).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) / Real.log ((m - p : ℕ) : ℝ)

/-- `IsReflectionClosedPrimeSet m C` holds when `C` is a subset of `coprimePrimeLocus m` such that
for every `p ∈ C`, every prime factor of `m - p` also belongs to `C`. -/
def IsReflectionClosedPrimeSet (m : ℕ) (C : Finset ℕ) : Prop :=
  C ⊆ coprimePrimeLocus m ∧ ∀ p ∈ C, ∀ q ∈ (m - p).primeFactors, q ∈ C

/-- `IsStationaryFactorDistribution m π` holds when `π` is a probability distribution supported on
`coprimePrimeLocus m` satisfying `π M_m = π`. -/
def IsStationaryFactorDistribution (m : ℕ) (π : ℕ → ℝ) : Prop :=
  (∀ q, q ∉ coprimePrimeLocus m → π q = 0) ∧
  (∀ q ∈ coprimePrimeLocus m, 0 ≤ π q) ∧
  (∑ q ∈ coprimePrimeLocus m, π q = 1) ∧
  (∀ q ∈ coprimePrimeLocus m,
    (∑ p ∈ coprimePrimeLocus m, π p * factorReflectionMarkovEntry m p q) = π q)

/-- Initial composite-reflection prime set `S_0(m) = {p ∈ coprimePrimeLocus m : ¬ Prime (m - p)}`. -/
def compositeReflectionInit (m : ℕ) : Finset ℕ :=
  (coprimePrimeLocus m).filter (fun p => ¬ Nat.Prime (m - p))

/-- One pruning step of the composite-reflection bootstrap percolation operator:
retains `p ∈ S` iff every prime factor of `m - p` still lies in `S`. -/
def compositeReflectionStep (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => ∀ q ∈ (m - p).primeFactors, q ∈ S)

/-- `k`-fold iterate of `compositeReflectionStep m` starting from `compositeReflectionInit m`. -/
def compositeReflectionIter (m : ℕ) : ℕ → Finset ℕ
  | 0 => compositeReflectionInit m
  | k + 1 => compositeReflectionStep m (compositeReflectionIter m k)

/-- Stabilized composite-reflection core `S_∞(m)` after `(coprimePrimeLocus m).card` monotone
pruning steps on the finite lattice of subsets of `coprimePrimeLocus m`. -/
def compositeReflectionCore (m : ℕ) : Finset ℕ :=
  compositeReflectionIter m (coprimePrimeLocus m).card

/-! ## Titchmarsh Hyperbola Defect, Joint-Parity Liouville Convolution, and Singular Series -/

/-- Titchmarsh hyperbola divisor defect `Δ_D(n) = τ(n) - 2 · #{u ∣ n : u ≤ cutoff}`. -/
def titchmarshHyperbolaDefect (cutoff n : ℕ) : ℤ :=
  (n.divisors.card : ℤ) - 2 * ((n.divisors.filter (fun u => u ≤ cutoff)).card : ℤ)

/-- Total prime factor multiplicity `Ω(n) = ∑_{p ∈ n.primeFactors} v_p(n)` (for `n ≠ 0`). -/
def bigOmegaCount (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p

/-- Liouville parity sign `λ(n) = (-1)^{Ω(n)}` for `n ≥ 1` (and `0` at `n = 0`). -/
def liouvilleParitySign (n : ℕ) : ℤ :=
  if n = 0 then 0 else (-1 : ℤ) ^ bigOmegaCount n

/-- Two-variable joint-parity Liouville weight `μ_odd(a, b) = 1 - λ(a) λ(b) ∈ {0, 2}` for
positive integers `a, b` (vanishing when `Ω(a) + Ω(b)` is even and equaling `2` when
`Ω(a) + Ω(b)` is odd, including non-Chen pairs such as `(3, 81)` with `Ω(81) = 4`). -/
def jointParitySpoofWeight (a b : ℕ) : ℤ :=
  1 - liouvilleParitySign a * liouvilleParitySign b

/-! ## Ordered Odd Antidiagonal, True Prime Marginals, and Qazaqzeh–Rawashdeh Shift Counts -/

/-- First coordinates `{3 ≤ u ≤ m - 3 : Odd u}` of the ordered odd antidiagonal `I_m`. -/
def oddAntidiagonalFirsts (m : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (m - 3)).filter Odd

/-- Exact odd-prime marginal `P_odd(m) = #{3 ≤ p ≤ m - 3 : Prime p}` on `I_m`. -/
def oddPrimeMarginal (m : ℕ) : ℕ :=
  ((oddAntidiagonalFirsts m).filter Nat.Prime).card

/-- Ordered `(S, S)` pair count `G_S(m)` on `I_m`. -/
def qrPairCountG (m : ℕ) (S : Finset ℕ) : ℕ :=
  ((oddAntidiagonalFirsts m).filter (fun u => u ∈ S ∧ (m - u) ∈ S)).card

/-- Ordered `(Sᶜ, S)` pair count `H_S(m)` on `I_m`. -/
def qrPairCountH (m : ℕ) (S : Finset ℕ) : ℕ :=
  ((oddAntidiagonalFirsts m).filter (fun u => u ∉ S ∧ (m - u) ∈ S)).card

/-- Ordered `(S, Sᶜ)` pair count `K_S(m)` on `I_m`. -/
def qrPairCountK (m : ℕ) (S : Finset ℕ) : ℕ :=
  ((oddAntidiagonalFirsts m).filter (fun u => u ∈ S ∧ (m - u) ∉ S)).card

/-- Ordered `(Sᶜ, Sᶜ)` pair count `D_S(m)` on `I_m`. -/
def qrPairCountD (m : ℕ) (S : Finset ℕ) : ℕ :=
  ((oddAntidiagonalFirsts m).filter (fun u => u ∉ S ∧ (m - u) ∉ S)).card

/-- Initial odd subset `{3, 5, …, 2 * count + 1}` of exact cardinality `count`. -/
def initialOddSubset (count : ℕ) : Finset ℕ :=
  (Finset.range count).image (fun j => 2 * j + 3)

/-- Left coordinates `{3 ≤ u ≤ 2n - 5 : Odd u}` of consecutive ordered pairs `((u, 2n - u), (u + 2, 2n - u - 2))` on `I_{2n}`. -/
def oddAdjacentFirsts (n : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (2 * n - 5)).filter Odd

/-- Qazaqzeh–Rawashdeh `R_1` count on `I_{2n}`: `u, u + 2, 2n - u - 2 ∈ S` and `2n - u ∉ S`. -/
def qrShiftROne (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((oddAdjacentFirsts n).filter
    (fun u => u ∈ S ∧ (u + 2) ∈ S ∧ (2 * n - u - 2) ∈ S ∧ (2 * n - u) ∉ S)).card

/-- Qazaqzeh–Rawashdeh `R_2` count on `I_{2n}`: `u, 2n - u, 2n - u - 2 ∉ S` and `u + 2 ∈ S`. -/
def qrShiftRTwo (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((oddAdjacentFirsts n).filter
    (fun u => u ∉ S ∧ (2 * n - u) ∉ S ∧ (2 * n - u - 2) ∉ S ∧ (u + 2) ∈ S)).card

/-- Qazaqzeh–Rawashdeh `R_3` count on `I_{2n}`: `u, 2n - u, u + 2 ∈ S` and `2n - u - 2 ∉ S`. -/
def qrShiftRThree (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((oddAdjacentFirsts n).filter
    (fun u => u ∈ S ∧ (2 * n - u) ∈ S ∧ (u + 2) ∈ S ∧ (2 * n - u - 2) ∉ S)).card

/-- Qazaqzeh–Rawashdeh `R_4` count on `I_{2n}`: `2n - u, 2n - u - 2, u + 2 ∉ S` and `u ∈ S`. -/
def qrShiftRFour (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((oddAdjacentFirsts n).filter
    (fun u => (2 * n - u) ∉ S ∧ (2 * n - u - 2) ∉ S ∧ (u + 2) ∉ S ∧ u ∈ S)).card

/-- Integer-valued Dirichlet convolution `(f * g)(n) = ∑_{(u, v) ∈ divisorsAntidiagonal n} f(u) g(v)`. -/
def dirichletIntConvolution (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ uv ∈ Nat.divisorsAntidiagonal n, f uv.1 * g uv.2

/-- Integer-valued divisor-count arithmetic function `τ(n)` (with `0` at `n = 0`). -/
def divisorCountInt (n : ℕ) : ℤ :=
  (n.divisors.card : ℤ)

/-- Integer-valued perfect-square indicator `1_□(n)` for `n ≥ 1` (`0` at `n = 0`). -/
def squareIndicatorInt (n : ℕ) : ℤ :=
  if n ≠ 0 ∧ IsSquare n then 1 else 0

/-- Truncated Hardy–Littlewood singular-series local factor product
`𝔖_Y(2 · halfM) = 2 · ∏_{3 ≤ p ≤ cutoff, Prime p, p ∣ halfM} ((p - 1) / (p - 2))`. -/
def truncatedSingularSeries (cutoff halfM : ℕ) : ℚ :=
  2 * ∏ p ∈ (Finset.Icc 3 cutoff).filter (fun p => Nat.Prime p ∧ p ∣ halfM),
    (((p - 1 : ℕ) : ℚ) / ((p - 2 : ℕ) : ℚ))

/-- Odd primorial `N_Y = ∏_{3 ≤ p ≤ cutoff, Prime p} p`. -/
def oddPrimorial (cutoff : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 3 cutoff).filter Nat.Prime, p

end TruthMines.GoldbachSpectralReflection
