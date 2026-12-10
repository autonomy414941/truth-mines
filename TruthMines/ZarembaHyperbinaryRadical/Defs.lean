import Mathlib.Algebra.ContinuedFractions.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-!
# Definitions for Hyperbinary and Seed-Reduced Radical Bounds on Zaremba's Conjecture

This module defines the regular continued-fraction partial-quotient predicate `ZarembaBounded q M`
directly in terms of Mathlib's `GenContFract.of ((a : ℚ) / (q : ℚ))`, together with the arithmetic
invariants that strictly refine Shulga's radical bound `rad(q) - 1` (*Bull. London Math. Soc.* 56
(2024), 2615–2624):

* `radical q`: the classical squarefree radical `∏_{p ∣ q} p`.
* `bitwiseDigit q i` and `bitwiseRadical q`: the bitwise radical `brad(q) = max_{i ≥ 0} ∏_{(v_p(q))_i = 1} p`.
* `dyadicTowerVal ds seed`: the value `d₀ · (d₁ · (⋯ (d_{N-1} · seed²)² ⋯)²)²` of a dyadic
  folding tower with multiplier list `ds` and top seed `seed`.
* `hyperbinaryRadical q`: the hyperbinary radical `hrad(q)`, minimizing `max(seed, max_{d ∈ ds} d)`
  over all dyadic folding towers for `q`.
* `topSeedCost m`: the explicit closed-form top-seed partial-quotient bound `σ(m)`, which achieves
  factor-of-`2`, `4`, and `8` reductions over `m - 1` across congruence classes of `m ≥ 5, m ≠ 6`.
* `seedReducedBound q`: the seed-reduced hyperbinary radical bound `srad*(q)`, minimizing
  `max(σ(seed), max_{d ∈ ds} (d - 1))` over all dyadic folding towers for `q`.
* `HyperbinaryAvoids a b` and `HyperbinarySmooth5 a b c`: hyperbinary carry-desynchronization
  relations governing `3`-smooth and `5`-smooth families at partial-quotient bounds `3`, `4`, and `5`.
-/

namespace TruthMines.ZarembaHyperbinaryRadical

/-- An integer `q ≥ 2` satisfies Zaremba's partial-quotient bound `M` if there exists an integer
`1 ≤ a < q` coprime to `q` whose regular continued fraction expansion
`GenContFract.of ((a : ℚ) / (q : ℚ))` has all partial denominators at most `M`. -/
def ZarembaBounded (q M : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧
    ∀ n : ℕ, ∀ b : ℚ,
      (GenContFract.of ((a : ℚ) / (q : ℚ))).partDens.get? n = some b → b ≤ (M : ℚ)

/-- Rational value `[0; c₁, c₂, …, cᵣ]` of a finite simple continued-fraction word in `(0, 1)`. -/
def evalCF : List ℕ → ℚ
  | [] => 0
  | c :: rest => 1 / ((c : ℚ) + evalCF rest)

/-- Canonical non-degenerate simple continued-fraction word in `(0, 1)`: nonempty, all entries
positive, and final partial quotient at least `2`. -/
def IsCanonicalCF (w : List ℕ) : Prop :=
  w ≠ [] ∧ (∀ c ∈ w, 1 ≤ c) ∧ 2 ≤ w.getLastD 0

instance instDecidableIsCanonicalCF (w : List ℕ) : Decidable (IsCanonicalCF w) := by
  unfold IsCanonicalCF
  infer_instance

/-- The Niederreiter–Dubno–Shulga foldable boundary class `S₁(M)`: words `[c₁, …, cᵣ]` of length
`r ≥ 2` with `1 ≤ cᵢ ≤ M` and endpoints `2 ≤ c₁, cᵣ ≤ M - 1`. -/
def IsFoldableCF (M : ℕ) (w : List ℕ) : Prop :=
  2 ≤ w.length ∧ (∀ c ∈ w, 1 ≤ c ∧ c ≤ M) ∧
    2 ≤ w.headD 0 ∧ w.headD 0 + 1 ≤ M ∧
    2 ≤ w.getLastD 0 ∧ w.getLastD 0 + 1 ≤ M

instance instDecidableIsFoldableCF (M : ℕ) (w : List ℕ) : Decidable (IsFoldableCF M w) := by
  unfold IsFoldableCF
  infer_instance

/-- Value `d₀ · (d₁ · (⋯ (d_{N-1} · seed²)² ⋯)²)²` of a dyadic folding tower with multiplier list
`ds = [d₀, …, d_{N-1}]` and top seed `seed`. -/
def dyadicTowerVal : List ℕ → ℕ → ℕ
  | [], seed => seed
  | d :: ds, seed => d * (dyadicTowerVal ds seed) ^ 2

/-- Classical squarefree radical `rad(q) = ∏_{p ∣ q} p`. -/
def radical (q : ℕ) : ℕ :=
  q.primeFactors.prod id

/-- Squarefree product `∏_{(v_p(q))_i = 1} p` of primes whose exponent in `q` has binary bit `i`
equal to `1`. -/
def bitwiseDigit (q i : ℕ) : ℕ :=
  (q.primeFactors.filter (fun p => (q.factorization p).testBit i)).prod id

/-- Bitwise radical `brad(q) = max_{i ≥ 0} bitwiseDigit q i`. Since `v_p(q) < q` for all `p ∣ q`
when `q ≥ 1`, taking the supremum over `i ∈ [0, q]` captures every nonzero exponent bit while
including `bitwiseDigit q q = 1`. -/
def bitwiseRadical (q : ℕ) : ℕ :=
  (Finset.range (q + 1)).sup (bitwiseDigit q)

/-- Explicit closed-form top-seed partial-quotient cost `σ(m)`, giving factor-of-`2`, `4`, and `8`
reductions over `m - 1` across congruence classes of `m ≥ 5, m ≠ 6`. -/
def topSeedCost (m : ℕ) : ℕ :=
  if m ≤ 4 then 3
  else if m = 6 then 5
  else if m % 2 = 1 then (m + 1) / 2
  else if m % 4 = 0 then max 3 (m / 4 - 1)
  else if m = 10 then 4
  else if m % 8 = 6 then max 5 ((m - 6) / 8)
  else max 4 ((m - 10) / 8)

/-- Hyperbinary radical `hrad(q)`: minimum of `max(seed, max_{d ∈ ds} d)` over all dyadic folding
tower decompositions `q = dyadicTowerVal ds seed` with `seed ≥ 2` and `∀ d ∈ ds, 1 ≤ d`. -/
noncomputable def hyperbinaryRadical (q : ℕ) : ℕ :=
  sInf { R : ℕ | ∃ (ds : List ℕ) (seed : ℕ),
    2 ≤ seed ∧ seed ≤ R ∧ (∀ d ∈ ds, 1 ≤ d ∧ d ≤ R) ∧ dyadicTowerVal ds seed = q }

/-- Seed-reduced hyperbinary radical bound `srad*(q)`: minimum of
`max(topSeedCost seed, max_{d ∈ ds} (d - 1))` over all dyadic folding tower decompositions
`q = dyadicTowerVal ds seed` with `seed ≥ 2` and `∀ d ∈ ds, 1 ≤ d`. -/
noncomputable def seedReducedBound (q : ℕ) : ℕ :=
  sInf { M : ℕ | ∃ (ds : List ℕ) (seed : ℕ),
    2 ≤ seed ∧ topSeedCost seed ≤ M ∧ (∀ d ∈ ds, 1 ≤ d ∧ d ≤ M + 1) ∧
      dyadicTowerVal ds seed = q }

/-- Base-`2` evaluation `∑ᵢ eᵢ 2ⁱ` of a list of redundant binary digits `[e₀, e₁, …]`. -/
def evalHyperbinary : List ℕ → ℕ
  | [] => 0
  | e :: es => e + 2 * evalHyperbinary es

/-- `HyperbinaryAvoids a b` holds when `a` admits a hyperbinary representation `a = ∑ᵢ eᵢ 2ⁱ`
with digits `eᵢ ∈ {0, 1, 2}` satisfying `eᵢ = 0` at every bit position `i` where bit `i` of `b`
is `1`. -/
inductive HyperbinaryAvoids : ℕ → ℕ → Prop
  | zero : HyperbinaryAvoids 0 0
  | bit_one {a b : ℕ} : HyperbinaryAvoids a b → HyperbinaryAvoids (2 * a) (2 * b + 1)
  | bit_zero_d0 {a b : ℕ} (h : a ≠ 0 ∨ b ≠ 0) :
      HyperbinaryAvoids a b → HyperbinaryAvoids (2 * a) (2 * b)
  | bit_zero_d1 {a b : ℕ} :
      HyperbinaryAvoids a b → HyperbinaryAvoids (2 * a + 1) (2 * b)
  | bit_zero_d2 {a b : ℕ} :
      HyperbinaryAvoids a b → HyperbinaryAvoids (2 * a + 2) (2 * b)

/-- Joint `5`-smooth hyperbinary compatibility `HyperbinarySmooth5 a b c`: at each bit position `i`,
`(eᵢ, bᵢ, cᵢ)` makes `2^{eᵢ} · 3^{bᵢ} · 5^{cᵢ} ≤ 6`, i.e., `cᵢ = 1 ⇒ eᵢ = bᵢ = 0`,
`bᵢ = 1 ∧ cᵢ = 0 ⇒ eᵢ ∈ {0, 1}`, and `bᵢ = cᵢ = 0 ⇒ eᵢ ∈ {0, 1, 2}`. -/
inductive HyperbinarySmooth5 : ℕ → ℕ → ℕ → Prop
  | zero : HyperbinarySmooth5 0 0 0
  | five_bit {a b c : ℕ} :
      HyperbinarySmooth5 a b c → HyperbinarySmooth5 (2 * a) (2 * b) (2 * c + 1)
  | three_d0 {a b c : ℕ} :
      HyperbinarySmooth5 a b c → HyperbinarySmooth5 (2 * a) (2 * b + 1) (2 * c)
  | three_d1 {a b c : ℕ} :
      HyperbinarySmooth5 a b c → HyperbinarySmooth5 (2 * a + 1) (2 * b + 1) (2 * c)
  | clear_d0 {a b c : ℕ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
      HyperbinarySmooth5 a b c → HyperbinarySmooth5 (2 * a) (2 * b) (2 * c)
  | clear_d1 {a b c : ℕ} :
      HyperbinarySmooth5 a b c → HyperbinarySmooth5 (2 * a + 1) (2 * b) (2 * c)
  | clear_d2 {a b c : ℕ} :
      HyperbinarySmooth5 a b c → HyperbinarySmooth5 (2 * a + 2) (2 * b) (2 * c)

end TruthMines.ZarembaHyperbinaryRadical
