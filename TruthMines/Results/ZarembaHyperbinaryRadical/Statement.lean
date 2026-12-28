module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-!
# Statements for Hyperbinary and Seed-Reduced Radical Bounds on Zaremba's Conjecture

Defines the regular continued-fraction partial-quotient predicate `ZarembaBounded`, the
hyperbinary and seed-reduced radical invariants (`radical`, `bitwiseDigit`, `bitwiseRadical`,
`dyadicTowerVal`, `topSeedCost`, `hyperbinaryRadical`, `seedReducedBound`), the foldable class
`IsFoldableCF`, the carry-desynchronization relations (`HyperbinaryAvoids`, `HyperbinarySmooth5`),
the continuant denominator `cfDen`, and the three settled theorem claims.
-/

@[expose] public section

namespace TruthMines.Results.ZarembaHyperbinaryRadical

/-- An integer `q ≥ 2` satisfies Zaremba's partial-quotient bound `M` if there exists an integer
`1 ≤ a < q` coprime to `q` whose regular continued fraction expansion
`GenContFract.of ((a : ℚ) / (q : ℚ))` has all partial denominators at most `M`. -/
def ZarembaBounded (q M : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧
    ∀ n : ℕ, ∀ b : ℚ,
      (GenContFract.of ((a : ℚ) / (q : ℚ))).partDens.get? n = some b → b ≤ (M : ℚ)

/-- The Niederreiter–Dubno–Shulga foldable boundary class `S₁(M)`: words `[c₁, …, cᵣ]` of length
`r ≥ 2` with `1 ≤ cᵢ ≤ M` and endpoints `2 ≤ c₁, cᵣ ≤ M - 1`. -/
def IsFoldableCF (M : ℕ) (w : List ℕ) : Prop :=
  2 ≤ w.length ∧ (∀ c ∈ w, 1 ≤ c ∧ c ≤ M) ∧
    2 ≤ w.headD 0 ∧ w.headD 0 + 1 ≤ M ∧
    2 ≤ w.getLastD 0 ∧ w.getLastD 0 + 1 ≤ M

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

/-- `2 × 2` integer matrix `[[a, b], [c, d]]` used for continuant recurrences and folding. -/
structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace Mat2

def one : Mat2 := ⟨1, 0, 0, 1⟩

def mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

end Mat2

/-- Elementary partial-quotient matrix `[[k, 1], [1, 0]]`. -/
def elemMat (k : ℤ) : Mat2 := ⟨k, 1, 1, 0⟩

/-- Continuant matrix product `elemMat c₁ · … · elemMat cᵣ` of a partial-quotient word. -/
def wordMat : List ℕ → Mat2
  | [] => Mat2.one
  | c :: cs => (elemMat (c : ℤ)).mul (wordMat cs)

/-- Continuant denominator `Q` of `[0; c₁, …, cᵣ] = P / Q`. -/
def cfDen (w : List ℕ) : ℕ := (wordMat w).a.toNat

/-- **Theorem A (Universal Seed-Reduced & Hyperbinary Radical Bound for Zaremba's Conjecture)**:
every integer `q ≥ 2` satisfies `ZarembaBounded q (seedReducedBound q)` and
`ZarembaBounded q (max (hyperbinaryRadical q - 1) 3)`, with
`seedReducedBound q ≤ max (hyperbinaryRadical q - 1) 3` and
`2 ≤ hyperbinaryRadical q ≤ bitwiseRadical q ≤ radical q`; pairwise bit-disjoint prime-power
exponents collapse `bitwiseRadical` from `∏ p` to `max p`; and `q = 240100 = 2^2 · 5^2 · 7^4`
exhibits strict simultaneous four-level separation `4 < 6 < 9 < 69`. -/
def Claim.universalHyperbinaryRadicalZarembaBound : Prop :=
  (∀ q : ℕ, 2 ≤ q →
    ZarembaBounded q (seedReducedBound q) ∧
    ZarembaBounded q (max (hyperbinaryRadical q - 1) 3) ∧
    ZarembaBounded q (max (bitwiseRadical q - 1) 3) ∧
    seedReducedBound q ≤ max (hyperbinaryRadical q - 1) 3 ∧
    2 ≤ hyperbinaryRadical q ∧
    hyperbinaryRadical q ≤ bitwiseRadical q ∧
    bitwiseRadical q ≤ radical q) ∧
  (∀ (ps : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ ps, p.Prime) → (∀ p ∈ ps, 1 ≤ e p) →
    (∀ p ∈ ps, ∀ r ∈ ps, p ≠ r → ∀ i : ℕ,
      ¬ ((e p).testBit i = true ∧ (e r).testBit i = true)) →
    ps.Nonempty →
    bitwiseRadical (ps.prod (fun p => p ^ e p)) ≤ ps.sup id) ∧
  (seedReducedBound 240100 ≤ 4 ∧
    hyperbinaryRadical 240100 = 7 ∧
    bitwiseRadical 240100 = 10 ∧
    radical 240100 = 70 ∧
    ZarembaBounded 240100 4)

/-- **Theorem B (Exact Hyperbinary Carry Characterization and Smooth Thresholds at Bounds `3, 4, 5`)**:
`hyperbinaryRadical (2^a * 3^b) ≤ 4 ↔ HyperbinaryAvoids a b` (`(a, b) ≠ (0, 0)`),
`HyperbinaryAvoids a (2^k) ↔ a % 2^(k+1) ≠ 2^(k+1) - 1`, yielding optimal bound `3` on
`2^a * 3^b` and `2^a * 3^(2^k)` (`a % 2^(k+1) ≠ 2^(k+1) - 1`) as well as `5^(2^N)` and its
`{1..4}`-dyadic cone, bound `4` on `2^a * 5^c`, `2^a * 5^(2^k)`, and `7^(2^N)` with its
`{1..5}`-dyadic cone, and Zaremba's bound `5` across `5`-smooth numbers `2^a * 3^b * 5^c`
satisfying `HyperbinarySmooth5 a b c`. -/
def Claim.hyperbinaryCarrySmoothZarembaThresholds : Prop :=
  (∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) →
    (hyperbinaryRadical (2 ^ a * 3 ^ b) ≤ 4 ↔ HyperbinaryAvoids a b)) ∧
  (∀ a k : ℕ, HyperbinaryAvoids a (2 ^ k) ↔ a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1) ∧
  (∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) → HyperbinaryAvoids a b →
    ZarembaBounded (2 ^ a * 3 ^ b) 3) ∧
  (∀ a k : ℕ, a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 →
    ZarembaBounded (2 ^ a * 3 ^ (2 ^ k)) 3 ∧ ZarembaBounded (2 ^ a * 5 ^ (2 ^ k)) 4) ∧
  (∀ a b c : ℕ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → HyperbinarySmooth5 a b c →
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 5) ∧
  (∀ N : ℕ, ZarembaBounded (5 ^ (2 ^ N)) 3 ∧ ZarembaBounded (7 ^ (2 ^ N)) 4)

/-- **Theorem C (Closed-Form Top-Seed Residue Reductions on General Dyadic Powers)**:
every integer `m ≥ 5` with `m ≠ 6` admits an explicit foldable witness in `S₁(topSeedCost m)`,
yielding partial-quotient bounds `(m + 1) / 2` for odd `m ^ (2 ^ N)` (`m ≥ 5`),
`max 3 (k - 1)` for `(4 k) ^ (2 ^ N)` (`k ≥ 2`), `max 5 j` for `(8 j + 6) ^ (2 ^ N)` (`j ≥ 1`),
and `max 4 j` for `(8 j + 10) ^ (2 ^ N)` (`j ≥ 1`). -/
def Claim.topSeedResidueDyadicPowerReductions : Prop :=
  (∀ m : ℕ, 5 ≤ m → m ≠ 6 →
    ∃ w : List ℕ, IsFoldableCF (topSeedCost m) w ∧ cfDen w = m) ∧
  (∀ m N : ℕ, 5 ≤ m → m % 2 = 1 → ZarembaBounded (m ^ (2 ^ N)) ((m + 1) / 2)) ∧
  (∀ k N : ℕ, 2 ≤ k → ZarembaBounded ((4 * k) ^ (2 ^ N)) (max 3 (k - 1))) ∧
  (∀ j N : ℕ, 1 ≤ j →
    ZarembaBounded ((8 * j + 6) ^ (2 ^ N)) (max 5 j) ∧
    ZarembaBounded ((8 * j + 10) ^ (2 ^ N)) (max 4 j))

end TruthMines.Results.ZarembaHyperbinaryRadical
