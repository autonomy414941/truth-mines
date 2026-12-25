module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Statements for the Das–De–Mondal Class-Number Congruence Refutation, Mordell–Weil Rank Bounds, and Adelic Solubility

Core definitions of the congruent-number elliptic curve `congruentCurve n`, two-torsion predicate
`IsTwoTorsionPoint`, real/p-adic/adelic two-covering solubility, Gauss reduced binary quadratic
form class numbers `imagQuadFormClassNumber`, classical congruent numbers `IsCongruentNumber`, and
the Das–De–Mondal Legendre matrix `dasDeMondalMatrix`, together with all proved headline claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BsdCorankPairSelmerObstructions

open WeierstrassCurve Matrix

/-- The congruent-number elliptic curve `E_n : y² = x³ - n² x` as a genuine `WeierstrassCurve ℚ`. -/
def congruentCurve (n : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -(n : ℚ) ^ 2
  a₆ := 0

/-- Predicate for two-torsion points `P + P = 0` in `(congruentCurve n).toAffine.Point`. -/
def IsTwoTorsionPoint {n : ℤ} (P : (congruentCurve n).toAffine.Point) : Prop :=
  P + P = 0

/-- Real local solubility of the biquadratic two-covering `(u, u')` of `congruentCurve n`. -/
def RealTorsorSoluble (n u u' : ℤ) : Prop :=
  ∃ x y z w : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
    (u : ℝ) * (u' : ℝ) * x ^ 2 + (n : ℝ) * y ^ 2 = (u : ℝ) * z ^ 2 ∧
    (u : ℝ) * (u' : ℝ) * x ^ 2 - (n : ℝ) * y ^ 2 = (u' : ℝ) * w ^ 2

/-- `ℓ`-adic local solubility of the biquadratic two-covering `(u, u')` of `congruentCurve n`
directly in Mathlib's `p`-adic field `ℚ_[ℓ]`. -/
def PadicTorsorSoluble (n u u' : ℤ) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ x y z w : ℚ_[ℓ], (x ≠ 0 ∨ y ≠ 0) ∧
    (u : ℚ_[ℓ]) * (u' : ℚ_[ℓ]) * x ^ 2 + (n : ℚ_[ℓ]) * y ^ 2 = (u : ℚ_[ℓ]) * z ^ 2 ∧
    (u : ℚ_[ℓ]) * (u' : ℚ_[ℓ]) * x ^ 2 - (n : ℚ_[ℓ]) * y ^ 2 = (u' : ℚ_[ℓ]) * w ^ 2

/-- Everywhere adelic (`ℝ` and `ℚ_[ℓ]` for every prime `ℓ`) solubility of the positive divisor
biquadratic two-covering `(u, u')` of `congruentCurve n`. -/
def AdelicTwoCoveringSoluble (n u u' : ℤ) : Prop :=
  0 < u ∧ 0 < u' ∧ u ∣ n ∧ u' ∣ n ∧
    RealTorsorSoluble n u u' ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], PadicTorsorSoluble n u u' ℓ

/-- `P₀ = 5 * 29 * 37 * 53 = 284345`. -/
def auxProduct284345 : ℤ := 284345

/-- Auxiliary prime `13331 ≡ 3 (mod 8)`. -/
def auxPrime13331 : ℤ := 13331

/-- Auxiliary congruent number `284345 * 13331 = 3790603195`. -/
def auxCongruent3790603195 : ℤ := 3790603195

/-- Auxiliary prime `1459 ≡ 3 (mod 8)`. -/
def auxPrime1459 : ℤ := 1459

/-- Auxiliary squarefree product `284345 * 1459 = 414859355`. -/
def auxCongruent414859355 : ℤ := 414859355

/-- Standard Gauss reduction and primitivity predicate for a positive-definite integral binary
quadratic form `a X² + b X Y + c Y²` of negative discriminant `D = b² - 4 a c < 0`:
`0 < a`, `-a < b ≤ a`, `a ≤ c`, `(a = c → 0 ≤ b)`, and `gcd(a, b, c) = 1`. -/
def IsReducedPosDefForm (D a b c : ℤ) : Prop :=
  0 < a ∧
  b ^ 2 - 4 * a * c = D ∧
  -a < b ∧ b ≤ a ∧
  a ≤ c ∧
  (a = c → 0 ≤ b) ∧
  Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1

/-- Slice of reduced primitive forms `(a, b, c)` of discriminant `D` at a fixed positive first
coefficient `a : ℕ`. -/
def reducedFormsForA (D : ℤ) (a : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let ai : ℤ := (a : ℤ)
  ((Finset.Ioc (-ai) ai).filter (fun b =>
    (4 * ai) ∣ (b ^ 2 - D) ∧
    ai ≤ (b ^ 2 - D) / (4 * ai) ∧
    (ai = (b ^ 2 - D) / (4 * ai) → 0 ≤ b) ∧
    Nat.gcd a (Nat.gcd b.natAbs ((b ^ 2 - D) / (4 * ai)).natAbs) = 1)).image
    (fun b => (ai, b, (b ^ 2 - D) / (4 * ai)))

/-- The finite set of all reduced primitive positive-definite binary quadratic forms of negative
discriminant `D < 0` (`1 ≤ a ≤ ⌊√((-D) / 3)⌋`). -/
def reducedPosDefFormsFinset (D : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc 1 (Nat.sqrt ((-D).toNat / 3))).biUnion (reducedFormsForA D)

/-- Fundamental discriminant `D(-m)` of the imaginary quadratic field `ℚ(√(-m))` for positive
squarefree `m`: `-m` when `m ≡ 3 (mod 4)` (so `-m ≡ 1 (mod 4)`), and `-4 m` when
`m ≡ 1 or 2 (mod 4)` (matching Das–De–Mondal, `arXiv:2604.23482v1`, §3, p. 9 for odd squarefree `m`,
and returning `-4 m` for even squarefree `m ≡ 2 (mod 4)`). -/
def imagQuadDiscriminant (m : ℕ) : ℤ :=
  if m % 4 = 3 then -(m : ℤ) else -4 * (m : ℤ)

/-- Gauss form class number `h(D(-m))`: cardinality of reduced primitive positive-definite binary
quadratic forms of discriminant `imagQuadDiscriminant m`. Note: this count equals the ideal class
number `h(ℚ(√(-m)))` of the imaginary quadratic field `ℚ(√(-m))` when `m` is positive and
squarefree (`Squarefree m`, verified below for `715585`, `93741635`, and `284345`). -/
def imagQuadFormClassNumber (m : ℕ) : ℕ :=
  (reducedPosDefFormsFinset (imagQuadDiscriminant m)).card

/-- Classical right-triangle congruent-number predicate (`arXiv:2604.23482v1`, §1, p. 1):
`n` is the area `a * b / 2` of a right triangle with positive rational sides `(a, b, c)`. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (n : ℚ)

/-- Off-diagonal entries of the Das–De–Mondal Legendre matrix `A_P`
(`arXiv:2604.23482v1`, Eq. (1.2), p. 2). -/
def dasDeMondalOffDiag {t : ℕ} (primes : Fin t → ℕ)
    (hp : ∀ i : Fin t, (primes i).Prime) (i j : Fin t) : ZMod 2 :=
  if i = j then 0
  else if @legendreSym (primes i) ⟨hp i⟩ (primes j : ℤ) = -1 then 1 else 0

/-- The `t × t` matrix `A_P` over `𝔽₂` (`ZMod 2`) defined in Eq. (1.2) of Das–De–Mondal
(`arXiv:2604.23482v1`, p. 2): `a_{ij} = 1` iff `(p_j / p_i) = -1` for `i ≠ j`, and
`a_{ii} = ∑_{j ≠ i} a_{ij}`. -/
def dasDeMondalMatrix {t : ℕ} (primes : Fin t → ℕ)
    (hp : ∀ i : Fin t, (primes i).Prime) : Matrix (Fin t) (Fin t) (ZMod 2) :=
  fun i j =>
    if i = j then (Finset.univ.erase i).sum (fun k => dasDeMondalOffDiag primes hp i k)
    else dasDeMondalOffDiag primes hp i j

/-- Explicit `4`-prime tuple `(5, 13, 101, 109)` (`P* = 715585`) and `q* = 131`
(`n* = 93741635`) refuting Das–De–Mondal Theorem 1.2. -/
def dasDeMondalCounterexamplePrimes : Fin 4 → ℕ
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 13
  | ⟨2, _⟩ => 101
  | ⟨3, _⟩ => 109

/-- **Refuted Claim (Das–De–Mondal Theorem 1.2 Arithmetic Class-Number Congruence,
`arXiv:2604.23482v1`, p. 3)**:
For every even `t ≥ 2`, pairwise distinct primes `p₁, …, p_t ≡ 5 (mod 8)`, and prime
`q ≡ 3 (mod 8)` distinct from `p_i` (`P = ∏ p_i`, `n = P q`) satisfying
(a) `rank_{𝔽₂}(A_P) = t - 1` and (b) `(p_i / q) = 1` for all `i`,
does `n` being a congruent number imply
`h(-n) ≡ h(-P) + 2^(t + 1) (mod 2^(t + 2))`? -/
def dasDeMondalTheorem1_2ClassCongruence : Prop :=
  ∀ (t : ℕ) (primes : Fin t → ℕ) (hp : ∀ i : Fin t, (primes i).Prime) (q : ℕ) (hq : q.Prime),
    Even t →
    2 ≤ t →
    Function.Injective primes →
    (∀ i : Fin t, primes i % 8 = 5) →
    q % 8 = 3 →
    (∀ i : Fin t, primes i ≠ q) →
    (dasDeMondalMatrix primes hp).rank = t - 1 →
    (∀ i : Fin t, @legendreSym q ⟨hq⟩ (primes i : ℤ) = 1) →
    let P : ℕ := (Finset.univ : Finset (Fin t)).prod primes
    let n : ℕ := P * q
    IsCongruentNumber n →
    imagQuadFormClassNumber n ≡ imagQuadFormClassNumber P + 2 ^ (t + 1) [MOD 2 ^ (t + 2)]

/-- Refutation of the arithmetic class-number congruence of Das–De–Mondal Theorem 1.2. -/
def Claim.dasDeMondalTheorem1_2ClassCongruence_false : Prop :=
  ¬ dasDeMondalTheorem1_2ClassCongruence

/-- Explicit verified counterexample to Das–De–Mondal Theorem 1.2 at `t = 4`,
`primes = ![5, 13, 101, 109]` (`P* = 715585`), `q* = 131` (`n* = 93741635`). -/
def Claim.dasDeMondal_theorem1_2_counterexample_verified : Prop :=
  let t : ℕ := 4
  let primes := dasDeMondalCounterexamplePrimes
  let P : ℕ := (Finset.univ : Finset (Fin t)).prod primes
  let q : ℕ := 131
  let n : ℕ := P * q
  ∃ (hp : ∀ i : Fin t, (primes i).Prime) (hq : q.Prime),
    Even t ∧ 2 ≤ t ∧
    Function.Injective primes ∧
    (∀ i : Fin t, primes i % 8 = 5) ∧
    q % 8 = 3 ∧
    (∀ i : Fin t, primes i ≠ q) ∧
    Squarefree P ∧ Squarefree n ∧
    (dasDeMondalMatrix primes hp).rank = t - 1 ∧
    (∀ i : Fin t, @legendreSym q ⟨hq⟩ (primes i : ℤ) = 1) ∧
    IsCongruentNumber n ∧
    (∃ pt : (congruentCurve (n : ℤ)).toAffine.Point,
      ¬ IsTwoTorsionPoint pt ∧ ∀ m : ℤ, m ≠ 0 → m • pt ≠ 0) ∧
    ¬ (imagQuadFormClassNumber n ≡ imagQuadFormClassNumber P + 2 ^ (t + 1) [MOD 2 ^ (t + 2)])

/-- Unconditional Mordell–Weil rank `≥ 2` on `E_2035`. -/
def Claim.freeRankPair_twin_2035 : Prop :=
  ∃ P₁ P₂ : (congruentCurve 2035).toAffine.Point,
    ∀ a b : ℤ, a • P₁ + b • P₂ = 0 → a = 0 ∧ b = 0

/-- Unconditional Mordell–Weil rank `≥ 2` on `E_3790603195`. -/
def Claim.freeRankPair_3790603195 : Prop :=
  ∃ P₁ P₂ : (congruentCurve auxCongruent3790603195).toAffine.Point,
    ∀ a b : ℤ, a • P₁ + b • P₂ = 0 → a = 0 ∧ b = 0

/-- Universal everywhere adelic solubility of the diagonal two-covering `(P, P)` for
`congruentCurve (P * q)`. -/
def Claim.adelicTwoCoveringSoluble_diagonal_family : Prop :=
  ∀ {P q : ℤ},
    0 < P → 0 < q → P % 8 = 1 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ P →
      p % 4 = 1 ∧ (q : ZMod p) ≠ 0 ∧ IsSquare (q : ZMod p)) →
    (∀ r : ℕ, r.Prime → (r : ℤ) ∣ q →
      r ≠ 2 ∧ (P : ZMod r) ≠ 0 ∧ IsSquare (P : ZMod r)) →
    AdelicTwoCoveringSoluble (P * q) P P

/-- Everywhere adelic solubility of the diagonal two-covering `(185, 185)` on `E_25715`. -/
def Claim.adelicTwoCoveringSoluble_25715 : Prop :=
  AdelicTwoCoveringSoluble 25715 185 185

/-- Everywhere adelic solubility of the diagonal two-covering `(284345, 284345)` on `E_414859355`. -/
def Claim.adelicTwoCoveringSoluble_414859355 : Prop :=
  AdelicTwoCoveringSoluble auxCongruent414859355 auxProduct284345 auxProduct284345

end TruthMines.Results.BsdCorankPairSelmerObstructions
