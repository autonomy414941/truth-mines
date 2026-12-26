module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Statements for Symmetric Torus Polynomial Approximations and Dual Nullspace Framework

Defines the Boolean cube `Cube`, standard embedding `boolToReal`, Hamming weight `hammingWeight`,
canonical weight points `canonPoint`, `boolAnd`, symmetric multivariate polynomials
`IsSymmetricMvPoly`, symmetric torus approximation `IsSymmetricTorusApprox`, the dual binomial
nullspace `InSymNullspace`, `l1Norm`, `KVConjecture4`, and the explicit `33`-variable witnesses
`optPsi33_27` and `monicPsi33_27`, together with the settled refutation and error-degree
trade-off claims.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TorusPolynomialBounds

/-- The `n`-dimensional Boolean cube `{0, 1}^n`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- Standard `{0, 1} ⊆ ℝ` embedding of a Boolean point. -/
def boolToReal {n : ℕ} (x : Cube n) : Fin n → ℝ :=
  fun i => if x i then 1 else 0

/-- Set of `1`-coordinates of a Boolean point `x ∈ {0, 1}^n`. -/
def onesFinset {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => x i = true)

/-- Hamming weight `|x|` of `x ∈ {0, 1}^n`. -/
def hammingWeight {n : ℕ} (x : Cube n) : ℕ :=
  (onesFinset x).card

/-- Canonical Boolean point `{0, ..., i - 1}` of Hamming weight `i` (for `i ≤ n`). -/
def canonPoint (n : ℕ) (i : Fin (n + 1)) : Cube n :=
  fun k => decide (k.1 < i.1)

/-- The `n`-bit Boolean `AND` function (`1` iff all coordinates are `true`). -/
def boolAnd (n : ℕ) (x : Cube n) : Bool :=
  decide (hammingWeight x = n)

/-- Permutation invariance of a multivariate polynomial `P ∈ ℝ[X₁, ..., Xₙ]`. -/
def IsSymmetricMvPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ P = P

/-- Symmetric torus polynomial `ε`-approximation of total degree at most `d`: a permutation-invariant
real polynomial `P ∈ ℝ[X₁, ..., Xₙ]` with `P.totalDegree ≤ d` and an integer lift `Z : {0, 1}^n → ℤ`
such that `|P(boolToReal x) - (1 / 2) f(x) - Z(x)| ≤ ε` at every `x ∈ {0, 1}^n`, i.e., `P(x)`
approximates `(1 / 2) f(x) mod ℤ` within `ε` on `{0, 1}^n ⊆ ℝ^n`. -/
noncomputable def IsSymmetricTorusApprox {n : ℕ} (f : Cube n → Bool) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : MvPolynomial (Fin n) ℝ) (Z : Cube n → ℤ),
    P.totalDegree ≤ d ∧
    IsSymmetricMvPoly P ∧
    ∀ x : Cube n,
      |MvPolynomial.eval (boolToReal x) P - (if f x then (1 : ℝ) / 2 else 0) - (Z x : ℝ)| ≤ ε

/-- Integer nullspace `nullspace(M̂(n, d)) ∩ ℤ^{n+1}` of Krishan and Vishwanathan's `(d + 1) × (n + 1)`
binomial matrix `M̂(n, d)_{j, i} = C(i, j)` (`arXiv:2607.12346`, Construction 5). -/
def InSymNullspace (n d : ℕ) (ψ : Fin (n + 1) → ℤ) : Prop :=
  ∀ j : Fin (d + 1), ∑ i : Fin (n + 1), (Nat.choose i.1 j.1 : ℤ) * ψ i = 0

/-- The `ℓ₁`-norm `‖ψ‖₁ = ∑_{i=0}^n |ψ_i|` of an integer vector `ψ ∈ ℤ^{n+1}`. -/
def l1Norm {m : ℕ} (ψ : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, |ψ i|

/-- Conjecture 4 of Krishan and Vishwanathan (`arXiv:2607.12346`, Section 5.1, p. 22). -/
def KVConjecture4 : Prop :=
  ∀ (n d : ℕ), 0 < n → d < n →
    ∃ ψ : Fin (n + 1) → ℤ,
      ψ ≠ 0 ∧
      InSymNullspace n d ψ ∧
      ψ ⟨n, Nat.lt_succ_self n⟩ = 1 ∧
      ∀ φ : Fin (n + 1) → ℤ, φ ≠ 0 → InSymNullspace n d φ → l1Norm ψ ≤ l1Norm φ

def zipSub : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x - y) :: zipSub xs ys
  | xs, [] => xs
  | [], ys => ys.map (- ·)

def stepOneSubX (xs : List ℤ) : List ℤ :=
  zipSub (xs ++ [0]) (0 :: xs)

def iterOneSubX : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | N + 1, xs => stepOneSubX (iterOneSubX N xs)

def e5InitList (r : Fin 6) : List ℤ :=
  match r.1 with
  | 0 => [0, 0, 1, 0, 0, 0]
  | 1 => [0, 0, 1, 1, 0, 0]
  | 2 => [0, 1, 2, 1, 0, 0]
  | 3 => [0, 1, 3, 3, 1, 0]
  | 4 => [1, 4, 6, 4, 1, 0]
  | _ => [1, 5, 10, 10, 5, 1]

def basis5List (r : Fin 6) : List ℤ :=
  match r.1 with
  | 0 => [0, 0, 1, -28, 378, -3276, 20475, -98280, 376740, -1184040, 3108105, -6906900, 13123110, -21474180, 30421755, -37442160, 40116600, -37442160, 30421755, -21474180, 13123110, -6906900, 3108105, -1184040, 376740, -98280, 20475, -3276, 378, -28, 1, 0, 0, 0]
  | 1 => [0, 0, 1, -27, 350, -2898, 17199, -77805, 278460, -807300, 1924065, -3798795, 6216210, -8351070, 8947575, -7020405, 2674440, 2674440, -7020405, 8947575, -8351070, 6216210, -3798795, 1924065, -807300, 278460, -77805, 17199, -2898, 350, -27, 1, 0, 0]
  | 2 => [0, 1, -26, 323, -2548, 14301, -60606, 200655, -528840, 1116765, -1874730, 2417415, -2134860, 596505, 1927170, -4345965, 5348880, -4345965, 1927170, 596505, -2134860, 2417415, -1874730, 1116765, -528840, 200655, -60606, 14301, -2548, 323, -26, 1, 0, 0]
  | 3 => [0, 1, -25, 297, -2225, 11753, -46305, 140049, -328185, 587925, -757965, 542685, 282555, -1538355, 2523675, -2418795, 1002915, 1002915, -2418795, 2523675, -1538355, 282555, 542685, -757965, 587925, -328185, 140049, -46305, 11753, -2225, 297, -25, 1, 0]
  | 4 => [1, -24, 272, -1928, 9528, -34552, 93744, -188136, 259740, -170040, -215280, 825240, -1255800, 985320, 104880, -1415880, 2005830, -1415880, 104880, 985320, -1255800, 825240, -215280, -170040, 259740, -188136, 93744, -34552, 9528, -1928, 272, -24, 1, 0]
  | _ => [1, -23, 248, -1656, 7600, -25024, 59192, -94392, 71604, 89700, -385320, 609960, -430560, -270480, 1090200, -1311000, 589950, 589950, -1311000, 1090200, -270480, -430560, 609960, -385320, 89700, 71604, -94392, 59192, -25024, 7600, -1656, 248, -23, 1]

def basis5Vec (r : Fin 6) (i : Fin 34) : ℤ :=
  (basis5List r).getD i.1 0

def linComb5 (c : Fin 6 → ℤ) (i : Fin 34) : ℤ :=
  ∑ r : Fin 6, c r * basis5Vec r i

def optCoords5 (r : Fin 6) : ℤ :=
  match r.1 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => -1
  | 4 => 0
  | _ => 2

def monicCoords5 (r : Fin 6) : ℤ :=
  match r.1 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | _ => 1

/-- The unique (up to sign) nonzero `ℓ₁`-minimizer in `nullspace(M̂(33, 27)) ∩ ℤ^{34}`,
corresponding to `(1 - X)^28 (2 (1 + X)^5 - X (1 + X)^3) = (1 - X)^28 (2 + 9 X + 17 X^2 + 17 X^3 + 9 X^4 + 2 X^5)`. -/
def optPsi33_27 : Fin 34 → ℤ :=
  linComb5 optCoords5

/-- The optimal odd-endpoint / `ψ_{33} = 1` vector `(1 - X)^28 (1 + X)^5` in
`nullspace(M̂(33, 27)) ∩ ℤ^{34}`. -/
def monicPsi33_27 : Fin 34 → ℤ :=
  linComb5 monicCoords5

/-! ## Claims -/

/-- Dual lower bound for symmetric torus approximation from an odd-sum nullspace vector. -/
def Claim.not_isSymmetricTorusApprox_of_odd_dual : Prop :=
  ∀ {n d : ℕ} (f : Cube n → Bool) {ε : ℝ} {ψ : Fin (n + 1) → ℤ},
    InSymNullspace n d ψ →
    Odd (∑ i : Fin (n + 1), (if f (canonPoint n i) then (1 : ℤ) else 0) * ψ i) →
    2 * ε * (l1Norm ψ : ℝ) < 1 →
    ¬ IsSymmetricTorusApprox f d ε

/-- Specialization of the dual lower bound to `boolAnd n` for odd-endpoint nullspace vectors. -/
def Claim.not_isSymmetricTorusApprox_boolAnd_of_odd_last : Prop :=
  ∀ {n d : ℕ} {ε : ℝ} {ψ : Fin (n + 1) → ℤ},
    InSymNullspace n d ψ →
    Odd (ψ ⟨n, Nat.lt_succ_self n⟩) →
    2 * ε * (l1Norm ψ : ℝ) < 1 →
    ¬ IsSymmetricTorusApprox (boolAnd n) d ε

/-- Exact classification of all nonzero vectors in `nullspace(M̂(33, 27)) ∩ ℤ^{34}`:
every nonzero `ψ` either equals `±optPsi33_27` or has `ℓ₁`-norm at least `10,073,820`. -/
def Claim.nullspace_33_27_classification : Prop :=
  ∀ {ψ : Fin 34 → ℤ},
    ψ ≠ 0 → InSymNullspace 33 27 ψ →
    ψ = optPsi33_27 ∨ ψ = -optPsi33_27 ∨ 10073820 ≤ l1Norm ψ

/-- Every vector in `nullspace(M̂(33, 27)) ∩ ℤ^{34}` with odd endpoint `ψ_{33}` has
`ℓ₁`-norm at least `10,073,820`. -/
def Claim.odd_last_l1Norm_ge_10073820_33_27 : Prop :=
  ∀ {ψ : Fin 34 → ℤ},
    InSymNullspace 33 27 ψ → Odd (ψ ⟨33, by decide⟩) →
    10073820 ≤ l1Norm ψ

/-- Exact odd-endpoint `ℓ₁`-minimum in `nullspace(M̂(33, 27)) ∩ ℤ^{34}`. -/
def Claim.exact_min_odd_last_l1Norm_33_27 : Prop :=
  InSymNullspace 33 27 monicPsi33_27 ∧
  monicPsi33_27 ⟨33, by decide⟩ = 1 ∧
  l1Norm monicPsi33_27 = 10073820 ∧
  ∀ ψ : Fin 34 → ℤ, InSymNullspace 33 27 ψ → Odd (ψ ⟨33, by decide⟩) →
    l1Norm monicPsi33_27 ≤ l1Norm ψ

/-- Refutation of Krishan and Vishwanathan's Conjecture 4 (`arXiv:2607.12346`, Section 5.1). -/
def Claim.not_kvConjecture4 : Prop :=
  ¬ KVConjecture4

/-- Closed-form parameterized symmetric torus polynomial error-degree trade-off for `boolAnd n`. -/
def Claim.not_isSymmetricTorusApprox_boolAnd_tradeoff : Prop :=
  ∀ {n m d₀ d R : ℕ} {ε : ℝ},
    0 ≤ ε →
    (m + 2) ^ ((d₀ + 1) * (d₀ + 1)) < 2 ^ (m + 1) →
    R * m ≤ n →
    d + 1 ≤ R * (d₀ + 1) →
    2 * ε * ((m + 1 : ℝ) ^ R) < 1 →
    ¬ IsSymmetricTorusApprox (boolAnd n) d ε

/-- Explicit closed-form uniform infinite dyadic family for `boolAnd n`. -/
def Claim.not_isSymmetricTorusApprox_boolAnd_dyadic_family : Prop :=
  ∀ {s R n : ℕ} {ε : ℝ},
    4 ≤ s → 1 ≤ R →
    4 * R * s * 2 ^ (2 * s) ≤ n →
    0 ≤ ε →
    2 * ε * (2 : ℝ) ^ ((3 * s + 2) * R) < 1 →
    ¬ IsSymmetricTorusApprox (boolAnd n) (R * 2 ^ s - 1) ε

end TruthMines.Results.TorusPolynomialBounds
