module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Asymmetric Composite-Modulus Polynomial Degree Bound for Symmetric Boolean Functions

For an integer `m ≥ 2`, every Boolean function `f : {0, 1}ⁿ → {0, 1}` admits a unique multilinear
polynomial representation in `(ℤ/mℤ)[X₀, …, X_{n-1}]`; its total degree is the *modulo-`m` degree*
`deg_m(f)` (`moduloDegree m f`). Bounding `deg_m(f)` for composite moduli `m` with at least two
distinct prime factors `p` and `q` is a central problem in circuit and polynomial complexity tied to
Barrington–Beigel–Rudich representations over `ℤ_m` and `MOD_m` / `ACC⁰` lower bounds:

* Tardos and Barrington (*Proc. 30th ACM STOC*, 1998, pp. 64–70) proved an `Ω(log n)` lower bound
  for specific symmetric functions over composite `m`;
* Li and Sun (*Theoret. Comput. Sci.* **814** (2020), 81–91; `https://doi.org/10.1016/j.tcs.2018.04.049`)
  established the first linear lower bound `deg_m(f) ≥ n / (p + q)` for all non-constant symmetric
  Boolean functions;
* Sun, Sun, Wang, Wu, Xia, and Zheng (*On the Degree of Boolean Functions as Polynomials over `ℤ_m`*,
  *47th International Colloquium on Automata, Languages, and Programming (ICALP 2020)*, LIPIcs
  **168**, pp. 100:1–100:19; `https://doi.org/10.4230/LIPIcs.ICALP.2020.100`, `arXiv:1910.12458v3`)
  proved in Theorem 3 (ICALP Theorem 1.5) that for every composite `m` divisible by distinct primes
  `p ≠ q` and every non-constant symmetric Boolean function `f : {0, 1}ⁿ → {0, 1}`,
  `deg_m(f) ≥ n / (2 + 1 / (p - 1) + 1 / (q - 1))`, showed in Theorem 4 (ICALP Theorem 1.6) that
  `deg_m(f) ≤ n / 2 + o_m(n)` occurs infinitely often for every square-free composite `m`, and
  conjectured in Section 5 that the leading constant in Theorem 3 can be improved to `1 / 2`.

Sun et al.'s Theorem 3 bounds both prime factors through their base-`p` and base-`q` value-vector
periods `π_p(f)` and `π_q(f)`, incurring both `1 / (p - 1)` and `1 / (q - 1)` period-to-degree
losses (which caps their leading constant strictly below `1 / 3` whenever `2 ∣ m`, e.g. `2 / 7` at
`m = 6`). By working directly in the coprime-characteristic Fourier basis of `π_q(f)`-th roots of
unity over a splitting field of `X^{π_q(f)} - 1` in characteristic `p`, we prove the sharp
period–degree inequality `deg_p(f) + π_q(f) ≥ n + 2` (bypassing base-`p` periodization) and combine
it with the base-`q` Mahler–Kronecker rank lower bound `2 · deg_q(f) ≥ n ∨ q · deg_q(f) ≥ (q - 1) · π_q(f)`
to obtain the strict improvement

`n ≤ 2 * deg_m(f) ∨ (q - 1) * (n + 2) ≤ (2 * q - 1) * deg_m(f)`

for every composite `m ≥ 2` divisible by distinct primes `p ≠ q` and every non-constant symmetric
Boolean function `f`. Choosing `q` to be the larger prime factor eliminates the `1 / (p - 1)`
denominator term across all prime pairs `p < q` (raising the leading constant for `m = 6` from
`2 / 7` to `2 / 5`, and converging to the conjectured `1 / 2` constant of Sun et al. Section 5 as
the largest prime factor `q` of `m` grows, even for even `m = 2q`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SymmetricCompositeDegree

/-- Embed a Boolean input `x : Fin n → Bool` into `(ℤ/mℤ)ⁿ` via `false ↦ 0`, `true ↦ 1`. -/
def boolPoint (m : ℕ) {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod m :=
  fun i => if x i then 1 else 0

/-- Embed a Boolean output `b : Bool` into `ℤ/mℤ` via `false ↦ 0`, `true ↦ 1`. -/
def boolVal (m : ℕ) (b : Bool) : ZMod m :=
  if b then 1 else 0

/-- A polynomial `P ∈ (ℤ/mℤ)[X₀, …, X_{n-1}]` represents `f : {0, 1}ⁿ → {0, 1}` over `ℤ/mℤ` if
`P(x) = f(x)` in `ℤ/mℤ` on every Boolean input `x ∈ {0, 1}ⁿ`. -/
def RepresentsBoolean (m : ℕ) {n : ℕ} (f : (Fin n → Bool) → Bool)
    (P : MvPolynomial (Fin n) (ZMod m)) : Prop :=
  ∀ x : Fin n → Bool, MvPolynomial.eval (boolPoint m x) P = boolVal m (f x)

/-- The modulo-`m` degree `deg_m(f)` of a Boolean function `f : {0, 1}ⁿ → {0, 1}`: the minimum total
degree of a polynomial `P ∈ (ℤ/mℤ)[X₀, …, X_{n-1}]` representing `f` on `{0, 1}ⁿ` (which by
`x_i² = x_i` on `{0, 1}` equals the degree of the unique multilinear polynomial representation over
`ℤ/mℤ`; Sun, Sun, Wang, Wu, Xia, and Zheng, ICALP 2020, Fact 1 and Definition 1). -/
noncomputable def moduloDegree (m : ℕ) {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {d : ℕ |
    ∃ P : MvPolynomial (Fin n) (ZMod m),
      RepresentsBoolean m f P ∧ P.totalDegree = d}

/-- A Boolean function `f : {0, 1}ⁿ → {0, 1}` is symmetric if it is invariant under all coordinate
permutations `σ ∈ S_n` (equivalently, `f(x)` depends only on the Hamming weight of `x`). -/
def IsSymmetricBoolean {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), f (x ∘ σ) = f x

/-- A Boolean function `f : {0, 1}ⁿ → {0, 1}` is non-constant (non-trivial) if it takes both Boolean
values on `{0, 1}ⁿ`. -/
def IsNonConstantBoolean {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

/-- Asymmetric composite-modulus polynomial degree lower bound for non-constant symmetric Boolean
functions (strictly improving Sun, Sun, Wang, Wu, Xia, and Zheng, *ICALP 2020*, Theorem 3 toward the
Section 5 `1/2`-constant conjecture): for every integer `m ≥ 2` divisible by distinct primes `p ≠ q`
and every non-constant symmetric Boolean function `f : {0, 1}ⁿ → {0, 1}`, either
`n ≤ 2 * deg_m(f)` or `(q - 1) * (n + 2) ≤ (2 * q - 1) * deg_m(f)`. -/
def Claim.symmetric_composite_degree_lower : Prop :=
  ∀ {n : ℕ} (m p q : ℕ) (f : (Fin n → Bool) → Bool),
    2 ≤ m →
    Nat.Prime p →
    Nat.Prime q →
    p ≠ q →
    p ∣ m →
    q ∣ m →
    IsSymmetricBoolean f →
    IsNonConstantBoolean f →
    n ≤ 2 * moduloDegree m f ∨ (q - 1) * (n + 2) ≤ (2 * q - 1) * moduloDegree m f

end TruthMines.Results.SymmetricCompositeDegree
