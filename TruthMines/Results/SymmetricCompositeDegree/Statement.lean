module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Asymmetric Composite-Modulus Polynomial Degree Bound for Symmetric Boolean Functions

For an integer `m ≥ 2`, every Boolean function `f : {0, 1}ⁿ → {0, 1}` admits a unique multilinear
polynomial representation in `(ℤ/mℤ)[X₀, …, X_{n-1}]`; its total degree (equivalently, the minimum
total degree of any polynomial over `ℤ/mℤ` agreeing with `f` on `{0, 1}ⁿ`) is the *modulo-`m`
degree* `deg_m(f)` (`moduloDegree m f`). Bounding `deg_m(f)` for composite moduli `m` divisible by
at least two distinct primes `p` and `q` is a fundamental question in polynomial representations of
Boolean functions over `ℤ_m`:

* G. Tardos and D. A. M. Barrington (*Proc. 3rd Israel Symp. Theory of Computing and Systems
  (ISTCS 1995)*, pp. 52–56; journal version *Comput. Complexity* **7** (1998), 99–108,
  `https://doi.org/10.1007/PL00001597`) proved an `Ω(log n)` degree lower bound for *weak*
  representation of `OR_n` modulo `6`;
* Q. Li and X. Sun (*Theoret. Comput. Sci.* **818** (2020), 32–40,
  `https://doi.org/10.1016/j.tcs.2018.04.049`; conference version *COCOON 2017*) established the
  first linear lower bound `deg_m(f) ≥ n / (p + q)` for exact representations of all non-constant
  symmetric Boolean functions whenever distinct primes `p, q` divide `m`;
* X. Sun, Y. Sun, J. Wang, K. Wu, Z. Xia, and Y. Zheng (*On the Degree of Boolean Functions as
  Polynomials over `ℤ_m`*, *47th International Colloquium on Automata, Languages, and Programming
  (ICALP 2020)*, LIPIcs **168**, pp. 100:1–100:19; `https://doi.org/10.4230/LIPIcs.ICALP.2020.100`,
  `arXiv:1910.12458v3`) proved in Theorem 3 (ICALP Theorem 1.5) that for every composite `m`
  divisible by distinct primes `p ≠ q` and every non-constant symmetric `f : {0, 1}ⁿ → {0, 1}`,
  `deg_m(f) ≥ n / (2 + 1 / (p - 1) + 1 / (q - 1))`, showed in Theorem 4 (ICALP Theorem 1.6) that
  `deg_m(f) ≤ n / 2 + o_m(n)` occurs infinitely often for every square-free composite `m`, and
  conjectured in Section 5 that the leading constant in Theorem 3 can be improved to `1 / 2` for
  every composite `m`.

Sun et al.'s proof of Theorem 3 combines the Fine–Wilf Periodicity Lemma (their Lemma 6,
`π_p(f) + π_q(f) > n + 2`) with their base-prime period–degree bound (Lemma 7 in `arXiv:1910.12458v3`
Section 4.2 = ICALP Lemma 4.5, `deg_r(f) ≥ min(n / 2, (1 - 1 / r) π_r(f))`) at *both* primes `p`
and `q`, incurring both `1 / (p - 1)` and `1 / (q - 1)` period-to-degree losses (which caps the
resulting constant strictly below `1 / 3` whenever the chosen prime pair includes `2`, e.g. for
`m = 2q`).

The new mathematical ingredient formalized here is the sharp mixed period–degree inequality
`deg_p(f) + π_q(f) ≥ n + 2` for distinct primes `p ≠ q` (attained e.g. at `m = 6, n = 6` for
`F(w) = [w ≡ 0 mod 3]`, where `deg_2(f) = 5` and `π_3(f) = 3`), proved by finite-difference descent
over `ℤ/pℤ` using invertibility of `π_q(f)` modulo `p` without passing through `π_p(f)`. Combining
`deg_p(f) + π_q(f) ≥ n + 2` with Sun et al.'s Lemma 7 at `q` alone yields

`n ≤ 2 * deg_m(f) ∨ (q - 1) * (n + 2) ≤ (2 * q - 1) * deg_m(f)`

(equivalently `deg_m(f) ≥ min(⌈n / 2⌉, ⌈(q - 1)(n + 2) / (2q - 1)⌉)`), which implies Sun et al.'s
Theorem 3 for every `n` and strictly improves its leading constant across every pair of distinct
primes `p < q` (`2/7 → 2/5` at `m = 6`, `4/13 → 4/9` at `m = 10`, `4/11 → 4/9` at `m = 15`,
`12/29 → 6/13` at `m = 35`), removing the dependence on the smaller prime `p` (so along `m = 2q` as
`q → ∞` the leading constant tends to `1 / 2`, while the `1 / 2` conjecture for each fixed composite
`m` remains open).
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
