# Transfer Krull positive semirings

This directory contains exact symbolic verification scripts and unit tests for the Graded Laurent Splitting Tower counterexample to Question 6.6 (`ques:mixed`) of Aaditya Bilakanti, Felix Gotti, Amrit Kandasamy, and Harold Polo, *On the bi-Krull property in positive semirings* (`arXiv:2611.38692v1`).

Question 6.6 asks whether a positive semiring $S$ with $(S, +)$ Krull and $S^\bullet = (S \setminus \{0\}, \cdot)$ transfer Krull must equal $\mathbb{N}_0$. The Graded Laurent Splitting Tower gives a negative answer by constructing $S \neq \mathbb{N}_0$ such that $(S, +)$ is a free commutative monoid and $S^\bullet$ is reduced and half-factorial.

## Files

- `verify_laurent_splitting.py` implements exact sparse multivariate Laurent polynomials over $\mathbb{Z}$ and sparse rational row reduction with `fractions.Fraction`. It uses only exact `int` and `Fraction` arithmetic, contains no `assert` statements, and raises `ValueError` on verification failures and invalid arguments.
- `test_verify_laurent_splitting.py` runs 14 `unittest` tests covering Laurent ring operations, exact division, sparse rational linear independence, splitting tower mechanics, Kainrath irreducibility and evasion checks, $\mathbb{N}_0[\sqrt{2}]$ atomicity checks, and boundary input validation.
- `prior-work.md` records the verbatim output of `tools/check_prior_art.py` across all eight venues for `2611.38692`, `bi-Krull`, and `transfer Krull positive semiring`.

## Verified claims

The script `verify_laurent_splitting.py` runs three independent verification suites:

1. **Graded Laurent Splitting Tower truncations.** Starting from $B_0 = \{1\}$ and $S_0 = \mathbb{N}_0$, the verifier constructs three finite tower prefixes:
   - A three-step tower that splits $4 = 2 \cdot 2$, $6 = 2 \cdot 3$, and $9 = 3 \cdot 3$. It verifies the closure identity $c_d c_e = c_{d+e} f^m$ on all 81 pairs $(d, e) \in [-4, 4]^2$ at each step (243 pairs total), verifies unique nonnegative integer decomposition of all 729 ordered pairwise basis products on $[-1, 1]^3$ inside the 125-element ambient basis on $[-2, 2]^3$ by both exact Laurent division and sparse rational row reduction, excludes all 249 nontrivial units $\pm y_0^{e_0} y_1^{e_1} y_2^{e_2} \neq 1$ in $[-2, 2]^3$, and checks the explicit witnesses $4 = (2 y_0)(2 y_0^{-1})$, $6 = (2 y_1)(3 y_1^{-1})$, and $9 = (3 y_2)(3 y_2^{-1})$ with $2 y_0 \notin \mathbb{N}_0$ and $\Omega = 1$ on every witness factor.
   - A four-step extension that splits $(2 y_0)^2 = (2 y_0)(2 y_0)$ at the fourth step. It verifies 81 closure pairs on $[-4, 4]^2$, checks all 6561 ordered pairwise basis products on $[-1, 1]^4$ inside a 675-element ambient basis, excludes all 161 nontrivial units in $[-1, 1]^4$, and checks the witness $(2 y_0)^2 = (2 y_0 y_3)(2 y_0 y_3^{-1})$ with $\Omega = 1$ on both factors.
   - A two-step non-monomial tower that splits $4 = 2 \cdot 2$ and then splits $5 + 2 y_0 + 2 y_0^{-1} = (1 + 2 y_0)(1 + 2 y_0^{-1}) \in S_1$. It verifies 162 closure pairs on $[-4, 4]^2$, verifies linear independence and unique nonnegative integer decomposition of all 625 ordered pairwise basis products on $[-2, 2]^2$ inside an 89-element ambient basis of multi-term Laurent polynomials, and excludes all 49 nontrivial units in $[-2, 2]^2$.
2. **Kainrath polynomial identities and splitting evasion.** For $K(x) = x^4 + 2x^3 - x^2 + 4x + 2$ from Section 2.3 and Example 6.5 of `arXiv:2611.38692v1`, the verifier checks $(x + 1) K(x) = x^5 + 3x^4 + x^3 + 3x^2 + 6x + 2$, checks $K(x)^2 = x^8 + 4x^7 + 2x^6 + 4x^5 + 21x^4 + 12x^2 + 16x + 4$, checks that both products have nonnegative integer coefficients, and checks the exact identity $8 K(x) = 8 x^4 + x (4x - 1)^2 + 31 x + 16$ that proves $K(x) \ge 2 > 0$ for every real $x \ge 0$. It proves that $K(x)$ is irreducible over $\mathbb{Z}$ by testing all 4 integer rational-root candidates ($\pm 1, \pm 2$) and all 20 monic quadratic divisor candidates over $\mathbb{Z}$. For one splitting step applied to $K(x)^2 = K(x) \cdot K(x)$ over $\mathbb{N}_0[x]$, it verifies 81 closure pairs on $[-4, 4]^2$, checks positivity of $a = y K(x)$ and $b = y^{-1} K(x)$ at 18 exact rational points $(x, y)$ with $x \ge 0$ and $y > 0$, checks 225 pairwise basis products across a 77-element ambient basis, confirms that $a \cdot b = K(x)^2$ lies in the split semiring while $K(x)$ has unique $x^2$ coordinate $-1$ and stays outside the semiring, and excludes all 17 nontrivial units $\pm y^d \neq 1$ for $d \in [-4, 4]$.
3. **Example 6.3 ($\mathbb{N}_0[\sqrt{2}]$) arithmetic and atomicity.** In exact $\mathbb{Z}[\sqrt{2}]$ arithmetic, the verifier checks $(1 + 2\sqrt{2})^3 = 25 + 22\sqrt{2} = (19 + 3\sqrt{2})(1 + \sqrt{2})$, checks $1 + (1 + \sqrt{2}) = (1 + \sqrt{2})\sqrt{2}$, and checks the norm identity $(-7)^3 = -343 = 343 \cdot (-1)$. Using proven exhaustive coefficient bounds cross-checked against exact norm division, it verifies that $1 + \sqrt{2}$, $1 + 2\sqrt{2}$, and $19 + 3\sqrt{2}$ are atoms of $\mathbb{N}_0[\sqrt{2}]^\bullet$ and that $25 + 22\sqrt{2}$ has exactly 4 ordered nontrivial two-factor decompositions.

## Running the verifier

Run the verification script and the unit test suite from the repository root:

```bash
python3 -B experiments/transfer-krull-positive-semirings/verify_laurent_splitting.py
python3 -B -m unittest discover -s experiments/transfer-krull-positive-semirings -p "test_*.py" -v
python3 -O -B -m unittest discover -s experiments/transfer-krull-positive-semirings -p "test_*.py" -v
python3 -B tools/check_records.py
```
