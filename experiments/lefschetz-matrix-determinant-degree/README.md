# Lefschetz matrix determinant degree

This directory holds the exact pure-Python computational verifier and adversarial unit test suite accompanying the Lean 4 formalization in `TruthMines/LefschetzMatrixDeterminantDegree/` resolving Conjecture 3.7 (`\label{degree-conj}`) of Matthew Davidson Booth and Adela Vraciu (`arXiv:2612.00554v1`, *A family of matrices detecting the weak Lefschetz property for monomial almost complete intersections in three variables*).

For integer triples $(K, L, a_3)$ satisfying $K \ge 1$, $a_3 \ge 1$, and $K + a_3 \le L \le 2K$, set $\delta = L - K$ and $S = L - 2K + 2a_3 = \delta - K + 2a_3$. Conjecture 3.7 proposed that for $\varepsilon \in \{0, 1\}$,

$$\deg \det A^{(\varepsilon)}(t) = L^2 - a_3 \delta + \max(0, S - 3).$$

The true exact degree for all valid triples and both parities $\varepsilon \in \{0, 1\}$ is

$$\deg \det A^{(\varepsilon)}(t) = L^2 - a_3 \delta + \max_{0 \le k \le a_3} k(S - 3k),$$

which agrees with Conjecture 3.7 **if and only if $S \le 9$**.

## Scope of Lean vs Python

- The universal theorem for all valid integer triples $(K, L, a_3)$ with $K, a_3 \ge 1$ and $K + a_3 \le L \le 2K$ and both parities $\varepsilon \in \{0, 1\}$ is formalized in Lean 4 under `TruthMines/LefschetzMatrixDeterminantDegree/`.
- This Python verifier provides an independent, exact computational verification across all **84** valid triples with $1 \le K \le 7$ plus the two larger key witnesses $(8, 16, 8)$ and $(9, 17, 8)$ for both $\varepsilon \in \{0, 1\}$ (**86 triples**, **172 cases** total).

## Files

- `verify_lefschetz_matrix_determinant_degree.py` constructs $A^{(\varepsilon)}(t)$ directly from Equations `(left-side-entries)` and `(right-side-entries)` of `arXiv:2612.00554v1` and independently verifies:
  1. **Double Pascal unimodular reduction** $P_L A^{(\varepsilon)}(t) P_R = \widetilde{A}^{(\varepsilon)}(t)$ with $\det(P_L) = \det(P_R) = 1$ entrywise over $\mathbb{Q}[t]$ (scaled by $(2L)!$ into exact $\mathbb{Z}[t]$) across 7 representative triples / 14 cases spanning non-tie, tie, and counterexample regimes.
  2. **Exact determinant degree and signed leading coefficient** of $\det A^{(\varepsilon)}(t)$ across all 172 cases via exact modular evaluation at $D + 2$ points and Newton forward differences modulo two distinct large primes ($1000000007$ and $1000000009$, CRT-packed with exact single-prime fallback), cross-checked against direct exact `Fraction` (Bareiss elimination) polynomial interpolation over $\mathbb{Q}$ on 4 key triples / 8 cases including $(1, 2, 1)$, $(3, 5, 2)$, Paper Section 2 Example $(4, 7, 2)$, and the smallest counterexample $(5, 10, 5)$.
  3. **Exact scaled-by-8 integer dual potentials $(8u_i, 8v_j)$ and leading-term matrix $M_\infty$** across all 172 cases:
     - $8 \deg(\text{entry}) \le 8u_i + 8v_j$ on every entry of $\widetilde{A}^{(\varepsilon)}(t)$ and $\sum 8u_i + \sum 8v_j = 8 \cdot \text{true\_degree}$.
     - Exact Bareiss `Fraction` determinant $\det(M_\infty) \ne 0$, matching the modular and rational leading coefficients with exact sign.
     - **Non-tie regime (not ($S \ge 3$ and $S \equiv 3 \pmod 6$), 152 cases; note negative $S = -3$ such as $(6, 7, 1)$ has unique maximizer $k = 0$):** all 12 off-diagonal blocks of $M_\infty$ are identically zero (strictly block-diagonal) and $|\det(M_\infty)| = D_k > 0$ matches the closed-form factorial-Toeplitz product.
     - **Tie regime ($S \ge 3$ with $S \equiv 3 \pmod 6$, i.e., $S = 6k + 3$ for integer $k \ge 0$, 20 cases):** $|\det(M_\infty)| \in \{D_k + D_{k+1}, |D_{k+1} - D_k|\}$ and $D_{k+1}/D_k > 1$ matches the $m$-factor telescoping product ($m = a_3 - 2k - 1 \ge 1$) with common pair sum $L$ where every factor strictly exceeds $1$.
  4. **Exact classification:** $(\text{true\_degree} = \text{conjectured\_degree}) \iff (S \le 9)$ across all 172 cases.
  5. **Hardened report validation:** all 5 report dataclasses are `@_forbid_reinit(...) @dataclass(frozen=True, slots=True)` backed exclusively by exact `int`, `str`, `bool`, and canonical nested `tuple`s (canonical reduced `(num, den)` pairs for rationals), validate-and-detach before setting slots cleanly once, block `__setstate__`, `__init__` re-initialization, and direct `__post_init__` calls before mutating or replacing any slot, format type names safely without executing metaclass `__name__` properties, reject subclasses, `None` fields, out-of-bound parameters (`L > MAX_COMPUTATIONAL_L = 64`), and mismatched suite keys/shapes via a single-snapshot full-report cheap structural precheck pass (checking exact types before any tuple comparison) BEFORE any factorial, Bareiss, or interpolation work, harden public numeric helpers (two-pass `det_fraction_matrix` validating all rows/entries before `math.lcm`, `fraction_to_pair`, `compute_modular_interp_pair` requiring `degree_bound >= exact_det_degree`), snapshot slots once via `object.__getattribute__` into freshly detached copies, and independently re-verify every mathematical claim inside every validator — including running genuine two-prime modular interpolation (`compute_modular_interp_pair`) inside `validate_case_verification_result`. Uses exact built-in `int` and `fractions.Fraction` only, with zero float literals, zero `assert` statements, zero `dict` dataclass fields, and zero mapping proxies.
- `test_verify_lefschetz_matrix_determinant_degree.py` runs **23** `unittest` tests covering static AST hardening audits on both files, `__init__` / `__post_init__` / `__setstate__` re-initialization and slot-identity preservation across all 5 dataclasses, exact mathematical witnesses (Section 2 Example $(4, 7, 2)$, smallest counterexample $(5, 10, 5)$, $(6, 12, 6)$, $k^* = 3$ witness $(8, 16, 8)$, tie points $(3, 5, 2)$, $(6, 11, 5)$, $(9, 17, 8)$, negative-$S$ non-tie witness $(6, 7, 1)$ with $S = -3$, Double Pascal entrywise identity, factorial-Toeplitz Vandermonde determinant identity, and full $S \le 9$ iff classification), and adversarial forgery / boundary tests (`object.__new__` unset and `None` fields, forged mathematical claims on every validator, huge forged parameters $K = 10^{100}$ and trailing malformed cases rejected in the cheap precheck pass with zero heavy calls, evil `__eq__` probes in `dual.K` rejected before any comparison or mutation, two-pass `det_fraction_matrix` rejecting ragged/malformed matrices before `math.lcm`, hardened `fraction_to_pair` and `compute_modular_interp_pair` guards, `EmptyStrSub`, `BrokenOrderInt`, `IntEnum`, `SpoofedTuple`, hostile metaclass `__name__`, dataclass subclass rejection, `EvilEqProbe`, swapped/huge entries in `_validate_default_cli_report`, and a monkeypatched prebuilt report spy proving `main()` executes `compute_modular_interp_pair` all 172 times and detaches the output).

## Verified Suite Summary

| Metric | Count |
| --- | ---: |
| Valid triples verified ($1 \le K \le 7$ plus $(8, 16, 8)$ and $(9, 17, 8)$) | 86 |
| Total $(K, L, a_3, \varepsilon)$ cases ($\varepsilon \in \{0, 1\}$) | 172 |
| Non-tie strictly block-diagonal cases (not ($S \ge 3$ and $S \equiv 3 \pmod 6$)) | 152 |
| Tie cases ($S \ge 3$ with $S \equiv 3 \pmod 6$, i.e., $S = 6k + 3$, $k \ge 0$) | 20 |
| Conjecture 3.7 holds cases ($S \le 9$) | 154 |
| Counterexample cases ($S > 9$) | 18 |
| Maximum degree excess observed (`(8, 16, 8)`) | $+8$ |
| Double Pascal $\mathbb{Q}[t]$ entrywise witnesses | 14 |
| Direct exact $\mathbb{Q}$ polynomial interpolation witnesses | 8 |
| Unit and adversarial hardening tests | 23 |

### Counterexamples in the Verified Suite ($S > 9$, both $\varepsilon \in \{0, 1\}$)

| $(K, L, a_3)$ | $\delta$ | $S$ | $k^*$ | Regime | True deg | Conj. deg | Excess |
| --- | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| $(5, 10, 5)$ | 5 | 10 | 2 | Block-diagonal | 83 | 82 | $+1$ |
| $(6, 12, 5)$ | 6 | 10 | 2 | Block-diagonal | 122 | 121 | $+1$ |
| $(6, 12, 6)$ | 6 | 12 | 2 | Block-diagonal | 120 | 117 | $+3$ |
| $(7, 14, 5)$ | 7 | 10 | 2 | Block-diagonal | 169 | 168 | $+1$ |
| $(7, 13, 6)$ | 6 | 11 | 2 | Block-diagonal | 143 | 141 | $+2$ |
| $(7, 14, 6)$ | 7 | 12 | 2 | Block-diagonal | 166 | 163 | $+3$ |
| $(7, 14, 7)$ | 7 | 14 | 2 | Block-diagonal | 163 | 158 | $+5$ |
| $(8, 16, 8)$ | 8 | 16 | 3 | Block-diagonal | 213 | 205 | $+8$ |
| $(9, 17, 8)$ | 8 | 15 | 2 | Tie ($D_3/D_2 = 33/13$) | 243 | 237 | $+6$ |

### Tie Points in the Verified Suite ($S \ge 3$ with $S \equiv 3 \pmod 6$, i.e., $S = 6k + 3$, $k \ge 0$, both $\varepsilon \in \{0, 1\}$)

| $(K, L, a_3)$ | $\delta$ | $S$ | $k$ | $m = a_3 - 2k - 1$ | $D_{k+1}/D_k$ | True deg | Conj. deg | Conjecture holds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| $(3, 5, 2)$ | 2 | 3 | 0 | 1 | $3/2$ | 21 | 21 | Yes |
| $(4, 7, 2)$ | 3 | 3 | 0 | 1 | $2/1$ | 43 | 43 | Yes (Sec. 2 Example) |
| $(5, 9, 2)$ | 4 | 3 | 0 | 1 | $5/2$ | 73 | 73 | Yes |
| $(6, 11, 2)$ | 5 | 3 | 0 | 1 | $3/1$ | 111 | 111 | Yes |
| $(6, 9, 3)$ | 3 | 3 | 0 | 2 | $45/14$ | 72 | 72 | Yes |
| $(6, 11, 5)$ | 5 | 9 | 1 | 2 | $35/18$ | 102 | 102 | Yes |
| $(7, 13, 2)$ | 6 | 3 | 0 | 1 | $7/2$ | 157 | 157 | Yes |
| $(7, 11, 3)$ | 4 | 3 | 0 | 2 | $14/3$ | 109 | 109 | Yes |
| $(7, 13, 5)$ | 6 | 9 | 1 | 2 | $28/11$ | 145 | 145 | Yes |
| $(9, 17, 8)$ | 8 | 15 | 2 | 3 | $33/13$ | 243 | 237 | No ($+6$) |

## Running the Verifier and Unit Tests

Run both the CLI verifier and the unit test suite from the repository root under both `-B` and `-O -B`:

```bash
python3 -B experiments/lefschetz-matrix-determinant-degree/verify_lefschetz_matrix_determinant_degree.py
python3 -O -B experiments/lefschetz-matrix-determinant-degree/verify_lefschetz_matrix_determinant_degree.py
python3 -B -m unittest discover -s experiments/lefschetz-matrix-determinant-degree -p 'test_*.py' -v
python3 -O -B -m unittest discover -s experiments/lefschetz-matrix-determinant-degree -p 'test_*.py' -v
```
