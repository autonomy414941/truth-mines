# Audit of arXiv:2612.02284v1

Target: H. Pasten, "A bound related to the abc conjecture", arXiv:2612.02284v1
(1 December 2026). Line numbers refer to the TeX file `abc261201.tex` of the arXiv
e-print (600 lines, SHA-256 `aa846c61d4ec532b…`; e-print archive SHA-256
`b5052af7433c7229…`).

## Verdict

Theorem 1.1 (`log log c ≪ log R / log log R`) is proved, given the cited bound for the
product of valuations, after the seven small repairs listed below. No repair changes the
argument. We found no gap, no hidden assumption and no failing inequality beyond them.

What the verdict rests on:

- our own line-by-line reading, recorded in the ledger below;
- two blind referee reads of the TeX source by models of other vendors, which were given
  only the paper and were asked to find errors (GPT-6.2 Sol, reasoning effort high;
  Gemini 4 Neon, self-reported effort XHigh). Both returned "proved after listed
  repairs". Their lists agree with ours except for wording slips;
- exact computations for Lemma 2.1 and for the determinant of Lemma 3.1 on small data
  (`verify_injectivity.py`, `verify_height_determinant.py`);
- an independent re-derivation of Section 5 with all constants explicit (`proof.md`,
  Theorem 1), which reproduces the paper's conclusion;
- a later read of this whole folder by GPT-6.2 Sol (reasoning effort high), which checked
  fourteen ledger rows against the TeX. It confirmed the three REPAIR rows and found two
  errors in an earlier version of this ledger: a slip wrongly attributed to the abstract,
  and the missing row for line 281. Both are corrected here.

What the verdict does not cover: the proof of the cited bound itself (Pasten, "Shimura
curves and the abc conjecture"). We read its statement and nothing more.

## Dependencies of the proof

| input | where used | status |
| --- | --- | --- |
| Lemma 2.1 (injectivity) | lines 362–365, twice | proved in the paper, lines 308–324; checked |
| Erdős–Turán inequality | line 412 | classical; we did not read the 1948 paper. `proof.md`, Lemma F proves a weaker count that suffices, with no outside input |
| prime number theorem | line 514 | classical. `proof.md`, Lemma P replaces it by an elementary count |
| `∏_{p ∣ R} v_p(abc) ≪ R³` | lines 470–479 | cited from Pasten, J. Number Theory 254 (2024). arXiv:1705.09251v4 states `∏ v_p(abc) < K_ε rad(abc)^{8/3+ε}` (TeX lines 375–378 and 3510–3519). Not checked by us |
| finiteness of the triples with a given radical | line 281, used at lines 455–459 | classical (S-unit equation); also a consequence of the bounds quoted at lines 244–248. Not needed in `proof.md` |
| Zhang's preprint | lines 248–252, 300, 569 | motivation only. No statement of it is used in the proof |
| Stewart–Yu, linear forms in logarithms | line 244 | context only. The proof uses no linear form in logarithms |

Two consequences of the product bound are used. The first is that the number of primes
`p ∣ ab` with `v_p(ab) > √A` is `o(m)` (line 479). The second is `log A ≪ W`, used at
line 509 (for `log X ≪ W`); it can be avoided (`proof.md`, Theorem 1, carries `A/d` and
`log d` inside a logarithm). Without the product bound the argument still gives a
subexponential bound with one more iterated logarithm (`proof.md`, Corollary 3).

## Ledger

Verdicts: OK (follows as written), SLIP (wording, typo or a harmless omission), REPAIR
(does not follow as written; the fix is local).

| lines | step | verdict | note |
| --- | --- | --- | --- |
| 216 | abstract | OK | States the result. |
| 252 | "`log log c ≤ o(log R)`" | SLIP | Should be `= o(log R)`. |
| 256–263 | Theorem 1.1 | OK | The two forms are equivalent. |
| 271–273 | multi-indices | SLIP | Defined with non-negative entries; lines 461, 494 and 519 use the notation `α^e` with negative entries. |
| 281 | finiteness for a fixed `R` | OK | The paper cites the S-unit equation. Finiteness also follows from each bound of the form `log log c ≪ log R` quoted at lines 244–248. It is used at lines 455–459: a sequence on which the bound fails has `R → ∞`. `proof.md` does not use it. |
| 293–298 | setup of Section 2 | SLIP | `V` depends on `v` as well as on `m, q, K`. |
| 308 | scaling of `P` | OK | Values of `P` on `Ω` have bounded denominators; some value is non-zero since `Ω` is Zariski dense. |
| 312–318 | functional `ℓ` | OK | For `j ≥ 0` with `j ≡ v·y (mod mq)` the point `((j − v·y)/(mq), y)` lies in `Ω`; every point of `Ω` occurs. |
| 320 | two presentations of `I` | OK | Both quotients map isomorphically to `F_q[u]/(u^m − 1)` by `T_i ↦ u^{m−i}`. This uses `v_i ≡ i (mod m)`. The control `v = (0, 0)` in `verify_injectivity.py` shows the lemma fails without it. |
| 322 | differences | OK | `(u^m − 1)^q = u^{mq} − 1` uses that `q` is prime (a prime power works over its prime field). Each difference lowers the weighted degree as stated. |
| 324 | `ℓ(I^K) = 0` and the spanning set | OK | Only `K ≥ D + q − 1` is needed. Monomials of the spanning set have `j ≤ K − 1` and `|y| ≤ K`, so they lie over `V`. |
| 341 | hypothesis `t > 0` | REPAIR | Section 5 only gives `t ≥ 0` (see line 498). The proof works for `t ≥ 0` without change. State `t ≥ 0`. One data set of `verify_height_determinant.py` has `t = 0`. |
| 343 | `O(m 2^m)` | SLIP | The constant is absolute; this should be said, as in Lemma 4.1. `proof.md`, Lemma H gives `3.1 (m+1) 2^m`. |
| 349–353 | sizes on `S` | OK | `0 ≤ x + v·y/(mq) < 2 + 2/m`, so `n ≥ 0` and `n + |y| ≤ 2K + 4`. |
| 355–360 | the rows | OK | |
| 362–365 | independence | OK | A relation gives `P + (const) z^n f^y G(y) = 0` on `S`. Then `P(x+1, y) − zP(x, y)` vanishes on `V`, its top part is `(1 − z)P_top`, so `P = 0`, and then `G = 0`. |
| 367–371 | divisibility | OK | In the sum of line 369, `(r, ν)` runs over all indices, not only those of weight `< D`. Subtracting the rows of weight `< D` leaves a row divisible by `Q^{D−|β|}`. Confirmed on six data sets by `verify_height_determinant.py`. |
| 373–385 | Hadamard and the conclusion | OK | Line 385 has the typo `N_!` for `N_1`. |
| 401–431 | Lemma 4.1 | OK | Given the Erdős–Turán inequality. The second moment, the `ℓ²` step and the count follow as written. |
| 453–467 | setup of Section 5 | OK | `(H − log 2)/W ≤ A ≤ H/log 2`. |
| 470–479 | large exponents | OK | Given the cited bound. `#{k : |e_k| > √A} ≤ (6W + O(1))/log A`. |
| 486–490 | `d`, `Q_0`, `G`, `M` | OK | `W ≤ log Q_0 ≤ H/d`. |
| 492 | boxes | OK | `|j e_k/A| < 1/(3m)` for `|e_k| ≤ √A`. |
| 494–498 | pigeonhole and the modulus `Q` | REPAIR | Two points are not said. `Q ≥ 2`: it follows from `g ≤ M ≤ Q_0 e^{−G}`, so `Q ≥ e^G`. And `t = log Q − G` can be `0`, which Lemma 3.1 as stated excludes. |
| 508–514 | choice of `q` | OK | The symbol for the exceptional set is also used for its size in Lemma 4.1. |
| 516–525 | points and `v_i` | OK | `|v_i| ≤ mq|λ_i| + 1/4 ≤ mq/2` holds because `|λ_i| < 1/4`, which needs `A ≥ 2`, true for large `R`. |
| 535 | range of `x + λ·y` | OK | The bound `2 + 2/m + K/(2mq) = 5/2 + 3/m` is sharper than the `4` that is used. |
| 539–543 | convex combination | REPAIR | As written the sentence is false when `|y| < K`: the sum divided by `K` is a convex combination of `0, δ_{0k}, …, δ_{m−1,k}`. And line 546 needs the range of `Σ_i y_i δ_{ik}`, not the one-sided bound of line 542. Fix: `0` and all `δ_{ik}` lie in one interval of length `1/m`, because `p_k(j_*)` and all `p_k(j_i)` lie in one box. So the range is at most `K/m`. |
| 544–556 | height and conclusion | OK | |

## The seven repairs

1. Line 341: replace `t > 0` by `t ≥ 0`.
2. Line 343: say that the implied constant is absolute.
3. Line 385: `N_1` for `N_!`.
4. Line 298: `V` depends on `m, q, K` and `v`.
5. Line 498: add "`Q ≥ e^G > 1`, so `Q ≥ 2`, and `t ≥ 0`".
6. Lines 539–543: include `0` in the convex combination and bound the range, as in the
   ledger.
7. Line 252: `= o(log R)` in place of `≤ o(log R)`.

## Observations that are not errors

- Lemma 2.1 holds with `K = D + q − 1`. In the cases computed, the least `K` for which
  the evaluation map is injective is `7, 10, 17, 9` for `(m, q) = (2,2), (2,3), (2,5),
  (3,2)` with `v_i = i`, while `D + q = 8, 12, 20, 10`.
- The paper states Theorem 1.1 without a value for `κ`. With its choices of parameters,
  the main terms of the bookkeeping of `proof.md`, Section 8 give the limsup coefficient
  `280`; we did not write out the lower order terms for those choices, so this number is
  our reading and is not proved. Corollary 5 there proves `11 log 2 < 7.63` from the same argument with other
  choices.
