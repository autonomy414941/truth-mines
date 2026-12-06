# Szpiro's conjecture: the Atkin–Lehner quotient in the modular degree bound

For an elliptic curve `E` over `Q` with conductor `N`, minimal discriminant `Δ_E` and
Faltings height `h(E)`, Szpiro's conjecture asks for `log |Δ_E| ≤ (6 + ε) log N + O_ε(1)`.
The best unconditional bounds are exponentially weaker. On 15 September 2026 H. Pasten
posted arXiv:2609.17390v1 with `h(E) ≪ N log log N` for all `E`, and `h(E) ≪_S N` for `E`
semistable outside a finite set `S`; recall `log |Δ_E| ≤ 12 h(E) + 16`.

This folder improves both bounds for conductors with many prime factors, and removes
`log log N` and the semistability condition for all conductors.

## Reusable core and next barrier

- **Reusable verified machinery.** (1) `modular_symbols.py`: self-contained exact-arithmetic weight-2 modular symbols for `Γ_0(N)` computing `H_1(X_0(N), Z)`, Hecke operators `T_p`, Atkin–Lehner involutions `w_Q`, and modular degrees cross-checked against Cremona's `ecdata` across 137 classes (`optimal_curve_degrees.txt`); (2) Theorem 1 (`δ | |W'| ∏_{c ∈ C'} η(c)`) and Remark 3.2 (`δ | |W| ∏_{c ∈ C_τ} η(c)`) for factoring out Atkin–Lehner quotients inside Pasten's congruence-modulus framework; (3) Lemma 4.2 + Remark 6.2 (multi-prime Fejér kernel joint-multiplicity reduction requiring only `|R(n)| ≤ C n^A N^{1−η}` from Petrow `arXiv:1710.09869v3` Theorem 1.1).
- **Exact remaining barrier / next rung.** (1) Combine Atkin–Lehner quotients with Shimura curves `X_0^D(M)` (`D > 1`) for the joint `φ(D)` and `2^{−ω(N)}` saving; (2) prove uniform `Σ_{w ≠ 1} |Tr(w | V)| = o(g)` in Remark 3.2 to halve the leading constant `1/12` to `1/24`; (3) compute explicit effective constants from an effective trace error term; (4) break the `O(N)` prime-power conductor barrier (where `|W'| ≤ 2`) or stack `h(E) ≪ N (3/4)^{ω(N)} log(ω(N)+2)` into effective Mordell / height applications.

## Results

Statements are in `statement.md`, proofs in `proof.md`.

- **Theorem 1.** Let `W'` be the group of Atkin–Lehner involutions of `X_0(N)` that fix
  the newform of `E`; its order is `2^{ω(N)}` or `2^{ω(N)−1}`. The modular degree divides
  `|W'|` times the product of the congruence moduli of the Hecke eigen-systems that
  survive on the quotient curve `X_0(N)/W'`. There are fewer than `ψ(N)/(6 · 2^{ω(N)})` of
  them. Pasten's bound uses all systems of level `N`: at most `ψ(N)/12`, and about `N/12`
  for squarefree `N`.
- **Lemma 4.2.** A bound for the number of eigenforms of level `N` with prescribed
  eigenvalues at `r` small primes: `(ψ(N)/12)(8/K)^r` plus a term of size `N^{2/3+ε}`,
  with `K` about `log N/(3 r log ℓ_r)`. With four primes it makes the systems that agree
  with `E` at those primes negligible.
- **Theorem 3.** For `N ≥ N_ε`,
  `h(E) ≤ (1/12 + ε)(ψ(N)/2^{ω(N)}) Λ(N)`, where `Λ(N) = log(4√ℓ_4(N))` if
  `2^{ω(N)} ≤ (log N)^2` and `Λ(N) = log N` otherwise; `ℓ_4(N)` is the fourth prime not
  dividing `N`.
- **Corollary 4.** `h(E) ≤ C N (3/4)^{ω(N)} log(ω(N) + 2)` for every `E` over `Q`. So
  `log |Δ_E| ≪ N` for all `E`, and `log |Δ_E| = o(N)` when `ω(N) → ∞`.
- **Comparison.** Pasten's bound is a constant times `M φ(D) log ℓ`, which is at least
  `φ(N) log 2` for every choice he allows. Corollary 4 is at most
  `C_2 (15/16)^{ω(N)} log(ω(N) + 2) φ(N)`, so it is `o(φ(N))` when `ω(N) → ∞`. Pasten's
  bound is already `o(N)` along some sequences, with a saving of at most `O(log log N)`.
- **Corollary 5.** For a bounded number of prime factors the bound has the order `N` of
  Pasten's bound. We do not claim a better constant there; his constant is not stated,
  and his bound may be the smaller one.

## What is not achieved

- No `o(N)` for all curves. For prime power conductors the order stays `N`, and when
  `|W'| = 1` the quotient curve saves nothing.
- No power saving `N^{1−δ}` and no subexponential bound. The saving is `2^{ω(N)}`, which
  is at most `N^{O(1/log log N)}`.
- Nothing on Shimura curves, and nothing new for Frey curves, where far better bounds
  are known.
- No explicit constants.

## Status of the proof

The proofs rest on statements that we cite and did not re-prove.

- Three come from Pasten's paper on Shimura curves: the congruence property of `η`, the
  bound `log η(c) < #c (log N + 4 log N/log log N)`, and `h(E) ≤ ½ log δ + 9`. Theorem 1
  uses none of them; Theorems 2 and 3 and the corollaries use them. Section 1 of
  `proof.md` also takes its set-up from that paper: the subvarieties `B_c` of the
  Jacobian and the description of the modular degree. The bound `2√ℓ` for Hecke
  eigenvalues at a prime `ℓ` is used as a standard fact.
- Lemma 4.2 uses the trace estimate of Serre and of Conrey, Duke and Farmer for `T_n`
  with `gcd(n, N) = 1`. We read it only as quoted in Petrow's paper, because the
  publisher's site refused the download of Serre's paper.
- Theorem 3 and Corollaries 4 and 5 need less: any bound `C n^A N^{1−η}` for the error
  term of the trace is enough, and Theorem 1.1 of Petrow's paper gives one (`proof.md`,
  Remark 6.2). We read that theorem at its source and did not check its proof.

No specialist has checked the argument. See "Review" below for the machine reviews.

## How new is this

- The search in `prior-work.md` found no bound for `h(E)` or for the modular degree that
  uses the Atkin–Lehner quotient. Pasten's three papers that we read do not use
  Atkin–Lehner involutions.
- The ingredients are standard: the compatibility of the modular parametrization with
  Atkin–Lehner involutions is classical, and Lemma 4.2 is the usual Fejér kernel
  argument for several primes at once. The combination is what we add.
- We cannot rule out that specialists know this.

## Files

| file | content |
| --- | --- |
| `statement.md` | the statements, and what is not proved |
| `proof.md` | proofs of Lemma 1.4, Lemma 2.1, Theorem 1, Proposition 3.1, Lemma 4.2, Theorems 2 and 3, Corollaries 4 and 5 |
| `literature-notes.md` | what was read, with line numbers, and what was cited without being opened |
| `prior-work.md` | unedited report of `tools/check_prior_art.py`, run before the work |
| `modular_symbols.py` | weight 2 modular symbols for `Γ_0(N)` with exact arithmetic: `H_1(X_0(N), Z)`, Hecke operators, Atkin–Lehner involutions |
| `verify_degree_divisibility.py` | Theorem 1, Proposition 3.1 and Remark 3.2 on every rational newform of level 11 to 100; comparison with the table |
| `optimal_curve_degrees.txt` | 137 isogeny classes with a Weierstrass equation and the modular degree, from Cremona's ecdata |
| `verify_multiplicity_kernel.py` | the kernel and the trace inequality of Lemma 4.2 on real Hecke operators, the elementary inequalities, a comparison table |
| `test_verifiers.py` | unit tests |

## Reproduce

Python 3 with the standard library only. Run from this folder.

```
python3 -E -B -O verify_degree_divisibility.py   # about 25 s
python3 -E -B -O verify_multiplicity_kernel.py   # about 5 s
python3 -B -m unittest test_verifiers            # 22 tests
```

Each verifier prints one line per check and ends with `RESULT: PASS`, exit code 0.
`verify_degree_divisibility.py --large` adds thirteen levels from 102 to 210 with three or
four prime factors and takes about four minutes more.

What the programs test, and what they do not:

- `verify_degree_divisibility.py` computes, for the 93 rational newforms of level 11 to
  100, the modular degree (as the square root of a lattice index), the group `W'`, the
  genus of the quotient, and the product of the differences `a_p(f) − a_p(g)` over the
  systems `g` on the quotient. The degree divides `|W'|` times that product in all 93
  cases, both for one prime and for the first separating prime of each system. Without
  the factor `|W'|` the divisibility fails for 52 curves, and with `|W'|/2` for 48.
  At these small levels the gain is uneven. Take the greatest common divisor, over the
  primes below 30, of the products at one prime. With `W'` this bound is smaller than
  without `W'` for 51 curves and larger for 8, where the factor `|W'|` costs more than
  the quotient saves. It equals the degree for 53 curves.
- The same program compares itself with an outside table. Each of the 93 classes of
  `optimal_curve_degrees.txt` has the point counts of exactly one computed system at all
  primes below 30 not dividing `N`, every system is met, and the computed modular degree
  equals the degree of the table for every curve.
- The variant of Remark 3.2 (the whole group `W`, and only the systems with the signs of
  `f`) holds for all 93 curves; without the factor `|W|` it fails for 63 curves, and with
  `|W|/2` for 21. It is smaller than the bound with `W'` for 21 curves and larger for 45.
- For genus at least 2 (81 curves) no Atkin–Lehner involution other than 1 acts as the
  identity on homology. For genus 1 some do, at the levels 14, 15, 20, 21, 24 and 36;
  they are translations. That the group acts faithfully on the curve is proved in
  `proof.md`, Lemma 2.1(c).
- With `--large` the same checks pass for 137 curves in all, the 93 above and the curves
  at thirteen levels with three or four prime factors. For the 137 curves the bound with
  `W'` is smaller than the one without for 91, larger for 8, and equals the degree for
  81. Without the factor `|W'|` the divisibility fails for 91 curves, and with `|W'|/2`
  for 80. All 137 degrees and systems agree with the table.
- All of this tests Theorem 1 and Remark 3.2 at small level. It is not a proof.
- `verify_multiplicity_kernel.py` checks the cosine expansion and the positivity of the
  kernel on a grid, and the inequality (4.3), `K^r · multiplicity ≤ Σ traces`, of
  Lemma 4.2 on real Hecke operators for levels 11 to 60 with `K = 4` and `r = 1, …, 4`
  primes: 180 cases, 45 of them with `r = 4`, the number of primes that Theorem 3 uses.
  With a wrong operator for `2 cos kθ` the inequality fails in 119 cases. For `r ≤ 2` the
  right side is summed term by term from exact traces; for all `r` it is computed as the
  trace of a product of operators, and the two agree. The program checks
  `g − 1 < ψ(N)/12` and the other elementary inequalities for `N ≤ 3000`, and
  `p_n < n^2` for `2 ≤ n ≤ 430`, the primes below 3000. It does not test the final bound
  of Lemma 4.2 or the trace estimate (4.1), whose error term dominates at these levels,
  and it does not test Theorem 3, which is asymptotic.

## Review

The mathematics was read by a model of another vendor, four times. Each read was blind:
the reader got the text inside the prompt, no tools, no programs, and no assessment of
ours. The first three reads got `statement.md`, `proof.md` and `literature-notes.md`; the
fourth got Sections 4 to 6 of `proof.md`. The model name and effort are the model's own
report.

| what | reader | outcome |
| --- | --- | --- |
| first version of the three documents | Gemini 4 Neon, self-reported effort XHigh | "correct after listed repairs". One major finding: we had copied the trace estimate (4.1) without the character value in its main term and stated it for all `n`; that statement is false (for example `N = 2q`, `n = 4`). The proofs use it only for `n` prime to `N`, where it is right as quoted, so no result changed. Seven minor findings: the order of the inclusions in Lemma 2.1(a); the link between the matrices and the moduli description, and that the involutions are defined over `Q`; standard facts of Section 1 not spelled out; the hypothesis of Lemma 4.2; the range of (1.2); the wording of Corollary 5; small points. All were applied |
| second version, after those repairs | Gemini 4 Neon, self-reported effort Extra High | "correct after listed repairs"; no fatal or major finding. Asked to test (4.1) against the Eichler–Selberg trace formula as it knows it, the reader reported that (4.1) holds for `n` prime to `N` with `C_0 = 13/12`. That derivation is the reader's, it is not in this folder, and we did not check it against a source. Nine minor findings: correspondences that agree outside a finite set need an argument to be equal; the descent of `w_Q` to `Q`; (4.1) is cited from a secondary source; "eigenbasis" in Lemma 4.2 of `statement.md`; what is counted by "about `N/12`"; a sentence on Shimura curves that understated `φ(D)/ψ(D)`; "the best bound" without "for general `E`"; the comparison of constants with Pasten in Corollary 5; small points. All were applied, except that the primary sources of (4.1) remain unopened |
| third version; the task named the passages added since: Remarks 3.2 and 6.2, the rewritten end of Lemma 2.1(d) and (2.2), the comparison with Pasten | Gemini 4 Neon, self-reported effort XHigh | "correct after listed repairs"; no fatal or major finding. Seven minor findings: the variant in `statement.md` did not exclude the class of `f`; one sentence of Remark 3.2 described the dropped classes wrongly for oldforms; the conditional claim of Remark 3.2 needs uniformity in the sign character; the wording of the comparison display for `ω(N) = 1`; "with `D > 1`" in Corollary 5 of `statement.md` was too narrow; the count of cited statements was too low; small points. All were applied. Two citations of Pasten's paper were replaced by arguments in `proof.md`, as the reader proposed |
| three passages changed after the third read started: the paragraph of Remark 6.2 that applies Petrow's Theorem 1.1 (sent with the verbatim text of that theorem), the two replaced citations, the comparison display | Gemini 4 Neon, self-reported effort Extra High | "correct after listed repairs"; no fatal or major finding. Three minor findings: Remark 6.2 assumed its bound for all `n` and Petrow gives it for `n ≤ N`; the unspecified constant in the hypothesis of Petrow's theorem; the first sentence of the proof of Corollary 4 left out why the bound depends on `N` alone. All were applied |

The repairs to the last read are wording inside Remark 6.2 and Corollary 4; no model read
them afterwards. The programs were not given to any reader.

The referee reports are not part of this folder. No GPT model read this folder. No human
has checked it.
