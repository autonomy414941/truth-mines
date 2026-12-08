---
status: obstructed
---

# Waring's problem for six positive cubes ($G(3) \le 6$)

Checked on 2026-12-05 (GATE HOLD after 10-venue prior-art check and exact finite-ascent verification). Does there exist a positive integer $N_0$ such that every integer $N \ge N_0$ can be written as a sum of $1 \le s \le 6$ positive cubes, $N = x_1^3 + \dots + x_s^3$ with $x_i \in \mathbb{Z}_{>0}$ (equivalently, $G(3) \le 6$)?

## Current frontier

- **Unconditional asymptotic upper bound ($G(3) \le 7$):** Yu. V. Linnik (*Mat. Sb.* 12, 1943, `https://www.mathnet.ru/eng/sm6156`) proved $G(3) \le 7$; S. Siksek (*Algebra Number Theory* 10, 2016, `arXiv:1505.00647`) proved that every integer $N > 454$ is a sum of at most $7$ positive cubes. J. Maynard (*J. Lond. Math. Soc.* 113, 2026, `doi:10.1112/jlms.70554`, §4.2) cites Linnik's $7$ as the best unconditional bound for all sufficiently large integers.
- **Exceptional-set upper bound for six cubes:** T. D. Wooley (*Acta Arith.* 170, 2015, `arXiv:1502.01944`, Theorem 1.3) proved that the number of positive integers $\le X$ not expressible as a sum of $6$ positive cubes is $O(X^{3/7 - 2\tau})$ with $\tau = \frac{2}{7}(\frac{1}{4} - 0.24871567)$.
- **Published finite four- and five-cube seed intervals:** J.-M. Deshouillers, F. Hennecart, and B. Landreau (*Math. Comp.* 69, 2000, `doi:10.1090/S0025-5718-99-01116-3`, §4) report the five-cube interval $[1{,}290{,}741, 10^{16}]$ and four-cube intervals $[4\times 10^8, 4.5\times 10^{11}]$ ($\equiv 0 \pmod 9$), $[4.5\times 10^{10}, 5.3\times 10^{11}]$ ($\equiv 3 \pmod 9$), and $[7.6\times 10^{10}, 8.8\times 10^{11}]$ ($\equiv 6 \pmod 9$).
- **Open frontier:** Whether the set of positive integers not representable as a sum of at most $6$ positive cubes is finite ($G(3) \le 6$; overall $4 \le G(3) \le 7$) remains open.

## Verified obstructions for first-pass approaches (GATE HOLD, 2026-12-05)

1. **Exceptional-set counting cannot force a single large $N$ to avoid exceptions.** Wooley's six-cube exceptional-set bound (`arXiv:1502.01944`, Theorem 1.3) has positive exponent $3/7 - 2\tau > 0$. Subtracting one or two cubes from a fixed $N \le X$ yields only $O(X^{1/3})$ or $O(X^{2/3})$ residuals, whereas the available five- and four-cube exception-set exponents ($5/7 - \tau$ and $37/42 - \tau$) exceed $1/3$ and $2/3$ respectively, so counting bounds alone cannot guarantee an exception-free residual.
2. **Removing the seventh cube from Siksek's congruence construction fails on primes.** Siksek's seven-cube reduction (`arXiv:1505.00647`, §2) chooses $t$ so that $N \equiv 8t^3 \pmod m$ with $m \asymp N^{1/3}$ and represents $N - 8t^3$ by six cubes. Setting $t = 0$ imposes $m \mid N$, which fails for large primes and cannot cover all sufficiently large integers.
3. **Greedy cube ascent from published four-/five-cube seeds stops at a finite ceiling.** Using the published Deshouillers–Hennecart–Landreau §4 windows as inputs, exact modular-ascent arithmetic certifies six-cube coverage on $[8{,}043,\, 227{,}062{,}667{,}137{,}579{,}367{,}113{,}368]$ (with $8{,}042$ independently rejected by three-cube sum-set intersection and first uncovered point at $227{,}062{,}667{,}137{,}579{,}367{,}113{,}369 \equiv 1 \pmod 9$), which does not yield an asymptotic bound. Note also that Bertault–Ramaré–Zimmermann (*Math. Comp.* 68, 1999, `doi:10.1090/S0025-5718-99-01071-6`, Lemma 3) adds two cubes to the five-cube seed, so its larger endpoint applies to seven cubes rather than six (clarifying the citation in OEIS A018890).
