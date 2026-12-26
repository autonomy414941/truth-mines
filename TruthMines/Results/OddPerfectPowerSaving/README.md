# A Polynomial Power-Saving Bound for the Largest Prime Factor of an Odd Perfect Number

Let $N$ be an odd perfect number ($\sigma(N) = 2 N$, $N$ odd), and let $P_1(N)$ denote its largest
prime factor. In [`prime_divisor_power_saving`](Main.lean) and
[`largest_prime_factor_power_saving`](Main.lean), we prove unconditionally that there exists an
absolute positive constant $C \in \mathbb{N}$ such that **every** prime divisor $q \mid N$—and in
particular $P_1(N)$—satisfies

$$
q^{163} \;\le\; C \, N^{54},
\qquad \text{i.e.,} \qquad
P_1(N) \;\ll\; N^{\frac{54}{163}} \;=\; N^{\frac{1}{3} - \frac{1}{489}}.
$$

## Comparison with Prior Literature

* **[Acquaah and Konyagin (2012)](https://doi.org/10.1142/S1793042112500935)** proved
  $P_1(N)^3 < 3 N$, establishing the $N^{1/3}$ upper-bound exponent for the largest prime factor of
  an odd perfect number (recorded as equation (1) in
  [Bibby, Vyncke, and Zelinsky (2021)](https://math.colgate.edu/~integers/v115/v115.pdf)).
  **[Brown (2016), Theorem 1](https://arxiv.org/abs/1602.01591)** proved $q < t$ for the Euler
  prime in $N = q^e t^2$, giving $q^3 < N$ when $e = 1$ (exponent $1/3$), and
  [`ecthelion2061-sys/odd-perfect-numbers-lean4`](https://github.com/ecthelion2061-sys/odd-perfect-numbers-lean4)
  improved the leading constant at exponent $1/3$ to $p < (\frac{263}{131} N)^{1/3}$ in general.
* **[Taylor (2026), Theorems 1.1–1.4](https://doi.org/10.5281/zenodo.24944828)** established
  power-saving bounds below $N^{1/(2j)}$ for $P_j(N)$ with $j \ge 2$ ($P_2(N)^{21} < 24576 N^4$,
  $P_3(N)^7 < 2 N$) and for prime products ($P_1 P_2 \ll N^{12/25}$), while retaining exponent
  $1/3$ ($P_1(N)^3 < 3 N$) for the largest prime factor $P_1(N)$.
  **[Xin (2026)](https://doi.org/10.5281/zenodo.25191347)** proved $p^5 < 64 N$ when $p^2 \parallel N$,
  leaving the multiplicity-one Euler prime at exponent $1/3$.
* **[`TruthMines.Results.OddPerfectCubicGap`](../OddPerfectCubicGap/README.md)** proved the
  stretched-exponential saving $q^3 \ll N \exp(-c (\log N)^{1/31})$ ($q^3 2^k \le 8192 N$ for
  $(512 k)^{31} \le \lfloor \log_2 N \rfloor$), leaving open whether a fixed polynomial power
  saving below $N^{1/3}$ holds.

The theorem `prime_divisor_power_saving` crosses the $1/3$ exponent barrier unconditionally with a
fixed polynomial power saving $\delta = 1/489$ ($54/163 < 1/3$).

## Proof Overview

If $v_q(N) \ge 2$, then $q^4 \le 2 N$ (`OddPerfectCubicGap.higher_power`), giving $q^{163} \le 2^{41} N^{54}$.
When $v_q(N) = 1$, $q$ is the Euler prime of $N$. Using [`Split`](../OddPerfectCubicGap/Accounting.lean),
choose a prime $r \mid N$ ($r \ne q$) whose geometric divisor sum $L(r, D) = 1 + r + \dots + r^m$
($m = v_r(N) \ge 2$ even, $D = m + 1 \ge 3$ odd) satisfies $L(r, D) = S q$. Writing
$N = q r^m U$, $v = v_r(q + 1)$, and $L(p, v_p(N) + 1) = k_p r^{a_p}$ ($r \nmid k_p$) for each
remaining prime $p \mid U$, set $W = \prod_{p \mid U} k_p$ and $A = (r - 1) S - 1$. The accounting
relations (`OddPerfectCubicGap.Budget`) give

$$
S W q^3 \;\le\; 8 N, \qquad r^v \;\le\; 2 S, \qquad W (r^D + A) \;=\; 2 (r - 1) r^v U,
$$

where every prime dividing $U$ has even exponent $\ge 2$. Since $m$ is even, $D = m + 1$ splits
into two complementary regimes:

1. **Long geometric sums ($D \ge 7$, i.e., $m \ge 6$ — [`LargeLengthAbc.lean`](LargeLengthAbc.lean)):**
   Let $g_0 = \gcd(r^D, A) = r^{v + w}$. Congruence modulo $r - 1$ extends `v_cost` to $g_0 \le 2 S$.
   Dividing $W (r^D + A) = 2 (r - 1) r^v U$ by $W g_0$ produces the coprime positive triple
   $$a + b = c, \qquad a = r^{D - v - w}, \quad b = \frac{A}{g_0}, \quad W r^w c = 2 (r - 1) U.$$
   Because $U$ is powerful ($\operatorname{rad}(U)^2 \le U$) and $r^w b \le g_0 b = A \le (r - 1) S$
   absorbs the $r^w$ factor from $U$, we obtain the exact integer inequality
   $$2 \bigl(\operatorname{rad}(a b c)\bigr)^2 \;\le\; r^5 S^2 W c.$$
   Applying the unconditional rational $abc$ bound
   ([`TruthMines.Core.NumberTheory.ABC.abc.variants.lt_constant_mul`](../../Core/NumberTheory/ABC/Main.lean))
   at $\varepsilon = 1/13$ yields $c^{12} \le K^{26} r^{70} S^{28} W^{14}$, hence
   $r^{12 D - 70} \le 2^{12} K^{26} (S W)^{40}$. Since $7 m \le 3 (12 D - 70)$ for all $m \ge 6$
   (with equality at $m = 6$, $D = 7$), this gives $q \le C_{\mathrm{abc}} (S W)^{54}$ uniformly
   for all $m \ge 6$.

2. **Short geometric sums ($D \in \{3, 5\}$, i.e., $m \in \{2, 4\}$ — [`SylvesterDeterminant.lean`](SylvesterDeterminant.lean), [`SmallLength.lean`](SmallLength.lean)):**
   If $v \ge 1$, then $r \le r^v \le 2 S$ implies $q \le 32 S^3 \le 32 (S W)^{54}$. If $v = 0$,
   then $\sum_{p} a_p = m$ and $\prod_{p} k_p \le W$, so by weighted pigeonhole some supplier
   $p^n \parallel U$ satisfies $k_p^m \le W^{a_p}$ ($1 \le a_p \le m$). In
   [`SylvesterDeterminant.lean`](SylvesterDeterminant.lean), the $(D + a_p) \times (D + a_p)$
   integer recurrence matrix encoding $W (r^D + S r - (S + 1)) \equiv 0 \pmod{\mu}$ and
   $C r^{a_p} - 1 \equiv 0 \pmod{\mu}$ has nonvanishing determinant for $|C| \ge 2$ by a discrete
   maximum principle over $\mathbb{Z}$, yielding $\mu \le (4 W S)^{a_p} (|C| + 1)^D$. Combining
   this bound at $\mu = p$ (for $k_p \ge 2$, paired with `periodic_box` for $k_p = 1$) and at
   $\mu = p^n$ ($C = k_p (1 - p)$, $|C| \ge 2$) substitutes $k_p^m \le W^{a_p}$ so the exponent
   $a_p$ cancels identically, giving $r^m \le 2^{173} S^{m(D+1)} W^{(2m+1)(D+1)}$ and hence
   $q \le 2^{174} (S W)^{54}$ (attained at $m = 4, D = 5$, where $(2m + 1)(D + 1) = 9 \times 6 = 54$).

Combining $q \le C_{\mathrm{split}} (S W)^{54}$ across both regimes with $S W q^3 \le 8 N$ gives
$q^{163} = q (q^3)^{54} \le 8^{54} C_{\mathrm{split}} N^{54}$.
