---
status: obstructed
related:
  - singmaster-conjecture
---

# Singmaster's conjecture on binomial coefficient multiplicities

Checked on 2026-12-11. For an integer $t \ge 2$, let
$N(t) = \#\{(n, k) \in \mathbb{N}^2 : 1 \le k < n,\; \binom{n}{k} = t\}$ denote
the number of times $t$ occurs in Pascal's triangle. Singmaster ([Amer. Math.
Monthly 78, 1971](https://doi.org/10.2307/2316907)) proved $N(t) = O(\log t)$
and conjectured that $N(t) = O(1)$, asking whether $N(t) \le 8$ holds for all
$t \ge 2$ (with $N(3003) = 8$ via
$\binom{3003}{1} = \binom{78}{2} = \binom{15}{5} = \binom{14}{6} = 3003$ and
symmetry, alongside the infinite Fibonacci family of multiplicity $\ge 6$ found
by Lind, *Fibonacci Quart.* 6 (1968), 86–93, and Singmaster, *Fibonacci Quart.*
13 (1975), 295–298).

Successive unconditional upper bounds were obtained by Abbott, Erdős, and Hanson
(*Amer. Math. Monthly* 81 (1974), 256–261) and Kane (*Integers* 7 (2007), #A53,
$N(t) = O((\log t)(\log\log\log t)/(\log\log t)^3)$). Matomäki, Radziwiłł, Shao,
Tao, and Teräväinen ([Quart. J. Math. 73, 2022](https://doi.org/10.1093/qmath/haac012);
[arXiv:2106.03335](https://arxiv.org/abs/2106.03335)) proved that every $t \ge 2$
has at most $4$ solutions in the interior region
$\exp((\log n)^{2/3 + \varepsilon}) \le k \le n - \exp((\log n)^{2/3 + \varepsilon})$
for $n \ge n_0(\varepsilon)$, formalized in Lean 4 alongside $N(t) \le C(\log t)^{1/2}$
by Razeghi ([Zenodo 10.5281/zenodo.24758073](https://doi.org/10.5281/zenodo.24758073),
2026-12-02). Closing the remaining boundary strip
$2 \le k < \exp((\log n)^{2/3 + \varepsilon})$ and determining $\sup_{t \ge 2} N(t)$
remain open.

## Machine-verified reductions, finite census, and method obstructions (`TruthMines.SingmasterConjecture`)

- **Non-weakening boundary-strip equivalence and eventual $N(t) \le 8$ reduction**
  (`DefsAndColumnDecomposition.lean`):
  Fixed-column row monotonicity implies at most one left-half solution ($2k \le n$)
  per column $k \ge 1$, yielding the exact decomposition
  $N(t) = 2 \cdot \#\mathrm{strictLeft}(t) + \#\mathrm{central}(t)$, the parity
  characterization $\mathrm{Odd}(N(t)) \iff \exists m \ge 1,\; \binom{2m}{m} = t$,
  and for any boundary width $W : \mathbb{N} \to \mathbb{N}$ admitting an eventual
  interior bound $\#\mathrm{interior}_W(t) \le B_{\mathrm{int}}$, the exact
  equivalence between full Singmaster boundedness and uniform boundedness on the
  non-trivial boundary strip $2 \le k < W(n)$ (and symmetrically $n - W(n) < k \le n - 2$).
- **Sharpness of MRSTT's interior $4$-solution bound and pure-kernel $10^{10}$ / central-binomial census**
  (`FibonacciCollisionsAndInteriorSharpness.lean`,
  `TenBillionCutoffAndCentralBinomialCensus.lean`):
  The Lind–Singmaster infinite family
  $\binom{F_{2i+2} F_{2i+3}}{F_{2i} F_{2i+3}} = \binom{F_{2i+2} F_{2i+3} - 1}{F_{2i} F_{2i+3} + 1}$
  ($i \ge 1$) produces arbitrarily large integers $t$ with $\ge 4$ interior
  solutions under every sublinear boundary profile $W(n) \le n / 3$ ($n \ge n_0$)
  and $\ge 6$ total solutions, proving that the MRSTT constant $4$ is sharp, while
  the two-parameter falling-factorial identity (`arXiv:2106.03335`, Eq. (1.5))
  yields infinitely many arbitrary-gap collisions $(x)_\ell = (y)_m$ ($\ell > m \ge 1$)
  prior to division by $k!$. Across all $2 \le t \le 10^{10}$, pure-kernel
  division-free verification (`decide +kernel`) certifies $N(t) \le 8$,
  $\{t \in [2, 10^{10}] : N(t) \ge 5\} = \{120, 210, 1540, 3003, 7140, 11628, 24310\}$,
  uniqueness of $3003$ for $N(t) \ge 7$, $N(t) \notin \{5, 7\}$, and
  $N(\binom{2m}{m}) = 3$ for all $2 \le m \le 34$ ($\binom{68}{34} > 2.84 \times 10^{19}$).
- **Vinogradov–Korobov $2/3$-exponent concavity barrier and GRH $(\log n)^2$ barrier**
  (`MethodBarriersAndLocalObstructions.lean`):
  In the MRSTT non-Archimedean Kummer-carry method (`arXiv:2106.03335`, §4), a
  logarithmic prime scale $x = \log P \in (0, L]$ ($L = \log n$) must satisfy both
  $\eta \le c_{\mathrm{VK}} x^3 / L^2$ (non-trivial Vinogradov–Korobov saving) and
  $x - \log m + \eta \le c_{\mathrm{VK}} x^3 / L^2$ (dominating the $m / P$
  carry-window truncation loss). By strict concavity of
  $(x - \log m + \eta) L^2 - c_{\mathrm{VK}} x^3$ on $[\log m, L]$, **no**
  admissible prime scale exists whenever $c_{\mathrm{VK}} (\log m)^3 < \eta L^2$
  and $\log m < (1 - c_{\mathrm{VK}}) L + \eta$, with unique scale $x = x_0$
  ($P = m$) at the exact $2/3$-exponent threshold. Even under GRH square-root
  prime-sum cancellation $x / 2 - \log\log n$, the coupled inequalities
  $\eta \le x / 2 - \log\log n$ and $x - \log m + \eta \le x / 2 - \log\log n$
  admit **no** prime scale whenever $\log m < 2(\log\log n + \eta)$, leaving fixed
  and sub-quadratic boundary columns $2 \le m < (\log n)^2$ strictly out of reach
  of prime-scale Kummer equidistribution.
- **Universal all-moduli multi-column congruence obstruction**
  (`MethodBarriersAndLocalObstructions.lean`):
  Because $\binom{k! M u + b}{k} \equiv \binom{b}{k} \pmod M$ ($b \ge k$) and
  $M \mid \binom{k! M w}{k}$ ($w \ge 1$) for every column $k \ge 1$ and modulus
  $M \ge 1$, every finite Chinese Remainder congruence sieve modulo $M \ge 2$
  admits infinitely many targets $t = M v \ge 2$ having arbitrarily high strict
  left-half local solutions $\binom{n_k}{k} \equiv t \pmod M$ ($n_k \ge N_0$,
  $2k < n_k$) simultaneously across arbitrarily many columns $1 \le k \le R$, and
  lifts all four left-half columns $k \in \{1, 2, 5, 6\}$ of $t = 3003$ to
  arbitrarily high rows modulo every $M \ge 1$. Closing the fixed-column boundary
  regime therefore requires global Archimedean / Baker–Runge–Thue Diophantine
  height bounds across column pairs rather than pure prime-scale carry counting or
  finite modular sieving.
