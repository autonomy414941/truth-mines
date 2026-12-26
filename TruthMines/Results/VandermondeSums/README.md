# Multi-band Vandermonde suffix kernels and an all-order asymptotic rate bound for binary subset-sum designs

Let $M$ binary columns of length $n$ distinguish every two different $h$-element subsets by their coordinatewise integer sums (`Tests h f` in [SubsetSumPacking.lean](../../Core/InformationTheory/SubsetSumPacking.lean), or `Design s f` in [SubsetSumFourier.lean](../../Core/InformationTheory/SubsetSumFourier.lean) for $h = 2s$). Equivalently, $n$ nonadaptive binary count tests identify any $h$ active items among $M$ candidates, which is the zero-error $h$-separable code model for the binary compositional multiple-access channel and implies the same upper bounds for binary $B_h$ codes and $h$-signature codes.

Write

$$
B(k) = \mathrm{base}(k) = \frac{4^k}{\binom{2k}{k}}.
$$

This directory introduces a discrete multi-band binomial suffix kernel of arbitrary half-width $m \ge 1$ on the $(2(s + m) + 1)$-point root-of-unity grid whose bit-flip $(2s)$-th moment evaluates in closed form via Vandermonde's identity (`EvenSums.central (s + m)`), derives rational closed-form rate upper bounds for all even and odd orders, certifies concrete base-$2$ records for orders $6$, $8$, $10$, and $15$, and proves a unified all-order quantitative asymptotic theorem eliminating the $+1$ additive constant of the classical binomial Shannon-entropy bound:

- Theorem `tests_asymptotic_rate` in [Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean), supported by [Asymptotic.lean](Asymptotic.lean)) proves that for **every integer $h \ge 3$** and every

$$
r > \frac{\ln(\pi h / 2) + 3 / \sqrt{h}}{2 h},
$$

all sufficiently large $n$ satisfy $M \le e^{n r}$ whenever `Tests h f` holds. In particular, $\limsup_{h \to \infty} \bigl(2 h\, R(h) - \ln(\pi h / 2)\bigr) \le 0$.

- Theorems `even_vandermonde_rate` and `odd_vandermonde_rate` in [Solution.lean](Solution.lean) (supported by [Rates.lean](Rates.lean)) prove that for every $s \ge 2$ and every half-width $m \ge 1$, the asymptotic rate in nats of `Design s f` (hence `Tests (2s) f`) is at most

$$
\mathrm{vandermondeEvenBound}(s, m)
= \max\left(
  \frac{\ln B(s)\, \ln B(m)}{s \bigl(\ln B(s) + 2 \ln B(m) - \ln B(s + m)\bigr)},\;
  \frac{\ln B(s + m) - \ln B(m)}{s}
\right),
$$

and the asymptotic rate in nats of `Tests (2s - 1) f` is at most

$$
\mathrm{vandermondeOddBound}(s, m)
= \max\left(
  \frac{\ln B(s)\, \ln B(m)}{(s - 1) \ln B(s) + (2s - 1) \ln B(m) - (s - 1) \ln B(s + m)},\;
  \frac{\ln B(s + m) - \ln B(m)}{s}
\right).
$$

- Theorems `six_design_rate`, `eight_design_rate`, `ten_design_rate`, and `fifteen_tests_rate` in [Solution.lean](Solution.lean) certify via integer logarithm bounds from [Core.InformationTheory.DyadicLog](../../Core/InformationTheory/DyadicLog.lean) that for all sufficiently large $n$:
  - $M_6(n) \le 2^{0.30949\, n}$ ($s = 3, m = 1$),
  - $M_8(n) \le 2^{0.255681\, n}$ ($s = 4, m = 1$),
  - $M_{10}(n) \le 2^{0.220373\, n}$ ($s = 5, m = 2$),
  - $M_{15}(n) \le 2^{0.16507\, n}$ ($s = 8, m = 2$).

## External literature and comparison

[D'yachkov, Section 5.1.1](https://arxiv.org/pdf/1401.7505#page=45) poses improving upper bounds on zero-error adder designs, and [D'yachkov, Polyanskii, Shchukin and Vorobyev, Proposition 1 and Section III.F](https://arxiv.org/pdf/1701.06085#page=5) highlight improving the large-$h$ Shannon-entropy upper bound on $h$-separable codes for the binary compositional channel. In [Fan, Gu, Hachimori and Miao, Lemma 3.4 and Theorem 3.5](https://arxiv.org/pdf/1905.10180#page=8), the best published upper bounds for binary $B_h$ codes and $h$-signature codes use D'yachkov–Rykov's 1981/1983 recurrence up to $h = 10$ ($0.3640$ bits at $h = 6$) and fall back for all $h \ge 11$ to the binomial Shannon-entropy bound $H(\mathrm{Bin}(h, 1/2))/h$, whose large-$h$ expansion is

$$
\frac{H(\mathrm{Bin}(h, 1/2))}{h} \ln 2 = \frac{\ln(\pi h / 2) + 1}{2 h} + O(h^{-3}) \quad \text{nats}.
$$

In earlier directories of this repository, the Gaussian suffix-variance bounds [EvenSums](../EvenSums/README.md) and [OddSums](../OddSums/README.md) reduced the heuristic asymptotic constant from $+1$ to $+1/2$ (an explanatory remark not formalized in Lean), while [FourGap](../FourGap/README.md) and [OddCosine](../OddCosine/README.md) used single-band $|d| \le 1$ kernels to obtain sharp bounds at $h = 4$ ($0.3994026$ bits) and $h = 5$ ($0.356262$ bits) — noting in [OddCosine](../OddCosine/README.md) that single-band kernels hit the pure-suffix corner and lose to wider windows by $h = 15$ ($0.174527$ vs. $0.174225$ bits), leaving multi-band positive trigonometric kernels open.

The table below gives numerical evaluations in bits (rounded upwards); Lean formally verifies the general closed-form bounds for all $s \ge 2, m \ge 1$, the unified all-order bound `tests_asymptotic_rate` for all $h \ge 3$, and the four concrete bounds marked with bold entries.

| Order $h$ | Binomial entropy / $h$ | Gaussian bound ([EvenSums](../EvenSums/README.md) / [OddSums](../OddSums/README.md)) | Single-band ([OddCosine](../OddCosine/README.md)) | Multi-band Vandermonde (`m`) |
| :--- | ---: | ---: | ---: | ---: |
| $6$ ($s = 3$) | $0.388894$ | $0.325450$ | — | **$0.309490$** ($m = 1$) |
| $8$ ($s = 4$) | $0.318025$ | $0.269566$ | — | **$0.255681$** ($m = 1$) |
| $10$ ($s = 5$) | $0.270643$ | $0.231554$ | — | **$0.220373$** ($m = 2$) |
| $12$ ($s = 6$) | $0.236544$ | $0.203828$ | — | $0.192637$ ($m = 2$) |
| $13$ ($s = 7$) | $0.222804$ | $0.193239$ | $0.186529$ | $0.184012$ ($m = 2$) |
| $15$ ($s = 8$) | $0.199995$ | $0.174225$ | $0.174527$ | **$0.165070$** ($m = 2$) |
| $20$ ($s = 10$) | $0.160387$ | $0.140656$ | — | $0.131195$ ($m = 2$) |

## Proof outline

1. **Discrete binomial phase kernel and Vandermonde moment ([Kernel.lean](Kernel.lean))**:
   On `Grid (s + m)` $= \mathrm{Fin}(2(s + m) + 1)$ with primitive root $\zeta_j = e^{2 \pi i j / (2(s + m) + 1)}$, set

$$
p_{s,m}(j) = \frac{\|\zeta_j + 1\|^{2m}}{(2(s + m) + 1)\binom{2m}{m}} \ge 0.
$$

   Expanding $(\zeta_j + 1)^{2m} \zeta_j^{-m} = \sum_{r=0}^{2m} \binom{2m}{r} \zeta_j^{r - m}$ and applying `EvenSums.orthogonal` on `Grid (s + m)` (since $a + r \le s + 2m \le 2(s + m)$ and $c + m \le 2(s + m)$ for all $0 \le a, c \le s$) shows that $\sum_j p_{s,m}(j)\, \zeta_j^a \overline{\zeta_j^c} = K_m(a - c) = \binom{2m}{m + a - c}/\binom{2m}{m}$ for $|a - c| \le m$ and $0$ otherwise (`fourier_kernel`). Summing any injective slice of `binomKernel s m` gives at most $\sum_{r=0}^{2m} \binom{2m}{r}/\binom{2m}{m} = B(m)$ (`sum_binomKernel_le`), while the $(2s)$-th bit-flip moment collapses directly via `EvenSums.central (s + m)`:

$$
\sum_{j : \mathrm{Grid}(s + m)} p_{s,m}(j)\, \|\zeta_j + 1\|^{2s}
= \frac{1}{(2(s+m)+1)\binom{2m}{m}} \sum_{j : \mathrm{Grid}(s + m)} \|\zeta_j + 1\|^{2(s + m)}
= \frac{\binom{2(s+m)}{s+m}}{\binom{2m}{m}}
= 4^s \frac{B(m)}{B(s + m)}.
$$

2. **Joint prefix-suffix Fourier moments and constant-factor repetition absorption ([Moments.lean](Moments.lean))**:
   For an $a$-bit prefix $f$ and $b$-bit suffix $g$, weighting prefix collisions $u \in \mathrm{hits}(s, f)$ by $\prod_{k=1}^b K_m(\Delta g_k(u))$ gives a nonnegative $(2s)$-th Fourier moment `VQ s m f g` invariant under bit flips on all $a + b$ coordinates. Averaging over all $2^{a+b}$ masks and applying Jensen's inequality gives

$$
M^{2s} B(m)^b \le B(s)^a B(s + m)^b\, \mathrm{VQ}_{s,m}(f, g).
$$

   Because every probe character has unit modulus and $\sum_j p_{s,m}(j) = 1$, factoring out any repeated pair of slots bounds $\sum_{u \in \mathrm{bad}(s, f)} w_m(g, u)$ via $(2s - 2)$-nd moment absorption with **no growing $b$-factor** (`VQ_bad`).

3. **Colored packing and unified prefix-suffix balancing ([Rates.lean](Rates.lean))**:
   Combining `VQ_bad` at $d = 2$ with `EvenSums.multiplicity` (for even orders $2s$) and `OddSums.packing_for_item` at a fixed omitted slot (for odd orders $2s - 1$) bounds $\mathrm{VQ}_{s,m}(f, g)$ on injective tuples by $2 (2s)^{2s} B(m)^b$ and $2 (2s)^{2s} M B(m)^b$, respectively. Strict submultiplicativity $B(s + m) < B(s) B(m)$ (`base_add_lt_mul`) ensures a positive denominator in the interior balance point and handles the pure-suffix corner $a = 0, b = n$ uniformly (`vandermonde_split`).

4. **Wallis bounds and all-order asymptotics ([Asymptotic.lean](Asymptotic.lean))**:
   The multiplicative recurrence $B(k + 1) = B(k) \frac{2k + 2}{2k + 1}$ yields both the telescoping bound $\ln B(s + m) - \ln B(s) \le \frac{m}{2s + 1}$ and the exact identity $B(k)^2 = (2k + 1) W_k$ in terms of Mathlib's Wallis product `Real.Wallis.W`, giving $\pi k < B(k)^2 \le \pi(k + 1/2)$. Choosing $m = \lfloor \sqrt{s} \rfloor + 1$ forces $2 \ln B(m) > \ln B(s + m)$ for every $s \ge 2$, placing both even and odd orders in the interior regime and bounding $2 h\, R(h)$ above by $2 \ln B(s) + 2(\ln B(s + m) - \ln B(s)) \le \ln(\pi h / 2) + 3 / \sqrt{h}$ for every $h \ge 3$.
