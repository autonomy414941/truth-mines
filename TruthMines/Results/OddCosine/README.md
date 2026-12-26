# Discrete cosine kernels and an upper rate of 0.356262 bits for binary five-subset-sum designs

A binary count test reports how many of the chosen items belong to a specified
pool. For an odd order $h = 2s - 1 \ge 3$, an $h$-subset-sum design
distinguishes every two different $h$-element subsets of the items from the
vector of $n$ coordinatewise integer sums. Write $M_h(n)$ for the largest number
of items in such a design.

This directory constructs an explicit $(s + 2)$-point discrete cosine phase
distribution for every $s \ge 2$ whose characteristic kernel $K_s$ is supported
strictly on differences $|d| \le 1$, proves an exact Pascal sum-of-squares
inequality controlling odd-difference suffix coordinates across all $s$, and
derives a closed-form asymptotic upper rate for odd-order designs:

- Theorem `odd_cosine_rate` in [Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves that for every
  $s \ge 2$ and every $r > \mathrm{oddCosineBound}(s)$, all sufficiently large
  designs satisfying [Tests](../../Core/InformationTheory/SubsetSumPacking.lean) of odd order $2s - 1$ obey
  $M_{2s - 1}(n) \le e^{n r}$.
- Theorem `five_design_rate` in [Solution.lean](Solution.lean) evaluates the bound at
  $s = 3$ ($h = 5$) using $\cos(\pi / 5) = (1 + \sqrt{5}) / 4$ to prove that for
  all sufficiently large $n$,

$$
M_5(n) \le 2^{0.356262\, n}.
$$

In particular, the same upper bounds hold for binary $B_{2s - 1}$ codes, where
multisets of size $2s - 1$ must also have distinct coordinate sums.

[D'yachkov, Section 5.1.1](https://arxiv.org/pdf/1401.7505#page=45) asks for
improved upper bounds on the zero-error rate of fixed-order binary adder
designs; see also
[D'yachkov, Polyanskii, Shchukin and Vorobyev, Proposition 1 and Section III.F](https://arxiv.org/pdf/1701.06085#page=5),
which distinguish the zero-error separable-code rate from the Shannon capacity
(the binomial entropy bound $H(\mathrm{Bin}(5, 1/2))/5 \approx 0.439639$ bits at
order $5$; see [D'yachkov, Equations (3)–(4)](https://arxiv.org/pdf/1401.7505#page=44))
and study the large-order regime. For order $5$, D'yachkov's Equation (7) for
the stricter multiset $B_5$ model gives $0.419541$ bits
([Fan, Gu, Hachimori and Miao, Lemma 3.4](https://arxiv.org/pdf/1905.10180#page=8)),
and the earlier [odd-order Gaussian bound](../OddSums/README.md) gives
$0.370805$ bits at $t = 2/5 = 0.4$ (or about $0.370739$ bits when numerically
minimized over $t$ near $t \approx 0.374845$), while binary BCH-type
constructions achieve rate $1/5 = 0.2$.

The table below gives numerical evaluations in bits rounded upwards for
comparison across small odd orders. The Gaussian `oddBound` column uses the
reference tilts from [OddSums](../OddSums/README.md) ($t = \ln(3)/2$ at $h = 3$
and $t = 2/h$ for $h \ge 5$). Lean verifies the general formula
`odd_cosine_rate` for all $s \ge 2$ and the explicit order-$5$ bound
`five_design_rate` ($0.356262$ bits).

| Order $h = 2s - 1$ | Entropy bound | D'yachkov Eq. (7) $B_h$ | Gaussian `oddBound` ($t = 2/h$) | `oddCosineBound` |
| :--- | ---: | ---: | ---: | ---: |
| $3$ ($s = 2$) | $0.603760$ | $0.562602$ | $0.508780$ ($t = \frac{\ln 3}{2}$) | $0.499510$ |
| $5$ ($s = 3$) | $0.439639$ | $0.419541$ | $0.370805$ ($t = 0.4$) | $0.356262$ |
| $7$ ($s = 4$) | $0.349520$ | $0.341208$ | $0.297289$ ($t = 2/7$) | $0.282150$ |
| $9$ ($s = 5$) | $0.292215$ | $0.290296$ | $0.250488$ ($t = 2/9$) | $0.235896$ |
| $11$ ($s = 6$) | $0.252320$ | — | $0.217684$ ($t = 2/11$) | $0.203937$ |
| $13$ ($s = 7$) | $0.222804$ | — | $0.193239$ ($t = 2/13$) | $0.186529$ |

For $s \ge 7$ ($h \ge 13$), numerical evaluation shows that the optimal suffix
fraction reaches the pure-suffix corner $b = n$ ($a = 0$), and for $s \ge 8$
($h \ge 15$) a single-band kernel supported only on $|d| \le 1$ gives a
slightly larger value than a wider Gaussian window (for instance $0.174527$ vs.
$0.174225$ bits at $h = 15$); exploring multi-band positive trigonometric
kernels supported on $|d| \le k$ is an open heuristic direction not formalized
here.

## Discrete Egerváry–Szegő cosine distribution

For $s \ge 1$ and $m \in \{0, 1, \dots, s + 1\}$, set ([Phase.lean](Phase.lean))

$$
\theta_{s,m} = \pi + \frac{(2m + 1)\pi}{s + 2}, \qquad
z_{s,m} = e^{i \theta_{s,m}}, \qquad
r_s = \frac{1}{2 \cos(\pi / (s + 2))},
$$

and define the discrete measure

$$
p_s(m) = \frac{1 + 2 r_s \cos \theta_{s,m}}{s + 2} \ge 0.
$$

Because $\cos \theta_{s,m} = -\cos((2m+1)\pi/(s+2)) \ge -\cos(\pi/(s+2))$, the
weights $p_s(m)$ are nonnegative, and root-of-unity orthogonality on the
$(s + 2)$-point shifted grid gives for all $0 \le i, j \le s$:

$$
\sum_{m=0}^{s+1} p_s(m)\, z_{s,m}^i \overline{z_{s,m}^j}
= K_s(i, j)
:= \begin{cases}
1 & \text{if } i = j, \\
r_s & \text{if } |i - j| = 1, \\
0 & \text{if } 2 \le |i - j| \le s.
\end{cases}
$$

In particular, $\sum_m p_s(m) = 1$, so weighting $2s$-tuples that collide on an
$a$-bit prefix by $\prod_{k=1}^b K_s(\mathrm{row}_+(u)_k, \mathrm{row}_-(u)_k)$
over a $b$-bit suffix expresses the total collision weight $Q_s(f, g)$ as a
nonnegative average of $(2s)$-th moments ([Moment.lean](Moment.lean)).

## Exact Pascal sum-of-squares parity inequality

For any $A, B \in \mathbb{C}$ and $s = k + 1 \ge 1$, expanding
$\|A + z_{s,m} B\|^{2s}$ against $p_s(m)$ gives ([Binomial.lean](Binomial.lean))

$$
\sum_{m=0}^{s+1} p_s(m)\, \|A + z_{s,m} B\|^{2s} = W_0(s, A, B) + W_1(s, A, B),
$$

where $W_0(s, A, B) = \sum_{i=0}^s \binom{s}{i}^2 \|A\|^{2(s-i)} \|B\|^{2i}$ and
$W_1(s, A, B) = 2 r_s \operatorname{Re}(A \bar{B}) \sum_{i=0}^{s-1}
\binom{s}{i}\binom{s}{i+1} \|A\|^{2(s-1-i)} \|B\|^{2i}$. Setting
$a_j = \binom{k}{j} \|A\|^{k - j} \|B\|^j$, we prove the exact polynomial
identity

$$
(k + 1) \sum_{i=0}^{k+1} \binom{k+1}{i}^2 x^{2(k+1-i)} y^{2i}
- (k + 2) \sum_{i=0}^k \binom{k+1}{i}\binom{k+1}{i+1} x^{2(k-i)+1} y^{2i+1}
= (k + 1) (x - y)^2 \Biggl(\sum_{j=0}^k a_j^2 - \sum_{j=0}^{k-1} a_j a_{j+1}\Biggr),
$$

whose final factor satisfies $2(\sum_{j=0}^k a_j^2 - \sum_{j=0}^{k-1} a_j a_{j+1})
= a_0^2 + \sum_{j=0}^{k-1} (a_j - a_{j+1})^2 + a_k^2 \ge 0$. At $x = y = 1$ this
also yields $(s + 1)\sum_{i=0}^{s-1} \binom{s}{i}\binom{s}{i+1} = s \binom{2s}{s}$,
giving the unit moment

$$
\sum_{m=0}^{s+1} p_s(m)\, \|1 + z_{s,m}\|^{2s}
= \binom{2s}{s} L_s = 4^s \gamma_s,
\qquad L_s = 1 + \frac{2s}{s + 1} r_s,
\qquad \gamma_s = \frac{L_s}{4^s / \binom{2s}{s}},
$$

and the bit-flip Jensen lower bound $\gamma_s^b M^{2s} \le \mathrm{base}(s)^a Q_s$
([Lower.lean](Lower.lean)). For general $A, B \in \mathbb{C}$, $(s + 1) W_1 \le
2 s r_s W_0$ bounds the sign-modulated moment gap by

$$
\sum_{m=0}^{s+1} p_s(m) \bigl(\|A + z_{s,m} B\|^{2s} - \|A - z_{s,m} B\|^{2s}\bigr)
\le 2 \mu_s \sum_{m=0}^{s+1} p_s(m)\, \|A + z_{s,m} B\|^{2s},
\qquad \mu_s = \frac{2 s r_s}{s + 1 + 2 s r_s}.
$$

## Slot omission and parameter-free tilted packing

Following [SubsetSumPacking](../../Core/InformationTheory/SubsetSumPacking.lean), omit one slot $j \in
\{\pm\} \times [s]$ from a $2s$-tuple $u$ and record the item $u_j$ together
with the shortened count vector $\mathrm{digit}_j(u)_k \in \{0, 1, \dots, 2s - 1\}$.
Whenever $K_s(\mathrm{row}_+(u)_k, \mathrm{row}_-(u)_k) \ne 0$, only three values
$\{s - 1, s, s + 1\}$ occur for $\mathrm{digit}_j(u)_k + \mathrm{bit}(j_1, g(u_j)_k)$:
when $\mathrm{row}_+ = \mathrm{row}_-$, every shortened count lies in $\{s - 1, s\}$;
when $|\mathrm{row}_+ - \mathrm{row}_-| = 1$, exactly $s - 1$ of the $2s$ slot
omissions produce an outer shortened count in $\{s - 2, s + 1\}$
([Omission.lean](Omission.lean)):

$$
2 \sum_{j} \mathbf{1}_{\mathrm{digit}_j(u)_k \in \{s - 2, s + 1\}}
= (s - 1) \Bigl(1 - \prod_i (-1)^{g(u_i)_k}\Bigr).
$$

Averaging over all $2s$ slots gives an omitted slot $j$ whose outer-count total
$c_j(u)$ obeys $\sum_u c_j(u)\, w(u) \le b \beta_s Q_s$ with
$\beta_s = \frac{(s - 1) r_s}{s + 1 + 2 s r_s}$. Choosing the parameter-free
tilt $t_s = \ln\bigl(\frac{s + 1}{s - 1}\bigr)$ weights the single outer
shortened count of each bit pattern by $e^{-t_s} = \frac{s - 1}{s + 1}$, so the
conditional price sum over $\{0, \dots, 2s - 1\}$ equals

$$
1 + r_s + r_s \cdot \frac{s - 1}{s + 1}
= 1 + \frac{2s}{s + 1} r_s
= L_s
$$

identically for both values of the omitted item's bit ([Budget.lean](Budget.lean)).
Setting $S_s = \ln L_s + \beta_s \ln\bigl(\frac{s + 1}{s - 1}\bigr)$, colored
slot-omission packing and $(2s - 2)$-nd moment absorption of repeated tuples
give

$$
Q_s \le 2 (2s)^{2s} M e^{b S_s} + \bigl(2 (1 + t_s b \beta_s) (2s)^2 M\bigr)^s.
$$

Balancing $a + b = n$ ([Solution.lean](Solution.lean)) yields the closed-form exponent

$$
\mathrm{oddCosineBound}(s)
= \max\left(
  \frac{\ln(\mathrm{base}(s))\, S_s}{s S_s + (s - 1) \ln L_s},\;
  \frac{\ln(\mathrm{base}(s)) - \ln L_s}{s}
\right),
$$

which [Solution.lean](Solution.lean) evaluates at $s = 3$ via integer logarithm bounds
from [Core.InformationTheory.DyadicLog](../../Core/InformationTheory/DyadicLog.lean) to obtain $0.356262$ bits.
