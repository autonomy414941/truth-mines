# Upper bounds for finite additive 2-bases

Let $A\subseteq\{0,\ldots,N\}$ have $k$ elements. Suppose every integer
from $0$ to $N$ is a sum of two elements of $A$, allowing repetition.
Call the basis *restricted* if $2a\le N$ for all $a\in A$.

**Theorem.** For $k\ge 25\,000\,000$,

| Basis | Bound on the number of covered integers | Certificate |
| --- | --- | --- |
| General | $N+1 < (217/500)k^2$ | [238 intervals](unrestricted.json) |
| Restricted | $N+1 < (199/500)k^2$ | [66 intervals](restricted.json) |

Thus the limsup of the largest attainable $N/k^2$ is at most **0.434**
in general and **0.398** under restriction. Equivalently, if $g(N)$
is the minimum size of a basis, then $\liminf g(N)^2/N\ge 500/217$.
The restricted analogue, along even $N$, is at least $500/199$.
Indeed $k^2\ge N+1$ by counting ordered pairs, so the size threshold
eventually holds. Allowing elements larger than $N$ in a nonnegative
basis does not affect the minimum since those elements can be deleted.

This advances [Erdős problem 791](https://www.erdosproblems.com/791)
on Rohrbach's problem. The closest bounds we found are in two working
papers by Lluis Eriksson. The [Laplace–Fourier paper, Corollary 5.4](https://airr.science/papers/ARR-2026-3NG9R1R2B79Y7BN2/versions/v1/)
reports an unrestricted upper bound of 0.4475. The [Fourier–Bochner
paper, Theorem 1.2](https://airr.science/papers/ARR-2026-57FV6BN1VB9PG8Q2/versions/v1/)
reports a restricted bound of 0.4109. Neither paper is needed for the
proof below. The exact constants remain open.

## Proof

Write $M=N+1$. Fix $\lambda=217/250$ in general, or $\lambda=199/250$
under restriction. Suppose for contradiction that $2M\ge\lambda k^2$.
Put $r=1-\lambda$ and $\theta_s=\pi s/M$.

### A positive measure from coverage

Give each $\theta_a$ for $a\in A$ mass $1/k$ to obtain $\mu$.
For $0\le s<2M$ place the following mass at $\theta_s$ to obtain $\nu$.

$$
\nu_s =
\frac{\#\{(a,b)\in A^2:a+b=s\}+\#\{a\in A:2a=s\}}{k^2}
-\frac{\lambda}{M}\mathbf 1_{s<M}.
$$

Every $s<M$ contributes at least two to the numerator, by the two
orders of a distinct pair or the extra copy of a diagonal. Thus $\nu$
is nonnegative, of mass $r+1/k$. The support of $\mu$ is in $[0,\pi]$.
Under restriction, $\mu$ is supported on $[0,\pi/2]$ and $\nu$ on
$[0,\pi]$. See [Surplus.lean](../../TruthMines/FiniteAdditiveBases/Surplus.lean).

### Twelve complex moments

Use the positive exponential convention
$\widehat\mu_j=\int e^{ij\theta}\,d\mu=C_j+iS_j$.
Each coordinate lies in $[-1,1]$. For $1\le j\le12$ put

$$
\tau=\frac{63661977236758}{10^{14}},\qquad
d_j=\begin{cases}\lambda\tau/j & j\text{ odd},\\0 & j\text{ even},\end{cases}
\qquad V_j=(C_j+iS_j)^2-i d_j.
$$

Put $V_0=r$ and $\delta=41/10^9$. We use

$$
|\widehat\nu_j-V_j|\le\delta\quad(0\le j\le12),\qquad
|V_j|\le r+2\delta.
$$

To see this, the surplus identity gives

$$
\widehat\nu_j=\widehat\mu_j^2+
\frac{1}{k^2}\sum_{a\in A} e^{2ij\theta_a}
-\lambda G_j,\qquad
G_j=\frac1M\sum_{s=0}^{M-1} e^{ij\theta_s}.
$$

The diagonal term costs at most $1/k\le40/10^9$, also the error at
frequency zero. For $j>0$, set $t=j\pi$ and $z=it/M$. The geometric
sum gives $M G_j(e^z-1)=(-1)^j-1$. Since $M\ge\lambda k^2/2\ge10^{14}$, we have
$|z|\le10^{-12}$. Use $|e^z-1-z|\le |z|^2$ and $|G_j|\le1$ to get

$$
\left|G_j-\frac{(-1)^j-1}{it}\right|\le t/M.
$$

The fraction is zero for even $j$ and $2i/(j\pi)$ for odd $j$.
Since $|2/\pi-\tau|\le10^{-12}$, the grid and rounding cost together
are below $10^{-9}$. The bound on $|V_j|$ follows by the triangle
inequality and the mass of $\nu$. These estimates are proved in
[Grid.lean](../../TruthMines/FiniteAdditiveBases/Grid.lean) and
[Moments.lean](../../TruthMines/FiniteAdditiveBases/Moments.lean).

### Inequalities available to the certificates

For a trigonometric polynomial
$P=c+\sum_{j=1}^{12}(a_j\cos j\theta+b_j\sin j\theta)$, write
$L_W(P)=cW_0+\sum_j(a_j\Re W_j+b_j\Im W_j)$ and
$\|P\|_1=|c|+\sum_j(|a_j|+|b_j|)$.

* On the basis support use $L_{\widehat\mu}(P)\ge0$ for sums of squares
  and sums of squares weighted by $\sin\theta$. Under restriction also
  allow the weight $\cos\theta$.
* On the surplus support use $L_V(P)+\delta\|P\|_1\ge0$ for sums of
  squares, allowing the additional weight $\sin\theta$ under restriction.
  Indeed, $L_{\widehat\nu}(P)\ge0$, and each moment coordinate changes
  by at most $\delta$. Combine the surplus polynomials before charging
  the error. See [Tests.lean](../../TruthMines/FiniteAdditiveBases/Tests.lean).
* Use ordinary squares of affine forms in $(C_j,S_j)$. Writing
  $u=C_j^2+S_j^2$, also use the two scalar inequalities

$$
\begin{aligned}
r+d_j-u+2\delta &\ge0,\\
r^2+p^2-d_j^2-2pu+4d_j C_j S_j+5\delta &\ge0
\qquad(p\in\mathbb R).
\end{aligned}
$$

The first follows from $u\le |V_j|+d_j$. For the second, expand
$|V_j|^2=u^2-4d_jC_jS_j+d_j^2$, use
$(r+2\delta)^2\le r^2+5\delta$, and add $(u-p)^2$ to the resulting
nonnegative difference. This is `scalar_tests` in `Moments.lean`.

### Closing the intervals

A step proves both $f-L\ge0$ and $H-f\ge0$ for $f=C_j\pm S_j$.
After both proofs, $(f-L)(H-f)\ge0$ becomes available to all later
steps. This couples the linear information about the basis to the
quadratic expressions in the surplus. For example, the first general
interval is $0.692107\le C_1+S_1\le1.152320$. Its product bounds
$(C_1+S_1)^2$ from above by an affine function of $C_1+S_1$.

For each proposed inequality $F\ge0$, subtract the indicated sum of
nonnegative polynomials, including all error allowances. Write the
residual as $q_0+\sum_{m\ne1}q_m m$, over distinct monomials $m$.
The checkers require $q_0-\sum_{m\ne1}|q_m|>0$. This suffices since
every monomial has modulus at most one. Induction uses only completed
earlier intervals. The final bounds are incompatible in each case.

| Basis | Last expression | Lower | Upper | Minimum residual margin across all bounds |
| --- | --- | ---: | ---: | ---: |
| General | $C_9-S_9$ | 1.595914 | −1.718962 | $\ge 48/10^9$ |
| Restricted | $C_{11}-S_{11}$ | 0.099430 | −0.022535 | $\ge 7799/10^9$ |

This excludes $2M\ge\lambda k^2$ and proves the theorem.

## Checking the proof

From the repository root, run

```sh
lake build TruthMines.FiniteAdditiveBases.Tests
python3 -E -B -O tools/verify_lean.py --compiled TruthMines/FiniteAdditiveBases/*.lean
python3 -E -B -O experiments/finite-additive-bases/verify.py
python3 -E -B -O experiments/finite-additive-bases/independent.py
```

Lean proves the finite reduction, moment estimates and validity of the
test inequalities. Two certificates establish the remaining 608 polynomial
inequalities. They contain 32,350 square rows with over 2.8 million
ordered coefficient products before trigonometric expansion. That large
exact expansion is checked outside the Lean kernel by two standalone
Python standard-library programs.

* [verify.py](verify.py) uses rational product-to-sum identities and
  accumulates a dictionary of monomial coefficients.
* [independent.py](independent.py) squares Laurent polynomials over
  Gaussian integers and uses scaled integer arithmetic. It recovers
  each bivariate quadratic by evaluation at $(0,0),(\pm1,0),(0,\pm1),(1,1)$.
  All terms are sums over separate frequencies, so this recovers every
  coefficient, including the mixed term $C_jS_j$.

Both checkers fix the target constants, validate dimensions and signs,
and require the contradiction. Neither invokes an optimizer.

### Data format

Each JSON file is a list of `[j, phase, low, high, left, right]`.
The expression is $C_j+\mathrm{phase}\,S_j$ with phase $\pm1$.
Divide the endpoints by $10^6$. Each of `left` and `right` is a proof
`[blocks, disks, tangents, cuts]`. Put $D=10^8$.

* Each block is a list of rows, and contributes the sum of the squares
  of the rows divided by $D^2$. A trigonometric row of order $h$ uses
  $(\sin h\theta,\ldots,\sin\theta,1,\cos\theta,\ldots,\cos h\theta)$.
  The first three blocks are basis squares of order 6, sine-weighted
  basis squares of order 5, and surplus squares of order 6. Next come
  twelve ordinary blocks on $(S_j,1,C_j)$, in increasing order of $j$.
  Restricted proofs append cosine-weighted basis squares and sine-weighted
  surplus squares, both of order 5.
* `disks` gives twelve multipliers in frequency order for the first
  scalar inequality. Each `[j, t, w]` in `tangents` uses the second scalar
  inequality at $p=t/100$ with multiplier $w$. Each `[i, w]` in `cuts`
  uses the product from earlier interval $i$ (zero-based). Divide all
  multipliers by $D$.

### Finding the certificates

For discovery, treat $C_j,S_j,C_j^2,C_j S_j,S_j^2$ as five separate
variables per frequency. Require the matrices of the quadratic forms
in each block's row coefficients to be positive semidefinite. Add the
scalar and earlier interval inequalities as linear constraints in those
variables. For odd $j$ choose positive tangency points by rounding
$d_j+r b$ to hundredths for $b\in\{-0.8,-0.4,0,0.4,0.8\}$.

Cycle through frequencies 1 to 11, trying the plus and minus signs in
turn. Optimize both endpoints using Clarabel, factor the dual matrices,
round the factors and multipliers, and allow slack for their residuals.
Append the resulting interval product and repeat. These search choices
only affect which integer witnesses are found. Replay needs no solver
output beyond the two JSON files.
