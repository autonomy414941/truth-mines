# A close-pair estimate for Montgomery's long averages

[Carneiro, Milinovich and Ramos, §1.2 and Corollaries 2 and 4](https://arxiv.org/pdf/2310.01913#page=2)
study the average of Montgomery's $F$ over $[b,b+L]$ as $T$ tends to infinity.
The pair correlation conjecture predicts a limit of 1 for every fixed
$b\ge1$ and $L>0$. For long intervals their bounds are 0.9303 and 1.3208
under RH, or 0.9314 and 1.3155 using Dirichlet GRH. A recent
[numerical certificate](https://isitsolved.com/journal/c8518e52e878)
reports $1.3205272\le C_1<1.320744$ for their first optimization problem.

## Result and scope

`zeta_long_averages` in [Solution.lean](Solution.lean) (statement [`Claim.zeta_long_averages`](Statement.lean)) gives

$$
0.936 < \frac1L \int_b^{b+L} F(\alpha,T)\,d\alpha < 1.293.
$$

For the upper bound there is an $L_0$ such that for every $L\ge L_0$
and sufficiently large $T$ the bound holds simultaneously for **all**
real $b$. For the lower bound first fix any $b\ge0$, then take $L$
sufficiently large depending on $b$, then $T$ sufficiently large. The
conclusion leaves open both convergence for fixed intervals and the
strong pointwise pair correlation conjecture.

This is a **conditional deduction**. Lean takes as inputs the
enumeration and counting asymptotic for the positive critical-line
zeros with multiplicity, a cutoff, five discrete moment limits, a
one-sided explicit formula and a continuous mean-square bound.
The precise input types and their application are in [Zeta.lean](Zeta.lean)
and [Application.lean](Application.lean). The source argument below
uses RH and in particular the mixed-moment result in
[Yuanda Xu, v3](https://arxiv.org/pdf/2611.34546v3), a recent preprint.
The number-theoretic results cited below are external to the Lean proof.
The theorem neither assumes nor proves any pair correlation asymptotic.

Write $M(T)=T\log T/(2\pi)$ and $x_{ij}=\log T(\gamma_i-\gamma_j)$.
[Basic.lean](Basic.lean) uses

$$
F(\alpha,T)=\frac{1}{M(T)}
 \sum_{0<\gamma_i,\gamma_j\le T}
 \frac{4\cos(\alpha x_{ij})}{4+(\gamma_i-\gamma_j)^2}.
$$

The imaginary parts of the exponential version cancel in opposite ordered
pairs. The central new estimate, `close_pairs` in [Global.lean](Global.lean),
is that **some fixed** $\delta>0$ works for all large $T$ in

$$
P_\delta(T)=\#\{i\ne j:\ 0<\gamma_i,\gamma_j\le T,\ |x_{ij}|\le\delta\}
 \le 0.29295 M(T).
$$

Xu's simple-zero bound controls the number of labels at multiple zeros.
An ordinate of multiplicity $m\ge2$ accounts for $m$ such labels and
$m(m-1)$ ordered pairs. Further, two different simple zeros can be
arbitrarily close as far as a simple-zero bound is concerned. Both
effects matter here. We use a short-gap argument for the mollified
detector and a different constraint on the coefficient of the prime sum
to pay for **every** neighbour. This uses information outside the
two-point Fourier optimization defining $C_1$.

## How the analytic inputs arise together

Assume RH. List the positive ordinates in nondecreasing order with
repetition. Riemann–von Mangoldt gives $n(T)/M(T)\to1$. Lean specifies
the number of labels at every positive height by the analytic order of
the Riemann zeta function. In particular it proves that consecutive equal
ordinates force the vanishing of the complex derivative there.

Use $X$ for the window height, $\ell=\log(X/(2\pi))$, $\rho(t)=1/2+it$,
$\theta=49999/100000$, $\psi=99999/100000$. Fix a smooth $0\le w\le1$
compactly supported in $(1.00001,1.99999)$ and equal to one on
$[1.00005,1.99995]$. Such a cutoff can be made from two smooth step
functions. Put $W=w^2$. Expectations $E$ use weights $W(\gamma_i/X)$
divided by their sum. The cutoff is fixed throughout, as are both
exponents and both polynomials. No uniformity at an exponent endpoint
or in a family of shrinking cutoffs is required.

### The two detectors

In the notation of [Xu, §§2–4](https://arxiv.org/pdf/2611.34546v3#page=6), put

$$
P(v)=1.07v-0.56v^2,\quad f_P(u)=P(1-u/\theta)\ (0\le u\le\theta),
\quad B_P(s)=\sum_{n\le e^{\theta\ell}}\mu(n) f_P(\log n/\ell)n^{-s}.
$$

Extend $f_P$ by zero above $\theta$. Let $g(v)=21/20-3v^2/5$ on
$[-1/2,1/2]$, zero elsewhere. Use $k(u)=(g*g)(u/\psi)/\psi$,
called $k_\psi$ by Xu, and put

$$
J(s)=\frac1\ell\sum_{n\le e^{\psi\ell}}\Lambda(n)k(\log n/\ell)n^{-s},
\quad a=1-k(0)/2,\quad
D(t)=\frac{\zeta'(\rho(t))B_P(\rho(t))}{\ell},\quad Q(t)=J(\rho(t))+a.
$$

[Zeta.lean](Zeta.lean) implements both finite sums using the Möbius
and von Mangoldt functions, including prime powers. For
$F_X(t)=\Im((\zeta B_P)(\rho(t)))$ it proves
$F_X'(\gamma_i)=\ell\Re D(\gamma_i)$ and
$F_X''(t)=-\Im((\zeta B_P)''(\rho(t)))$.

### DiscreteMoments

Use [Xu, Lemmas 2.3 and 4.3 and Corollary 4.4](https://arxiv.org/pdf/2611.34546v3#page=13).
Write $p=P(1)$ and define

$$
A=p/2+\int_0^\theta f_P,\qquad
V=\frac{p^2+\theta^{-1}\int_0^1(P')^2}{12},\qquad
\mu_J=-\int_0^\psi u k(u)\,du,\qquad h=a+\mu_J,
$$

$$
C=\int_0^\psi k(u)\left(\frac{p-f_P(u)}2+
  \int_0^u f_P(v)\,dv-\frac p2(u+u^2)\right)du .
$$

The first moment of $D$ tends to the real number $A$. The covariance in
Corollary 4.4 uses the conjugate of the second factor. Adding the real
offset $a$ preserves it, and undoing the centring adds $Ah$. These
give the following five limits.

| Average | Formula | Value |
|---|---|---|
| $E\Re D$ | $A$ | 25749791 / 60000000 |
| $E\Re Q$ | $h$ | 7833176199619 / 23333100000000 |
| $E(\overline D D)$ | $A^2+V$ | 47992345745447506319 / 179996400000000000000 |
| $E\Re(D\overline Q)$ | $Ah+C$ | 24669315083060427301233645826982696447800376299 / 125992440188997480018899924400126000000000000000 |
| $E(\overline Q Q)$ | $h^2+\int_0^\psi u k(u)^2\,du-\mu_J^2$ | 65865452669281277 / 388881111150000000 |

[Parameters.lean](Parameters.lean) checks strict inequalities directly
from the integrals. In particular the fourth value is about 0.195799962649,
strictly below 0.195800. The proof checks the autocorrelation by coefficient
comparison and integration of monomials, and splits the covariance at
$\theta$. [Application.lean](Application.lean) passes from all five limits
to simultaneous bounds and bounds the sum of weights by $n(2X)-n(X)$.

### ExplicitFormula

Use [Xu, equation (3.3)](https://arxiv.org/pdf/2611.34546v3#page=10).
Its test function at argument $x/(2\pi)$ equals

$$
K(x)=\left(\int_{-1/2}^{1/2}g(v)\cos(\psi x v)\,dv\right)^2
$$

by evenness and the $2\pi$ in the Fourier transform. In particular
$K(0)=1$. Nonnegativity on the real axis lets us restrict the sum over
all ordinates to the positive ones at most $2X$. The uniform remainder
in (3.3) tends to zero, giving `ExplicitFormula` with the main term
$k(0)\log(\gamma_i/(2\pi))/\ell-2\Re J(\rho(\gamma_i))$.
For $X\le\gamma_i\le2X$ the ratio differs from one by at most
$(\log 2)/\ell$. Lean accounts for this term and the remainder separately,
allowing $5\cdot10^{-7}$ each, and derives the bound
$2-2\Re Q(\gamma_i)+10^{-6}$.

### ContinuousMoment

Here is the derivation from [Young, *A short proof of Levinson's theorem*,
Lemma 3 and equations (3.1)–(3.4)](https://www.math.ntnu.no/emner/MA3001/2020v/2022v_MA3004/Young.pdf#page=3).
It uses a continuous integral, with no sampling at zeros.

1. For a fixed real polynomial $R$ with $R(0)=0$, $R(1)=1$ use Young's
   shifted integral with $B_R$ in place of his mollifier on the line.
   His $\psi(\sigma_0+it)$ is exactly $B_R(1/2+it)$, since the shift in
   its coefficients cancels the real shift of the argument. Use his
   height parameter $Y=3X/2$ and a smooth majorant of $[X,2X]$ between
   zero and one supported inside $[Y/2,2Y]$, obtained by dilating one
   fixed bump. Its derivatives satisfy his (2.3).
2. Write $H=e^{\theta\ell}=Y^{\eta}$ for the length (Young’s $M$), with
   $\eta=\theta\ell/\log Y$. For large $X$, $\theta/2\le\eta\le\theta<1/2$.
   The estimate in Lemma 3 is uniform here. In the proof, Lemma 5 uses
   $hk\le H^2\le Y^{2\theta}$, so one can fix the larger exponent
   throughout the off-diagonal estimate. In §6 the displaced contour
   saves a fixed power since $H^2/Y\le Y^{2\theta-1}$. The logarithmic
   estimates there use $\log H\asymp\log Y$. In the main term (3.3) both
   $\eta^{-1}$ and $H^{O(1/\log Y)}$ are bounded. This explains the
   constant-factor change in the length compared to $Y^\theta$.
3. Young's uniform estimate is $O(Y)$ on the bidisc of shifts of radii
   $O(1/\log Y)$ about zero. The compactly supported integral is holomorphic
   in both shifts there. Cauchy's formula as in (3.4), with $j$ derivatives
   in each shift, gives for $j=0,1,2$

   $$
   \int_X^{2X}|\zeta^{(j)}(\rho(t)) B_R(\rho(t))|^2\,dt
       \ll_R X(\log X)^{2j}.
   $$

   Indeed the two zeta derivatives at zero shifts are conjugates, so the
   smooth majorant can be dropped on the indicated interval. This also
   holds for every fixed $R$ with $R(0)=0$. Write
   $R(v)=[R(v)+(1-R(1))v]-(1-R(1))v$, apply the normalized bound to
   the bracket and to $v$, and use the triangle inequality in $L^2$.
4. For $r=0,1,2$ differentiation of the finite sum gives
   $B_P^{(r)}=(-\theta\ell)^r B_{R_r}$ with
   $R_r(v)=(1-v)^rP(v)$. The preceding extension covers $P(1)=0.51$
   and $R_1(1)=R_2(1)=0$. Apply the product rule twice. Each term in
   $(\zeta B_P)''$ has squared $L^2$ norm
   $O(X\ell^{2r}(\log X)^{2(2-r)})=O(X(\log X)^4)$.
   Thus the same bound holds for their sum. Since
   $M(X)\ell^3\asymp X(\log X)^4$ with $M(X)=X\log X/(2\pi)$,
   one fixed constant works in `ContinuousMoment`.

## From the inputs to all ordered pairs

* [Gap.lean](Gap.lean) works between consecutive zeros. If a centre has
  another label within $\delta/\ell$, it has an adjacent such label.
  At unequal ordinates Rolle's theorem and Cauchy–Schwarz bound the
  squared derivative at the centre by the gap length times the integral
  of $|F_X''|^2$ on the gap. It vanishes at equal ordinates. Each gap
  can be charged by its two ends. For centres in the cutoff the short
  gaps lie in $[X,2X]$ for large $X$. After division by $\ell^2$, the
  sum of $(\Re D)^2$ over these centres is at most $2C\delta M(X)$.
* [Residual.lean](Residual.lean) and [Window.lean](Window.lean) take
  $\delta$ so small that $K\ge0.999999$ on $[-\delta,\delta]$. For
  $m\ge2$ labels in the neighbourhood **including the centre**, the
  explicit formula gives $0.999999m\le2-2\Re Q+0.000001$.
  The integer inequality $m-1\le(1+0.83(m-2)/2)^2$ has its tightest
  constraint on the coefficient at $m=3$. Accounting for both errors
  and the possibly nonzero detector, Lean proves

  $$
  m-1 \le 1.0002|1-D-0.83Q|^2+20000(\Re D)^2.
  $$

  The five limits give $E|1-D-0.83Q|^2\to0.29273109899\ldots$.
  The proof works with enclosures, bounding the weighted residual sum by
  $0.29274M(X)$. Taking $\delta C\le10^{-9}$ leaves at most
  $0.29285M(X)$ weighted ordered pairs. Only the centre is weighted.
* [Global.lean](Global.lean) iterates this bound on the consecutive
  plateaux. The induction extends the neighbour cutoff from $T$ to
  $T+1$ to retain pairs straddling a boundary. This gives the stated
  estimate for $P_\delta(T)$ with the full-height scale $\log T$.

## From pairs to long averages

[Positivity.lean](Positivity.lean) represents the Cauchy weight by the
cosine transform of an exponential and proves $F\ge0$ by sums of squares.
Thus the primitive from zero is monotone. [Smoothing.lean](Smoothing.lean)
and [Primitive.lean](Primitive.lean) average this primitive over endpoint
translations in $[-1,1]$. At frequency $x$ the resulting term before
weighting is $t\,\mathrm{sinc}(tx)\,\mathrm{sinc}(x)$, where
$\mathrm{sinc}(x)=\sin(x)/x$ with value one at zero. Each sinc lies in
$[-0.218,1]$, and the product after multiplication by $t$ is bounded in
absolute value by $1/x^2$ away from zero.

[Tail.lean](Tail.lean) controls this tail using only the same close-pair count.
If $v_i$ is the population within radius $\delta$ of label $i$, including
itself, every strip of width $\delta$ has $\sum_j1/v_j\le1$ over its
labels. Summing strips to both sides and symmetrizing with
$2\le v_i/v_j+v_j/v_i$ gives

$$
\sum_{|x_{ij}|>\delta}x_{ij}^{-2}
 \le 4\delta^{-2}\sum_i v_i=4\delta^{-2}(n(T)+P_\delta(T)).
$$

[Sums.lean](Sums.lean) bounds a general increment from above by smoothing
outwards, and bounds the primitive from zero below by smoothing inwards.
The leading coefficients after division by $M(T)$ are at most
$1.29296$ and at least $0.9361$, respectively. For fixed $b\ge0$ one may
subtract the bounded initial integral up to $b$ in the lower estimate.
[Averages.lean](Averages.lean) absorbs the endpoint and tail costs after division
by $L$ and proves the two stated quantifiers.
