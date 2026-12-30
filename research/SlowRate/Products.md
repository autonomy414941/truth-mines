# The initial norm and bridge to vanishing

Keep [Slopes](Slopes.md) and its constants. Consider first (4).
Set
$$
 \begin{split}
    X_t^2&=\sum_{j\ne0}\|e^{\Psi_j-2s}U_j\|_{s\ge s_r}^2,\\
    W(s)&=\|e^{-2\sigma}U(\sigma)\|_{\sigma\ge s}.
 \end{split}
$$
For finite $t\ge s_r$, $\Psi_j=O_t(x/s^{\gamma_0})$ at infinity
uniformly in $j$ by (6), so (1) implies $X_t<\infty$.
It also gives continuity in finite $t$ by dominated convergence
on each compact parameter interval. The jump in the choice
of $q$ has no effect on this norm.

## 1. Source estimate and fixed strip

Use [Dense, Projection](../Dense/Projection.md) with
the same non-invariant fields and the same $F_j$ there.
For any $\mu<2$ sufficiently close to two,
$$
        \Big(\sum_{j\ne0}F_j(s)^2\Big)^{1/2}
                \le C e^{C s} W(s)^\mu .                          \tag{10}
$$
Indeed on $[s,s+1]$ times the cut, the $L^2$ norm of $U$
is bounded by $e^{2(s+1)} W(s)$. All high Sobolev norms are
uniformly bounded by smoothness. Interpolate with fraction
$\mu/2$ on the first bound and embed into the required fixed
number of continuous derivatives, including at the left end.
Use both factors in the quadratic Taylor error of Projection §1.
This also proves that the strip norms $D_j$ there obey
$$
             \Big(\sum D_j^2\Big)^{1/2}
                           \le C e^{C s_r} W(s_r)^{1/2}
$$
for any fixed strip length, using interpolation on the strip
or covering it by boundedly many unit intervals. The constants
are uniform in large $s_r$. Take $\mu>3/2$.

Use (O8) with the slopes already proved to give (O7).
For these unbounded slopes at finite $t$, the estimate is
legitimate without a cap. Indeed (1) gives
$W(s)\le C e^{-c_2 x/s^a}$ on the tail by monotonicity of
$x/s^a$. The same interpolation argument shows that every
needed fixed derivative of $U$ is bounded there by
$C e^{C s-c_2 x/(2s^a)}$. Since $\gamma_0>a$, all weighted
integrations by parts and cutoff limits are justified at each
fixed $t$ by (6), even after any fixed exponential factor in
$s$. The estimates on these limits have constants independent
of $t$. The strip can use the supremum of the slope there as
in [Critical spin, Joining §2](../CriticalSpin/Joining.md).

The strip cost in (O8) tends to zero in squared sum norm
as $s_r\to\infty$, uniformly in $t$. In fact (6) bounds the
strip phases by $4\eta e^{(s_2-s_r)/2}x(s_r)/s_r^a$
and the strip slopes by $C x(s_2)$. Fix $\eta$ so the
coefficient of $x(s_r)/s_r^a$ is less than $c_2/4$.
Use the fixed strip length from Projection.

## 2. Band error and continuity

For characters paying the error in (O8), (9) and (2) imply
an upper bound $C v^C e^{-(A-C_4)\sqrt{v}}$ for its norm.
Indeed the interval length is $\log(M/(dP))=O(1+\log\log v)$
and $B_j\le C v$ there. There are at most a fixed number of
qualifying lattice points per unit interval of $v$, since
$|m|\le D/v$. Only characters with
$v\ge d c_1 e^{s_r}/(\log v)^{2\gamma_0}$ can contribute.
Thus the combined cost tends to zero as well.

For the weighted source use the product estimate in
[Critical spectrum, Nonlinearity §1](../CriticalSpectrum/Nonlinearity.md).
Take $\Psi_j$ as the known phases and $\Phi_j=q\Psi_j$ as
targets, so (A) gives exactly (26) there. The bound uses
only monotonicity, the strict margin, smooth flatness and
$X_t$, which is finite already. In detail, for each fixed
number of derivatives and each $N$ the corresponding
supremum of $U_i$ and its derivatives on a cut is at most
$$
    C_N e^{-Ns}(1+|i|)^{-N}
         e^{-(1-\kappa/2)\Psi_i} X_t^{1-\kappa/2}
$$
by interpolation on $[s,s+1]$ and unweighted rapid decay in
the characters. The Taylor remainder has a convergent series
in the nontrivial fields, with at least two factors, invariant
coefficients at the mean and at most exponential cost in
the degree as proved there. Sum by convolution using (A).
Thus for $X_t\le1$, summing (O8) in squared norm and taking
square roots, also using $\Phi_j\ge\Psi_j$, gives
$$
               X_t\le o(1)+ C e^{-s_r} X_t^{2-\kappa}.            \tag{11}
$$
For $t=s_r$, (6) gives on $s\ge s_r$
$$
     \Psi_j(s)\le 3 R_0\eta s_r^{\gamma_0-a}x/s^{\gamma_0}
                             \le 3 R_0\eta x/s^a.
$$
Choose $3 R_0\eta<c_2$ as well. It follows that $X_{s_r}\to0$
as $s_r\to\infty$. This choice retains (5) with a growing
factor $s_r^{\gamma_0-a}$ on the whole half cylinder.

Fix $s_r$ large enough for all estimates, for the starting
norm to be below one, and for both coefficients in (11) to
be below $1/4$. Continuity excludes a first hit of one.
Let $t\to\infty$, so $\Psi_j\to2\alpha x$ pointwise. Fatou gives
$$
          X(\alpha):=\|e^{2\alpha x-2s}U\|_{s\ge s_r}<\infty
                 \quad\text{for }\alpha=\eta s_r^{-a}>0.          \tag{12}
$$

## 3. Raising the constant

Use constant coefficients as allowed at the end of Slopes.
Given $X(b)<\infty$ with $\alpha\le b<A_*$ take
$\lambda=6b/5$. On each character the target exponent is now
$2 q\lambda x$, with $q=1$ unless the larger multiplier of
(8) is specified. Take $\mu$ in (10) also greater than $3/2$.
Then $(1+\epsilon)\lambda<\mu b$, so (10) together with
$W(s)\le e^{-2b x}X(b)$ pays for the target-weighted source.
The band term has exactly the same bound as in §2, and the
fixed strip term is finite uniformly over the characters in
squared sum norm.

To justify this use of (O8), cap the slope on each character
separately after a sufficiently large radius parameter $s$
past the test interval. Taper its logarithmic derivative from
$1/2$ smoothly to zero over one unit of $s$ as in
[Dense, Improvement §1](../Dense/Improvement.md).
The slope is eventually bounded, nondecreasing and at most
$q\lambda x$. The phase never increases relative to its target.
Since $m\ne0$, use $\chi^2$ to pay for
$1+v+|\chi| v+l_j^2$ with the needed constants beyond the
start of the taper. The estimates for the cap are therefore
uniform in the character and cap position, with the starting
position allowed to depend on the character. Remove the cap
by Fatou on each character using the finite right hand bounds
with the target weights, then sum. This gives $X(6b/5)<\infty$.
After finitely many steps $X(A_*)<\infty$.

The rate increase and vanishing in
[Dense, Improvement §§2–3](../Dense/Improvement.md) now
apply without any product condition. They give $U=0$ on the
tail. Stationarity reconstructs the collar with its affine and
torus Killing fields, as claimed.
