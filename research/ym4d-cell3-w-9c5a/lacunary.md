# The logarithm in pathwise transport is sharp for the centered kernel

30 December 2026, w-9c5a. Proof for review. Here is an obstruction to strengthening [the repeated-probe bound](tiled.md) by deterministic estimates based only on a square-root modulus of coordinate runs. It concerns **the normalized 81-shift map itself** on the 4D periodic SU(2) lattice. It is independent of a choice of coefficients for the radial likelihood and uses no stochastic errors. In particular, the loss is present even if one controls every bare segment simultaneously in a good frame. It is not a probability lower bound for the Wilson law.

## 1. Result

Let $m=2^K$ and take periods divisible by $m$ and at least $8m$. Set
\[
        \eta=\sup_{[x,y]}\sqrt{m/l}\,|1-U_{[x,y]}|,
            \qquad 1\le l\le m ,
\]
over all straight runs of length $l$ in a single frame. Use the normalized mean at each of the $K$ transitions. A zero mean permits any zero-cost output, for definiteness 1. Write $Q$ for the largest terminal plaquette chord. Then
\[
                        Q\le C\min(1,\eta+(1+K)\eta^2).
 \tag{1}
\]
There are inputs with $\eta=O(K^{-1/2})$ on which $\liminf Q\ge1$. Moreover, for $K$ sufficiently large and all $0<s\le c/\sqrt K$,
\[
       \sup_{\eta\le s} Q\ \ge\ c'\,(s+K s^2) .
 \tag{2}
\]
For this last statement one may require that **all** intermediate means have norm above $1/2$. Thus the crossover from $u^2$ to $u/(1+K)$ in the threshold exponent of the repeated-probe bound is intrinsic to the worst-case conversion of a common run modulus. This conclusion leaves room to use joint probabilities or signed cancellation.

For (1), the binary split of Section 2 of [the run estimate](runs.md) bounds any sum of imaginary parts on a length-$d$ run by
$C(\eta\sqrt{d/m}+\eta^2 (d/m)\log(2d))$. Use the straight-sum and endpoint decomposition there for the iterated linear map $C_1^j$, then the absolute row bound $5\cdot2^j$ on the quadratic remainders. Explicitly, if $z_n$ is the largest full link chord at stride $n$, then with $x_n=\eta^2 n/m$, $l_n=1+\log_2 n$,
\[
         z_n\le C(\sqrt{x_n}+l_n x_n)
                +C\sum_{d<n}^{\rm dyadic}(n/d)z_d^2 .
\]
For small chords the remainder estimate follows from Taylor expansion at the identity, including the scalar component. When one input is large, boundedness gives the same estimate with a larger constant. Substitution of $A\sqrt{x_d}+B l_d x_d$ bounds the sum including its constant by $C'A^2 l_n x_n+C'B^2 l_n^2 x_n^2$. First fix $A$, then $B$ sufficiently large and then $l_m x_m$ sufficiently small. Induction gives the bound and all means are close to 1. For larger $l_m x_m$ use $Q\le2$. Sum four chords for (1).

## 2. A periodic curve and an exact two-dimensional reduction

Use quaternion units $\mathbf i,\mathbf j,\mathbf k$ with $\mathbf i\mathbf j=\mathbf k$. Put $t=x_1+x_2$ and
\[
 u(t)=\sum_{d=8,16,\ldots,m}^{\rm dyadic}
       \sqrt{d/m}\,(\mathbf i\cos(2\pi t/d)+\mathbf j\sin(2\pi t/d)),
                       \qquad g(t)=\exp(\epsilon u(t)).
\]
Only the positive 1-links in the strip $|x_3|\le m$ are nontrivial, where they equal $g(t)^{-1}g(t+1)$. All runs telescope. The bound
\[
        |u(t+l)-u(t)|\le
        C\sum_d\sqrt{d/m}\min(1,l/d)\le C'\sqrt{l/m}
\]
gives $\eta\le C|\epsilon|$. In particular all bare rectangular holonomies of longer side at most $m$ satisfy the same square-root bound up to a constant.

Let $H$ be the terminal positive 1-link at $x_3=0$, using terminal coordinates for this link. Its cone is inside the strip, since its excursions along 3 total at most $1+2+\cdots+m/2=m-1$. At $x_3=3$ the corresponding terminal link is 1. Every terminal link is independent of $x_1,x_2$ by bare periodicity in both variables. Hence the terminal $1$ by $3$ rectangle in directions 1 and 3 along this strip has holonomy $H$, even if the joining 3-links are nontrivial. If the SU(2) angle of $H$ is $\alpha\in[0,\pi]$, at least one of the three terminal plaquettes has chord $\ge 2\sin(\alpha/6)$ by the bi-invariant geodesic triangle inequality.

To compute $H$ extend the strip homogeneously. In this extension the spectator links 3 and 4 remain 1. In fact their means are weighted averages of $A_z A_z^*$ where $A_z$ is the mean connector, and the unshifted contribution is positive. The projections of uniform shortest connector lists to the first two axes are uniform shortest lists, independently at the two ends given the shift. The remaining two shift coordinates sum out. Thus it suffices to compute the centered **nine-shift** recursion on links depending on $t$. Gauge-transform by $\exp(\epsilon u(t)/2)$ at the vertices. Writing $h(t)=\exp(\epsilon u(t)/2)$ gives initial links
\[
               a_1(t)=h(t)^{-1}h(t+1),\qquad
               a_2(t)=h(t)h(t+1)^{-1}.
 \tag{3}
\]
This conjugates $H$ by $h(0)$ and preserves its angle. Nonvanishing of the means in this homogeneous computation for the parameters used below follows from Section 4.

Exchanging the two axes is conjugation by $\mathbf k$. At each stride $n$ the links therefore have the form
\[
    a^n_{1,2}(t)=\sqrt{1-|v_n(t)|^2}\exp(\mathbf k\theta_n(t))
                                               \ \pm\ v_n(t),
 \tag{4}
\]
where $v_n$ lies in the $\mathbf i,\mathbf j$ plane and $t$ is the sum of the two coordinates at that stride. The phases are lifted additively as specified below. The period is $m/n$.

## 3. The quadratic source

At $v=0$, any lifted $\theta(t)$ gives a one-dimensional pullback, and all paths to the same end have the same product. Thus the map on phases at $v=0$ is exactly
\[
              (\mathcal D\theta)(t)=\theta(2t)+\theta(2t+1).
\]
For the first variation $v$ at the identity the mean linear connector vanishes by exchange of the axes. On this antisymmetric pair the linear map $\mathcal L$ is the shifted two-link sum with positive coefficients having row sum 2. For one frequency $\omega=2\pi/d$, identifying the plane with complex numbers, the first variation $f_n=\partial_\epsilon v_n|_0$ from (3) is
\[
        f_{n,d}(t)=\tfrac12\sqrt{d/m}\,(e^{in\omega}-1)
                \left(\frac{\sin(n\omega/2)}{n\sin(\omega/2)}\right)^4
                e^{in\omega t},\qquad f_n=\sum_d f_{n,d}.
 \tag{5}
\]
The fourth power is the product of the two tensor tent masks. This is zero from $n=d$ onward. Summing the geometric tails in $d$ gives $\|f_n\|_\infty\le C\sqrt{n/m}$.

At the input the coefficient of $\epsilon^2$ in the phase is
$-\frac14(u(t)\times u(t+1))_{\mathbf k}$. For one step at zero phase, denote the quadratic phase source in $v$ by $P(v)$. Multiply the directed increments on each path in order. An edge on axis $i=1,2$, traversed with sign $s$, contributes $s(-1)^{i-1}v(t_a)$ at its lower $t$-coordinate $t_a$. The $\mathbf k$ component at second order is the sum of ordered cross products, with no phase term from the real normalization. For $v(t)=A e^{i\lambda t}$ the source is the constant $|A|^2 b(\lambda)$, with
\[
 b(\lambda)=\tfrac78\sin\lambda-\tfrac34\sin(2\lambda)
      -\tfrac18\sin(3\lambda)
 =\sin\lambda\,(1-\tfrac32\cos\lambda-\tfrac12\cos^2\lambda).
 \tag{6}
\]
For a finite enumeration of (6), for each $z\in\{-1,0,1\}^2$ let $r=|z|_1$. Take each of the $(r!)^2$ pairs of orders of the nonzero signed entries. Concatenate the first, the steps $+1,+1$ along axis 1, and the negated reverse of the second. Starting from 0, record the smaller of the two running sums at each step and its signed axis factor $\sigma_a=s(-1)^{i-1}$. For every pair $a<b$ add
$2^{-2-r}\sigma_a\sigma_b\operatorname{sign}(t_b-t_a)/(r!)^2$
in column $|t_b-t_a|$. Columns $1,2,3$ sum to $7/8,-3/4,-1/8$, with zero elsewhere. This enumeration is also checked using rational arithmetic in `lacunary_checks.py`.

Propagation by $\mathcal D$ to the last link sums each source over the output period. At the initial stride, distinct frequencies are orthogonal over $m$. At stride $n$ each live frequency has $d\ge2n$, and distinct ones remain distinct on the even sublattice, since $2n/d$ are distinct in $(0,1]$. Hence mixed modes in the cross products sum to zero. There are $m/(2n)$ output sites, giving the following quadratic phase coefficient at stride $m$:
\[
 \begin{split}
  \sum_d c_d,\qquad
   c_d={}&-\tfrac d4\sin(2\pi/d)\\
    &+\sum_{n<d}^{\rm dyadic}
        \frac{d}{2n}\sin^2(\pi n/d)
       \left(\frac{\sin(\pi n/d)}{n\sin(\pi/d)}\right)^8 b(2\pi n/d).
 \end{split}
 \tag{7}
\]
The contribution for $n=d/2$ vanishes, $n\le d/8$ gives nonpositive terms by (6), and $n=d/4$ gives at most 1 by the normalized sine bound. The first term is at most $-\sqrt2$ for $d\ge8$. In fact $c_d=c_\infty+O(d^{-2})$, where
\[
       c_\infty=-\frac\pi2+
        \sum_{j\ge1}2^{j-1}\sin^2(\pi/2^j)
       \left(\frac{\sin(\pi/2^j)}{\pi/2^j}\right)^8 b(2\pi/2^j)
                     \ \le\ 1-\sqrt2 .
 \tag{8}
\]
Use $j=\log_2(d/n)$, a summand bound $C4^{-j}$, and $(\pi/d)/\sin(\pi/d)=1+O(d^{-2})$. The sign is analytic. Numerically $c_\infty\simeq-1.37184352$.


## 4. Controlling the phase to finite amplitude

For any fixed $T<\infty$ suppose $K\epsilon^2\le T$ and let $K$ tend to infinity. We show, uniformly in these parameters, that
\[
        \|v_m\|_\infty\le C_T|\epsilon|,\qquad
        \theta_m=\epsilon^2\sum_d c_d+O_T(\epsilon^4 K).
 \tag{9}
\]
In this section norms of fields are suprema. Put $r_n=\sqrt{n/m}$ and $L_n=1+\log_2 n$. The bounds needed for the initial data are, for any length-$n$ segment of successive $t$'s,
\[
 \begin{split}
   \left|\sum (v_1-\epsilon f_1)\right|&\le
              C|\epsilon|^3 (r_n+L_n r_n^2),\\
   \left|\sum (\theta_1-\epsilon^2\theta_1^{[2]})\right|&\le
              C\epsilon^4 (r_n+L_n r_n^2),\\
   \left|\sum \theta_1\right|&\le C\epsilon^2(r_n+L_n r_n^2).
 \end{split}
 \tag{10}
\]
Here $[2]$ denotes the coefficient of order two. To prove (10), extend $\epsilon$ to a fixed complex disk about zero, using bilinear quaternion multiplication and the linear quaternion conjugation. For (3) the products still telescope, and the norm of a product minus 1 on a subsegment of length $l$ is bounded by $C\sqrt{l/m}$ on the disk by boundedness of $u$ and its increment estimate. The binary split now bounds the sum of the **full** quaternion differences by $C(r_n+L_n r_n^2)$, with the same proof since multiplication is bounded bilinear. For the phase take the analytic arctangent of the ratio of the $\mathbf k$ and scalar coordinates on a smaller fixed disk. At one link this differs from the $\mathbf k$ coordinate by at most $C/m$, using the link bound $C/\sqrt m$. Thus the same sum bound holds for the phase. The plane projection is odd and the phase is even in $\epsilon$ by (3). Cauchy's estimate on these sums proves (10). In particular the propagated initial plane error under $\mathcal L^{\log_2 n}$ is bounded by the first right side in (10), since this power averages translated length-$n$ sums.

The following local estimates hold while $\|v_n\|$ is below a fixed small constant, with arbitrary real phase. Write $V_n=\|v_n\|$, $\Theta_n=\|\theta_n\|$:
\[
 \begin{split}
    \|v_{2n}-\mathcal L v_n\|&\le C(\Theta_n+V_n^2)V_n,\\
    \|\theta_{2n}-\mathcal D\theta_n\|&\le C V_n^2,\\
    \|\theta_{2n}-\mathcal D\theta_n-P(v_n)\|
                                      &\le C(\Theta_n+V_n^2)V_n^2 .
 \end{split}
 \tag{11}
\]
When $v_n=0$ all path products are identical and the mean has norm one, uniformly in the phases. For small $V_n$ take the phase difference from $\mathcal D\theta_n$ in the branch about zero. The map is smooth with bounded derivatives on this compact periodic domain of input angles. It is odd in the plane variables in the first line, even in the last two by simultaneous conjugation by $\mathbf k$. Taylor expansion in these variables and Lipschitz dependence of the linear and quadratic coefficients on the angles give (11).

First prove
\[
       V_n\le C_T|\epsilon| r_n,\qquad
       \Theta_n\le C_T\epsilon^2 (r_n+L_n r_n^2).
 \tag{12}
\]
Bootstrap $V_d\le A|\epsilon| r_d$ for all earlier strides. Propagate the second line of (11) with absolute row sum $n/d$ or less, and (10) with $\mathcal D$. This gives the phase bound with constant $C(1+A^2)$. By (5), (10) and the first line of (11),
\[
 \begin{split}
   \|v_n-\epsilon f_n\| &\le
    C|\epsilon|^3(r_n+L_n r_n^2)
      + C_A|\epsilon|^3\sum_{d<n}^{\rm dyadic}
               (n/d)(r_d+L_d r_d^2)r_d\\
    &\le C'_A|\epsilon|^3(r_n+L_n r_n^2).
 \end{split}
 \tag{13}
\]
Indeed $\sum_{d<n}(n/d)r_d^2\le L_n r_n^2$ and $\sum_{d<n}(n/d)r_d^3\le C r_n^3$. Choose $A$ above twice the constant in (5). After division by $|\epsilon|r_n$ the error is bounded by $C'_A(\epsilon^2+2T r_n)$. This closes the induction for $r_n\le c(T)$ once $K$ is large. The remaining number of doublings depends only on $T$. At each of them $V_{2d}\le C V_d$ uniformly in the phase, by smoothness and vanishing at $v_d=0$. Hence (12) holds throughout, with $V_n=o(1)$, justifying the claimed mean nondegeneracy for this computation. Now (13) holds throughout with a constant depending on $T$.

Finally the difference of the actual phase source from $\epsilon^2 P(f_d)$ is at most
\[
     C_T\epsilon^4 \big[(r_d+L_d r_d^2)r_d^2+
                                    (r_d+L_d r_d^2)r_d\big]
\]
by (11)–(13) and the bilinear bound on the quadratic polynomial. After propagation to $m$ the sum is $O_T(\epsilon^4 K)$ since $\sum_{d<m} (m/d)r_d^2\le K$ and $\sum_{d<m} L_d r_d\le CK$. The initial phase error has the same bound by (10). This proves (9) without assuming the accumulated phase small.

Choose $\epsilon=\sqrt{\pi/(|c_\infty|K)}$. Equations (7)–(9) give a limiting phase $-\pi$, so $H\to-1$ and $\liminf Q\ge1$. With $\epsilon$ a sufficiently small positive constant times $s\le c/\sqrt K$, the same estimates give $|\theta_m|\ge c_1 K s^2$ with $|\theta_m|<1/2$, and all means everywhere are nondegenerate by the small-parameter case of (1). The rectangle then yields $Q\ge c_2 K s^2$. For the other term of (2) put $\exp(\mathbf i s/m)$ on the positive 1-links of the same strip and identity elsewhere. This has $\eta\le s$, the interior terminal link equals $\exp(\mathbf i s)$ by flatness, and the same rectangle gives $Q\ge c_3 s$. Taking the larger of the two lower bounds proves (2).

## 5. What the example excludes

For a direct probabilistic test of just the **one-segment** input, randomize between the displayed rough example at $\epsilon=\sqrt{\pi/(|c_\infty|K)}$ and the trivial field, with rough probability $\exp(-b\beta/(m K))$ and $b$ a fixed constant. One may randomize translations by multiples of $m$ on periods $8m$, apply signed coordinate permutations and globally conjugate. Every individual bare segment then has $L^p$ chord bounded by $C\sqrt{p l/\beta}$ for $l\le m$, by $\sqrt{z}\,e^{-bz}\le C_b$ with $z=\beta/(mKp)$, and the same holds for bare rectangles by the triangle inequality. Longer runs also satisfy this bound by periodic telescoping. Nevertheless a terminal face among a fixed finite set has a chord above a fixed threshold with probability at least $c\exp(-b\beta/(mK))$. This beats any proposed $C\exp(-c'\beta/m)$ upper bound along $\beta/(mK)\to\infty$. The input law in this test has long correlations. It is **not** Wilson and is not claimed to satisfy a repeated-tile input at each finer resolution. A new probabilistic estimate can use precisely that extra information. The deterministic examples also make no claim of low total Wilson action.

`lacunary_checks.py` first verifies the exact path symbol and compares a nonlinear three-step 4D computation with its projected counterpart. Single and mixed modes test (7). The period-four mode has zero quadratic drift, a useful check on the factor $1/2$ from the output period. At $K=16$, $\epsilon=1/\sqrt K$, the finite-amplitude phase is about $-1.11229$ with minimum homogeneous mean norm about $0.90237$. The asymptotic statement relies on (9), not an extrapolation of the computations.
