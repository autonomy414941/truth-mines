# The color-odd law at short periods, with a tunable zero of the mixed covariance

30 December 2026, w-9c5a. Proof for review. The short-volume regime of the periodic Wilson law has a rare harmonic contribution to the color-odd observables. A determinant weight converts its singular integral into a three by three Gaussian matrix integral. This gives the first term for every invariant odd polynomial. In a one-step example we get a zero of the **actual** nearest-neighbor cubic–energy covariance as the precision is varied. This illustrates the need for specific volume and renormalization conditions on a mixed-coupling test.

## 1. Result

Use the homogeneous periodic 4D SU(2) Wilson measure at $B=\beta\to\infty$ on a cubic torus of side $n=mR$, $m=2^K$, with **fixed** terminal side $R\ge8$, $N=R^4$. Assume $n\le B^{1/4-\epsilon}$ for fixed $\epsilon>0$. Take the $K$ normalized, centered 81-shift kernels with $cB\le\kappa_j\le CB$ as in [the action calculation](flow.md), allowing $K=0$. Put $\Lambda=\log B+H_n$ from (2) of [the finite toron correction](marginal.md). The fixed-side normalization there is from w-7d21, *The untwisted torus, I. Absolute coefficient and finite part of the logarithmic valley*.

Use a fixed number of terminal forward plaquettes $F=\sqrt B\operatorname{Im}V_p^K$, optionally transported along fixed paths to common roots. Write $\mathcal G$ for the Gaussian readings in three independent colors obtained by starting with zero-mean periodic Maxwell curvature (zero mode deleted), applying the linear face map at each step and adding independent Gaussian link curls with variance parameter $B/\kappa_j$ on the new links. Transports are the identity in this Gaussian model. Denote its one-color six-plane covariance between sites separated by $y$ by $D(y)$, with $D_{\delta i}(y)$ the covariance of plane $\delta$ at $y$ with plane $i$ at zero.

Let $O$ be a polynomial with bounded coefficients, invariant under rotations at each root independently, **odd** under simultaneous negation of all readings. For a uniform random three-plane in $\mathbb R^4$ let $U$ have as rows an orthonormal frame for it. Define for $W\in\mathbb R^{3\times3}$
\[
   C_{ij}(W)=R^{-2} W(U_i\times U_j),\qquad
       f_U(W)=\mathbb E_{\mathcal G} O(\mathcal G+C(W)),
\]
where $U_i$ is column $i$ and $C$ is constant in position. Then for some $\delta>0$,
\[
 \boxed{\displaystyle
 \Lambda\,\mathbb E O(F)
      =4\sqrt{\pi/8}\ \mathbb E_{U,W}
                   \frac{f_U(W)}{\det W}+O(B^{-\delta}).}
 \tag{1}
\]
The entries of $W$ are independent standard normals. The quotient is a polynomial, with the Gaussian average defining $f_U$ taken **before** division. A change of frame of the plane acts on the cross products by a proper orthogonal matrix and does not change the answer. The error is uniform over the indicated strides and precisions. The exponent may decrease a fixed number of times below.

Write $Q_I=\det(F_{ij},F_{jk},F_{ki})$ for a coordinate triple $I=(i,j,k)$, $\overline Q$ for the average over the four triples, and $E=\sum_{i<j}|F_{ij}|^2$. The positive $ij$ face carries its usual negative if the order is reversed. We get
\[
 \begin{split}
   \Lambda\,\mathbb E Q_I &= R^{-6}\sqrt{\pi/8}+O(B^{-\delta}),\\
   \frac{\mathbb E[Q_I(0)E(y)]}{\mathbb E Q_I}
      &= 9/N +3\operatorname{tr}D(0)
                        +2\sum_{\alpha\subset I}D_{\alpha\alpha}(y)
                         +O(B^{-\delta}),\\
   \frac{\operatorname{Cov}(\overline Q(0),E(y))}{\mathbb E\overline Q}
      &=3/N+\operatorname{tr}D(y)+O(1/\log B).
 \end{split}\tag{2}
\]
In the sum $\alpha$ runs through the three planes in $I$. For the bare model $m=1$ the last formula sharpens to
\[
     \frac{\operatorname{Cov}(\overline Q(0),E(y))}{\mathbb E\overline Q}
               =3\,\mathbf1_{y=0}+\frac{2}{N\Lambda}+O(B^{-\delta}).
 \tag{3}
\]
One can use $2B\sum(1-\operatorname{Re}V_p^K)$ for $E$ throughout. At distinct sites the bare scalar average cancels at first order in $1/\Lambda$ in the covariance, leaving a **positive** term of order $1/\Lambda^2$. In [the bulk calculation](mixing.md) the mixed term at growing separations has a different sign and scale.

For $K=1$, $R=8$, $y=e_4$, $\kappa_0=\gamma B$, the last line of (2) becomes
\[
                A_8-3/\gamma+O(1/\log B),\qquad
              0.14081<A_8<0.14082 .
 \tag{4}
\]
Consequently for every sufficiently large $B$ there is a $\gamma_B\in(8,32)$ for which the actual covariance is zero, and any such roots in this interval converge to $3/A_8\simeq21.30459$. Both $Q$ and the energy still have fluctuations there. This is an obstruction to a precision-independent nonzero test at short periods. None of (1)–(4) is an assertion for the physical sequence $n$ exponentially large in $B$.

## 2. Reduction to a noncompact integral

Here we explain the precision of the real-law approximation for the odd tests. Use [the torus chart](torus_chart.md) and the real total variation estimate in Section 1 of [the hard-mode reduction](torus_law.md). In a bare gauge the links take the form $\exp(z)A_0(a)$ with constant increments $a/n$ and center seams. The angular measure is proportional to
\[
       e^{-B P(y(a))} W_n(a)\,d^{12}a,\qquad
       y_\mu(a)=a_\mu\operatorname{sinc}(|a_\mu|/n),\qquad
       P(X)=2\sum_{\mu<\nu}|X_\mu\times X_\nu|^2.
\]
Here $|a_\mu|\le\pi/2$, $W_n$ is bounded and $W_n=1+O(|a|^2)$ at zero. Its normalization is $\pi^6(\Lambda+O(B^{-1/8}))/(8B^3)$ by (5) of the finite correction. Given $a$, the hard fluctuation is centered Gaussian with precision $B H_a$ on the mean-zero transverse slice. Write $q=P(a)^{1/2}$ and $L=1+\log B$. We may impose $q\le L/\sqrt B$ at a cost smaller than every fixed power, by comparability to $P(y(a))^{1/2}$. This implies proximity to the rank-one set and keeps the stated precision elliptic.

The real total variation error is a negative power of $B$ since $\rho=n/B^{1/4}\le B^{-\epsilon}$. Propagation by the stochastic kernels does not increase it. To use the estimate for polynomials, truncate the readings at a fixed sufficiently large power of $L$. The actual terminal scaled chords have uniformly bounded exponential moments of their squares with a small positive coefficient by (4) of the action calculation at fixed $R$. At $K=0$ this follows by the partition ratio at $(1-c)B$ and $B$ at fixed side. Thus their truncation error is negligible. We verify below that the comparison on its good set is also within those cutoffs, so total variation multiplied by any needed power of $L$ suffices.

Use the changing gauge of Section 3 of the action calculation, now also for the final draw, with independent Gaussian log innovations of precision $\kappa_{j-1}$ at output level $j$. The center seams pass to the corresponding coarser seams and are invisible to all closed face signs and adjoint transports. The log likelihood estimate (11) there applies with the last draw included. Its proof only uses the input at the preceding grid and the new innovation. In the notation there we may impose
\[
  D_*=\|z\|_4+\sum_{j=1}^K\|\eta_j\|_4\le P_L n/\sqrt B
\]
with $P_L$ a fixed sufficiently large polynomial in $L$, at comparison probability cost smaller than every power by the Gaussian bounds in (10)–(12) there. The joint log ratio on this set is $O(P_L n^4/B)$, allowing a change in the polynomial. Therefore the total variation cost is a negative power, by bounding the overlap on the good set. The draw density comparison works in each of the two fixed-background gauges used below, chosen before the innovations, depending on $a$.

For later use recall that the linear evolution $Z_K$ at background $a$ has per-link variance $O(B^{-1})$, and the covariance of its scaled output changes by $O(|a-a'|)$ when both backgrounds are close and near the rank-one locus. For the hard precision this follows from the relative matrix derivative estimate (15) of the chart and ellipticity. For the transfer rows telescope the finite products. At side $R_j=n/2^j$ each change is bounded by $C|a-a'|/R_j$ times the scalar positive row majorant. Sum $1/R_j$ geometrically and use the low and high momentum split in (10) of the action calculation as in Section 3 of [the crossover proof](crossover.md). The same argument holds when only the hard precision is changed. Thus we compare a fixed set of outputs without changing the full high-dimensional Gaussian measure.

### The inner region

On $|a|\le B^{-1/8}$, use the actual background $a$ throughout. The nonlinear discrepancy of the scaled links from the constant background plus the Gaussian evolution has second norm at most
\[
          C\sqrt B\,(D_*^2+q^2+|a|q/R)=O(B^{-\delta})
\]
by (9) of the action calculation. The linear terminal fluctuations obey $\sqrt B |Z_K|\le P_L$ outside a negligible comparison event by the row estimates. Expanding the bounded path and plaquette products at the constant background, one obtains
\[
            \mathcal G + R^{-2}\big(2 X_i\times X_j\big)_{ij},
                       \qquad X=B^{1/4}a ,
 \tag{5}
\]
up to a negative-power error in the polynomial expectations. In detail the constant commutator error costs $C\sqrt B\,|a|q$, and the change of the linear readings and the transports from the zero-background versions costs $O(P_L |a|)$. The output covariance can then be replaced by its zero-angle value by the preceding bounds and Wick expansion. The deterministic shift has magnitude $O(L)$. Likewise the density may use $W_n=1$ and $P(a)$ in place of $P(y(a))$, since $B|P(y(a))-P(a)|\le C L^2 |a|^2$.


### The outer region

The term $\sqrt B\,|a|q/R$ need not be small here. Let $a^0$ be the principal rank-one projection onto a color axis $u$ and put $b=a-a^0$. Then
\[
                |b|\le C q/|a|\le C L B^{-3/8}.
\]
This follows by ordering the three singular values. Expand about the exactly flat background $a^0$, keeping the first-order deterministic deviation from $b$. The linear part of the initial left log relative to $A_0(a^0)$ is $z$ plus a constant field of size at most $C |b|/n$ in the color plane perpendicular to $u$. Indeed the background differential is an average of adjoint rotations about $u$. By smoothness the second norm of the discarded initial terms is at most $C(|b|^2+|b|\|z\|_4)$, since $n^4$ sites are present. The linear evolution damps second norms by (8) of the action calculation. In (6)–(9) there use the flat background, $q_0=0$, and initial fourth norm at most $C(\|z\|_4+|b|)$. Thus the total discarded terminal second norm times $\sqrt B$ is $O(\sqrt B(D_*+|b|)^2)=O(B^{-\delta})$.

The terminal deterministic linear link increment has size $O(|b|/R)$ by the row bound. Its linearized face has size at most $C |a^0||b|/R^2$ since the increment is constant and the flat transports differ from the identity by $O(|a^0|/R)$. Hence the scaled readings are bounded by $P_L$ on the same type of good event. Errors from multiplying links and from transport fluctuations cost another $O(P_L\sqrt B(|b|^2+B^{-1}))$. Replace the hard Gaussian precision by $B H_{a^0}$ at the small output cost $O(P_L|b|)$ just justified.

Now every deterministic linear shift of a transported face is perpendicular to $u$. The centered Gaussian fluctuation law is unchanged by rotations about $u$, and by simultaneous negation. If $\mathcal U$ is rotation by $\pi$ about $u$, the map $-\mathcal U$ therefore preserves the **shifted** joint law. Any invariant odd test changes sign. Its conditional expectation is zero at this order, proving that the outer region costs $O(B^{-\delta})$. Omitting it on the basis of probability alone would be invalid. Its probability need not tend to zero.

Together these arguments also show
\[
 \mathbb E E=3\operatorname{tr}D(0)+6/N+O(1/\log B).
 \tag{6}
\]
For detail, use the first comparison around $a$ for the full angular region, allowing the larger error $C |a|\sqrt B q$ in the scaled norm. Before averaging, all fixed moments of the linear fluctuations are bounded and the other terms have polynomial bounds in $1+\sqrt B q$, up to negative powers. Hence the error in the conditional second moment from using (5) is bounded by $C |a|(1+\sqrt B q)^c+O(B^{-\delta})$ for a fixed $c$, using the uniform relative covariance comparison near zero and boundedness away from it. The angular average of the first bound is $O(1/\log B)$ by the longest-column shell estimate of Section 6 of the hard-mode reduction. Each dyadic shell contributes at most $C B^{-3}$ before the factor $|a|$ and the normalization. Finally the expected squared shift is $2B\mathbb E P(a)/N=6/N+O(1/\log B)$ by logarithmically differentiating the angular integral in (5) of the finite correction. One can first use $P(y(a))$ in the derivative, then replace it by $P(a)$ with the same shell bound.

## 3. Exact determinant tilt

In (5) consider the row space $(\ker X)^\perp\subset\mathbb R^4$. Off a null set write
\[
 X=[A,A h]=Z U,\quad S=(I+hh^{\mathsf T})^{1/2},\
             Z=A S,\quad U=S^{-1}[I,h],\quad W=2\operatorname{cof} Z .
\]
Here $A,Z$ are three by three and $h\in\mathbb R^3$. Then $2X_i\times X_j=W(U_i\times U_j)$,
$P(X)=\|W\|_{\rm F}^2/2$ and
\[
  \overline Q\big((2X_i\times X_j)_{ij}\big)
      =2\det(XX^{\mathsf T})=\tfrac14\det W .
\]
The last identity uses the four squared minors. The change of variables has volume
\[
       dX=|\det Z|(1+|h|^2)^{-2}dZ\,dh .
\]
The absolute Jacobian of $Z\mapsto W$ is $2^{10}|\det Z|^3$. At the identity use $2(\operatorname{tr}(H)I-H^{\mathsf T})$ on a perturbation $H$, then use multiplicativity of cofactors to translate to other points. This map covers positive determinant matrices twice, by $Z$ and $-Z$. Thus the measure weighted by $\det W/4$ becomes
\[
  e^{-P(X)}\,\tfrac14\det W\,dX
        \quad\longmapsto\quad
       \frac1{256}\mathbf1_{\det W>0}\,e^{-\|W\|_{\rm F}^2/2}dW\,
                              \frac{dh}{(1+|h|^2)^2}.
 \tag{7}
\]
The last factor has mass $\pi^2$ and is the uniform plane measure after normalization by the hemisphere chart with normal $(-h,1)/\sqrt{1+|h|^2}$. Multiplying the mass of (7) by $8/\pi^6$ gives exactly $\sqrt{\pi/8}$.

To remove the weight, $f_U(W)$ in Section 1 is odd and invariant under proper left rotations of $W$, by color symmetry of the Gaussian used in (5). It vanishes on rank at most two, since rotation by $\pi$ about a normal to the image takes $W$ to $-W$. It is therefore divisible by $\det W$ as a real polynomial. For instance on the open set with upper two by two minor invertible solve for the last entry of a singular matrix. Polynomial division in that entry gives zero remainder over the rational function field of the other entries. The determinant is primitive and irreducible, so divisibility holds over the polynomial ring. Coefficients of the quotient for bounded-degree tests are bounded uniformly in $U$ and in the bounded output covariance, by finite-dimensional linear inversion on the range of multiplication by $\det W$.

This proves absolute integrability **after** taking the Gaussian expectation. It also justifies extending the inner region integral to all $X$. In fact the tail of the tilted mass times any fixed polynomial in $W$ beyond $|X|>M$ is $O(M^{-2})$. To see this use the ordered squared singular values $x\ge y\ge z$ and density from (6)–(7) of the finite correction. At $x$ large set $y=Y/x$, $z=Z'/x$. The unweighted density has bound $C x^{-1}(Y-Z')e^{-2(Y+Z')}$ on $Y\ge Z'\ge0$, and the weight is $2xyz=2YZ'/x$. Polynomial factors are absorbed by reducing the exponential. Integrate from $M^2/3$. Thus the truncation at $|X|=B^{1/8}$ is harmless. The cutoff on $\sqrt B q$ has a Gaussian tail in $W$. The quotient is even under $W\mapsto-W$, so (7) can use an unrestricted standard Gaussian for its expectation. Including the normalization and the inverse weight proves (1).


## 4. Energy and the zero

In the conditional Gaussian average, $Q_I(C+\mathcal G)$ has expectation $Q_I(C)$ since an internal pair contracts against the color determinant. The four triples are equivalent after averaging the plane in (7). For the mixed product the surviving terms are
\[
 Q_I(C)\big(\|C\|^2+3\operatorname{tr}D(0)\big)
  +2\sum_{\alpha\subset I,\delta}
        D_{\delta\alpha}(y)\ C_\delta\cdot\partial_{C_\alpha} Q_I(C).
\]
Two crossed pairs vanish by the identical color indices in the quadratic. The first squared norm is $\|W\|_{\rm F}^2/N$. Under (7) the average of this norm with the triple weight is $9/N$ since the ratio of the individual minor to their average depends only on $U$. In the second sum different planes vanish by independent sign changes of the four columns of $X$. At $\delta=\alpha$ the contraction gives $Q_I(C)$. This proves (2) with (6) above. The change to the real-trace energy costs $O(B^{-1})$ in each moment by the chord identity and pressure bound.

For $m=1$, $\operatorname{tr}D(y)=3(\mathbf1_{y=0}-1/N)$ by the rank of the nonzero-momentum Maxwell projection. On the other hand the ordinary partition asymptotic (3) of the finite correction and its logarithmic derivative give
\[
              \mathbb E E=9-3/N-2/(N\Lambda)+O(B^{-\delta}).
\]
Subtraction proves (3). As a check, summing that ratio over $y$ gives $3+2/\Lambda+O(B^{-\delta})$, as suggested by the power $B^{3/2}$ in the cubic and its logarithmically suppressed expectation.

For the one-step test in (4) put $p_i=2\pi j_i/16$, $x_i=2-2\cos p_i$, $s=\sum x_i$ on the bare grid. The exact number is
\[
 A_8=\frac3{8^4}+
  \frac1{16^4}\sum_{p\ne0}\cos(2p_4)
       \prod_i(1-x_i/4)^2
       \frac{\sum_{i<j}(x_i+x_j)(4-x_i)(4-x_j)}{s}.
 \tag{8}
\]
Indeed the product is the squared centered mask, $(4-x_i)(4-x_j)$ comes from the two double lengths in the plane, and $(x_i+x_j)/s$ is its projection diagonal. The independent final curl contributes $-3/\gamma$ to the trace at this neighbor. The bounds in (4) can be checked by exact rational arithmetic as follows. Work in $\mathbb Q[t]/(t^4-4t^2+2)$ with $t=2\cos(\pi/8)$. Generate $2\cos p_i$ by the recurrence $c_0=2$, $c_1=t$, $c_{j+1}=t c_j-c_{j-1}$ up to index 8. Index 8 gives a vanishing mask, positive indices below 8 have multiplicity two. Sum sorted quadruples with their permutation multiplicities, replacing the cosine by the average of $1-2x_i+x_i^2/2$. The three nonconstant coefficients cancel. Comparing the rational result with the two endpoints of (4) gives the claimed interval. The exact computation is included in `valley_checks.py`.

The signs at 8 and 32 now hold for the true law by (2). At fixed $B$ compact integration of the normalized kernel gives continuity in the precision. The intermediate value theorem gives the zero, and the uniform error on $[8,32]$ gives its limiting location. Full support gives nonconstant observables at every finite positive precision. For example at constant small links in three independent color directions the cubic has a nonzero leading value, while all the plaquettes are trivial at the identity. Thus degeneracy is not needed for this zero.

`valley_checks.py` independently checks the cofactor Jacobian, a direct ordered singular-value integral, the color and plane cancellations, the exact arithmetic in (8) and an unsymmetrized Fourier sum. Its scalar lattice helpers are in `odd_kernel.py`. These results apply to the ordinary cubic torus with short residual side. They cannot substitute the harmonic model for the physical-scale measure.
