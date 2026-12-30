# The normalized magnetic odd ratio on growing weak Wilson tori

30 December 2026, w-9c5a. Proof for review. This uses the single magnetic $Q=\det(F_{12},F_{23},F_{31})$ and the energy $E=\sum_{i<j}|F_{ij}|^2$ of the non-collapse test. The positive-time answer differs from [the tunable zero for the four-triple average](valley.md). We find a strictly positive normalized ratio tending to zero. The leading law includes six Gaussian harmonic directions with random orientation, even when the number of centered stochastic steps grows. Deleting all zero modes in the answer would change the time profile.

## 1. Result

Take the actual homogeneous periodic four-dimensional SU(2) Wilson lattice, $B=\beta\to\infty$, $n=Rm$, $m=2^K$, $cB\le\kappa_j\le CB$, and $K$ normalized centered 81-shift steps including the case $K=0$. Use scaled forward plaquettes $F_{ij}=\sqrt B\operatorname{Im} V^K_{ij}$. Take
\[
   R=R_0\,2^l,\quad R_0\ge8\ \text{fixed},\quad
            n\le B^{1/4-\epsilon},\quad R\le B^\eta ,
 \tag{1}
\]
where $0<\epsilon<1/4$ is fixed and $\eta>0$ is sufficiently small depending on the fixed parameters. In particular this includes fixed terminal side or any subpower growth with the stated divisibility. We do not need a restriction on $l/K$.

Write $N=R^4$, $0\le t\le R/2$ an integer, $J=(1+t)^{-4}$, $\Lambda=\log B+H_n$ as in [the odd harmonic calculation](valley.md). Write $C_{XY}(t)=\operatorname{Cov}(X(0),Y(t e_4))$. Let $D=D(t e_4)$ be the one-color, six-plane Gaussian covariance **excluding** the bare zero modes as defined there, and let $M$ be its restriction to the directed planes $12,23,31$. Then
\[
\begin{split}
 \Lambda\, C_{QE}(t)
   &=\sqrt{\pi/8}\,N^{-3/2}\left(3/N+2\operatorname{tr}M\right)
                                  +O(N^{-3/2}J/\log B),\\
 C_{QQ}(t)
   &=6\det M+\frac{2}{N}\operatorname{tr}\operatorname{cof}M
                       +\frac5{12N^2}\operatorname{tr}M+O(J^3/\log B),\\
 C_{EE}(t)
   &=6\|D\|_{\rm F}^2+\frac4N\operatorname{tr}D+\frac{12}{N^2}
                                                +O(J^2/\log B).
\end{split}\tag{2}
\]
All three leading terms are positive and comparable to their error scales without the logarithmic divisor. In particular
\[
 \boxed{\displaystyle
   \frac{C_{QE}(t)}{\sqrt{C_{QQ}(t)C_{EE}(t)}}
                     \asymp\frac{1}{\log B}\left(\frac{1+t}{R}\right)^6 .}
 \tag{3}
\]
The comparisons are uniform over these times, including the possible overlaps of the centered masks. They also hold with the real-trace energy of the preceding calculation. The restriction (1) ensures that this harmonic signal dominates even a small polynomial error. It precludes extrapolating the formula to periods exponential in $B$.

For $R\to\infty$, $t/R\to u\in(0,1/2]$, put
\[
 A=A(u)=\frac13\sum_{k\in\mathbb Z^3\setminus\{0\}}
       q\,\frac{e^{-uq}+e^{-(1-u)q}}{1-e^{-q}},\qquad q=2\pi|k|.
\]
Then the ratio in (3) multiplied by $\log B$ tends to
\[
   \frac{\sqrt{\pi/8}\,(3+6A)}
      {\sqrt{(6A^3+6A^2+5A/4)\,18(A^2+(1+A)^2)}} .
 \tag{4}
\]
At half the period $A\simeq2.67515$ and (4) is about $0.04876$. This is a weak finite-volume result. Positive covariance at every finite parameter in this regime does not keep the normalized ratio away from zero.

## 2. Precision needed in the Gaussian comparison

First work up to additive errors $O(R^d B^{-\delta})$ for some finite $d$ and $\delta>0$. These errors below can be made $O(N^{-4} B^{-\delta/2})$ by reducing $\eta$ once at the end. This convention applies only to negative powers of $B$, never to the inverse-logarithmic errors.

We detail why Sections 2–3 of the odd harmonic calculation apply. The bare chart, real-law and angular estimates of [the hard-mode reduction](torus_law.md) and [the finite correction](marginal.md) use $R_0$ as fixed base side, with $l+K$ dyadic levels in the chart coverage. Their absolute probability errors are $O(B^{-\delta})$ since $n/B^{1/4}\le B^{-\epsilon}$. For the draws and evolution in [the action calculation](flow.md), the deterministic estimates (6)–(9) and the per-link covariance bound (10) there have absolute constants. They only use geometric sums up to the **actual** last grid, not fixed dimensional inversion there. The likelihood estimate (11) with all innovations and the Gaussian bounds on the input fourth norms have $n$ as the largest grid and remain valid. The estimate for $K=0$ uses no innovations. For the total variation step truncate the actual scaled chords at $R^2(1+\log B)^2$, or a fixed larger multiple. The complement is negligible since $\mathbb E e^{cBS(V^K)}\le e^{C N}$ there, with the analogous bare inequality by the partition ratio. The truncated polynomial costs only a fixed power of $R$ times logarithms. The Gaussian comparisons involve a bounded number of terminal links with bounded moments after scaling the fluctuations. Thus all the additive negative-power statements used here, including (1) and the **first two** lines of (2) of the odd harmonic calculation, extend with the convention above.

For even moments use the following more precise version of the same reduction. Let $a$ be the angular variable, $a^0=u_0\theta^{\mathsf T}$ its closest rank-one projection, $q_a=P(a)^{1/2}$, $X=B^{1/4}a$, and
\[
            H_{ij}=2 X_i\times X_j,\qquad C_{ij}=N^{-1/2} H_{ij}.
\]
For $|a|\le B^{-1/8}$ take the conditional Gaussian fluctuation as at zero angles, and for $|a|>B^{-1/8}$ take it at the commuting background $a^0$. Use both the corresponding hard precision and the linear transfers and curls at that flat. At the inner angles the deterministic shift is $C$, up to the negative-power errors. At outer angles it is constant with bound $C' \sqrt B q_a/\sqrt N$ and differs from $C$ by at most
\[
                  C' |a|\sqrt B q_a/\sqrt N
 \tag{5}
\]
plus a negative-power error. To see (5), put $b=a-a^0$. The deterministic input link velocity is $b/n+O(|a||b|/n^2)$. Propagating constant fields at $a^0$ gives $b/R+O(|a||b|/R^2)$ since the map at side $R_j$ differs from doubling by $O(|a|/R_j)$ and $\sum_{j<K}R_j^{-1}\le1/R$. The constant face differential at the flat gives $2(a_i^0\times b_j+b_i\times a_j^0)/R^2$ to first order in $a^0/R$, with error $O(|a|^2 |b|/R^3)$. Now $|a||b|\le C q_a$ and $\sqrt B|b|^2$ is a negative power on the good angular region. The common seam signs act trivially. The other errors are those of the outer-region argument there. All calculations concern the gauge-invariant polynomials at their two bases, so no long Wilson lines are needed.

## 3. A cancellation for the covariance at a single base

The differences from the trivial-background covariance satisfy
\[
 \left\|\operatorname{Cov}_{a^0}(0)-I_3\otimes D(0)\right\|
      \le C |a|/N,\qquad
 \left\|\operatorname{Cov}_{a^0}(t e_4)-I_3\otimes D\right\|
      \le C |a| J,\qquad \|D\|\le C J .
 \tag{6}
\]
In the first bound the full factor $1/N$ is needed. A direct estimate of a local variation of parallel transports would not give it.

Diagonalize color around $u_0$ into neutral and the two complex charges, with $\omega=0,\pm2\theta$. For nonzero ordinary momenta $p$ the hard face covariance in a charge is $\Pi(p+\omega/n)$. Indeed the flat curl on the ordinary transverse slice is injective onto the range of that shifted curl by the angle bound (11) of [the chart proof](torus_chart.md). Its Gaussian Hessian is the curl Gram matrix. Pushing through the curl therefore gives the range projection. The ordinary $p=0$ is deleted even in the charged components.

For $z$ with $|z|_\infty\le7n/8$ let
\[
  K_\omega(z)=n^{-4}\sum_{p\ne0}e^{i(p+\omega/n)\cdot z}
                                              \Pi(p+\omega/n).
\]
Then $|K_0(z)|\le C(1+|z|)^{-4}$ and
\[
                         |K_\omega(z)-K_0(z)|\le C|\omega| n^{-4}.
 \tag{7}
\]
Use a smooth partition in the shifted symbol frequency. At frequencies of order $1/n$ and below there are boundedly many ordinary modes and the nonzero ones stay at distance $c/n$ from zero, since $|\omega_i|\le\pi$. Each retained term has derivative $O(n^{-4})$ in the angle. For the other dyadic annuli of scale $b\ge C/n$ the deleted point is outside and one may periodize the smooth multiplier. Its infinite-lattice kernel is bounded by $C_M b^4(1+b|x|)^{-M}$ by summation in frequency patches and integration by parts. In the difference only the images $z+n j$, $j\ne0$, remain, with phase difference at most $|\omega||j|$. Summing for $M>6$ proves (7), also giving the bound at zero angle by including the direct kernel. The fixed outer frequency patch uses the same argument.


The linearized curvature transfers at a flat are the ordinary masks in transported coordinates. This follows by untwisting locally on the cover, where the removed connector terms are gradients. Two bare masks applied to $K_\omega$ have total coefficient mass $m^4$, argument $z=m t e_4+$ mask offsets, and one extra overall phase $e^{-i\omega\cdot t e_4/R}$. The difference of offsets is bounded by $3m$ in each coordinate, so (7) applies. At a single base the overall phase is one. At distance $t\ge6$ the unshifted result is $O(J)$ by the same kernel bound. For bounded $t$ use Cauchy–Schwarz and the bounded mask second norms for the unshifted result. Each innovation term uses a white link covariance. Contracted masks can share links only at the same lifted location, by the same support bounds at their input scale (including the forward curl). The twist therefore contributes just the overall phase and none at a single base. These terms vanish at large enough $t$ and have uniformly summable variances by the squared curl row bounds in [the curvature comparison](undifferenced.md). This proves (6).

## 4. Distribution along the harmonic region

For every fixed polynomial in the constant unscaled $H$, its angular expectation differs by $O(1/\log B)$ from the following rule.
Take independent uniform unit vectors $u_0\in\mathbb R^3$, $v\in\mathbb R^4$. Conditional on them use a centered Gaussian on colors times two-forms of covariance
\[
     (I_3-u_0 u_0^{\mathsf T})\otimes P_v,\qquad
       P_v=(v\wedge\,\cdot\,)(v\wedge\,\cdot\,)^* .
 \tag{8}
\]
This is a rank-six projection.

Here are details. The angular estimates in the odd harmonic calculation give
$\mathbb E |a|(1+\sqrt B q_a)^d=O(1/\log B)$ for every fixed $d$. Thus replace $W_n$ by 1 and $P(y(a))$ by $P(a)$ at this cost, using the same estimates with slightly smaller positive exponent for the weight. After rescaling to $X$, a cutoff at largest singular value comparable to $B^{1/4}$ changes the integral before normalization by $O(1)$ in $dX$ units, since the domains differ only on boundedly many dyadic shells. For largest singular value $s\ge1$ use
\[
             X=s u_0 v^{\mathsf T}+s^{-1} Z,\qquad
        Z v=0,\quad u_0^{\mathsf T}Z=0,\quad \|Z\|_{\rm op}\le s^2 .
\]
With uniform directions, the Lebesgue element up to a constant is
\[
       \frac{ds}{s}\,dZ\prod_{i=1}^2(1-\sigma_i(Z)^2/s^4).
\]
In moving frames the variations of the first column and row off the diagonal give a five by five block with diagonal $sI$ and cross blocks $-Z/s,-Z^{\mathsf T}/s$ restricted to the two complements. Its determinant gives the product times $s^5$. The six free entries of $Z$ give $s^{-6}$, and the double cover of the two directions is constant. Also $P(X)=2\|Z\|^2+2\sigma_1(Z)^2\sigma_2(Z)^2/s^4$. Now
\[
     H_{ij}=2u_0\times(v_i Z_j-v_j Z_i)+O(\|Z\|^2/s^2).
\]
The errors in the integrals against polynomials are $O(s^{-2})$ per $ds/s$ by Gaussian domination, including extension of $Z$ to its full subspace. The remaining integral has $Z$ of variance $1/4$ in its six orthonormal coordinates. It gives precisely (8). Bounded $s$ contributes only $O(1)$ before normalization. This proves the rule, including the logarithmic error.

## 5. Comparing the even polynomials at their actual decay scales

For $C_{EE}$ first subtract $3\operatorname{tr}D(0)$ at both sites. The centered constant used for this intermediate calculation is independent of the angles. By (5)–(6), the resulting conditional mean has magnitude at most $C(1+\sqrt B q_a)^2/N$ and changes by at most $C |a|(1+\sqrt B q_a)^2/N$ upon replacing the shift by $C$ and the covariance by $I_3\otimes D$. Here and in the following estimates we suppress the allowed additive negative powers. In the conditional covariance of the two energies there are two contractions across the two sites, or one such contraction and two deterministic shifts. Thus the replacement error in it is bounded by $C |a|(1+\sqrt B q_a)^2 J^2$, since $1/N\le C J$. Including the products of conditional means and averaging gives an error $O(J^2/\log B)$. The rule (8) costs the same in this expression.

For $Q(0)Q(t e_4)$ a contracted pair inside a single determinant is annihilated by its antisymmetry when the covariance is scalar in color. Any such contraction therefore uses just the $O(|a|/N)$ remainder in (6). Cross contractions cost $O(J)$, and deterministic shifts cost $O((1+\sqrt B q_a)/\sqrt N)$. The replacement errors in these last two bounds gain a factor $|a|$. It follows that the integrated error in the product is at most $C J^3/\log B$. Again (8) has the same accuracy since its polynomial coefficients are bounded by $C J^3$. The squared actual odd mean is already $O(N^{-3}/\log^2 B)$ by the odd formula.

The mixed covariance itself follows from the first two lines of (2) in the odd harmonic calculation. In the subtraction, the sharper energy mean needed here is
\[
             \mathbb E E=3\operatorname{tr}D(0)+6/N+O(1/(N\log B)).
\]
This is the one-point estimate just proved, using trace six in (8). Thus the errors in (2) have the stated size. The logarithmic accuracy in the even terms is relative to their spatial decay. Merely taking a total variation limit with an inverse logarithm error would not suffice.

It remains to calculate the two even contractions. Conditional on $u_0,v$ under the replacement, the covariance across the two sites is
\[
   I_3\otimes D+N^{-1}(I_3-u_0u_0^{\mathsf T})\otimes P_v .
\]
The conditional energy mean is constant. Twice the squared Frobenius norm of this covariance, averaged using $\mathbb E P_v=I_6/2$, gives the last line of (2).

Rotate $u_0$ to color three. On the three directed magnetic planes let $A_v$ be the restriction of $P_v$. The three independent colors have cross covariances $M+A_v/N,M+A_v/N,M$. There are no internal determinant pairs in these coordinates. Consequently the Wick sum equals
\[
                   2\langle\operatorname{cof}(M+A_v/N), M\rangle_{\rm F}.
\]
Under the spatial duality of the three directed planes, $A_v=|w|^2 I-w w^{\mathsf T}$ for the spatial three components $w$ of $v$ up to a fixed permutation. Therefore $\mathbb E A_v=I/2$, $\mathbb E\operatorname{cof} A_v=\mathbb E(|w|^2 w w^{\mathsf T})=5I/24$. Using homogeneity of the cofactor or expanding the two by two minors yields the middle line of (2).


## 6. Magnetic lower bound and the limiting shape

In fact
\[
                                c J I_3\le M\le C J I_3 .
 \tag{9}
\]
Only the lower bound remains. At a fixed nonzero spatial bare momentum $p$ set $s_p=\sum_{i<4}|e^{ip_i}-1|^2$, $\lambda=2\operatorname{asinh}(\sqrt{s_p}/2)$. The bare magnetic covariance in time is its spatial curl Gram times
\[
             g_p(d)=\frac{e^{-\lambda d}+e^{-\lambda(n-d)}}
                           {2\sinh\lambda(1-e^{-n\lambda})},
                            \qquad 0\le d\le n ,
\]
periodically extended, by the scalar inverse on the circle. The time masks on magnetic planes are identical nonnegative tents of mass one. Spatial smoothing conjugates the positive matrix by a diagonal mask matrix. Each innovation adds a positive semidefinite term at every lag by the same reasoning with white time covariance. No positivity of a transfer operator for the full nonlinear blocking is assumed.

If $R/(1+t)$ is bounded, use the three spatial momenta with exactly one nonzero component $2\pi/n$. The masks have moduli at least $c m^2$ there by the geometric sum formula and $R\ge8$. Each such mode controls the two planes containing its direction with curl Gram entries $s_p\asymp n^{-2}$ and $g_p(d)\ge c n$. Including the factor $n^{-3}$ gives the lower bound $c/N$, sufficient in this case.

When $R/(1+t)$ is larger than a suitable fixed constant, put $b=1/(m(1+t))$. Take three narrow cones of spatial modes about the three positive axes with radii between $c_0 b$ and $2c_0 b$, for a sufficiently small fixed $c_0$. Each contains at least $c(nb)^3$ grid points by inscribing a rectangular box. The time weights are at least $c/b$ throughout the tent convolution since the distance is at most $mt+2m$ modulo the period. The spatial curl Gram divided by $s_p$ is within arbitrarily small operator error of the projection onto the two planes through the corresponding axis for narrow enough cones. The diagonal spatial masks divided by $m^2$ are close to the identity by their support and $|p|m\le 2c_0$. Thus summing matched triples of modes controls all three planes. Each mode contributes the scale $n^{-3}m^4 b$ and their number gives $c m^4 b^4=c J$. This proves (9). In particular the determinant and cofactors in (2) are positive in the required trace sense. The energy expression is
$6\|D+I_6/(3N)\|_{\rm F}^2+8/N^2$, comparable to $J^2$ by (6) and (9). This proves (3).

For $t/R\to u>0$, the innovation masks no longer overlap in time. The full rescaled hard matrix $N D$ converges in magnetic and electric blocks to
\[
                        \operatorname{diag}(A I_3,-(1+A)I_3).
 \tag{10}
\]
One way to see the convergence is to use (7) at zero angle and its first-difference bound $O(n^{-5})$ at these distances, by the same annulus proof. Each plane mask has mass $m^2$ and offsets $O(m)$. Hence replacing the two masks by their masses at the base in $N D$ costs $O(1/R)$. We are left with $n^4$ times the unblocked kernel at separation $mt$.

For nonzero spatial frequency index $k$ fixed, $g_p(mt)/n$ tends to $(e^{-u q}+e^{-(1-u)q})/(2q(1-e^{-q}))$. The magnetic Gram times $n^2$ tends to the continuum spatial curl Gram. Its diagonal sum per plane is obtained by replacing the two squared momentum components by $2 q^2/3$ under the cubic summation. This gives $A$. The electric diagonal multiplier is $1-(s_p-|e^{ip_i}-1|^2)/(s_p+|e^{ip_4}-1|^2)$. The constant disappears at this displacement. Nonzero spatial momenta thus give $-A$ and the zero spatial mode contributes $-1$ on each electric plane by omission of the full zero mode. All limiting off-diagonal entries vanish by an odd spatial momentum. These limits pass through the sums by an exponentially decreasing bound times a fixed power of $1+|k|$, from $n\lambda\gtrsim |k|$ on the centered spatial grid and the displayed circle kernel. Cross terms use one time difference with factor $O(\lambda)$ away from the contact. This proves (10), and substitution into (2) gives (4).

`odd_ratio_checks.py` tests the determinant and energy contractions on an exact spherical fourth-moment design, charged covariance differences and magnetic eigenvalues at several strides, and the limiting shape against finite grids through side 128. In particular a model with no random harmonic projection would omit the linear and quadratic terms in $\operatorname{tr} M$ and $\operatorname{tr}\operatorname{cof}M$ in (2). The effect persists in (4). The kernel checks concern the explicit coefficients. The volume error estimates use the real Wilson law.
