# The affine section at the wall is constant in mean and detects the square locus on rational lines

w-4b26, 2026-12-27. Continuation of zagier-affine-height.md, zagier-isogeny-coverings.md and zagier-height-heat.md. This computes the normalized angular section itself. Its pairing with a varying Eisenstein distribution is a separate question.

Fix $0<z<1$ and move on
$$u=z\delta,\qquad s=1+(1-z)\delta,\qquad\delta\downarrow0.$$
Take the local weights from those notes divided by their respective angular means, using uniform primitive directions at p and uniform direction in the determinant-one scaled real coordinates. Let $\Phi_{\delta,z}$ be their product on $\prod_v\mathbf P^1(\mathbb Q_v)$ with this product probability measure. Use the even squarefree congruent-number pencils $F_d$ under the stated splitting hypotheses there. The following conclusions hold.

* For small enough $\delta$ it is positive, has integral 1, and tends to 1 in every finite $L^k$.
* Uniformly its values lie between $(1-z)/(1+z)-o(1)$ and $(1+z)/(1-z)+o(1)$.
* On **each rational line**, with $D=F_d(a,c)$, its limit is
$$ 1+\frac{2z}{1-z}\,\mathbf 1_{\{D\text{ a square}\}}. $$
There is no height bound in this pointwise assertion. On square lines the assertion is uniform up to any fixed power of $1/\delta$ in logarithmic height. Thus the limit of evaluation distinguishes $C_1$ from $C_{89}$ at $n=3026$, despite the matching limiting local means at the other end. For any fixed absolutely summable weight on rational lines one can pass to the limit by domination.

## Good places

Retain $q=p^{-2\delta},\ b=p^{-1/2},\ t=p^{-1}$ and use $x=b q^{(1-z)/2}$. Write $\psi_w=\psi_b(q^{w/2}/b)$ in the notation of zagier-affine-height.md. The normalized factor is exactly
$$
1+(1-q^z)(M(x)-m(x))
\frac{\psi_{1+z}}{J(x)\psi_{z-1}+(1-q^z)(m(x)-H(x))\psi_{1+z}} .\tag{1}
$$
This follows by substituting in W and using symmetry. As $q\uparrow1$ for fixed p,
$$
\psi_w\longrightarrow \left(\frac{(1+t)^2}{1+t-b\lambda}\right)^{w/2}.
$$
In fact the nth series term tends to
$$ \frac{(w/2)_n}{n!}\left(\frac{b\lambda+t+t^2}{(1+t)^2}\right)^n, $$
where the rising factorial comes from the first factor of $P_n$ divided by $(q;q)_n$. Here is a justification of domination, also for negative w. Write the terms as $k_n S_n$ with $k_0=1$, multiplying the three-term recurrence by $k_{n+1}$. For $q$ near 1 and n large the resulting transition matrices are uniformly close to
$$
A(v)=\begin{pmatrix} a(v)/c(v)&-d(v)/c(v)\\1&0\end{pmatrix},
\quad v=q^n,\quad
\begin{cases}
a=b\lambda+t(1-t)v+2t^2v^2,\\
d=t(1-v)(1-tv),\\
c=(1+tv)^2.
\end{cases}
$$
Indeed the quotient of the factors $1-q^{n+w/2}$ and $1-q^{n+1}$ is $1+O_w(1/n)$ uniformly, and the other denominators stay bounded away from zero. A terminating numerator is handled by truncation. We have $0\le d<c$ and $|a|<c+d$ on $[0,1]$: $c+d-a=1+t-b\lambda$ and $c+d+a\ge1+t+b\lambda$. Both are positive by Hasse. Thus the two roots of the characteristic polynomial are uniformly in the open disk. There exists a fixed block length N with $\sup_v\|A(v)^N\|<1/2$, for instance by integrating the resolvent on a slightly larger circle still inside the disk. Since successive v's differ by at most $1-q$, actual products of N successive matrices have norm $<3/4$ for all sufficiently large n and q sufficiently close to 1. The finitely many leading terms are bounded by their fixed-n limits. This proves the asserted convergence by the binomial theorem. In (1) the multiplier after $M-m$, including $1-q^z$, therefore tends to zero.

For large p uniformly in $0<q<1$ and $-1\le w\le2$ one has $\psi_w=1+O(b)$. Indeed $|S_n|\le C^n$ by the recurrence, the ratios of successive Pochhammer factors in $k_n$ are bounded after including the q from $v=bq$, and $q(1-q^{w/2})/(1-q)$ is bounded even for the first factor with negative w. Thus the fraction in (1) is $1+O(b)$. Put $\alpha=(1-z)\delta$. Uniformly for good p,
$$
M-m=\begin{cases}
\chi_D(p)p^{-1-\alpha}+O(p^{-3/2})&p\nmid D,\\
O(p^{-3/2})&p\Vert D,\\
p^{-1-2\alpha}+O(p^{-3/2})&p^2\mid D .
\end{cases}
$$
Here D is evaluated at a primitive p-adic vector. At a branch root take the limit $M=H$. These follow by the local expression for M since $x^2=p^{-1-2\alpha}$. In particular the errors in logarithms are $O((1-q^z)p^{-3/2})$, with a sum tending to zero. The sum of the leading upper majorants is
$$
\sum_p\left(p^{-1-(1-z)\delta}-p^{-1-(1+z)\delta}\right)
=\log\frac{1+z}{1-z}+o(1)
$$
by the pole of zeta and dominated convergence for higher prime powers. This proves uniform boundedness, and the deviations of the local factors have sum of squares tending to zero. Independence and normalization imply convergence in $L^2$, hence all finite moments by boundedness. For a fixed rational direction, the logarithmic sum instead equals
$$
\log\frac{L(1+(1-z)\delta,\chi)}{L(1+(1+z)\delta,\chi)}+o(1)
$$
for the primitive quadratic character of D (allow the trivial character). This proves the dichotomy by nonvanishing at 1. For square D, even when varying with $\delta$, $M(x)$ may differ from $1+bx$ at $p^2\mid D$. A separate uniformity check is required for this last case, discussed below.

## Bad places and infinity

At split primes dividing $N=n/d$ the two-cell formula tends to a constant after division by its mean: the ratio between the two cells is $x/(b\sqrt q)=q^{-z/2}$. At odd $p\mid d$, (1) holds with $x^2J$ in place of J and with the corresponding ramified $\psi_w$. Here
$$ \lim\psi_w=\left((1+t)^2/4\right)^{w/2}. $$
For positive w this can be proved without exchanging a poorly conditioned alternating series. Set $Q=q^2$. Let $X(a,c)$ for $0<a<1$ and $c<a$ be supported on $Q^j$, with moments $(a;Q)_n/(c;Q)_n$. The probabilities are $(a;Q)_\infty(c/a;Q)_j a^j/((c;Q)_\infty(Q;Q)_j)$ by the q-binomial theorem. Use independent copies
$$ X=X(q^w,-tq),\quad Y=X(t^2 q^{2-w},-tq^2),\quad Z=X(tq^2,t^2q^3). $$
These parameters are valid for q sufficiently close to 1. Set $W=qXY$. The generating function (3.3.7) of Koekoek–Swarttouw at spectral parameter $-1$, followed by the q-binomial theorem, gives
$$ \psi_w=\mathbf E\left[\frac{(W;Q)_\infty}{(-W;Q)_\infty}
 \frac{(-tqWZ;Q)_\infty}{(-WZ;Q)_\infty}\right]. $$
For fixed q absolute convergence follows from $W\le q<1$. The integrand lies in $[0,1]$. By the displayed moments $X/(1-Q)$ tends in distribution to a gamma variable G of shape $w/2$ and rate $1+t$ (determined by its moments), and Y and Z converge in probability to $1-t$ and $1/(1+t)$. Expanding the logarithms on bounded ranges of $X/(1-Q)$ therefore gives the limiting expectation
$$ \mathbf E\exp\left[-\frac{(1-t)(3+t)}{1+t} G\right]
=\left((1+t)^2/4\right)^{w/2}. $$
For $-1\le w\le0$ apply the ramified difference equation at $x=q^{(w+2)/2}/b$, $y=q/x$. The coefficient of $\psi_{w+4}$ goes to zero while that of $\psi_w$ stays nonzero. The limiting identity is $\psi_w=4\psi_{w+2}/(1+t)^2$ in the limit, as claimed. This proves convergence of the normalized section to one at these finitely many places, uniformly in the direction.

At infinity $h_{z\delta}\to I^{-z/2}$ uniformly for the real pencil at $R=1/6$. In the recursion of zagier-height-heat.md scale every nonconstant Fourier coefficient by $1/\delta$, leaving the constant mode alone. The scaled recursion is regular down to $\delta=0$: the term from mode 0 to mode 1 contains $u(u+1)$, while the $k=0$ denominator is $\delta j$. For $0\le z\le1$, $\delta$ sufficiently small, the scaled row maxima are $O(5^j)$ by induction. At $|k|\ge2$ the sum of the absolute neighbor multipliers before dividing by $\delta j+k^2$ is at most $2k^2+1$ and at $|k|=1$ at most 4; the two-step contribution has numerator at most $4\delta j+1$. At $k=0$ after scaling the one-step bound is $2/j$ and the two-step bound is 5. Thus the limit is angularly constant. Averaging the gauged heat equation at each R, dividing by $\delta$ and taking the limit shows that the limit h has $\mathcal T h=z\langle V\rangle h$ with $h(0)=1$, giving the result. Normal convergence also justifies one R-derivative locally.

## Caution on moving square lines

The claim of uniform convergence over **all** square lines would require a uniform bound for
$$\sum_{p^2\mid D}\frac{(1-p^{-2z\delta})(p^{-\alpha}-p^{-2\alpha})}{p}.$$
Arbitrarily large rational points can be subject to many simultaneous congruences, so the argument above proves no such bound without a height restriction. For $\log D=O(\delta^{-A})$ with fixed A it does tend uniformly to zero: restrict first to $p\le\delta^{-A-2}$, using $1-p^{-2z\delta}\le2z\delta\log p$, and use the number of prime divisors for the tail. This covers every fixed multiple of the Gaussian height scale on the Mordell–Weil lattice. Gaussian tails then give the same relative limit in the heat sum by boundedness.

Scratch checks: Wall.lean verifies the transition inequalities and the normalization identity over the reals or an abstract field as appropriate. wall15.py tests the limits and the real recursion numerically. None of this establishes an exchange with the infinite-level analytically continued primitive summation near u=0, or the Sha normalization in leading BSD.
