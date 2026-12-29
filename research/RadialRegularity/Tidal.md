# Tidal data and localized radial interpolation

Retain the notation of [Cylinder](Cylinder.md) and use cut $L^2$ spaces as Hilbert spaces. We estimate the single derivative in (7) at a large scale $t$ such that
$$
         A_t=A(t^4)\le t^{1/4},\qquad t/2\le\tau\le t .            \tag{8}
$$
Constants are independent of $t,\tau$ on these intervals. The use of only some intervals will be justified in [Growth](Growth.md).

## 1. The radial equation and a first bound on $F_0$

In the coordinates of the theorem,
$$
  \mathcal R=-\tfrac12\partial_\rho^2\gamma+
                  \tfrac14(\partial_\rho\gamma)\gamma^{-1}(\partial_\rho\gamma).
$$
For example, this is the Gaussian Jacobi equation with the connection on the transverse screen. It also follows directly in $r$ coordinates from $\Gamma^u_{ij}=-\partial_r\gamma_{ij}/2$, $\Gamma^k_{ri}=\gamma^{kj}\partial_r\gamma_{ji}/2$, using $\partial_\rho=\Gamma\partial_r$. The $r$ components added to angular vectors in changing to fixed $\rho$ drop out. With $\Pi$ as in the statement, the invariant part of the quadratic expression formed from $\Pi\gamma$ alone makes no contribution after $I-\Pi$. Subtract that expression before projecting. The exact projected equation is
$$
 \partial_\rho^2 b=-2\mathcal T+B_1(\rho)\partial_\rho b+B_0(\rho)b,             \tag{9}
$$
with bounded operators on the cut Hilbert space. Indeed differences of the products and inverse cut metrics factor in this way with smooth bounded coefficients, followed by the bounded projection. The cut action preserves $\Gamma$, hence $\Pi$ commutes with $\partial_\rho$. In particular no derivatives of $B_0,B_1$ are needed, even if the operator coefficients contain derivatives of the invariant part of $\gamma$.

Let $f=\mathcal T$ in this case, and $f=b$ under the alternative hypothesis. It is Hilbert-space flat at zero. Taylor's integral formula, Cauchy–Schwarz and (1) give, for $j\ge1$,
$$
  \|f(\rho)\|_M
      \le \frac{\rho^{j-1/2}}{(j-1)!\sqrt{2j-1}}\,
                                \|\partial_\rho^j f\|_{L^2}
      \le C^{j+1}\rho^{j-1/2} A(j)^j .                            \tag{10}
$$
For $f=\mathcal T$, (9) with zero initial data and Gronwall give
$\|b\|_M+\|\partial_\rho b\|_M\le C\int_0^\rho\|\mathcal T(u)\|_M\,du$ at that radius. For $f=b$, one can differentiate Taylor's formula once for $j\ge2$. Consequently in **both** cases, after enlarging $C$,
$$
     \|y(s)\|_M+\|Dy(s)\|_M\le C(Ce^{-s} A(j))^j,\qquad j\ge2.       \tag{11}
$$
Take $j=\lceil 8t\rceil$. For $s\ge\log(C A_t)+1$ the right side decays at least as $C\exp[-j(s-\log(C A_t))]$. On the rest the fields are uniformly bounded. Integrating with weight $e^{2\tau s}$ gives
$$
       F_0(\tau)\le\tau\log A_t+C\tau
               \quad(t/4\le\tau\le 2t).
$$
Thus on (8), by convexity and $F_0/\tau\to\infty$,
$$
      m=O(\log t),\qquad 0\le G\le C t\log t .                     \tag{12}
$$
The contribution of $s>t$ to $\|DU\|^2$ is exponentially small in $t$ by (11).

## 2. Local derivative estimate

Use $B(s)=\tau s-F_0(\tau)$ for the residual exponent. We claim
$$
  \|DU\|^2\le C\left[\tau^2+
             \mathbb E\big((1+|B|)^2(1+e^{-s} A_t)^2\big)\right] . \tag{13}
$$
The expectation uses the **full** probability of Cylinder §3. On $B<-\tau$ one can estimate $DU$ directly using $e^B$, $y,Dy$ and the fixed cutoff. Their unweighted norms are finite, so this part is negligible. It suffices to cover $B\ge-\tau$ and $s\le t$. There $\eta=1$ for large $t$, and the same holds in the slightly enlarged intervals used next, since $F_0(\tau)/\tau\to\infty$.

Use the central interval $|B|\le2$ with $k=2$ and dyadic intervals $k\le |B|\le 2k$ on each side with $k=2,4,\ldots$, taking only those meeting the indicated region. Thus $k\le C t^2$ and $k\le t^4$ for large $t$. In the $s$ variable subdivide each interval of length greater than one into equal pieces of lengths between $1/2$ and $1$. Enlarge each piece by a small fixed fraction of its length on each side. The enlargements have bounded overlap, have length at most two and still obey $|B|\le C k$ and $k\le C(1+|B|)$. Compare $e^{-s}$ anywhere in such a piece with $\rho_I=\sup_I e^{-s}$ on its enlargement $I$. The ratio is bounded above and below. There are $O(1+k/\tau)$ pieces per dyadic interval.

For each piece take a cutoff $\theta$ equal to one there, supported in $I$, with
$$
              |\theta^{(i)}|\le(C(\tau+k))^i,\qquad 1\le i\le k .
$$
To construct it convolve a slightly enlarged indicator with $k$ copies of a smooth probability density supported at scale a small constant times $\min(k/\tau,1)/k$. Differentiate a different copy at each step. This also ensures $0\le\theta\le1$. We have
$$
 \left\|D^k(\theta e^{B-\mu s} f)\right\|_{L^2(ds\,d\mu_*)}
       \le \big[C(\tau+k(1+\rho_I A_t))\big]^k,\quad
                   \mu=\tfrac52\text{ or }\tfrac12 .              \tag{14}
$$
Indeed for $i\le k$,
$$
 D^i f=(-1)^i\sum_{j=0}^i
              \left\{\begin{matrix}i\\ j\end{matrix}\right\}
                                \rho^j\partial_\rho^j f .
$$
The braces are Stirling numbers of the second kind and $j!$ times the coefficient is bounded by $j^i$ by counting surjections. Use (1) with $A(j)\le A_t$ and $e^{-2\mu s}ds=\rho^{2\mu-1}|d\rho|$. For $j=0$ use the fixed unweighted norm. The cost of these derivatives is at most a constant times $(C k(1+\rho_I A_t))^i$ on $I$. The undifferentiated factor $e^B\le e^{Ck}$ is paid once. Leibniz's formula with the cutoff bounds proves (14).

Choose a large fixed $D_0$ and put
$$
                       \Lambda=D_0(\tau+k(1+\rho_I A_t)).
$$
In the Fourier variable dual to $s$, the part of $D(\theta U)$ at absolute frequency $\le\Lambda$ costs at most $\Lambda\|U\|_I$ by Plancherel, with $\|\,\cdot\,\|_I$ denoting the cylinder norm restricted to $I$. In the alternative case $f=b$ we have $\theta U=\theta e^{B-s/2}f$, so (14) gives a bound $\Lambda e^{-2k}$ for the high part, choosing $D_0$ sufficiently large.

For $f=\mathcal T$, use (9) with $b=e^{s/2} y$ and $\rho^2\partial_\rho^2=D^2+D$. It gives
$$
       D^2 y=-2 e^{-5s/2}\mathcal T+\widetilde B_1 Dy+\widetilde B_0 y
$$
with bounded operator coefficients. Consequently
$$
 D^2(\theta U)=-2\theta e^{B-5s/2}\mathcal T+\mathcal E,\qquad
 \|\mathcal E\|\le C\big((\tau+k)\|DU\|_I+(\tau+k)^2\|U\|_I\big).
$$
Here we have used only two derivatives of the cutoff, kept the tidal term separate, and used the equation for the other second derivative. For the high part of $D(\theta U)$ divide by absolute frequency once. The tidal contribution is at most $2\Lambda^{-1}e^{-2k}$ by (14). For the rest use $\Lambda^{-1}\|\mathcal E\|$. Thus in either case the derivative on the original piece costs at most
$$
        C\Lambda\|U\|_I+(C/D_0)\|DU\|_I+C\Lambda e^{-2k}
$$
with constants independent of $D_0$ for sufficiently large $D_0$. This argument never differentiates the operator coefficients in (9).

Square and sum. Choose $D_0$ to absorb the derivative term by bounded overlap. The errors involving $e^{-4k}$ cost $O(\tau^2)$ in total since $A_t\le t^{1/4}$, $\tau\asymp t$ and there are at most $C(1+k/\tau)$ pieces for each $k$. For the first term use the stated comparisons on $I$. With the discarded tails already estimated, this proves (13).

## 3. Separating the mean radius

The residual exponent satisfies
$$
           B=G-F_0(0)+\tau(s-m).
$$
If $V\le 1/\tau$, then
$$
               \|DU\|^2\le C\left(\tau^2+
                               G^2(1+e^{-2m} A_t^2)\right).       \tag{15}
$$
Indeed $\mathbb E e^{-2s}\le e^2 e^{-2m}+C V$ by splitting at $|s-m|=1$ on a cylinder bounded below in $s$. Apply (13) and bound the other term containing $(s-m)^2$ by $C\tau^2 V(1+A_t^2)$. By (8), (12) and the variance bound, both this and $C(1+G^2)V A_t^2$ are $O(\tau^2)$. This proves (15). No concentration rate beyond the stated variance bound has entered.
