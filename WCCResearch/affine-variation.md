# A complete clock for null rays and an affine rate at missing ends

**Research proof for audit, 30 December 2026.** We use the [moving front integral](front-integral.md), hence its specified intrinsic continuation input, and the [arrival bounds](arrival-bounds.md). The logarithmic rate here concerns the infimum over **independently chosen** charts, with time measured by the actual remaining affine parameter. The geodesic may have been cut from a front. Its initial shadow is allowed to change without any prescribed bound. For the separate formal reduction to finite endpoint tests see [integer trials](integer-trials.md).

## 1. Affine breakdown

Use the marked smooth vacuum problem. For arbitrary $y\in J^+(\Sigma)$ set
$$
                Q(y)=B(y)(1+R(y))
$$
with the continuous observables of [arrival bounds, (1)](arrival-bounds.md). Let $Y$ be any $C^1$ future causal path from $\Sigma$ with nonzero tangent. Transport the initial normal along it to get $U$. Write $d\ell=-g(U,\dot Y)\,ds$ for its positive observer length element.

**Theorem 1.** A future endpoint in the actual development exists if and only if
$$
                         \int_Y Q\,d\ell<\infty .                   \tag{1}
$$
For the maximal future geodesic from any nonzero future causal vector of initial energy one, $d\ell=d\lambda$ with the original affine parameter. At its upper endpoint $\sigma$ we have
$$
      \int_0^\sigma Q(\gamma(\lambda))\,d\lambda=\infty,\qquad
      \int_0^\sigma \exp(C\mathcal V_\Sigma(\gamma(\lambda)))\,
                                                    d\lambda=\infty \tag{2}
$$
for a universal $C>0$. In particular if $\sigma<\infty$, the ratio of the optimized variation to $\log(1/(\sigma-\lambda))$ has limit superior at least $1/C$. For every $0<\epsilon<1/C$ the excess over that logarithm times $\epsilon$ is unbounded. Also for either such integrand the integral over any available prefix, including an upper cutoff $A$ interpreted by integration **only on the existent portion** $[0,A)\cap[0,\sigma)$, is finite precisely for $A<\sigma$ when $A$ is positive and finite.

To prove (1), work above a fixed short initial prefix, and take the front test with a fixed $E>1$. For a measured timelike velocity $V$ at $p\le Y(s)$ compare to the initial normal transported along its geodesic. The factor in energy is at most $a=E+\sqrt{E^2-1}$. Transport that normal further along the photon to the receiver, where it is an arrival. For $p=Y(s)$ no extra transport is needed. The energy of the photon with the parallel normal is constant. Thus at that receiver,
$$
 \begin{split}
     d_s(k,V)&\le 2a B(Y(s))\,\ell'(s),\\
     \mathcal E(p,V)&\le C a^4 R(Y(s)).
 \end{split}
$$
For the first inequality use $-g(k,\dot Y)\le 2(-g(k,U))(-g(\dot Y,U))$. The second is conversion of four tensor slots. For the pair term one can avoid a second boost factor. Transport $V,W$ along the photon and put $L=V+W$ at the receiver. Each of the two velocities differs from $U$ by rapidity at most $\log(aB(Y(s)))$. In the $U$ rest frame write $L=(e,\mathbf p)$ with $e\le2aB(Y(s))$. For $k_Y$ the photon at reception,
$$
  \frac{1-g(V,W)}{-g(k_Y,L)}
    =\frac{e^2-|\mathbf p|^2}{2(-g(k_Y,L))}
    \le\frac{e+|\mathbf p|}{2(-g(k_Y,U))}
    \le\frac{2aB(Y(s))}{-g(k_Y,U)} .
$$
The numerator compensates for a small denominator when the sum points close to the photon. Thus $b(s)\le4aB(Y(s))\ell'(s)$. Consequently $f+b\le C_E Q(Y(s))\ell'(s)$ in (1) of the front test. That theorem gives the endpoint when the integral is finite. For the converse, near an endpoint all histories lie in a common compact slab and $Q$ is bounded by continuity. The transported observer is bounded by integrating the transport equation in a smooth temporal parameter, so the length is finite.

A geodesic of finite affine duration with a future endpoint would extend by the geodesic ODE. Indeed its temporal speed stays between positive constants in a compact terminal chart by the nonaffine equation and bounded causal speeds. Thus position and velocity stay in a compact part of the tangent bundle there. The first divergence in (2) follows from (1) at finite duration and $Q\ge1$ at infinite duration. The second follows from [arrival bounds, (5)](arrival-bounds.md), using the initial curvature norms on the full slice. The assertion at a regular finite cutoff uses local boundedness, including (2) of [moving histories](moving-histories.md). If the claimed lower bound on the limit superior failed, the second integrand near the end would be bounded by a constant times $(\sigma-\lambda)^{-p}$ with $p<1$, which is impossible. $\square$

One can use the sharper local observable $B(Y)(1+R_{\partial}(Y))$ in (1), with $R_\partial$ defined just like $R$ using only points $p\in H_Y\setminus I^-(Y)$. It is upper semicontinuous by the compact path argument. We keep the history maximum for the continuous clock and monotonicity below.

For a hypothetical incomplete ray, (2) implies a precise alternative for powers. It is impossible to have both
$$
              B(\gamma(\lambda))=O((\sigma-\lambda)^{-b}),\qquad
              R_\partial(\gamma(\lambda))=O((\sigma-\lambda)^{-r})
$$
with $b,r\ge0$ and $b+r<1$. This conclusion does not localize the curvature to the ray itself. The measured light fronts may reach deep into the interior.

## 2. Continuous evaluation on a fixed positive half-line

Let $x$ denote the datum, initial foot and normalized null direction as in [event exterior](event-exterior.md). Put
$$
    u_x(t)=\int_0^t Q(\gamma_x(s))\,ds,\qquad
      t_x(u)=u_x^{-1}(u),\quad 0\le u<\infty .                      \tag{3}
$$
Now every finite $u$ gives a regular event, even if $\sigma(x)$ is finite. This change of time is used only to evaluate the geodesic. Lengths in the statement remain **affine**. The function $t_x(u)$ is strictly increasing and concave with continuous derivative
$$
          \partial_u t_x(u)=1/Q(\gamma_x(t_x(u))),\qquad
          \lim_{u\to\infty}t_x(u)=\sigma(x).                        \tag{4}
$$
Indeed (2) gives the full range of $u$, including for incomplete rays, and monotonicity of $Q$ gives concavity. The construction is joint continuous in $(x,u)$, as are the events, velocities and derivative in (4) in smooth compact comparisons. To verify this at a finite $u$ bracket the inverse by two regular affine parameters with strict inequalities in (3), or by zero and a strict upper comparison at $u=0$. Integrals along the compact segments are continuous by Lemma 1 of arrival bounds, compact stability and smooth dependence. Pass to smaller brackets. This also proves that the integral in (3), extended by $+\infty$ when $t\ge\sigma(x)$, is continuous into $[0,\infty]$. At a missing time use arbitrarily large lower bounds witnessed on one strictly earlier compact prefix.

For a compact label family of normalized rays with continuous initial values and a continuous positive requested duration $a(x)$, existence through $a(x)$ on every ray is equivalent to a **common** integer $N$ with $t_x(N)>a(x)$ for every label. The strict comparisons are open and increase with $N$. This does not say that existence for every label implies a common upper bound if the parameter set is noncompact or the requested duration discontinuous.

A quantitative convergence test follows by dyadic condensation:
$$
       \sigma(x)=\infty
       \quad\Longleftrightarrow\quad
        \sum_{j\ge0}\frac{2^j}{Q(\gamma_x(t_x(2^j)))}=\infty.        \tag{5}
$$
Each dyadic contribution to affine length lies between $2^j$ times the derivative at the two endpoints of that interval. This tests lifetime throughout the actual geodesic flow. One must still test generation. A focal point or an earlier timelike arrival can destroy the required boundary while all quantities in (3) stay finite.
