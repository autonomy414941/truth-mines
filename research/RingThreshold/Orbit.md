# The vertical null orbit and the rotation of its screen

## 1. The first zero

In [Separation (4)](../RingSpectrum/Separation.md) write $U(X),W(v)$ for the angular potentials. Their sum is a positive smooth multiple of $p_0$ on the open rectangle. It is positive for $z\le3/4$, and negative somewhere for $z$ sufficiently close to one. On $3/4<z<1$ its quotient by $p=z+q^2$ has strictly negative $z$ derivative by the pointwise computation of [Crossings §3](../RingSpectrum/Crossings.md). Here $p$ is just the scalar normalizing factor.

Both individual potentials are strictly convex on their open intervals. For $U$ write the first term as a sum of positive multiples of $(1\pm X)^{-1}$. The remaining terms are a square of an affine function divided by a positive affine function and an affine summand. For $W$, use the strictly positive second derivative of $v(v+q)/(1-v^2)$, seen by its power series on $(0,1)$, and convexity of $-pv/(v+q)$. The end $v=0$ has $W=0$ and $U$ uniformly positive on compact parameter intervals here, by its formula. At $X=\pm1$ or $v=1$ the respective potential diverges to positive infinity locally uniformly in the parameters. Therefore the minimum first reaches zero at a unique parameter $z_c$ and at an interior point $o$ with positive definite Hessian and $D>0$ in (2). These conclusions use only a compact interval containing $z_c$ and the strict sign derivative of the **normalized** sum. On its zero the positive scalar prefactor has no effect on the sign of the derivative. The same holds for the Hessian at a critical zero. The axis and end assertions on the timelike span are as in [Gauge §3](../RingPerturbations/Gauge.md).

## 2. Screen transport

Work at $z_c$ with the physical metric, written on the principal region
$$
            g=b_{ij}(y)dy^i dy^j+\Lambda_{AB}(y)d\alpha^A d\alpha^B
$$
where $\alpha=(t,\phi,\psi)$, $y$ are local base coordinates centered at $o$, and $b(o)$ is Euclidean. Use the axes of the Hessian in (2), keeping this coordinate choice fixed as $z$ varies. Set $N=\Lambda^{-1}\zeta$ at $o$. The constant orbit field with this value is tangent to a null geodesic there. Indeed its norm vanishes and its norm gradient is the negative of the gradient of $p_0$ at $o$. Equivalently its acceleration along the orbit is zero.

Take an orbit unit spacelike vector $S$ perpendicular to $N$ and a complementary null vector perpendicular to $S$. Together the base vectors $e_i=\partial_{y_i}$ and $S$ represent the screen $N^\perp/\mathbb R N$. Use invariant frames along the orbit. Write $c_i=S^t\Lambda_i N$, with $\Lambda_i=\partial_{y_i}\Lambda$. Since $N^t\Lambda_i N=0$, the orbit covector $\Lambda_i N$ is a combination of $\zeta$ and $S^\flat$. Its squared length is $c_i^2$. The connection on the invariant screen frame along the orbit is
$$
             \nabla_N e_i=(c_i/2)S,\qquad
             \nabla_N S=-\tfrac12\sum c_i e_i
                    \quad\pmod{\mathbb R N}.                      \tag{3}
$$
These formulas follow from the mixed Christoffel terms $\Lambda^{-1}\Lambda_i/2$ and $-b^{ij}\Lambda_j/2$. Hence the rotation speed on the screen is $|c|/2$.

For this orthogonal block metric the vacuum orbit equation is
$$
 \Delta_b\Lambda+\nabla\log\sqrt{|\det\Lambda|}\cdot\nabla\Lambda
                   =b^{ij}\Lambda_i\Lambda^{-1}\Lambda_j.
$$
It follows directly from the same mixed Christoffel terms in $\operatorname{Ric}_{AB}$. Twice differentiating $\zeta^t\Lambda^{-1}\zeta$ with **fixed** $\zeta$ gives at $o$
$$
 \Delta_b p_0
     =2\sum_i N^t\Lambda_i\Lambda^{-1}\Lambda_i N-N^t(\Delta_b\Lambda)N
     =\sum_i c_i^2.
$$
The drift drops out by criticality. Thus $|c|/2=\omega$ in (2). In particular $\omega\ne0$ and $d_1+d_2\le2\omega$. For the induced action $\mathcal R$ of $\nabla_N$ on invariant symmetric trace-free screen covariant tensors, the eigenvalues of $-2i\mathcal R$ are
$$
                     -4\omega,-2\omega,0,2\omega,4\omega.           \tag{4}
$$
Indeed the complexified vector representation has weights $-1,0,1$ for a plane rotation. The symmetric square has pairwise sums and the trace removes one of the two zeros. The sign convention for orienting the screen can interchange the two ends of this list. Each eigenvalue is simple.
