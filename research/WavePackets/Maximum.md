# Excluding a first failure of packet decay

Use the finite family of charts and center cutoffs of [Transform](Transform.md), with the equations (2) and (3) of [Gauge](Gauge.md). Use orders $s=N+2$ for every metric variable $u$ and $s=N$ for every curvature component $v$, with $N=30$. For a scalar component $a$ consider
$$
             \frac{\chi(x)e^{w(x,\xi)}\lambda^s |Ta(x,\xi)|}{M_a},
      \qquad M_a=M_u\ \text{or}\ M_v.                            \tag{1}
$$
The constants are fixed independently of $\delta,L$. Choose $M_v$ large enough that all its unweighted expressions are less than $1/2$. Do the same for $M_u$, taking it also sufficiently large compared to $M_v$ as specified below.

For a fixed cap $L$, the maximum over charts, components, centers and frequencies is attained if positive and is continuous for $0\le\delta\le1$, by rapid decay with bounded weight for this cap. If some fixed $\delta>0$ gives a bound by one for unboundedly many $L$, sending $L$ to infinity gives decay $C e^{-c\lambda^\alpha}$ on the open cover with $\chi=1$. The Gevrey conclusion then follows from (2) in [Transform](Transform.md) and the derivative estimate there. Local analytic neighborhoods supply the rest of a collar.

Otherwise take $L\to\infty$ and $\delta=\delta_L\downarrow0$ at a first equality with one. More explicitly, for each integer $m$ all sufficiently large caps must give a maximum greater than one at $\delta=1/m$, so choose such a cap and take the first equality in $[0,1/m]$. At equality all components obey the weighted bounds on their center supports with their cutoffs. The uncut bounds and moment estimates of [Transform](Transform.md) and [Products](Products.md) now hold on the required neighborhoods with constants independent of the sequence.

Choose a maximizing component in a fixed chart along a subsequence. Write $U=Ta(x,\xi)$ there. At this maximum $\chi\ge c>0$ by the transfer estimate. Also $\lambda\to\infty$ by the strict initial bound and $\delta\to0$, and $w\to\infty$ by smooth unweighted decay of every order. The centers can only accumulate in $K$, by analytic decay at every analytic point and $w\le C\lambda^\alpha$. We may use
$$
      |U|=M_a E_s/\chi,\qquad |M_\beta(a)/U|\le C_\beta\lambda^{-|\beta|/2}.
                                                                    \tag{2}
$$
All constants in remainder estimates below are allowed to depend on both fixed $M_u,M_v$.

## 1. The principal part

For the equation of the chosen component write $q=H^{ij}$ or $g^{ij}$ as a matrix, and $P=q^{ij}\xi_i\xi_j$. The entries of $q$ have order $N+2$ by the polynomial formulas. At the tested centers
$$
  T(q^{ij}\partial_i\partial_j a)
       = -P U+i\lambda P_\xi\cdot M(a)-P_x\cdot M(a)
                                  +O(\lambda E_s),                \tag{3}
$$
where $M$ denotes the first moment vector. Indeed integration by parts gives
$$
 T(\partial_i\partial_j a)
  =-\xi_i\xi_j U+i\lambda(\xi_i M_j+\xi_j M_i)
                -\lambda\delta_{ij}U+\lambda^2 M_{ij}.
$$
The last two terms are $O(\lambda E_s)$. In the linear term of (5) of [Products](Products.md), $M_k(\partial_i\partial_j a)=-\xi_i\xi_j M_k(a)+O(\lambda E_s)$ by the same integration by parts, including derivatives on $z_k-x_k$. This proves (3). All errors from the fixed input cutoffs are exponentially small at these centers.

## 2. The metric cannot maximize

For a metric component the right side of (2) in [Gauge](Gauge.md) has transform
$$
                   A(x,u(x))Tv+O(E_{N+1/2}) .
$$
Here (6) of [Products](Products.md) is important, since an unknown coefficient times $v$ occurs at leading order. All first derivative products have order at least $N+1$. The matrix $H^{ij}$ gives $P\ge c_0\lambda^2$ for sufficiently high frequencies, uniformly for the chart family. Multiply (3) by $\chi/E_N$ and use (2). Terms with first moments are $O(\lambda^{-1/2})$ after this multiplication, and the right side has absolute value at most $C_A M_v+o(1)$, with $C_A$ a uniform row sum bound for the actual smooth algebraic coefficient. Thus
$$
                            c_0 M_u \le C_A M_v+o(1).
$$
Take $M_u$ initially with $c_0 M_u>C_A M_v$. This excludes such maxima. No smallness of the nonlinear coefficients or of the other remainder constants is needed.

## 3. Imaginary part at a curvature maximum

Now $P=p=g^{ij}\xi_i\xi_j$. The right side of the curvature equation has transform $O(\lambda E_N)$ by (1) of [Products](Products.md), including the terms $(\partial^2u)v$. Divide (3) by $U$. By (2) and reality of the principal coefficients,
$$
       |p|\le C\lambda^{3/2},\qquad
       \left|\lambda p_\xi\cdot\Re(M/U)-p_x\cdot\Im(M/U)\right|
                        \le C\lambda .                           \tag{4}
$$
In particular every limiting normalized direction has $p=0$ over $K$ and is future or past since $d\tau$ is temporal. If there are no such directions this already contradicts concentration.

The exact derivatives of the transform, at nonzero frequency, are
$$
 \partial_x U=i\xi U+\lambda M,\qquad
 \partial_{\xi_j}U=-i M_j+
       (\partial_{\xi_j}\lambda)\left(\frac{n}{2\lambda}U-
                                       \frac12\sum_i M_{ii}\right).
$$
Differentiate the logarithm of (1) at the maximum. The logarithmic derivatives of $\chi$ are bounded there, and $\partial_\xi\log\lambda=O(\lambda^{-1})$. Taking real parts gives
$$
          \lambda\Re(M/U)=-w_x+O(1),\qquad
                  \Im(M/U)=-w_\xi+O(\lambda^{-1}).
$$
The second inequality in (4) therefore gives
$$
                         |H_p w|\le C\lambda .
$$
This contradicts (2) of [Escape](Escape.md) since $r\asymp\lambda$ here, $\alpha>0$ is fixed and $w\to\infty$. This proves the theorem.
