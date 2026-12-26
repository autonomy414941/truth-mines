# A logarithmic angular frequency criterion for sideways wave continuation

Suppose a smooth wave–transport system vanishes on one side of an entire transverse torus. How fast must the angular frequency grow for the system to emerge on the other side? The answer here works for smooth coefficients with arbitrary dependence on the angular variable, including when null rays tangent to the separating surface bend into the unknown side.

## Theorems

Use coordinates $(r,x,y)$ with period one in $x,y$, a symmetric matrix $M=\begin{pmatrix}a&b\\b&c\end{pmatrix}$, and a tangential velocity $V$. For finite real vectors $u,z$ of possibly different sizes assume

$$
P=\partial_r^2+\partial_i(M^{ij}\partial_j),\qquad L=\partial_r+V^i\partial_i,\qquad i,j\in\{x,y\},
$$
$$
|Pu|^2+|Lz|^2\le C\left(|u|^2+|\partial_r u|^2+|\nabla_{x,y}u|^2+|z|^2\right),\qquad a\ge\delta>0.
$$

Fields and coefficients are smooth on the cylinder, these inequalities hold on $0<r\le R$, and $u=z=0$ for $r\le0$. Only the behavior on a collar matters. Write $H=\int|u|^2$, $Y=\int|\partial_yu|^2$ for the squared slice norms with flat measure.

* **`continuation`.** There is a positive collar on which both fields vanish if, wherever $0<H\le e^{-16}$, we have
  $$
  \frac{Y}{H}\le D h^2(\log h)^3,\qquad h=-\log H.
  $$
  Equivalently, failure forces this normalized squared frequency $Y/(Hh^2(\log h)^3)$ to be unbounded arbitrarily close to the initial torus.
* **`ultradifferentiable`.** The same conclusion follows under the uniform angular derivative estimates
  $$
  \int|\partial_y^k u|^2 \le \left(D k^2 \log^3(k+2)\right)^k,\qquad k=1,2,\ldots.
  $$
  This is a nonquasianalytic scale. Up to exponential factors in $k$, the norm bound is $k!\log^{3k/2}(k+2)$. The associated Carleman series converges by comparison with $\sum_{k\ge 2}1/(k\log^{3/2} k)$. The bound is on one direction in the solution and makes no demands on the high derivatives of the coefficients or of $z$ beyond smoothness.

These are the two Lean claims. The comparison with Denjoy–Carleman classes, examples and geometric motivation below are explanatory. No signature condition is placed on $\det M$. For instance $M=\operatorname{diag}(1,-1-r)$ is allowed, as are arbitrary smooth perturbations keeping $a$ uniformly positive. On the model, null rays tangent at zero have positive second derivative of $r$ and the sign for ordinary continuation from $r<0$ fails.

## Context

* [Laurent and Léautaud, *Lectures on unique continuation for waves*](https://arxiv.org/abs/2307.02155), Theorems 2.2, 2.23, 2.24 and §3, discuss the strong pseudoconvexity theorem, counterexamples of Alinhac and Alinhac–Baouendi, and the theory with partial analyticity of the operator. The present result trades local geometric and operator regularity conditions for a whole-slice solution estimate. An open piece of a surface alone does not give the integrations by parts used here.
* [Filippas, Laurent and Léautaud, *Invisible solutions for Schrödinger and wave equations*](https://hal.science/hal-05830608), Theorem 1.3, and [part II](https://arxiv.org/abs/2612.30996), Theorem 1.3, construct invisible solutions and potentials of time Gevrey order $1+\varepsilon$ for any $\varepsilon>0$. Part II, Remark 1.10 and Corollaries 2.6 and 3.1, also gives time-periodic examples. See also [Liao, Lü, Zhang and Zheng, arXiv:2610.25327v3](https://arxiv.org/abs/2610.25327v3), Theorem 2.1, for real scalar periodic potentials. The positive result here occupies a finer scale between analytic regularity and every fixed Gevrey order $>1$. It does not settle uniqueness for a corresponding class of **potentials**, or optimality of the exponent here.
* [`CubicNullContinuation`](../CubicNullContinuation) uses a lower bound on $\partial_r M-dM$ and weighted errors. Its torus calculus is reused here. On the model above, the variation on $(1,1)$ is $-1$ at zero for every choice of $d$. The new theorem requires no one-sided sign on the variation. It pays for this by a condition on $u$.
* [Radu, arXiv:2609.23872v3](https://arxiv.org/abs/2609.23872v3), Proposition 4.2 and §5, motivates the question of continuation across a whole photon front arising from smooth stationary vacuum rigidity. In normal coordinates at a timelike front the stationary curvature equations can involve wave variables and auxiliary transport variables. If a meridian interval has zero end strips, it can be lengthened and closed up smoothly there. Applying the theorem requires a uniform system in such coordinates and angular control of its wave variables. No spacetime extension, automatic angular estimate or black-hole classification is claimed.

## Proof

All integrals below are over one torus unless explicitly marked. Define

$$
K=\int |u_r|^2,\quad E=K-\int M^{ij}u_i\cdot u_j,\quad
Z=\int |z|^2,\quad U=H+K+\int|\nabla_{x,y}u|^2+Z .
$$

1. **Slice estimates.** `Slices.lean` and `Coefficients.lean` give
   $$
   (H')^2\le4HK,\qquad H''=4K-2E+2\int u\cdot Pu,\qquad
   E'=2\int u_r\cdot Pu-\int(\partial_r M^{ij})u_i\cdot u_j.
   $$
   Thus $|E'|,Z',\int|Pu|^2\le C_0 U$. Put $B=C_0\int_0^r U(t)\,dt$ so $|E|,Z\le B$. Using $a\ge\delta$ to bound the $x$ derivatives by $K+B$ and $Y$, `Energy.lean` gives, with an enlarged $C\ge1$ and any $v\ge1$,
   $$
   B'\le C(K+H+Y+B),\qquad
   vH''\ge(4v-1)K-3vB-H-Y-Cv^2H .
   $$
   The second inequality completes a square in $Pu$ and $Cvu$.
2. **Contact.** On $[0,R]$ shortened so $H\le e^{-16}$ and $8CR\le1$, suppose there is an interior point with $H>0$. For arbitrarily large $A$, minimize $e^{At}\log(-\log H(t))$ at a positive-mass slice $s$. `Barrier.lean` uses a compact positive superlevel set to justify the interior minimum. At $s$ write $\ell=\log h$, $v=h\ell$, $d=h\ell^2$. Throughout the interval
   $$
   H(t)\le \exp(-\exp(\ell e^{A(s-t)})),
   $$
   with equality at $s$. Hence $H'=AHv$, $4K\ge A^2 H v^2$ and $H''\le A^2 H(v^2-d-v)$ there.
3. **Past energy.** For $t\le s$, `Decay.lean` bounds $H(t)+Y(t)$ by $(1+C)H(s)vd\,e^{Av(t-s)/2}$. Indeed $q=-\log H(t)\ge h+Av(s-t)$ at positive masses and $q^2\log^3 q$ costs at most half the exponential decay. Using the slice estimates first with multiplier $1$ gives $B'\le C H''+4CB+C(C+2)(H+Y)$. Integration in `Budget.lean` and `Criterion.lean` saves a factor of $Av$ on the last term and absorbs $4CsB(s)$. Thus $B(s)=O_C(AH(s)d)$. Using multiplier $v$ at contact now forces $A^2\le A^2/4+O_C(A)$, impossible. The zero-mass case then gives $B=0$.
4. **Angular interpolation.** `Angular.lean` writes $H_j=\int|\partial_y^j u|^2$. For $t>0$, integration by parts gives $H_{j+2}-2tH_{j+1}+t^2 H_j\ge0$. If $H_1>tH_0$ then $H_k>t^kH_0$ for every positive integer $k$. Taking $k=\lceil h\rceil$ and $t=32eD h^2\log^3 h$ proves the first frequency estimate under the derivative hypothesis.
