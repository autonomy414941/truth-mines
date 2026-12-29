# An escape weight of small positive order

Use the analytic atlas and common time from [Gauge](Gauge.md). A spatial covector $\xi$ is identified with the full spacetime covector annihilating $T$, with components $(0,\xi)$. Write
$$
   p(x,\xi)=g^{ij}(x)\xi_i\xi_j,\qquad
   H_p=p_\xi\cdot\partial_x-p_x\cdot\partial_\xi,\qquad
   r=|\xi|_0 ,
$$
where the last norm is supplied by a fixed Riemannian target metric. We work over a compact neighborhood of the core inside the enlarged target image. When we write $K$ we mean its image. The Hamilton equations on $p=0$ are precisely the projection of the full null Hamilton equations at zero time momentum, with the omitted time coordinate recovered by integration.

## 1. Escape on normalized future directions

Let $Z$ be the compact set over $K$ with $r=1$, $p=0$ and $g^{-1}(d\tau,\xi)<0$. This is the future set for a choice of time orientation. There is a positive gap in the last inequality there by temporality. Extend functions on the unit bundle by positive homogeneity of degree zero. Then $\mathcal X=H_p/r$ on such functions gives a smooth vector field on the unit bundle. No smoothness of $Z$ is needed. A full orbit in $Z$ would lift to a maximal unparametrized null geodesic staying spatially in $K$. Indeed the radius in normalized time solves the scalar equation
$$
     (\log r)'=H_p(\log r)/r
$$
with bounded right side over $Z$. Reconstruction of the time coordinate and radius works on each finite normalized interval. The normalization is intrinsic along the lifted curve, with normalized time a positive constant times Riemannian arc length in a stationary auxiliary metric up to bounded positive factors over $K$. Thus an infinite normalized endpoint cannot be a regular point of extension. This uses no affine completeness.

There is a smooth real function $b$ with $\mathcal X b>0$ on $Z$. Otherwise separation of the space of restricted derivatives from the open positive cone of $C(Z)$ would give a probability on $Z$ annihilating the derivatives of all smooth test functions. Cut off $\mathcal X$ away from a neighborhood of $Z$. For this complete flow $\phi_s$, testing with $a\circ\phi_s$ gives constancy of the integral of $a\circ\phi_s$ for every smooth $a$. Invariance of the support contradicts nontrapping. If $Z$ is empty the characteristic part of the argument is unnecessary.

Cut $b$ off to zero near the opposite directions, keeping it unchanged near $Z$, and add its antipodal pullback. Scale this even function so that
$$
       H_p b/r > 2 + |H_p\log r|/r                         \tag{1}
$$
on $Z$ and a fixed conic neighborhood. On the opposite neighborhood the derivative reverses sign. Use smooth degree-zero extension with a spatial cutoff to define $b$ in all the charts needed below.

## 2. Uniform estimates for capped weights

For $0<\alpha\le 1/2$, $L\ge1$ and $0\le\delta\le1$ set
$$
   F_L(r)=\frac{r}{1+r/L},\qquad
   w(x,\xi)=\delta e^{\alpha b(x,\xi)}F_L(r)^\alpha ,
   \qquad w(x,0)=0 .
$$
These values transform exactly under chart changes. Since $d\log F_L/d\log r=(1+r/L)^{-1}$, (1) gives
$$
                  |H_p w|\ge 2\alpha r w                 \tag{2}
$$
on the indicated neighborhoods uniformly in the cap. We also have, in each compact chart region at $\xi\ne0$,
$$
   w\le C r^\alpha,\qquad
   |\partial_x w|\le C\alpha w,\qquad
   |\partial_\xi w|\le C\alpha w/r .                      \tag{3}
$$
The constants can be fixed for $0<\alpha\le1/2$ independently of $\delta,L$. Also $w(x,t\eta)\le w(x,\eta)$ for $0\le t\le1$.

Choose $\alpha>0$ sufficiently small, once for all, so that
$$
             e^{\alpha\,\mathrm{osc}(b)}<2,\qquad
             w(x,\xi+\eta)\le w(x,\xi)+w(x,\eta) .         \tag{4}
$$
To prove the second assertion let $r=|\xi|_0\ge|\eta|_0=t r>0$. Monotonicity of $F_L$ and of $r/F_L(r)$ gives
$$
    w(x,\eta)\ge e^{-\alpha\,\mathrm{osc}(b)} t^\alpha w(x,\xi).
$$
If $t\le1/2$, integrate (3) along $\xi+s\eta$, whose norm is between $r/2$ and $3r/2$. This gives an increment at most $C\alpha t w(x,\xi)$, absorbed by the last lower bound. If $1/2\le t\le1$, the weight of the sum is at most $e^{\alpha\,\mathrm{osc}(b)}2^\alpha w(x,\xi)$. Its prefactor tends to one, while the corresponding lower bound for the sum of weights tends to two. This proves (4). Zero covectors give the assertion directly.

The spatial and angular dependence of $b$ can be large. This is why an arbitrary small order is allowed. The upper bound $1/2$ on the order keeps the weight variation across a Gaussian packet uniformly bounded on the scale of its width.
