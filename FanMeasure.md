# The exact endpoint area of null Jacobi fans and the rays carrying limiting mass

**Paper theorem for audit.** We compute the remaining area of a point-based Jacobi fan on a contracting null sheet in four dimensions. There are two terms. One is the exponential of the integrated normalized shear. The other is a rank-one contribution detected by a decreasing quadratic form on the entrance screen. The latter is essential even in Minkowski space. The calculation is along a single ray and needs **no bound on angular distortion, curvature, shear, or their derivatives**. We then connect it to a signed tidal integral, obtain sharp asymptotics for vanishing local shear cost, and identify which rays can carry a finite nonzero limiting Hawking mass under the hypotheses of PersistentMass.md.

The geometric motivation is [Christodoulou, A33–A34](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). For integral strong-curvature tests compare [Clarke–Królak](https://doi.org/10.1016/0393-0440(85)90012-9) and ConeBlueshift.md §§4–5. The endpoint formula concerns the distortion of a *different* Jacobi family from the one whose point-based area is sought. The last application also uses the separate vacuum filling inequality of IncomingTrapping.md §3. No formalization or priority claim for the classical optical identities is implicit.

## 1. Optical data and the endpoint formula

Let a null geodesic in a smooth four-dimensional spacetime be part of a smooth hypersurface-orthogonal null congruence with negative expansion, parametrized by $s$ with expansion $-2$, $0\le s<\infty$. It is enough to have along the ray a nonsingular screen Jacobi matrix of zero Wronskian with these contraction times. Normalize affine parameter $\tau$ by $\tau(0)=0$, $d\tau/ds(0)=1$. The screen is the spacelike quotient of the orthogonal space by the null line. In a parallel orthonormal frame let $J$ be the Jacobi matrix of the congruence with entrance labels orthonormal, $J(0)=I$. Thus $J$ uses perpendicular connecting fields modulo the ray. Put
$$
 \begin{aligned}
     J_s&=(-I+D)J,\qquad \alpha=\tfrac12\operatorname{tr}(D^2),\\
     \beta&=\alpha+\tfrac12\operatorname{Ric}(L,L),\qquad
          A_s=\int_0^s\beta\,du,\qquad q_s=e^{2s}J^tJ ,
 \end{aligned}
$$
where $J_s$ on the left denotes the derivative in $s$, $L=d\gamma/ds$ and $D$ acts in the parallel screen. Then $D$ is symmetric trace free, $D^2=\alpha I$, and $\det J=e^{-2s}$, $\det q_s=1$. In vacuum $A_s$ agrees with the accumulated shear of PersistentMass.md. Here we allow null convergence $\operatorname{Ric}(L,L)\ge0$. Raychaudhuri gives
$$
         w(s)=ds/d\tau=e^{s+A_s},\qquad
         \tau_*=\int_0^\infty e^{-u-A_u}\,du\le1 .                  \tag{1}
$$
Indeed the trace of the affine optical matrix is $-2w$, with squared norm $2w^2(1+\alpha)$.

Let $J_a$ be the different point-based Jacobi fan with vertex at $\tau(a)$, zero value and identity **affine** derivative there. Put $V_a(s)=|\det J_a(\tau(s))|$. Write $\operatorname{adj}$ for the adjugate in the orthonormal entrance basis. Define the following forms:
$$
           H_s=e^{-s-A_s}q_s,\qquad C_s=\operatorname{adj} H_s
                                      =e^{-s-A_s}q_s^{-1}.
$$

**Theorem 1.** Both forms decrease in the positive semidefinite order. Their limits have rank at most one, with $C_\infty=\operatorname{adj}H_\infty$. For every $a\ge0$,
$$
 \boxed{\displaystyle
  V_a(\infty)=\lim_{s\to\infty}V_a(s)
     =e^{-2a}\left(e^{-2A_\infty}
       +\tfrac12\int_a^\infty e^{2t}\operatorname{tr}(H_t C_\infty)\,dt\right).
 }                                                                    \tag{2}
$$
The integral is finite. The two nonnegative terms cannot both be positive. In particular, point fans collapse at every vertex exactly when
$$
                 A_\infty=\infty\qquad\text{and}\qquad H_\infty=0 .   \tag{3}
$$
The second condition follows already from any one of
$$
 \liminf_{s\to\infty}e^{-s-A_s}\|q_s\|=0,\qquad
 \int_0^\infty \left[(1-\sqrt\alpha)^2+
                       \tfrac12\operatorname{Ric}(L,L)\right]ds=\infty .
                                                                    \tag{4}
$$
For each $s>a$ one has the quantitative lower bound
$$
                 V_a(s)\ge e^{-2a-2A_s}(1-e^{a-s})^2 .              \tag{5}
$$

### 1.1. Proof of the formula

Let $Z=e^sJ$, so $Z'=DZ$ in contraction time, and set $g=(1-\sqrt\alpha)^2+\operatorname{Ric}(L,L)/2$. Directly,
$$
 \begin{split}
    -H_s'&=e^{-s-A_s} Z^t\left((I-D)^2+
                            \tfrac12\operatorname{Ric}(L,L)I\right)Z
                              \ \ge\ g H_s,\\
    -C_s'&\ge g C_s .
 \end{split}                                                         \tag{6}
$$
For the second line use the fact that adjugation in two dimensions is linear and preserves positive order, being conjugation by a fixed quarter turn on symmetric matrices. Since $\det H_s=e^{-2s-2A_s}$ the rank claim and (4) follow. If $A_\infty<\infty$, then $g$ has infinite integral, for instance by $\beta+g\ge1/2$. Thus the two terms in (2) are mutually exclusive.

Reduction of order in the zero-Wronskian family gives for $s>a$
$$
 \begin{split}
 J_a(\tau(s))&=J(\tau(s))\,P_a(s)\,J(\tau(a))^t,\\
 P_a(s)&=\int_a^s e^{t-A_t}q_t^{-1}\,dt
                         =\int_a^s e^{2t} C_t\,dt .
 \end{split}
$$
Indeed the affine derivative of $P_a$ is $(J^tJ)^{-1}$, giving the indicated vertex normalization. The matrix is positive definite after the vertex. In particular
$$
                V_a(s)=e^{-2a-2s}\det P_a(s).
$$
For (5) use the concavity and homogeneity of $\sqrt{\det}$ on positive two by two matrices, or expand the determinant of a sum using $\operatorname{tr}((\operatorname{adj}R)S)\ge2\sqrt{\det R\det S}$ for positive $R,S$. This gives $\sqrt{\det P_a(s)}\ge\int_a^s e^{t-A_t}\,dt\ge e^{-A_s}(e^s-e^a)$.

By linearity of the adjugate and differentiation of the determinant,
$$
 \begin{aligned}
   (\det P_a(s))'&=e^{2s}F_a(s),\\
   F_a(s)&=\int_a^s e^{2t}\operatorname{tr}(H_t C_s)\,dt,\\
   V_a(s)&=e^{-2a}\int_a^s e^{-2(s-u)}F_a(u)\,du .                  \tag{7}
 \end{aligned}
$$
The positive integrand of $F_a$ obeys
$$
  e^{2t}\operatorname{tr}(H_t C_s)
       \le 2 e^{-2A_t}\exp\left(-\int_t^s g\right),\qquad t\le s,    \tag{8}
$$
by (6) since $H_t C_t=(\det H_t)I$.

If $A_\infty=\infty$, the contribution to $F_a(s)$ from $b\le t\le s$ is at most $6e^{-2A_b}$ for any $b\ge a$. In fact use $1\le 2(\beta+g)$ inside the integral (8). The term with $\beta$ is bounded using the derivative of $e^{-2A_t}$ and that with $g$ using the derivative of $\exp(-\int_t^s g)$. Thus for $s\to\infty$ one can pass to the limit on each bounded interval first and then discard the tail uniformly. This gives
$$
             F_a(s)\longrightarrow
                    \int_a^\infty e^{2t}\operatorname{tr}(H_t C_\infty)\,dt .
$$
It is finite by the same estimate. The last integral in (7) then gives (2).

If $A_\infty<\infty$, write $r=s-t$ in $F_a$. For bounded $r\ge0$, $A_s-A_t\to0$ and in the sense of quadratic forms
$$
                   e^{-2\int_t^s\sqrt\alpha}\,q_t\le q_s
                             \le e^{2\int_t^s\sqrt\alpha}\,q_t .
$$
This follows by differentiating $|Z X|^2$ for a fixed label vector $X$. Both factors tend to one by Cauchy–Schwarz. Hence
$$
   e^{2t}\operatorname{tr}(H_t C_s)
         =e^{-r-A_t-A_s}\operatorname{tr}(q_t q_s^{-1})
                           \longrightarrow 2e^{-r-2A_\infty}.
$$
The integrand is dominated by $2 e^{A_\infty-r/2}$ by (8) since $g+\beta\ge1/2$. Thus $F_a(s)\to 2e^{-2A_\infty}$ and (7) proves (2) in this case as well. Strict positivity of the integral for $C_\infty\ne0$ follows from $H_t>0$ at finite $t$. This proves (3).

### 1.2. A flat example that requires the second term

In an ordinary flat null cylindrical congruence take $J=\operatorname{diag}(1,1-2\tau)$ for $0\le\tau<1/2$. Thus $e^{-2s}=1-2\tau$, $\alpha=1$, $A_s=s$, $H_s=\operatorname{diag}(1,e^{-4s})$. The integral in (2) gives $V_a(\infty)=e^{-4a}/4$, the square of the remaining affine time. Integrated shear alone would predict collapse incorrectly. At a flat round vertex $J=(1-\tau)I$, the first term alone gives $V_a(\infty)=e^{-2a}$. The test classifies the endpoint of the congruence, including a regular focal endpoint. It does not label all such endpoints singular.

## 2. Sharp links with a signed tidal primitive

Assume now vacuum along the given ray. Let $\mathcal R$ be the tidal matrix in the same parallel screen so the affine Jacobi equation reads $\ddot J+\mathcal R J=0$. Put
$$
 \mathcal P(\tau)=\int_0^\tau\mathcal R(v)\,dv,\qquad
 \mathcal I(s)=\int_0^{\tau(s)}(\tau_*-v)|\mathcal P(v)|^2\,dv ,
$$
where the norm is Hilbert–Schmidt. Then (3) is equivalent to $\mathcal I(\infty)=\infty$. Indeed finite $\mathcal I$ gives positive limiting area for all sufficiently late point vertices by the weighted Riccati construction of ConeBlueshift.md §5.1. Conversely its estimate (12) forces area collapse under infinite $\mathcal I$ for a nonsingular tail of each fan, which we have from (7). If the ray is viewed as a tail of a longer geodesic, earlier point vertices are covered by the reduction-of-order rank argument of that same §5. A change in the starting constant of the signed primitive does not affect finiteness on a finite affine interval. Thus (3) is also the precise Tipler strong alternative for such an incomplete ray, with the area definition using orthogonal Jacobi fields vanishing at a point.

Here is a sharper relation. Set $b_j=A_{j+1}-A_j$, $j=0,1,\ldots$.

**Theorem 2.** Along every such vacuum generator,
$$
                       \mathcal I(s)\le 2 A_s+\alpha(0).           \tag{9}
$$
If $b_j\to0$, then for each fixed vertex $a$,
$$
       e^{2a+2A_s} V_a(s)\longrightarrow 1,\qquad
                 (\tau_*-\tau(s)) w(s)\longrightarrow 1 .         \tag{10}
$$
If additionally $A_\infty=\infty$, then
$$
            \mathcal I(s)\sim -\log V_a(s)\sim 2A_s .
$$
If $\sum b_j^2<\infty$, the difference $\mathcal I(s)-2A_s$ tends to a finite real constant, even for divergent $A_s$. In particular $V_a(s)e^{\mathcal I(s)}$ tends to a strictly positive finite limit. These conclusions allow rapid signed oscillations in $\mathcal R$.

**Proof.** In this section let $P=w^{-1}\mathcal P(\tau(s))$, $Y=D+P$, and $h=(\tau_*-\tau(s))w(s)$. The optical equation in the parallel frame and (1) give
$$
 \begin{split}
 D'&=(1-\alpha)D-w^{-2}\mathcal R,\qquad
 P'=w^{-2}\mathcal R-(1+\alpha)P,\\
 Y'&=2D-(1+\alpha)Y,\qquad
 h'=(1+\alpha)h-1,\qquad
 \mathcal I'=h|P|^2 .
 \end{split}
$$
We have $0<h\le1$ by monotonicity of $A$. Since $2\langle D,Y\rangle=(|Y|^2)'/2+(1+\alpha)|Y|^2$, subtraction before taking the square yields the exact identity
$$
  2\alpha-\mathcal I'=
       \tfrac12(h|Y|^2)' +2\alpha(1-h)
                         +\tfrac12(1-h+\alpha h)|Y|^2 .            \tag{11}
$$
The last two terms are nonnegative. Since $Y(0)=D(0)$, this proves (9).

Suppose $b_j\to0$. Then for every $\epsilon>0$ we have $A_s-A_t\le C_\epsilon+\epsilon(s-t)$ for $s\ge t\ge0$, and $A_s-A_{s-r}\to0$ for fixed $r$. From (1),
$$
       h(s)=\int_0^\infty e^{-r-A_{s+r}+A_s}\,dr\longrightarrow1 .
$$
To evaluate the fan use $P_a(s)$ of §1, distinct from $P$. Conjugate $e^{-s+A_s}P_a(s)$ by $q_s^{1/2}$, which has determinant one. The result is
$$
      \int_0^{s-a} e^{-r+A_s-A_{s-r}}\,
                 q_s^{1/2}q_{s-r}^{-1}q_s^{1/2}\,dr .
$$
The relative metric bound of §1 shows convergence of the integrand to $e^{-r}I$ at fixed $r$. Its norm is bounded by
$$
              \exp\left(-r+A_s-A_{s-r}+2\sqrt{r(A_s-A_{s-r})}\right).
$$
This is bounded by $C e^{-r/2}$ by taking $\epsilon$ sufficiently small and using Young's inequality. Thus the matrix integral tends to $I$. Taking determinants proves (10).

Variation of constants in the equation for $Y$ gives
$$
 \sup_{[j,j+1]}|Y|^2
       \le C e^{-2j}|D(0)|^2+C\sum_{i=0}^j e^{-(j-i)} b_i .
$$
Use Cauchy–Schwarz with the exponential kernel. The right side tends to zero. Also
$$
        0\le1-h(s)\le\int_s^\infty e^{s-t}\alpha(t)\,dt ,
$$
by $1-e^{-x}\le x$ and Fubini. Its supremum on the same unit is at most $C\sum_{i\ge j} e^{-(i-j)}b_i$. In (11), the integrals of $\alpha(1-h)$ and $\alpha h|Y|^2$ are therefore $o(A_s)$ if $A_s\to\infty$. The integral of $(1-h)|Y|^2$ also has this property since $\int_0^s |Y|^2\le C(1+A_s)$ by the first convolution estimate, or by the equation for $Y$ and Young's inequality. This proves the asymptotics. If $\sum b_j^2<\infty$, both sequences of unit suprema are square summable by discrete convolution with summable kernels. Cauchy–Schwarz gives convergence of all three nonnegative integrals. Since $h|Y|^2\to0$, (11) gives the finite difference limit. This proves Theorem 2.

## 3. Where the limiting mass can live

**Theorem 3.** Use the smooth spherical vacuum geometry and (1) of PersistentMass.md, with $0\le k<1/7$ and $p>2$. Suppose the ordinary Hawking mass has finite limit. Define the measurable sets of labels
$$
    \mathcal W=\{x:\mathcal I(\infty,x)<\infty\},\qquad
                    \mathcal S=S\setminus\mathcal W .
$$
The set $\mathcal W$ allows both weak singularities and regular endpoints. The measure $\lambda$ in (2) of that paper belongs to $W^{-1,p}$. There is a finite nonnegative measure $\mu$ with
$$
 \begin{aligned}
    e^{-s}(K_s-z(s))\,dA&\longrightarrow\mu
                \quad\text{strongly in }W^{-1,r}\quad(1<r<2),\\
    \lim m_H(s)&=c_{\mathcal A}\mu(S),\qquad
                 \mu(\mathcal S)=\lambda(\mathcal S)=0,\\
    \mu&=e^{A_\infty}\lambda,\qquad
                 \lambda=e^a\sqrt{V_a(\infty,\cdot)}\,\mu
                              \quad\text{for every fixed }a\ge0 .   \tag{12}
 \end{aligned}
$$
Here point fans use the affine normalization at the **entrance**, and labels may be measured in the smooth area element $dA$ of that entrance. If the limiting mass is positive, then $\mathcal W$ has positive $W^{1,p'}$ capacity, where $1/p+1/p'=1$. In particular its Hausdorff dimension is at least $2-p'>0$. No positive area is inferred from this capacity conclusion. With no separate angular metric hypothesis, the same conclusions hold if the full $L^2_s W^{1,p}$ normalized shear norm is finite, in which case in fact all rays lie in $\mathcal W$.

**Proof.** In an orthonormal basis for the entrance cut, $J$ is the matrix of angular variations in the parallel screen, since changing from $s$ to affine cuts only adds multiples of the ray. Thus $q_s$ of §1 is precisely the marked normalized metric of PersistentMass.md, in this basis. One has $\|q_s\|\le C e^{ks}$, so $H_\infty=0$ at **every** label. By Theorem 1 and §2,
$$
  \mathcal W=\{A_\infty<\infty\}=\{V_a(\infty)>0\},\qquad
                          V_a(\infty)=e^{-2a-2A_\infty} .
$$
The limits and sets are measurable by continuous finite-time dependence.

By PersistentMass.md Theorem 1, finite mass forces its unstable one-form $W$ to vanish and $\int e^{A_\infty}\,d\lambda<\infty$. Hence $\lambda(\mathcal S)=0$. The measures $e^{A_s}\lambda$ tend in total variation to $\mu=e^{A_\infty}\lambda$ by monotone convergence. Its value on $\mathcal S$ is zero. With the norm error estimate (3) of that note and $W^{1,r'}\subset C^0$ for $r<2$, all of (12) follows. This convergence in a negative norm is not a total variation assertion about the signed Hawking mass densities themselves.

If $\mu(S)>0$, also $\lambda(S)>0$. For a smooth test $f\ge1$ on a neighborhood of $\mathcal W$, $\lambda(S)\le\langle\lambda,f\rangle\le \|\lambda\|_{W^{-1,p}}\|f\|_{W^{1,p'}}$. Equivalently one can take a compact subset of $\mathcal W$ of positive $\lambda$ measure and use nonnegative tests covering it. This gives the claimed capacity lower bound. For the dimension implication, a compact subset of dimension below $2-p'$ has finite covers by small coordinate balls with arbitrarily small sum of the $(2-p')$ powers of the radii. Use the maximum of nonnegative cutoffs equal to one on slightly enlarged balls, supported on the doubled balls, with gradients bounded by a constant over the radius. Its $W^{1,p'}$ norm to the power $p'$ is bounded by a constant times that sum, by the weak derivative rule for the maximum. Smooth approximation preserving a lower bound, or the same test by continuity, contradicts positive capacity. Finally full time-square-integrability gives uniform finite $A_\infty$ by the surface Sobolev embedding and all necessary bounds by the last part of PersistentMass.md §4.

For example under these hypotheses a cone with **only** Tipler strong generators and finite limiting Hawking mass must have zero limiting mass. If in addition $k=0$ and the local unit shear norms tend to zero, it can have no arbitrarily late trapped graphs of bounded logarithmic oscillation, by PersistentMass.md Theorem 2. Conversely positive finite mass in this latter class gives strict traps and a set of weak or regular rays of the capacity just proved. The one-ended Schwarzschild sheet of IncomingTrapping.md §10 illustrates that a strictly trapped region can indeed have weak incoming point fans. Its radial tidal matrix vanishes although the spacetime curvature is unbounded at its future end. A ray test and a regularity theorem for a four-dimensional neighborhood are different questions.
