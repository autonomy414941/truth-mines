# Trapped graph cuts with arbitrarily large persistent shear

**Paper theorem for audit.** We prove a finite-segment criterion for a smooth, strictly future trapped sphere on an incoming null hypersurface in four-dimensional vacuum. No integrated shear smallness is imposed. It suffices that a sufficiently negative part of the final conjugate expansion is distributed with a negative Sobolev bound, up to a bounded error and any further negative contribution. The segment can have arbitrary earlier signs of that expansion. The criterion implies strict trapping in every sufficiently late fixed-width window when the limiting Hawking mass is positive and a growing torsion mode is absent, under first-angular-derivative bounds. In particular it applies to **finite positive** limiting mass with persistent large shear. Unlike the tests in TipMass.md and PersistentMass.md, no interval with a small shear integral is needed.

The direction of the trapped-surface inequality is important. After a bounded scalar change, one quadratic gradient term has a good sign and can be discarded. This permits uniform elliptic estimates on long windows by using a positive invariant density in place of perturbation around the mean. The weight is chosen by smoothing the focusing coefficient in time with a one-sided kernel. The unaveraged coefficient can be unbounded in the class of segments.

For background compare the geometric setting of [Christodoulou, A34](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), the anisotropic trapped-surface construction of [Klainerman–Luk–Rodnianski, arXiv:1302.5951](https://arxiv.org/abs/1302.5951), and the graph formula in [Roesch–Scheuer, arXiv:2103.16402](https://arxiv.org/abs/2103.16402). Here the input is measured on a single finite segment, using an adverse expansion at its **far** end. We do not solve a characteristic existence problem. The mass application also needs a smooth bounded side in order to infer the sign of a limiting distribution.

## 1. Geometry and finite theorem

Use the notation of TipMass.md §§1–2. For the finite theorem a smooth embedded incoming vacuum null sheet with spherical cuts on $a\le s\le c$ suffices. Let $L$ be its future generator of expansion $-2$, $Ls=1$. Here $s$ denotes logarithmic contraction from a chosen normalization. The cut metrics are $e^{-2s}q_s$, with fixed smooth area form $dA$ for $q_s$. Denote the inverse metrics by $Q_s$. The following equations, including the expression for the conjugate half expansion $y[u]$ of a graph, are all we use from the vacuum null geometry:
$$
 \begin{aligned}
 q_s'&=2q_sD,\quad \alpha=\tfrac12\operatorname{tr}(D^2)\ge0,\quad
 j_s=Q_s\omega(s),\\
 z'&=(1+\alpha)z-K_s+\mathrm{div}\,j_s+|\omega|_{q_s}^2,\\
 e^{-2u}y[u]&=z(u)+\mathrm{div}(Q_u\,du)
                           +2j_u\cdot du-\alpha_u|du|_{q_u}^2 .
 \end{aligned}                                                        \tag{1}
$$
Here $K_s$ is the Gauss curvature of $q_s$, $\nabla_X L=(-I+D)X+\omega(X)L$ on constant cuts, and $z(s)$ is half the other expansion times $e^{-2s}$ with null pairing $-2$. Divergence uses $dA$ and acts **after** substitution $s=u(x)$ in the last line. The derivative of $Q_s$ in this divergence accounts for the term with $-2D$ in the fixed-time formula (7) of TipMass.md. The incoming expansion of the graph remains $-2$.

Use fixed smooth reference geometry $\gamma$ on $S^2$ and a fixed smooth area form $dA$ throughout. Let $2<p<\infty$ and use $\|\cdot\|_{r,*}$ for the $L^r(dA)$ norm of the time supremum of the pointwise reference norm on the given segment. Assume the following bounds with some $C,H<\infty$:
$$
 \begin{aligned}
 C^{-1}\gamma\le q_s&\le C\gamma,\qquad
              \|\nabla^\gamma q\|_{p,*}+\|\omega\|_{p,*}\le C,\\
   \sup_{x,s}\int_s^{\min(c,s+1)}\alpha(t,x)\,dt&\le H,\qquad
   \left\|\sup_{a\le s\le c}\int_s^{\min(c,s+1)}
                         |d\alpha(t,\cdot)|\,dt\right\|_p\le C .
 \end{aligned}                                                       \tag{2}
$$
The suprema inside the norms matter. The differential in the last condition is spatial. These are bounds on the particular block or collection of blocks, not on transversal derivatives or interior fillings.

**Theorem 1 (finite trapping).** Given (2), $m_0>0$, $C_0<\infty$, there are finite constants $B,\Lambda_0$ depending only on these bounds and fixed reference objects and $p$ with the following property. On a segment with $c-a=B$ suppose the final value admits a distributional decomposition
$$
          z(c)\,dA=R-\Lambda\,M-P,\qquad
       \Lambda\ge\Lambda_0,\quad M,P\ge0,\quad M(S)\ge m_0,\qquad
          \|R\|_{W^{-1,p}}+\|M\|_{W^{-1,p}}\le C_0 .                \tag{3}
$$
There is no upper bound required for $P$. Then the open segment contains a smooth strictly future trapped graph. One may increase $B$ arbitrarily by increasing the required $\Lambda_0$.

Here $M,P$ are nonnegative measures and $R$ is a distribution. Thus (3) need not contain any patch on which $z(c)$ has a prescribed pointwise upper bound. The elliptic construction uses just one part of the final negative contribution. Condition (3) can hold in a strong concentration regime, but a uniform $W^{-1,p}$ bound on a normalized nonzero part is essential to the uniform argument.

## 2. Uniform projected inversion with large drift

We give details of the analytic estimate used on the sphere. Use a fixed metric of area form $dA$ for this section. For uniformly positive symmetric measurable matrices $G$ on covectors with both ellipticity constants fixed, and vector fields $b$ with $\|b\|_p\le C_1$, put
$$
                    L v=\mathrm{div}(G\,dv)+b\cdot dv .
$$
There is $2<r<p$, determined by the ellipticity and $p$, such that for smooth coefficients the following estimates hold uniformly:
$$
 \begin{split}
 L^*\rho&=\mathrm{div}(G\,d\rho-\rho b)=0,\quad\int\rho\,dA=1,\quad
       \rho\ge c_2>0,\quad\|\rho\|_{W^{1,r}}\le C_2,\\
 Lv&=f-\langle f,\rho\rangle,\quad\int v\,dA=0,\qquad
                 \|v\|_{W^{1,r}}\le C_2\|f\|_{W^{-1,r}} .          \tag{4}
 \end{split}
$$
The two equations are uniquely solvable with the indicated normalizations. They apply as well to continuous $G,b$. No derivative or common continuity modulus enters the constants.

First, for the principal part with mean-zero unknown there is the uniform estimate
$$
 \|v\|_{W^{1,r}}\le C_3\|\mathrm{div}(G\,dv)\|_{W^{-1,r}}
$$
for $r>2$ sufficiently close to two. Indeed identify vectors and covectors in the fixed metric. Scale $G$ by a positive number so that $I-\delta G$ has operator norm at most $\kappa<1$, using the two ellipticity constants. The operator $d\Delta^{-1}\mathrm{div}$ has $L^2$ norm at most one by the energy identity and finite $L^4$ norm by the smooth-metric elliptic estimate. Its $L^r$ norm is therefore less than $1/\kappa$ for $r$ close enough to two, by interpolation. Inverting by a Neumann series for the gradient with the remaining term $d\Delta^{-1}\delta\,\mathrm{div}(G\,dv)$ proves the estimate. Here $\Delta^{-1}$ always removes the mean. This is the elementary small-exponent version of the Meyers estimate.

For smooth coefficients the maximum principle makes the kernel of $L$ the constants. The index is zero by ellipticity and homotopy to the Laplacian. A real nonzero adjoint kernel element has nonzero integral, since $Lv=1$ is impossible. Normalize the integral to one. The solvability of $Lv=f-\langle f,\rho\rangle$ for smooth $f\ge0$ implies $\langle f,\rho\rangle\ge0$ by evaluation at a maximum. Thus $\rho\ge0$ and the strong maximum principle gives $\rho>0$ (one may subtract a large nonnegative zeroth order term in the adjoint equation and use the minimum principle).

Testing the adjoint equation with $1/\rho$ gives $\|d\log\rho\|_2\le C_4$. By the two-dimensional Moser–Trudinger inequality for mean-zero functions, $\exp(\pm t(\log\rho-\overline{\log\rho}))$ has bounded integral for every fixed $t>0$. This follows also for the linear exponent from the square-exponential estimate by Young's inequality. Since $\int\rho=1$, the mean $\overline{\log\rho}$ is bounded above and below. Hence both $\rho$ and $\rho^{-1}$ have uniform $L^t$ bounds for every finite $t\ge1$. Apply the principal-part estimate to $\rho$ minus its mean with source $\mathrm{div}(\rho b)$, using $r<p$. It follows that $\|\rho\|_{W^{1,r}}\le C_2$. In particular $\rho$ has a uniform Hölder bound of exponent $1-2/r$. Together with the reciprocal moment for any $t>2/(1-2/r)$ this gives a uniform positive minimum. Indeed if a minimum tends to zero, integration on balls of radius comparable to that minimum raised to $1/(1-2/r)$ contradicts the moment bound.

For the solution with zero mean, apply $L$ to $(v-\int\rho v)^2/2$ and integrate against $\rho$. This gives
$$
        \int\rho\,G(dv,dv)\,dA
                 =-\left\langle f,\rho\left(v-\int\rho v\,dA\right)\right\rangle .
$$
The product on the right has $W^{1,r'}$ norm bounded by $C\|dv\|_2$ by the two-dimensional Sobolev embeddings, the bound on $\rho$ and Poincaré. Thus $\|dv\|_2\le C\|f\|_{W^{-1,r}}$. Now $b\cdot dv$ belongs to $L^{2p/(p+2)}\subset W^{-1,r}$ with this same bound up to constants. Another application of the principal-part estimate gives (4).

The argument for smooth data extends by approximation in $W^{-1,r}$. For continuous coefficients take uniform smooth approximations with the same bounds up to fixed factors. The projected operator (subtract the $dA$ mean of the output) between mean-zero $W^{1,r}$ and $W^{-1,r}$ spaces converges in operator norm and the smooth inverses have a common bound. Hence the limit has a bounded inverse, by the inverse perturbation lemma. Adjoint densities converge along a subsequence uniformly and weakly in $W^{1,r}$, satisfying the asserted equation, normalization and bounds. Uniqueness follows by testing against the range of $L$ and constants. This proves (4).

## 3. A bounded weight and a transported decomposition

For the proof of Theorem 1, constants in estimates below are independent of the length $c-a$ unless expressly indicated. We may assume $R,M,P$ in (3) have smooth densities with the same bounds up to fixed factors, maintaining the identity exactly. Apply the same heat regularization in the reference area metric to all three, preserving positivity and total mass. It is uniformly bounded in $W^{-1,p}$ at small times by duality or smooth elliptic theory. Add the smooth difference $z(c)$ minus its regularization to the new $R$, choosing the time small enough to make its $W^{-1,p}$ norm at most one. Smoothness of the actual final value on this individual compact cut suffices. Below the letters stand for the resulting densities relative to $dA$.

Put
$$
 \vartheta_s=\int_s^c e^{s-t}\alpha(t)\,dt,\qquad b_s=e^{\vartheta_s}.
$$
By (2) and summation on unit intervals,
$$
 0\le\vartheta_s\le H_*=\frac{H}{1-e^{-1}},\qquad
 \|d\vartheta\|_{p,*}+\|db\|_{p,*}\le C_5,\qquad
         b_s'=(\vartheta_s-\alpha_s)b_s .                          \tag{5}
$$
Here $db_s$ uses fixed-time spatial differentiation. The smoothing ensures $b_s$ stays between one and a fixed constant even on a very long window. In particular, by (1),
$$
 \begin{split}
     (b_s z(s))'&=(1+\vartheta_s)b_s z(s)
                       -b_s(K_s-\mathrm{div}\,j_s-|\omega|_{q_s}^2),\\
     b_u e^{-2u}y[u]&=b_u z(u)+\mathrm{div}(b_u Q_u\,du)
          +(2b_u j_u-Q_u(db_s)|_{s=u})\cdot du
                                      -b_u\vartheta_u |du|_{q_u}^2 .
 \end{split}                                                        \tag{6}
$$
Thus the quadratic term has a favorable sign. No unaveraged value of $\alpha$ on the graph is needed.

Use the divergence decomposition
$$
     b_t(K_t-\mathrm{div}\,j_t-|\omega|_{q_t}^2)
               =\mathrm{div}\,F_t+G_t,\qquad
                  \|F\|_{p,*}+\|G\|_{p/2,*}\le C_6 .
$$
Indeed, local curvature has types $Q\partial\Gamma$ and $Q\Gamma\Gamma$, with fixed smooth coordinate weights. Move one derivative onto a divergence, using a fixed partition. The vector is bounded by $C(1+|\nabla^\gamma q|)$ and the remainder by $C(1+|\nabla^\gamma q|^2)$. The other terms and the product with $b$ obey the same norm estimates by (2), (5). All these decompositions use smooth fields for the given segment. Write $R=\mathrm{div}\,F_*+G_*$ by a fixed smooth Poisson equation, with $\|F_*\|_p+|G_*|\le C_7$ and $G_*$ constant.

Set
$$
 p_{st}=\exp\left(-\int_s^t(1+\vartheta_v)\,dv\right),\quad
 e^{-(1+H_*)(t-s)}\le p_{st}\le e^{s-t} .
$$
Its spatial differential obeys
$$
           |d p_{st}|\le e^{s-t}(t-s)\sup_{[a,c]}|d\vartheta_v|.
$$
Solving the first line of (6) backwards from $b_c=1$ gives exactly
$$
 \begin{aligned}
   b_s z(s)&=-p_{sc}(\Lambda M+P)+\mathrm{div}\,Z_s+r_s,\\
   Z_s&=p_{sc}F_*+\int_s^c p_{st} F_t\,dt,\\
   r_s&=p_{sc}G_*-d p_{sc}\cdot F_*
                  +\int_s^c(p_{st}G_t-d p_{st}\cdot F_t)\,dt .
 \end{aligned}                                                       \tag{7}
$$
We have
$$
   \|Z\|_{p,*}+\|\partial_s Z\|_{p,*}+\|r\|_{p/2,*}\le C_8 ,
                    \qquad \partial_s Z_s=(1+\vartheta_s)Z_s-F_s .
$$
Indeed the exponential kernels, also with one power of $t-s$, have bounded suprema and integrals. Take the pointwise time suprema of the spatial factors before Hölder in space. There is no derivative of $\alpha$ in time.

## 4. Proof of the finite theorem

Insert (7) in the graph equation (6), converting the fixed-time divergence of $Z_s$ into the divergence of the composition minus $(\partial_s Z_s)|_{s=u}\cdot du$. This gives
$$
 \begin{aligned}
 b_u e^{-2u} y[u]&\le -p_{uc}(\Lambda M+P)+\mathrm{div}\,Z_u+r_u+L_u u,\\
 L_u v&=\mathrm{div}(G(u)\,dv)+B(u)\cdot dv,\\
 G(u)&=b_u Q_u,\qquad
 B(u)=\left(2b_s j_s-Q_s db_s-\partial_s Z_s\right)|_{s=u} .
 \end{aligned}                                                       \tag{8}
$$
For all continuous $u$ with values in $[a,c]$, $G(u)$ is uniformly elliptic and bounded, and
$$
             \|B(u)\|_p+\|Z_u\|_p+\|r_u\|_{p/2}\le C_9 .
$$
These bounds are independent of block length, of $\Lambda$ and of $P$.

Let $\rho_u$ be the normalized adjoint solution of §2. Choose a **fixed** $\sigma>0$ large enough that
$$
   f_u=\sigma M-\mathrm{div}\,Z_u-r_u,\qquad
                       \langle f_u,\rho_u\rangle\ge1
$$
for every such $u$. Indeed the first pairing is at least $\sigma c_2 m_0$ and the remaining pairings have uniform bounds by (4). Solve
$$
                L_u v=f_u-\langle f_u,\rho_u\rangle,\qquad
                            \int v\,dA=0 .
$$
By (4) the $W^{1,r}$ norm, hence the uniform norm, of $v$ is bounded by a constant $C_{10}$ independent of $c-a$. In particular $M$ is estimated only in $W^{-1,p}\subset W^{-1,r}$.

Now fix $B>2C_{10}+2$ and take $\Lambda_0=\sigma\exp((1+H_*)B)$. On a segment of length $B$ the map $u\mapsto a+B/2+v$ acts on the closed convex set of continuous functions with values in $[a,c]$. It is continuous by uniform convergence of the composed coefficients on the individual smooth segment and the bounded projected inverse in (4). It is compact by $r>2$. Schauder's fixed point theorem gives a graph with values strictly in the segment. This graph is smooth. Indeed the initial Hölder bound makes $G(u),Z_u$ Hölder on this individual segment. The lower terms are in $L^r$ and can be written as constants plus divergences of $W^{1,r}$ vector fields by a fixed Poisson equation. The divergence Schauder estimate gives $C^{1,\delta}$ for some $\delta>0$ and smooth elliptic bootstrap applies. No estimate of the derivatives of the regularized measures is required.

At the fixed point $du=dv$. By (8),
$$
           b_u e^{-2u} y[u]\le
                (\sigma-\Lambda p_{uc})M-p_{uc}P-1\le-1 .
$$
This proves strict trapping. All length choices were made **after** the uniform estimates. This order is why using a weight that can decay exponentially across the segment would present a problem here.

## 5. Application to limiting Hawking mass

Use the smooth achronal spherical vacuum sheet with smooth initial bounded side of PersistentMass.md §1. Suppose its (1) holds with $k=0$. Thus the normalized cut metrics are uniformly bounded in $W^{1,p}$ and uniformly elliptic, and the normalized shear has bounded sliding-unit $L^2_t W^{1,p}$ norm in fixed labels. Denote $A_s=\int_0^s\alpha$, $W$ the growing torsion coefficient, and $\lambda$ the limiting measure in that paper. Assume the following additional angular bound:
$$
  \left\|\sup_{s\ge0}\left(
      |\nabla^\gamma q_s|+
       \int_s^{s+1}\big(|d\alpha(t)|+|\mathrm{div}_{q_t}D(t)|\big)\,dt
                              \right)\right\|_p<\infty .            \tag{9}
$$
For instance uniform $C^1$ bounds on $q_s,D(s)$ and uniform ellipticity suffice. The tensors need not converge, and (9) does not require time-integrable shear.

**Theorem 2.** If $W=0$ and $\lim m_H(s)>0$, including a positive infinite limit, there is a fixed $B$ such that **every** sufficiently late interval $[a,a+B]$ contains a smooth strictly future trapped graph. In particular the conclusion holds if
$$
                            0<\lim m_H(s)<\infty .
$$
Equivalently as an obstruction, absence of such trapping on arbitrarily late intervals of each fixed length implies either $m_H(s)=O(e^{-s})$ or $m_H(s)\ge c e^{3s}$ for all sufficiently large $s$. In the second case $A_s-3s\to+\infty$ for almost every label on which $W$ is nonzero. If $\liminf A_s/s<3$ at almost every label only the first possibility remains.

**Proof.** In the $W=0$ case, (6) of PersistentMass.md and (9) give $\|\omega\|_{p,*}$ bounded uniformly over the whole half-line, by the geometric sum over future units. Thus (2) holds on every segment with the same constants. By (3) of that paper,
$$
             z(c)\,dA=R_c-e^{c+A_c}\lambda,\qquad
                     \sup_c\|R_c\|_{W^{-1,p}}<\infty .
$$
Here we also used the uniform curvature bound in $W^{-1,p}$ from the metric hypotheses. Positive limiting mass is equivalent in this case to $\lambda(S)>0$, by the extended integral formula. Apply (3) of the present paper with
$$
              M=\lambda,\qquad P=e^c(e^{A_c}-1)\lambda,\qquad
                                      \Lambda=e^c .
$$
The constants in Theorem 1 are uniform. Take $a$ sufficiently large after fixing $B$ to meet the final threshold. This proves the trapping assertion. Finite mass forces $W=0$ by PersistentMass.md Theorem 1. That theorem also gives the stated zero and nonzero mode alternatives and the growth requirement on $A_s$.

Only the existence direction of the trapped-cut criterion is asserted here. With persistent large shear, zero limiting mass has not been shown to exclude late trapped graphs. If the unit norms instead tend to zero, the two-way criterion of PersistentMass.md applies without (9). Nor do we assert that the growth alternative $W\ne0$ occurs on any smooth cone in a one-ended maximal vacuum development. The one-ended exact Schwarzschild sheet in IncomingTrapping.md §10 tests the positive finite sign and the normalization. As there, concluding visibility or censorship of a specified terminal past needs a relation of its trace to the sheet.
