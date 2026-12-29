# A local chart for the full critical constraint manifold and its leading tails

**Research argument for audit, 29 December 2026.** We work with the actual smooth vacuum data on marked three-space, with both original critical weights and no parity condition. We identify the linear variables that remain after restriction to a fixed end at leading order. At nonzero future timelike ADM vector the exact nonlinear class map becomes a **linear open quotient** in suitable local coordinates. The quotient need not have a bounded linear section. At zero ADM vector the image has a different structure.

The elliptic ingredients are closely related to [generic-vacuum.md](generic-vacuum.md), §2, [Corvino–Schoen](https://arxiv.org/abs/gr-qc/0301071), [Chruściel–Delay](https://arxiv.org/abs/gr-qc/0301073) and [Bartnik](https://arxiv.org/abs/gr-qc/0402070). We keep the full uniform weighted topology on arbitrary seeds. Compact or little-Hölder perturbations alone do not provide this chart. We give the argument independently of the nonlinear prescribed-exact-end density in [critical-ends.md](critical-ends.md). That density, when used, provides a further restriction on the centers of experiments.

## 1. Linear spaces and assertions

Use $\rho,p_m,t_m,\mathcal D,\mathcal D_+$ and the constraint convention of [critical-ends.md](critical-ends.md), §1. Subtract $0_e=(e,0)$ to work on pairs $w=(h,k)$. Write
$$
 \mathcal L w=(\partial_i\partial_j h_{ij}-\Delta h_{ii},
                 \partial_j k_{ij}-\partial_i k_{jj}),\qquad
 \Phi(0_e+w)=\mathcal L w+Q(w).
$$
Let $X$ be the linear space of smooth pairs with all the $p_m$ bounds **and** $\mathcal L w=O_\infty(\rho^{-4})$. Here $O_\infty(\rho^{-d})$ means every derivative of order $i$ is $O(\rho^{-d-i})$. The topology of $X$ includes these additional weighted seminorms on the linear source. Let $Y$ consist of smooth scalar and covector sources of this weight four. Both are Fréchet spaces. The linear flux functional on $X$ is
$$
     q(w)=\left(\frac1{16\pi}\int_{\mathbb R^3}\mathcal L_0 w\,dx,\
                \frac1{8\pi}\int_{\mathbb R^3}\mathcal L_{\rm mom} w\,dx\right).
                                                                         \tag{1}
$$
It agrees with ADM on vacuum data. Equivalently use the boundary integrals on spheres and take the limit. In particular $|q(w)|\le C t_1(w)$.

For a subspace of the smooth flat kernel $\mathcal K=\ker\mathcal L$, its tail quotient identifies elements whose difference has all $t_m=0$ and uses the $t_m$ topology. Write:
$$
\begin{array}{ll}
 \mathcal H&\text{the tail quotient of }\mathcal K,\\
 \mathcal U&\text{the tail quotient of pairs }(h,k)\text{ with both tensors flat TT},\\
 \mathcal S&\text{the tail quotient of }(2\operatorname{sym}\partial X_0,0),\\
 \mathcal N&\text{the tail quotient of }(0,-\partial^2 f).
\end{array}
$$
The spatial vector field $X_0$ and scalar $f$ here are smooth with $\partial X_0,\partial f=O_\infty(\rho^{-1})$. TT means trace-free and divergence-free in the Euclidean metric. Representatives of the potential fields can grow logarithmically.

Write $\mathcal C=\{(E,P):E>|P|\}$. Let $\pi$ denote the leading class map, identifying data whose differences have $t_m=0$ for all $m$. Exact equality off a compact set is a stronger condition.

**Theorem 1.**

1. The smooth vacuum data are a smooth split Fréchet submanifold of the positive part of $0_e+X$, with their **given** topology. The tangent space at $a$ is $V_a=\ker D\Phi_a$. The charts are restrictions of compatible implicit-function charts at finite orders.
2. After a fixed linear choice of four monopoles, the space of leading classes of $X$ is topologically and linearly
$$
              \mathbb R^4\times\mathcal H
                 =\mathbb R^4\times\mathcal U\times\mathcal S\times\mathcal N .
                                                                         \tag{2}
$$
All three factors of $\mathcal H$ are Fréchet spaces in the tail topology. The image of $\mathcal D_+$ is exactly $\mathcal C\times\mathcal H$. Using positive mass with rigidity, the remaining image of $\mathcal D$ is exactly $\{0\}\times\{0\}\times\mathcal S\times\mathcal N$ in (2).
3. At $a\in\mathcal D_+$ there are local coordinates $\zeta\in V_a$, zero at $a$ and tangent to the identity, for which
$$
                  \pi(d(\zeta))=\pi(a)+[\zeta].                       \tag{3}
$$
Here $[\cdot]:V_a\to\mathbb R^4\times\mathcal H$ is the actual linear tail map. It is continuous, onto and open. In particular each fixed timelike class has local coordinates in the **closed linear** subspace $V_a\cap\{t_m=0\text{ for all }m\}$. No complement to this last subspace is asserted.

## 2. The linear quotient

### 2.1. Four monopoles and the flat kernel

For $F\in Y$, let $G F=(\phi e,\partial_i Z_j+\partial_j Z_i-\tfrac12\delta_{ij}\operatorname{div}Z)$ with decaying Newton potentials
$$
               -2\Delta\phi=F_0,\qquad \Delta Z=F_{\rm mom}.
$$
Then $\mathcal L G=I$. The potential of a source $O_\infty(\rho^{-4})$ has its Newton monopole plus $O_\infty(r^{-2}(1+\log r))$ at large $r$, with the same estimate differentiated at every fixed order. For values, subtract $1/|x|$ from the kernel, use the bound $C|y|/|x|^2$ on $|y|<|x|/2$, and use the source bound on the other pieces. Scaled interior elliptic estimates give derivatives. The logarithm allows a divergent first moment. Let $C(q)$ be a fixed smooth regularization near zero of the pair for
$$
              \phi=2E/r,\qquad Z=-2P/r .
$$
Use the same compact cutoff on these potentials before applying the displayed differential expression. It has $q(C(q))=q$, $\mathcal L C(q)$ compactly supported. Thus
$$
       w\ \longmapsto\ \big(q(w),\ [w-G\mathcal L w]_{\mathcal H}\big)        \tag{4}
$$
gives a bijection of the leading classes with $\mathbb R^4\times\mathcal H$. Its inverse adds $C(q)$ to a kernel representative. The first coordinate estimate after (1) and the monopole expansion give continuity in the tail seminorms in both directions. In particular no continuity estimate for a weighted **integral of the absolute** linear source in terms of the tail seminorms is required.

To see that $\mathcal H$ is Fréchet, its topology agrees with the locally convex quotient topology on $\mathcal K/\mathcal K_0$, with $\mathcal K_0$ the common zero-tail subspace. One inequality follows from $t_m\le p_m$. For the other, cut a flat solution $w$ to zero through radius $R$ and leave it unchanged beyond $2R$. The error has vanishing ten flat moments including the first moments, since it is $\mathcal L$ of a compactly supported pair (subtract $w$ before applying $\mathcal L$). On the rescaled annulus its ordinary Sobolev size at order $m+3$ is at most $C_m p_{m+6,R}(w)/R$. Use [Mao–Oh–Tao, Lemma 2.2](https://arxiv.org/abs/2308.13031) to correct the error with compact support and the usual gains of two and one derivatives. The resulting flat solution agrees with $w$ on the far exterior and has $p_m$ norm at most $C_m p_{m+6,R}(w)$. Smoothness follows from the higher order bounds of that same linear operator. Taking the infimum over representatives and letting $R$ grow proves the reverse continuity. A quotient of a Fréchet space by a closed subspace is Fréchet.

### 2.2. Separate the two coordinate freedoms

Let $(h,k)\in\mathcal K$. Solve on $\mathbb R^3$
$$
 \Delta X_{0,i}=\partial_j h_{ij}-\tfrac12\partial_i h_{jj},
                     \qquad -\Delta f=k_{jj}.                        \tag{5}
$$
For a weight-two source the Newton kernel with the constant $1/|y|$ subtracted converges at infinity and is locally integrable. Differentiation once gives an absolutely convergent integral of a kernel of size $C|x-y|^{-2}$. Splitting at $|x|/2$ and $2|x|$ gives $\partial X_0,\partial f=O(\rho^{-1})$. Interior estimates on fixed rescaled annuli after subtracting the local constant give all the derivatives. If the source has zero leading class at weight two, the same estimates are little-oh at each order. Indeed an arbitrarily small tail costs that small constant times $1/r$ in the first derivative, while each fixed compact source costs $O(r^{-2})$ there.

Subtract $(2\operatorname{sym}\partial X_0,-\partial^2 f)$. The remaining $k$ has zero trace and divergence by $\mathcal L_{\rm mom}=0$. The remaining $h$ satisfies the spatial harmonic gauge $\operatorname{div}h=\tfrac12 d\operatorname{tr}h$ and $\mathcal L_0 h=0$, so its trace is a decaying entire harmonic function, identically zero. Thus both residual tensors are TT. Exact potential pairs of the indicated type are recovered by (5) up to constants, since entire harmonic functions with decaying gradient have constant value. The estimates including their little-oh versions prove that the resulting projections descend to continuous complementary projections on $\mathcal H$. This gives the last decomposition in (2) with closed Fréchet factors. In particular the two-coordinate factor is precisely the kernel of the TT projection on $\mathcal H$.

There is a curvature test on $\mathcal H$. For a flat kernel pair its TT class vanishes if and only if
$$
            \mathrm{Rm}'_e(h)=o_\infty(r^{-3}),\qquad
            \partial_i k_{jl}-\partial_j k_{il}=o_\infty(r^{-3}).     \tag{6}
$$
The potential terms have zero linearized curvatures. For the converse take the TT remainders and rescale by $(R h(Ry),R^2 k(Ry))$. Every sequence $R\to\infty$ has a compact-smooth subsequential limit on punctured three-space. It is TT, bounded by $C/|y|,C/|y|^2$ at all radii, with both curvatures zero. The first TT tensor is harmonic by the linearized Ricci identity. An entire punctured-space harmonic function bounded by $C/r$ is a constant multiple of $1/r$ by removal after subtracting the singular monopole, or by the Kelvin transform. Divergence-free forces that constant matrix to vanish. For the second, each column is a gradient by simple connectivity and the curl identity, with potential harmonic by zero divergence. The bound $C/r^2$ on its gradient gives a constant limit at infinity and, after subtraction, size $C/r$ everywhere by radial integration. Thus $k_{il}=c_l\partial_i(1/r)$, impossible for a symmetric tensor unless $c=0$. Every subsequential limit is zero, proving (6) at all orders.

## 3. A global linear inverse with only four leading modes

Fix a smooth $a=(g,k)\in\mathcal D$, write $P=D\Phi_a$, and take $0<\beta<\alpha<1$, $1/2<\sigma<1$. Use the scaled Hölder norm
$$
 \|u\|_{l,\alpha,d}=\|u\|_{C^{l,\alpha}(B_2)}
       +\sup_{R\ge1} R^d\|u(R\,\cdot)\|_{C^{l,\alpha}(1<|y|<2)} .
$$
One can enlarge the annuli by fixed factors. Denote the full spaces by $C^{l,\alpha}_d$ and the closures of compact smooth fields by $c^{l,\alpha}_d$. For integer $l\ge0$ let
$$
 \begin{split}
  Y_l&=(C^{l,\alpha}_4)^4,\\
  X_l&=\{(h,p)\in C^{l+2,\alpha}_1\times C^{l+1,\alpha}_2:
                              \mathcal L(h,p)\in Y_l\}.
 \end{split}
$$
Use the sum of the three norms on $X_l$. These are Banach spaces by local convergence and the graph condition. Their projective limits are $Y,X$. Scaled products, including the two powers from rescaling the spatial constraints, show that $Q$ is analytic into $Y_l$ on the open positivity locus for metric deviations in the two ordinary field spaces. In particular
$$
      (P-\mathcal L)(h,p)
       =O(\rho^{-1})\partial^2 h+O(\rho^{-2})\partial h
          +O(\rho^{-3})h+O(\rho^{-1})\partial p+O(\rho^{-2})p         \tag{7}
$$
with differentiated coefficient bounds at every order. The possible weight-three terms in $\Phi$ are exactly the ones put in the graph norm. On the vacuum set this extra source is $-Q(w)$ and hence the **relative** topology from $0_e+X$ coincides with the prescribed topology.

Set
$$
        B_g(\phi,Z)=\big(\phi g,\ \nabla_i Z_j+\nabla_j Z_i
                                 -\tfrac12\operatorname{div}_g Z\,g_{ij}\big),
$$
with $Z$ a covector. The operator $P B_g$ has diagonal principal part $(-2\Delta_g\phi,\Delta_g Z)$, with connection Laplacian in the second block. In particular there is no second derivative of $Z$ in the first block or of $\phi$ in the second. Write $D_0=(-2\Delta,\Delta)$ componentwise in flat coordinates.

### 3.1. The auxiliary inverse

We detail the auxiliary result needed here, following the proof in [generic-vacuum.md](generic-vacuum.md). There are finitely many smooth compactly supported tensor pairs $w_i$ and finitely many homogeneous linear restrictions on $z=(\phi,Z)$ given by smooth compact test functionals, such that
$$
        (z,c)\longmapsto P\left(B_g z+\sum c_i w_i\right)             \tag{8}
$$
is an isomorphism from the restricted $(c^{2,\beta}_\sigma)^4$ times a finite-dimensional space onto $(c^{0,\beta}_{2+\sigma})^4$.

First $D_0$ is invertible on the two little spaces by Newton potentials. A source of weight $2+\sigma$ gives the $O(\rho^{-\sigma})$ bound by splitting the kernel integral, and scaled interior Schauder estimates give the derivatives. The potentials of compact smooth sources decay at weight one, so their cutoffs approximate in the little space. The kernel is trivial by harmonicity. For the linear path from $D_0$ to $P B_g$, normalize the scalar sign and scale. The leading parts are uniformly elliptic with common scalar symbol. On scaled large annuli the difference from flat in the coefficients of orders $2,1,0$ after multiplying by $1,R,R^2$ is $O(1/R)$ in fixed Hölder norms. Using the flat inverse on an exterior cutoff and absorbing this small term, followed by interior Schauder estimates on a larger fixed compact set, gives uniformly on the path
$$
           \|z\|_{2,\beta,\sigma}\le
             C\left(\|A z\|_{0,\beta,2+\sigma}+\|z\|_{C^0(B_{R_0})}\right).
                                                                         \tag{9}
$$
The cutoff commutator involves at most one derivative on a fixed annulus, controlled by the interior estimate. The last term is compact on the domain unit ball. Thus the kernel is finite dimensional and the range closed, by applying compactness on a complement of the kernel. The Fredholm index remains zero. To spell out the possible infinite-cokernel issue, at a limit operator on the path let the kernel dimension be $d$. If there were at least $d+1$ independent cokernel directions, adjoining these to the operator restricted to a kernel complement gives an operator bounded below, by closed range. The same holds under small perturbations. A nearby index-zero operator restricted to that fixed complement has cokernel dimension $d$ plus the dimension of its restricted kernel, which is zero by the lower bound. This contradicts the $d+1$ independent directions. Openness and local constancy of the ordinary Fredholm index finish the path argument.

Next adjoin columns $P w$ for compact smooth pairs. Any continuous functional annihilating these columns and the original range solves the distributional adjoint equation $P^*(N,Y')=0$. Pair using $dV_g$. As in [finite-jet-tests.md](finite-jet-tests.md), §5, its scalar and covector fields, collectively $U$, satisfy a first-order finite-type system for $(U,\partial U)$. In particular they are smooth by local elliptic regularity and satisfy on the end
$$
                 |\partial^2 U|\le C(r^{-3}|U|+r^{-2}|\partial U|).
$$
The functional bound forces $|U|+r|\partial U|=O(r^{\sigma-1})$. Indeed, if it failed, take points with radii $R\to\infty$ and normalize $U(R\,\cdot)$ by the size of its rescaled first jet at each chosen point. The rescaled first-order system gives uniform bounds for the first jets on a fixed enlarged annulus by integration along paths, and their derivatives are bounded there too. A subsequential $C^1$ limit on a smaller annulus is nonzero. Testing the functional on a fixed smooth annular probe at scale $R$, the integral divided by $R^3$ and the normalizing size tends to zero by the bound $O(R^{2+\sigma})$ on the probe norm. This would make the limit zero as a distribution. With the proved decay, integrate the second derivatives from infinity along rays and then the first derivatives. For $b_R=\sup_{r\ge R}(|U|+r|\partial U|)$ this gives $b_R\le C b_R/R$. Thus $U=0$ by finite type. The functional vanishes on the entire little space by density. Finite codimension now supplies the finitely many columns in (8), chosen independent modulo the range, and smooth compact test functionals can remove the finite kernel. This proves (8).

### 3.2. The actual critical inverse

Let $\mathcal Z_l$ consist of $z\in(C^{l+2,\alpha}_1)^4$ satisfying the same linear restrictions and $D_0 z\in Y_l$, again in the graph norm. With
$$
                      B(z,c)=B_g z+\sum c_i w_i
$$
the map $B:\mathcal Z_l\times\mathbb R^q\to X_l$ is bounded by the leading-symbol calculation and the decay of the coefficients of $\mathcal L B_g-D_0$. Here $q$ as a dimension in $\mathbb R^q$ counts the finite columns. Then
$$
             P B:\mathcal Z_l\times\mathbb R^q\ \xrightarrow{\ \sim\ }\ Y_l
                                                                      \tag{10}
$$
is an isomorphism, using the **same** columns and complement at every order. Indeed the faster weights and the strict Hölder gap include both sides in the corresponding little spaces of (8), by cutoff and smooth approximation. Given $F\in Y_l$ solve (8). Scaled interior estimates give $z\in C^{l+2,\alpha}_\sigma$ with controlled norm. In $D_0 z$ the error from $(P B_g-D_0)z$ has weight $3+\sigma>3$. Thus the flat equation has integrable source with decay faster than three. The Newton potentials decay at weight one, and their difference from $z$ is an entire harmonic function tending to zero. Scaled interior estimates now give $z\in C^{l+2,\alpha}_1$. Substituting again puts $D_0 z$ in $Y_l$. This proves the bounds in (10) and uniqueness follows from (8).

Define $\mathcal R_a=B(PB)^{-1}$. It is a compatible right inverse $Y_l\to X_l$. Its leading class for smooth inputs is **exactly** that of $C(q(\mathcal R_a F))$ by the monopole expansion of $D_0 z$ and the extra decay of $B_g-B_e$. This is the reason for using four specific monopoles, including the trace-adjusted momentum potential. The same monopole conclusion holds for any $B(z,c)$ with smooth $z$ in all the $\mathcal Z_l$.

## 4. Nonlinear coordinates and the charge directions

In $X_l$ write $V_{a,l}=\ker P$. The bounded projections $I-\mathcal R_a P$ and $\mathcal R_a P$ split off $V_{a,l}$ and the range of $B$, compatibly at all orders. For $v\in V_{a,0}$ small, solve uniquely near zero for $z,c$ in
$$
                        \Phi(a+v+B(z,c))=0 .                          \tag{11}
$$
The Banach implicit function theorem applies by (10), and the solution is analytic with derivative zero at zero. Projection of the difference from $a$ onto $V_{a,0}$ is the inverse coordinate map.

We justify the smooth-category assertion, since taking a countable intersection of independently shrinking implicit neighborhoods would give no chart. Keep **one fixed small base-order neighborhood**. If $v\in V_{a,l}$ there, the equation for $z$ is an elliptic system in which the second-derivative coefficients depend smoothly on the metric part of $a+v+B(z,c)$ and on the smooth background. The principal blocks are small perturbations at base order of those in (8). After the scalar normalization the system remains strongly elliptic. The remaining terms involve at most first derivatives of $z$, derivatives of $v$ through two and one respectively, and the fixed smooth fields. Interior regularity gives $C^{l+2,\alpha}$ for $z$ on compact sets. On a fixed rescaled annulus use $z(Ry)$, $(v_h(Ry),R v_p(Ry))$ and the rescaled background, with equations multiplied by $R^2$. At order zero the fields relative to flat, including $z$, have the $O(1/R)$ bounds. At each successive differentiated order, the unknown highest derivatives remain in the same leading blocks. All inhomogeneous terms cost $O_l(1/R)$ by the already controlled lower orders and the rescaled input bounds, since the zero fields solve the flat equations. Interior estimates on nested enlarged annuli give the weight-one $C^{l+2,\alpha}$ norm of $z$. Finally (11), the graph bound on $\mathcal L v$, and the weight-four nonlinear terms give $D_0 z\in Y_l$.

At each such point the linearization in $(z,c)$ remains invertible at order zero on the fixed neighborhood by norm perturbation. The same interior and rescaled estimates on that linearized equation give the higher orders, using (7) with the new background to recover $D_0 z$ at weight four for the variation. Thus the Banach implicit maps at all orders agree on the common low-order domain intersected with the respective higher spaces. In particular the restriction to smooth inputs has continuous iterated directional derivatives in the Fréchet spaces, by checking each seminorm in a Banach chart. This is smoothness in the Bastiani sense. Incorporating a variable right side in (11) gives the ambient submanifold chart by the same argument. This proves assertion 1 of Theorem 1.

For $a\in\mathcal D_+$ we need four tangent vectors with independent charges and **no other leading tail**. Dilation and small normal tilts with spatial renormalization give tangent vectors $u_i\in V_a$ with independent charges, by [critical-ends.md](critical-ends.md), Lemma 2. In physical charge coordinates the derivative columns at $(E,P)$ are $(E,P)$ and $(-P_j,-E\mathbf e_j)$, of determinant $-E^2(E^2-|P|^2)$. These are smooth weighted variations and hence variations in $X$ by the constraint identity. They need not themselves be pure monopoles.

Let $\chi_R$ equal one through $R$ and zero beyond $2R$, with the ordinary scaled bounds. Put
$$
                v_{i,R}=(I-\mathcal R_a P)(\chi_R u_i).
$$
These are smooth tangent vectors with pure monopole tails. The input $P(\chi_R u_i)$ is a commutator supported in the annulus of size $O(R^{-3})$ in scaled norms. Its $c^{0,\beta}_{2+\sigma}$ norm is $O(R^{\sigma-1})$. Hence (8) gives
$$
     v_{i,R}\longrightarrow u_i
         \quad\text{in }C^{2,\beta}_\sigma\times C^{1,\beta}_{1+\sigma}.
$$
For tangent vectors $u$ we have $\mathcal L u=-(P-\mathcal L)u$, so by (7) the flux (1) on this subspace is continuous even in these **weaker** norms. The integrand is bounded by a constant times $\rho^{-3-\sigma}$ times that norm. Therefore $q(v_{i,R})\to q(u_i)$. Taking a large finite $R$ and changing the four basis vectors gives a linear map
$$
                E_a:\mathbb R^4\to V_a,\qquad
                [E_a t]=(t,0)\text{ in (2)}.                         \tag{12}
$$
Continuity of ADM on arbitrary pairs in the weaker weights would be false. Only the differentiated constraint on the tangent space was used.

For any $h\in\mathcal K$, $(I-\mathcal R_a P)h$ has the same $\mathcal H$ coordinate as $h$ by §3.2. Equation (12) therefore gives surjectivity of the linear map $V_a\to\mathbb R^4\times\mathcal H$. Both are Fréchet, so the open mapping theorem gives openness. To make this map **exact** in the nonlinear chart, change variables from $v$ to
$$
             \zeta=v+E_a q(B(z(v),c(v))).                             \tag{13}
$$
Here $q$ denotes the flux in (1). The derivative at zero is the identity. This is a local diffeomorphism in a fixed low-order neighborhood by the Banach theorem, and its inverse preserves every higher order since the adjustment lies in a fixed smooth four-dimensional space. Equivalently invert only the four finite coordinates, keeping the complementary coordinates fixed. The implicit inverse is smooth at every higher level there. The correction $B$ has pure monopole tail. Thus (13) gives (3), proving assertion 3.

## 5. Realizing every allowed leading class

Here the distinction between an end and a full solution is important. We first make a smooth vacuum **end** with any four-vector and any $\mathcal H$ coordinate. Timelikeness is imposed when filling. Fix $q_0=(E,P)$ and a representative $h_0\in\mathcal K$ for the other coordinate. On $r$ large let $w=C(q_0)+h_0$. Then $\mathcal L w=0$ there. We correct at higher decay without changing its leading class.

Scale by $L$ as $(w_h(Ly),Lw_k(Ly))$ and cut the result to zero on $|y|\le1$, retaining it on $|y|\ge2$. Denote this pair by $w_L$. Its ordinary two field norms at each fixed order are $O_l(L^{-1})$. Let $\chi$ be a smooth cutoff equal to one beyond radius three and zero through two. Put
$$
             G^0 F=G F-C(q(G F))
$$
with the regularizing cutoff in $C$ through the unit ball. This is a bounded $Y_0\to X_0$ operator with zero leading class, by §2.1, and $\mathcal L G^0 F=F$ outside the unit ball. Solve
$$
                        F=-\chi Q(w_L+G^0 F).                       \tag{14}
$$
The field norm of $w_L$ is small. The usual scaled quadratic estimates give a contraction in a $Y_0$ ball of radius $O(L^{-2})$, with coefficient $O(1/L)$. This gives the vacuum equations for $0_e+w_L+G^0 F$ on $|y|>3$.

For smoothness, write $G^0 F=B_e z$ with $z$ the flat potentials after subtracting the regularized scalar and vector monopoles. Then $D_0 z=F$ up to smooth compact sources, constant linear combinations with coefficients given by integrals of $F$. Substitute (14). This is the same small elliptic system in the potentials as in §4 with the nonlinear terms multiplied by $\chi$. It gives smoothness and, at each fixed order, the weight-one bounds by scaled interior estimates. Equation (14) recovers weight four for every derivative of $F$. Thus the higher-order monopole expansion applies. Undoing the fixed scaling gives a smooth end with precisely the prescribed leading class. Subtracting the monopoles changes the potential throughout the end but changes its linear **source** only in the compact core. No vacuum condition was imposed there.

If $q_0\in\mathcal C$, join flat data on the inside to this end at sufficiently large radius by [Mao–Oh–Tao, Theorem 1.7 and Remark 1.9](https://arxiv.org/abs/2308.13031). In the scaled units at radius $D$ the energy and momentum jump equals $8\pi q_0/D+O(D^{-2})$ and the other six moments cost $O((1+\log D)/D^2)$. For the latter, integrate the flat constraints on exterior annuli against the linear moments. The nonlinear sources are $O(r^{-4})$ and the test grows at most linearly, costing at most $O(\log D)$ before the first-moment rescaling. The input norm squared is $O_l(D^{-2})$. Thus the hypotheses hold for a fixed boost bound strictly above $E/\sqrt{E^2-|P|^2}$ and sufficiently large $D$, as in [charge-closure.md](charge-closure.md), §4. The resulting datum is smooth, complete and agrees with the end near infinity. This proves that no leading TT or coordinate shape is excluded by fixing **any** timelike vector.

For $q_0=0$ use the positive mass and null rigidity statements identified in [charge-closure.md](charge-closure.md), §§1,7. Every remaining datum arises from a spacelike hypersurface in Minkowski space. In the case of a Minkowski immersion $F$, a rigid motion gives
$$
    F(x)=(f(x),x+X_0(x)),\qquad
    \partial f,\partial X_0=O_\infty(\rho^{-1})
$$
by the Gauss–Weingarten equations. Indeed the frame equation has coefficients $O_\infty(r^{-2})$. Integration along each ray gives a bounded frame and a limit with $O(1/r)$ error. The angular oscillation on $S_r$ is also $O(1/r)$ by paths of length $O(r)$. Normalize the common limiting frame and differentiate the equations. The induced deviation has leading terms $(2\operatorname{sym}\partial X_0,-\partial^2 f)$ in the second-form convention $\mathcal L_T g=-2k$. Products omitted have at least one additional power of decay.

Conversely given such $f,X_0$, subtract constants at one point on $S_R$ and cut them off to zero through $R$ and to their original centered values beyond $2R$. They are $O(1)$ in the intervening annulus after centering, by the gradient bounds. The resulting map into Minkowski space is a spacelike immersion for $R$ large, its spatial part a global diffeomorphism since its derivative is uniformly close to the identity. The induced metric is complete and the vacuum data have exactly the requested leading coordinate class and zero charge. This proves the remaining image assertion in Theorem 1. For the exclusion of a nonzero null ADM vector we use the rigidity input, not the linear class decomposition alone.

## 6. At the flat datum the charge is quadratic in the physical directions

For comparison, at $0_e$ the restriction of (1) to $V_{0_e}$ vanishes identically by $\mathcal L v=0$. Let a smooth curve of constrained data have tangent with TT projection $(h,p)$ at the flat datum, using (5) on the **full fields**. In physical ADM units its four-vector is
$$
  (E(t),P_i(t))=\frac{t^2}{16\pi}
       \left(\int (|\partial h|^2/4+|p|^2)\,dx,\
                        \int p^{jl}\partial_i h_{jl}\,dx\right)+o(t^2).
                                                                         \tag{15}
$$
For a TT tangent first expand the two constraints to second order. The coefficient of $t^2$ from the spatial scalar curvature at $e+t h$ integrates to $-\int|\partial h|^2/4$. For example, use the first variation of $\int R\,dV$ on expanding balls. The boundary terms in the differentiated first variation contain $h\,\partial h$ and cost $O(1/R)$ on the sphere. The interior derivative is $-\int\langle\mathrm{Ric}'(h),h\rangle$ since trace and linearized scalar vanish. With $\mathrm{Ric}'(h)=-\Delta h/2$ this gives $-\int|\partial h|^2/2$ for the second derivative. The volume change contributes nothing to the second-order coefficient. The other scalar term integrates to $-\int |p|^2$. In the momentum equation, expand the inverse metric and connections. The inverse-metric derivative term $-h^{ab}\partial_b p_{ia}$ integrates to zero by divergence-free $h$, the contracted Christoffel term vanishes, and the trace derivative is an integrable divergence with vanishing boundary term. The remaining coefficient integrates to $-\tfrac12\int p^{jl}\partial_i h_{jl}$. Inserting these terms with the opposite sign in (1) proves (15) for TT tangents.

For a pure coordinate tangent use the immersion $(tf,x+tX_0)$ for $t$ small, with the same weight bounds as above. Its charge is zero. The second-order charge depends only on the tangent, since the first differential on the tangent space vanishes and §4 gives smooth local coordinates. For every unit vector $\nu$, the quadratic coefficient of $E-\nu\cdot P$ is positive semidefinite by positive mass and vanishes on these coordinate tangents. Therefore the mixed terms with them vanish by polarization. This proves (15) for all tangents.

For each $\nu$ the resulting integrand is a sum of $|p-\partial_\nu h/2|^2$ and one quarter of the transverse derivative squares of $h$. If it vanishes, $h$ is constant along transverse planes and hence zero by decay, and then $p=0$. Thus every nonzero full TT direction gives a strictly timelike quadratic vector. This is a pointwise-in-direction assertion. There is no uniform gap from the null cone over the unit sphere of all directions. A compactly supported TT tangent, for example, has zero **leading** TT class but contributes to (15).

## 7. What this changes for genericity

In the timelike region the quotient is now the explicit product $\mathcal C\times\mathcal U\times\mathcal S\times\mathcal N$ and the open-map assertion follows from (3). Each fiber is still separable and completely metrizable, by [TailClass.lean](TailClass.lean). The relative Baire argument of [critical-ends.md](critical-ends.md), §§7–8, applies. In particular the test for residual $W$ can range over the entire indicated product with no unlisted solvability condition on the asymptotic degrees of freedom. If one also uses the prescribed-exact-end density theorem, challenges inside a given fiber can use compact modifications of one fixed exact end.

Care is required when iterating category statements over the factors. The tail spaces can be nonseparable. The use of separability of the **fiber** in the cited proof is substantive. Treating all factors of (2) as separable, or projecting a residual set automatically onto residual restrictions at each value of a coordinate, would not be justified. An application avoiding that issue is in [gauge-tests.md](gauge-tests.md).

The charge correction in (13) and the compact insertion in §5 are not estimates of the evolution. Neither supplies the unbounded post-crossing affine lengths for one fixed reference required by the original claim.
