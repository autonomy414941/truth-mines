# Uniform finite tests at finite initial regularity

**Paper argument for audit, 29 December 2026.** This strengthens the finite-list reduction of [fixed-exterior-tests.md](fixed-exterior-tests.md), §§4–5. At a specified output order, only **one higher finite-order bound** on the inputs is needed. The inputs can be arbitrary smooth local vacuum data on sufficiently large balls. They need have no previously given asymptotically flat extension. A single finite list of successful interior replacements serves all the balls, with a common bound on the observation radii. The theorem is an equivalence with strong density of a strict experiment. It does not establish that density.

The constraint inputs are the free-charge lifting argument of [finite-locality.md](finite-locality.md), §1, and, only to insist on a particular countable test list, the compact insertion argument of the fixed-exterior note, §2. No global stability result is needed for the equivalence. An important point is that ordinary mollification at a varying spatial scale may introduce an error of weight three. The exterior correction below is for sources of weight **four**.

## 1. Notation and two uniform extension estimates

Write $e$ for the Euclidean metric and $0_e=(e,0)$. The seminorm $p_j$ on differences of pairs controls the spatial derivatives through $j$, with weights $\rho^{1+i}$ on the metric and $\rho^{2+i}$ on the second form at derivative $i$, where $\rho(x)=(1+|x|^2)^{1/2}$. Use $p_{j;L}$ on $\overline B_L$, $(g,k)$ for a datum, $r_L$ for restriction there and $Y_L$ for the smooth positive solutions of the two vacuum constraints on that closed ball. The full critical smooth vacuum data are denoted by $\mathcal D$. All error tolerances will be strict. Increasing the finite orders below by any fixed amount is harmless.

We recall the following consequences of the exterior inverse. One may use $j(m)=m+8$ for its input order. For any $M<\infty$ there are $C,R_0$, depending on $m,M$, with the following properties.

* For $L\ge R_0$ and $u\in Y_L$ with $p_{j(m);L}(u-0_e)\le M$ there is a smooth $a\in\mathcal D$ with $r_L a=u$ and $p_m(a-0_e)\le C$.
* For $a\in\mathcal D$ with $p_{j(m)}(a-0_e)\le M$, $T\ge R_0$ and $v\in Y_T$ with $\Delta=p_{j(m);T}(v-r_T a)\le1$, one can impose $r_T a'=v$ at cost $p_m(a'-a)\le C\Delta$ in $\mathcal D$.

The first is the second with flat background and fixed input bound $M$ in place of one. Indeed on $x=L y$ the exterior collar pair $(g(Ly)-e,Lk(Ly))$ has ordinary size $O(M/L)$ and the contraction threshold can be met by increasing $R_0$. In the second estimate the corresponding difference is $O(\Delta/T)$. For the orders, use $s=m+4$ in the lifting argument. The collar extension is bounded from smooth inputs through $s+2$ derivatives to the required $H^{s+2}$ and $H^{s+1}$ norms, by the usual smooth half-space extension in fixed collars. The constraints use two derivatives of the metric and one of the second form, and the base inverse gains these orders. Sobolev embedding on the three-dimensional shells then suffices. The two spare derivatives in $j(m)$ allow fixed charts and cutoffs. Higher regularity of the exact solution is obtained by the commutator induction, without a higher uniform bound in the stated estimate. Neither estimate needs a positive lower metric bound in the unknown interior, since the new equation is solved only on the far exterior.

## 2. A smoothing lemma at the critical weight

**Lemma 1.** Let $L_i\to\infty$ and $u_i\in Y_{L_i}$ satisfy
$$
            p_{j(m);L_i}(u_i-0_e)\le M,\qquad g_i\ge \mu e,\quad\mu>0 .
$$
There is a subsequence converging in $C^{j(m)-1}$ on compact sets to a positive classical vacuum pair $a$ on $\mathbb R^3$. Every such limit belongs to the $p_m$ closure of $\mathcal D$ among pairs with finite $p_m$.

The same approximation conclusion holds for a positive classical solution $a$ bounded through $j(m)-1$ at these weights, provided it admits smooth vacuum approximations on each fixed ball in $C^{m+6}$ there. It suffices to have these on arbitrarily large balls, with no common bound on derivatives above $m+6$ for those approximations.

*Proof.* Arzelà–Ascoli and a diagonal choice give the first compact convergence. Positivity, the constraints and all the indicated pointwise weighted inequalities pass to the limit. Put $s=m+4$. Write $a=0_e+w$, $w=(h,k)$, and use the flat scalar and momentum linearization $\mathcal L$ with the unmodified covector momentum constraint. Thus $\Phi(0_e+w)=\mathcal Lw+Q(w)$, where $Q$ is at least quadratic around zero. On the exterior it consists of terms of the types
$$
  O(h)\partial^2 h,\quad O(1)(\partial h)^2,\quad O(1) k^2,
     \quad O(h)\partial k,\quad O(1)\partial h\, k ,
$$
with smooth metric-dependent contractions near $e$.

### 2.1. Average a group of exact solutions

For $A\in SO(3)$ and $\lambda=\exp t$ use the action on components
$$
  w_{t,A}(x)=
   \big(A^T h(\lambda A x)A,\ \lambda A^T k(\lambda A x)A\big).
$$
It preserves the **full** constraints, by coordinate pullback and constant geometric scaling. The flat background is fixed. Average this pair against a smooth nonnegative probability density on $\mathbb R\times SO(3)$ supported within $\delta$ of the identity in fixed local coordinates, and call the result $w_\delta$. This is smooth on the punctured space. The group acts transitively there, and differentiating in its infinitesimal generators can be moved onto the kernel and constant component factors by a change of variables. These generators are the dilation field and the rotations, spanning the tangent space. Equivalently this is ordinary smoothing on the log-radius cylinder and the homogeneous angular space. On every far end it has finite weighted bounds of **all** orders, for each fixed $\delta>0$. Indeed a scaled derivative on a fixed rescaled annulus is a combination of words in these generators with uniformly bounded coefficients. The zeroth order decay is preserved under the bounded scale changes. The cost per higher derivative may depend on $\delta$.

For $|x|\ge R/2$ with $R$ sufficiently large, the weighted derivatives of $w_{t,A}-w$ through $s+2$ cost $O_M(\delta)$ by the mean value theorem, since the bound through $s+3$ is available. This holds also for $w_\delta-w$. On each shell $D<|x|<2D$, $D\ge R$, put $v^{[D]}(y)=(h_v(D y),D k_v(D y))$. The corresponding bounds on scale one are $O_M(D^{-1})$ and $O_M(\delta/D)$ for the fields and their differences. Since every individual transformed pair solves the equations and scaling commutes with the linear averaging,
$$
 \Phi(0_e+w_\delta^{[D]})
    = Q(w_\delta^{[D]})-\int Q(w_{t,A}^{[D]})\,d\mu_\delta(t,A).
                                                                        \tag{1}
$$
In $H^s$ on the fixed annulus the right side is $O_M(\delta/D^2)$ by the quadratic Lipschitz bound, in fact $O_M(\delta^2/D^2)$ by Taylor expansion at the average. Returning to unscaled source components costs a further $D^{-2}$. Thus the constraint error is controlled with weight four. No leading linear commutator has to be absorbed.

### 2.2. Retain a smooth interior

Choose **one** sufficiently large $R$ depending on $m$ and a fixed bound for the indicated norms of $a$. Let $\widetilde a_i$ be the interior approximation through $B_{2R}$, and put $\eta_i=p_{s+2;2R}(\widetilde a_i-r_{2R}a)\to0$. Keep this smooth solution through $R$, interpolate by a fixed scaled cutoff on $R<|x|<2R$, and use $0_e+w_\delta$ from $2R$ onward. With scale $R$ the entire scaled exterior pair relative to flat has norm $O_M(1/R)$ in
$$
        X=H^{s+2}_1\times H^{s+1}_2,
$$
using the supremum of annular Sobolev norms in the lifting lemma. Its smooth constraint error $F$, zero on the interior side, has
$$
                 \|F\|_{H^s_4}\le C_M(\eta_i+\delta)/R.               \tag{2}
$$
On the first fixed annulus use the ordinary Lipschitz bound against the interior solution. On the shell of scaled radius $D/R\ge2$, (1) gives $O_M(\delta R^2/D^4)$ before applying the weight $(D/R)^4$. Annuli overlapping the transition use the two estimates on fixed enlargements. The same source has finite weighted norms of all orders for fixed $i,\delta$, by (1) and smoothness off the origin. For this last finiteness statement one need not differentiate the unsmoothed integrands in (1) beyond their regularity. Indeed the average of the physical quadratic sources is itself a group smoothing, since
$$
          Q(w_{t,A})(x)=\lambda^2
           \big(Q_0(w),A^T Q_{\rm mom}(w)\big)(\lambda Ax)
$$
by equivariance of the full and linear operators. This gives the higher scaled derivative bounds by the same generator argument.

Now use the right inverse $K:H^s_4\to X$ supported on the exterior of the closed unit ball from the locality note. If $v$ is the scaled background deviation just made, solve
$$
            f=-F-\big(Q(v+Kf)-Q(v)\big)
$$
as there, with zero interior source. For the fixed large $R$, the coefficient is $O_M(1/R)$ and $\|Kf\|_X\le C_M(\eta_i+\delta)/R$. The same smooth commutator induction applies with the inhomogeneous source (2), since the latter has all the word bounds just proved. Undo the scaling. The global output is smooth vacuum, agrees with the prescribed smooth interior through $R$, is positive by exterior smallness and interior positivity, and satisfies
$$
                 p_m(a_{i,\delta}-a)\le C_M'(\eta_i+\delta).
$$
This proves Lemma 1. The interior approximability assumption in its second formulation matters. The proof has not used a global smoothing assertion for arbitrary low-regularity constrained pairs with symmetries.

## 3. A single finite list of local replacements

Let $F^T\subset Y_T$ be strict experiments, open for smooth convergence on the closed ball. Assume that $F^T$ lifts to $F^L$ whenever $L>T$ by restriction to the smaller ball, in the sense that success of the restriction implies success of the extension. Define
$$
              F=\bigcup_{T\in\mathbb N_{\ge1}}r_T^{-1}(F^T)
              \quad\text{on }\mathcal D .
$$
For example take the finite reference and crossing tests of [finite-locality.md](finite-locality.md), §3, at one fixed order. The enclosing rim, causal competitions and post-crossing interval are all measured in the **open-ball** MGHD when testing $F^T$. Compact past comparison gives precisely these hypotheses. A union of such tests over allowed reference domains, or over any given open set of reference parameters, works too. A different family later in this note consists of finite compactness-or-trapping tests.

One may use any countable menu $\mathcal M_T$ dense among the restrictions of full smooth data in $Y_T$. It can consist of **actual restrictions**. For definiteness the same countable sequence supplies all menus as follows. Use
$$
 \begin{split}
     Z_0&=\{z\in\mathcal D:z=((1+4/r)^4 e,0)\text{ on } r\ge3\},\\
     \mathcal M_T&=\{v_{T,i}:i\ge1\},\qquad
       v_{T,i}=\left.(T^{-2}g_{z_i}(\cdot/T),T^{-2}k_{z_i}(\cdot/T))\right|_{\overline B_T},
 \end{split}
$$
where $z_i$ is a fixed countable dense list in $Z_0$. Here the good annulus condition defining $Z$ in the fixed-exterior note is unnecessary. We need no open restriction map at the Schwarzschild center. The set $Z_0$ is a closed subset of a Polish leading-tail class. Section 2(1) of that note gives a member realizing any full datum on $\overline B_T$ by this relabeling. Hence the list is dense as asserted. The factors are coordinate factors for the two covariant tensors. In particular an affine request $n$ stays $n$ in the unit-ball data. The compact insertion may change the geometry arbitrarily outside the prescribed ball. Only success **inside** it is used.

Let $\mathcal P=\{a\in\mathcal D:p_d(a-a_*)<\delta_0\}$ be a basic open patch. We allow $\mathcal P=\mathcal D$ by omitting the patch inequalities. The center of the seminorm ball can also be any smooth bounded pair, for instance $0_e$ in an initial upper bound. For $m\ge d$ let
$$
                     j=j(m),\qquad J=j(j(m))=m+16 .
$$
For $M\ge1$ and $0<\xi<\delta_0$ put
$$
  \mathcal K_L=\{u\in Y_L:g_u\ge M^{-1}e,\
    p_{J;L}(u-0_e)\le M,\quad p_{d;L}(u-r_La_*)\le\delta_0-\xi\}.     \tag{3}
$$
All quantifiers over $L,T$ below can be confined to positive integers.

**Theorem 2.** The following are equivalent.

1. $F$ is dense on $\mathcal P$ in the full weighted smooth topology.
2. For every $m,M,\xi$ as above, $0<\eta\le1$ and $N\ge1$, there exist $D\ge N$ and a **finite** set of pairs $(T,i)$ with $N\le T\le D$ and $v_{T,i}\in F^T$, such that for **all** $L\ge D$ and every $u\in\mathcal K_L$, some listed pair obeys
$$
                  p_{j;T}(v_{T,i}-r_T u)<\eta .                       \tag{4}
$$
3. Given $m,M,\xi$ as above, $\epsilon>0$ and $N\ge1$, there are such a $D$ and such a finite list for which, for **all** $L\ge D$ and every $u\in\mathcal K_L$, some listed pair and some $a'\in\mathcal D$ satisfy
$$
         r_T a'=v_{T,i},\qquad p_{m;L}(r_La'-u)<\epsilon .             \tag{5}
$$

For (4) it suffices to test only $L=D$. Indeed the restrictions of all the larger input classes then lie in $\mathcal K_D$. In particular (4) is a condition wholly on one finite ball at a time, with no requirement that the input extend farther. Parameters $M,\xi,\eta,\epsilon$ can be restricted respectively to integers increasing to infinity and positive rational numbers decreasing to zero. No enumeration of all sequences of derivative bounds is needed.

*Proof that 1 implies 2.* Fix the parameters. If 2 fails, for every sufficiently large integer $l$ there are $L_l\ge l$ and $u_l\in\mathcal K_{L_l}$ defeating every successful pair with $N\le T\le l$, $i\le l$. Pass to a diagonal limit $a$ by Lemma 1 at order $j$. This limit has all the bounds needed to approximate it by smooth global data in $p_j$, and $p_d(a-a_*)\le\delta_0-\xi$ by pointwise passage to the limit. Take an approximation within $\min(\eta,\xi)/4$. It lies in $\mathcal P$. By density there is a $b\in F\cap\mathcal P$ with $p_j(b-a)<\eta/2$. Choose a fixed $T\ge N$ such that $r_T b\in F^T$. By openness and the menu density choose a fixed $i$ with $v_{T,i}\in F^T$ and $p_{j;T}(v_{T,i}-r_T b)<\eta/4$. On that fixed ball $r_T u_l\to r_T a$ in $p_{j;T}$ along the subsequence. Thus the fixed pair succeeds in (4) for large $l\ge\max(T,i)$, a contradiction.

*Proof that 2 implies 3.* Increase $N$ first to allow the first extension estimate of §1 with output $j$ and input $J$. It gives a bound $M'$ on $p_j(\widehat u-0_e)$ for an extension of **every** $u$ in (3) at $L\ge N$. Increase $N$ again to permit the second estimate, with output $m$ and background bound $M'$. Choose $\eta$ so small that $C\eta<\epsilon$ there. Use 2, extend $u$ to $\widehat u$ and apply the second estimate to replace $r_T\widehat u$ by the selected $v_{T,i}$. The result satisfies (5). It even satisfies $p_m(a'-\widehat u)<\epsilon$ on the full space. If $u$ was the restriction of a specified full datum with $p_j$ bounded by $M'$, **that** extension may instead be used.

*Proof that 3 implies 1.* Given any $a\in\mathcal P$ and any requested global order $m_0$ and tolerance $\epsilon_0$, first use the second estimate at output $m_0$ with background $a$. In 3 choose $m\ge\max(d,j(m_0))$, then $M$ large and $\xi$ small so every $r_L a$ belongs to (3). This uses the finite $p_{m+16}$ and the global positive lower metric bound of this one datum. Take $N$ above the lifting threshold, and $\epsilon\le1$ so small that the second estimate costs less than $\epsilon_0$. The result $a'$ from (5) at $u=r_La$ has a successful restriction to $B_T$, close enough there to $r_T a$. Lift this restriction with background $a$. The resulting **global** success is within $\epsilon_0$ in $p_{m_0}$, proving density. In particular no estimate on the part of the arbitrary $a'$ outside $B_L$ was silently used.

## 4. Consequences and tests of scope

For the spherical sufficient condition take $\mathcal P=\{p_8(a-0_e)<B\}$ for each integer $B\ge1$. For each patch choose one fixed reference radius $b_B$, for instance sufficiently large for the uniform exterior theorem used in [exterior-delay.md](exterior-delay.md). Use $F^T=F^T_{b_B,n}$ for each integer $n\ge1$. If the finite lists (4) exist at all resolutions for each such family, then the original residual A26 assertion follows. Indeed Theorem 2 gives a dense open set for every $n$ in the patch. Their intersection works there with one fixed reference. The countably many open patches cover the data space. The lists, the radii $D$ and the incoming domains may depend on $n$. The reference cannot run out to infinity with $n$. Failure of the full assertion therefore forces failure of some finite-list condition for **any** such allocation of fixed references. The converse for an arbitrary allocation is not claimed.

For the compact-trace A34 question this reduction is exact. Fix one of the countably many nested pairs $K\Subset U$ of [finite-locality.md](finite-locality.md), §5, and use $\mathcal P=\mathcal D$. Take $F^T$ empty until $\overline U\subset B_T$. Then use the union of compactness of $D^+(K)$ and existence of a strict trapped surface in $D(U)$ in the chosen convention. These conditions are open and local to $B_T$ by §§2,4–5 there. Requiring (4) for all pairs and parameters is equivalent to residual A34 by that countable open representation and Theorem 2.

If (4) fails there is a diagonal limit of the losing local data with a strong hole in the experiment. With the fixed $j,\eta$ in the proof, there cannot be a $b\in F$ with $p_j(b-a)<\eta$. Otherwise a fixed pair would eventually succeed by the same strict-margin argument. Lemma 1 therefore also supplies a **smooth** point with a smaller strong hole. An apparent obstruction coming only from escape to higher and higher derivatives on the increasing balls does not suffice.

The bound on the input jets in (3) is needed for this compactness argument. A bound on $p_m$ alone does not even yield precompactness in the local $C^m$ topology. For example pull flat data back by the map
$$
                   x\mapsto x+c\,h^{-m-1}\chi(x)\sin(hx_1)e_1
$$
with integer $h\to\infty$, $\chi$ a fixed smooth compactly supported cutoff equal to one on a small box, and fixed sufficiently small nonzero $c$. These are smooth marked vacuum data with uniform positivity and $p_m$ bounds. On the box the $11$ entry is $(1+c h^{-m}\cos(hx_1))^2$. Its $m$th derivatives are not equicontinuous, including the case $m=0$ interpreted at order zero. This example concerns regularity of the marked input. It does not prove optimality of the gap $16$ in the theorem.

The finite lists remain a mathematical existence test. There is no numerical bound on $D$ and no promised algorithm for certifying all the local constrained inputs in (3). In particular the fact that the members of $Z_0$ have complete future null infinity in their **full** developments does not prove a successful local experiment within the relabeled unit ball.

## 5. Smooth interior approximation without a symmetry assumption

The interior approximation used in Lemma 1 can itself be proved with a finite regularity margin. This will permit approximate constraint data, and even finite arrays of jets, on the universal side of Theorem 2. For the augmented elliptic argument compare [generic-vacuum.md](generic-vacuum.md), §2, [Corvino–Schoen, Proposition 3.1](https://arxiv.org/abs/gr-qc/0301071), and [Bartnik, Theorems 3.6 and 3.12](https://arxiv.org/abs/gr-qc/0402070). Here and below $H^q$ denotes ordinary $L^2$ Sobolev regularity, with no weight on compact spaces.

**Lemma 3.** Let $s\ge4$ be an integer, and let $(g,k)$ be a $C^{s+3}$ classical vacuum solution on a neighborhood of a closed ball $K$, with $g>0$. It is the $C^{s-1}(K)$ limit of smooth vacuum pairs on neighborhoods of $K$. No absence of Killing initial data on $K$ is assumed.

*Auxiliary compact problem.* Extend the pair to a sufficiently large flat coordinate torus, as $C^{s+3}$ tensors denoted $a=(g,k)$, positive in the first component, preserving the original solution on an open ball containing $K$. This uses a cutoff and convex interpolation with the flat metric. Fix a slightly larger closed ball $K'$ containing $K$ in its interior and still in that solution region. Write $P=D\Phi_a$ for the differential of the scalar and covector momentum constraints. Use source space $H^s$ of a scalar and a covector. In this proof the constraint conventions are
$$
 \Phi_0=R_g+(\operatorname{tr} k)^2-|k|^2,\qquad
 \Phi_i=\nabla^j k_{ij}-\nabla_i\operatorname{tr} k .
$$
Define
$$
       B_g(f,X)=(fg,\nabla_i X_j+\nabla_j X_i
                                    -\tfrac12\operatorname{div}X\,g_{ij})
$$
for a scalar and a covector in $H^{s+2}$. Then $P B_g:H^{s+2}\to H^s$ is Fredholm. Its principal part is $(-2\Delta_g f,\Delta_g X)$, with the connection Laplacian on covectors. In the momentum component the two gradients of the divergence cancel. In the scalar component the variation of $k$ enters only to first order in $X$. The claim follows by comparing with the same diagonal operators shifted off zero, since the remaining order-one terms are compact by Rellich. More explicitly $1-\Delta_g$ on scalars and covectors is an isomorphism at these orders by coercivity and ordinary elliptic regularity on the compact torus. The coefficients here have more than the required number of derivatives.

Augment the range by the two kinds of columns
$$
          P v\quad(v\ \text{any smooth tensor pair}),\qquad
          e'\quad(e'\ \text{any smooth source supported off }K').     \tag{6}
$$
The augmented range is all of $H^s$. Indeed a continuous annihilator is a distribution $(N,Y)$ of order in $H^{-s}$ using $dV_g$ for the pairing, supported on $K'$ with $P^*(N,Y)=0$ on the whole torus. This adjoint equation is of finite type, including at nonvacuum points of the extended background. Here are details to exclude a distribution at the edge. Variation of $k$ gives
$$
  \nabla_{(i}Y_{j)}=(\operatorname{div}Y)g_{ij}
                     +2N((\operatorname{tr} k)g_{ij}-k_{ij})
                    =-2N k_{ij}
$$
where the trace was taken for the last equality. Variation of $g$ gives $\nabla_i\nabla_jN-\Delta_g N\,g_{ij}$ equal to terms linear in $N,Y,\nabla Y$ with coefficients involving at most the curvature, $k,\nabla k$ and their algebraic contractions. In fact the metric dependence of the momentum equation has only first derivatives of the metric variation, so its adjoint contributes only these lower terms. Taking the trace solves for the full Hessian of $N$. Differentiating the symmetric gradient equation, adding two permutations and subtracting the third, and commuting covariant derivatives gives the full second derivatives of $Y$ in terms of $N,\nabla N,Y,\nabla Y$. In local coordinates the vector $Z=(N,Y,\partial N,\partial Y)$ therefore satisfies
$$
                            \partial_i Z=A_i Z                         \tag{7}
$$
with $C^{s+1}$ coefficients. These calculations are distributional with bounded multipliers at the indicated orders.

Initially $Z\in H^{-s-1}$. Equation (7) puts all its first derivatives in that same space, so the Fourier characterization on the torus gains one order. Iterate to obtain at least $H^3$, hence $C^1$, and use ordinary uniqueness along paths. Since $Z$ vanishes off $K'$ it vanishes everywhere. This proves the range assertion by finite codimension. Consequently **finitely many** columns (6) suffice and the augmented operator has a bounded linear right inverse, by restriction to the orthogonal complement of its kernel in the Hilbert domain.

*Nonlinear approximation.* Replace $B_g$ by $B_{\bar g}$ for a fixed smooth positive $\bar g$ sufficiently close in $C^{s+2}$ to preserve surjectivity of the augmented operator. This is ordinary norm perturbation from $H^{s+2}$ to $H^s$ with the finite columns retained. Take smooth $a_l\to a$ in $C^{s+2}$ by mollification on the torus. Choose a smooth $\chi$ equal to zero near $K'$ and one off the original solution region, so $\chi\Phi(a)=\Phi(a)$. Solve
$$
  \Phi\!\left(a_l+B_{\bar g}(f,X)+\sum c_i v_i\right)
                        -\sum d_i e'_i=\chi\Phi(a_l)                 \tag{8}
$$
with the unknowns tending to zero in $H^{s+2}\times\mathbb R^q$, where $q$ counts the two kinds of finite columns. At $a$ the zero unknowns solve the equation. Its derivative in those unknowns is the surjection just proved, allowing either sign of the last columns. The Banach implicit function theorem on a fixed complement applies. The operator in (8) is smooth as a map to $H^s$ on the open positive locus, by the second-order dependence on the metric and first-order dependence on the second form. On a neighborhood of $K$ both the right side and the exterior columns vanish.

For fixed $l$ the solutions of (8) are smooth. In the four unknown functions the second derivatives enter linearly. The leading blocks at the auxiliary solution are a small perturbation of the two diagonal Laplacians above, invertible in the symbol at every nonzero covector. The leading coefficients depend on position and the scalar unknown, while the remaining terms depend smoothly on at most first derivatives. Uniform ellipticity after the scalar sign change and rescaling holds for large $l$ and small unknowns. Starting from $H^{s+2}\subset C^{s,\alpha}$ for $0<\alpha<1/2$, ordinary elliptic Schauder regularity on the boundaryless torus gains successive derivatives. Restriction gives the asserted smooth pairs. Since $B_{\bar g}$ loses at most one derivative on $(f,X)$, the convergence on $K$ holds in $H^{s+1}$ for the second form. In dimension three this gives $C^{s-1}$ convergence for both components, proving Lemma 3.

In particular a full positive classical vacuum pair with finite $p_{m+10}$ and $C^{m+10}$ regularity is in the $p_m$ closure of smooth vacuum data. Use Lemma 3 at $s=m+7$ in the second part of Lemma 1. Positivity on compact sets and the decay at infinity imply a global positive lower bound.

## 6. Only finitely many possible input arrays at each level

Here is a further form of the equivalence which does not quantify over any local solutions on the **input** side of a given test. The output list still has to supply genuine strict successes. For clarity use the equivalent seminorms given by the maximum of the weighted absolute values of the ordinary multi-index derivative components. Use these consistently for the patch and all estimates in this section. Equivalence at every fixed order suffices for the density question. Put
$$
                j=m+8,\quad H=j+10,\quad
                G_D=D^{-1}\mathbb Z^3\cap\overline B_D,\qquad
                \tau_D=(2D)^{-H-8}.
$$
Here $D\ge8$ is an integer. Use $\mathcal P,m,M,\xi,N,\eta$ as in Theorem 2. A **table** assigns symmetric tensor components $z_\alpha$ for each metric and second-form derivative $|\alpha|\le H$ at each $x\in G_D$. They are multiples of $\tau_D$ in $[-M-3,M+3]$. In the rules below compute derivative expressions directly on these arrays at the grid points.

1. The order-zero metric is at least $(M^{-1}-1/D)e$ and at least $(2M)^{-1}e$. The weighted size relative to $0_e$ through $H$ is at most $M+1/D$. The patch difference from $a_*$ through $d$ is at most $\delta_0-\xi+1/D$ if imposed.
2. Each component of the two constraints has absolute value at most $1/D$.
3. For each pair $x,y\in G_D$ at distance at most one, every component and $|\alpha|<H$ obey
$$
 \left|z_\alpha(y)-z_\alpha(x)
        -\sum_{\nu=1}^3(y_\nu-x_\nu)z_{\alpha+\mathbf e_\nu}(x)\right|
          \le 10(M+1)|y-x|^2+1/D .                                  \tag{9}
$$
At order $H$ require instead $|z_\alpha(y)-z_\alpha(x)|\le10(M+1)|y-x|+1/D$.

No consistency between different values of $D$ is required. In particular a table at one level need not admit any interpolating solution at all.

For a pair $(T,i)$ with $N\le T\le D$, $i\le D$, call it eligible if $v_{T,i}\in F^T$ and
$$
     \frac{100(j+4)(M+2+p_{j+1;T}(v_{T,i}-0_e))}{D}<\eta/8 .         \tag{10}
$$
Say it fits a table if the weighted difference through order $j$ is less than $\eta/2$ on $G_D\cap\overline B_T$.

**Theorem 4.** Strong density of $F$ in $\mathcal P$ is equivalent to the following requirement. For every choice of the parameters, there exists an integer $D\ge\max(N,8)$ for which **every** table obeying 1–3 has a fitting eligible pair. In fact in the dense case a fixed finite list of pairs works for all sufficiently large $D$ at those parameters.

*Proof.* Suppose first that $F$ is dense but no such eventual fixed list exists. For arbitrarily large $l$, choose $D_l\ge l$ and a table defeating all pairs with $N\le T\le l$, $i\le l$, counting any ineligible pair as a loss. On each compact set the component values have a common bound, and 3 and the next-derivative bounds give a common Lipschitz estimate with an additive error tending to zero. Pass to a subsequence by sampling at nearest grid points to a countable dense set and then using finite nets on compact sets. Along it all component values converge uniformly on variable grids in compact sets to continuous functions. For any fixed pair of spatial points less than one apart, approximate both by grid points and pass to the limit in (9). The quadratic Taylor error proves differentiability of each lower function with precisely the next listed derivatives. Hence the functions are the jets through $H$ of one $C^H$ pair $a$. Rules 1 and 2 give global positivity, the weighted bounds at order $H$, the closed inner patch bound, and the exact vacuum equations. In particular the additive errors in 3 cannot conceal a nonzero source in a diagonal limit.

By §5 and Lemma 1, $a$ can be approximated by smooth vacuum data in $p_j$ since $H=j+10$. As in the first implication of Theorem 2, choose a successful full datum within $\eta/8$ of $a$ in $p_j$, using the patch margin. Then choose a fixed $T,i$ with $T\ge N$ giving a successful restriction within $\eta/4$ of $r_T a$ in $p_{j;T}$. The pair is eligible for all sufficiently large $D_l$, and compact convergence gives a fit on $\overline B_T$. This is a contradiction.

Conversely, let $a\in\mathcal P$ be smooth. For each requested $m$ choose $M$ large enough for $p_{H+1}(a-0_e)\le M$ and $g_a\ge M^{-1}e$, and choose $\xi>0$ within the patch margin. The actual jets rounded to the nearest multiples of $\tau_D$, preserving symmetry, satisfy 1–3 for all sufficiently large $D$. Indeed the weighted rounding error is bounded by $(2D)^{H+2}\tau_D$, the constraint map is uniformly Lipschitz on the relevant bounded two-jets with uniformly controlled inverse metric, and (9) follows from ordinary Taylor expansion on the segment in the ball. The order-$H$ estimate follows from the next derivative bound. Choose $N$ above this threshold and large enough to make the weighted rounding error less than $\eta/8$.

Every $x\in\overline B_T$ lies within $4/D$ of $G_D\cap\overline B_T$ for $1\le T\le D$, by moving inward at most $2/D$ before rounding. Differentiating the weight and the component being multiplied shows that the Lipschitz norm of each weighted difference through $j$ is bounded by $4(j+4)(M+2+p_{j+1;T}(v_{T,i}-0_e))$. Thus (10) converts a fit into $p_{j;T}(v_{T,i}-r_Ta)<\eta$. Using the second estimate of §1 on this fixed background, with $N$ sufficiently large and $\eta$ sufficiently small, now gives a full success within any requested $p_m$ tolerance. This proves density.

For instance, on a patch about $0_e$ with rational parameters the admissibility tests for the finite input tables are real algebraic comparisons over rational numbers, including the positive matrix bound. The output successes, their jet values and suitable derivative bounds require separate justification. Theorem 4 makes no computability claim for these labels. Bounds or a construction on the vacuum evolution are still required to supply enough labels for (10). In particular the diagonal argument cannot use a sequence of finite experiments with escaping references to prove the existence of a single successful reference.

## 7. Two decay checks

Averaging need not give another solution. For example average the two Schwarzschild metrics $(1+a/r)^4 e$ and $(1+b/r)^4 e$ with equal weights on an exterior annulus, $a,b>0$, with zero second form. These are two dilations of one end. Writing the result as $\psi^4 e$ gives $\psi=1+(a+b)/(2r)+3(a-b)^2/(8r^2)+O(r^{-3})$. Thus $R=-8\psi^{-5}\Delta\psi=-6(a-b)^2/r^4+O(r^{-5})$. This exhibits both the quadratic cancellation and the exact source weight.

For a negative control, take a linearized pure spatial gauge perturbation $h_{ij}=\partial_i Z_j+\partial_j Z_i$ with $Z=(x_1/r,0,0)$ off the origin. Then $\mathcal L_0 h=0$, but
$$
      \mathcal L_0(r^2\Delta h)=
               \frac{8(2x_1^2-x_2^2-x_3^2)}{r^5} .
$$
The second-order term of a radial Euclidean mollifier of width $\delta r$ applied separately to the components is a nonzero constant times $\delta^2 r^2\Delta h$. Taylor expansion on a fixed annulus and homogeneity give a weight-three leading error at directions where this expression is nonzero. Thus replacing the group average by this apparently similar smoothing would break (2). [Check script](check_finite_jets.py).
