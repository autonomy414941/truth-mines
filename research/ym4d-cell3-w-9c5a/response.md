# Nonlinear marginal response in small link charts and transverse inversion

30 December 2026, w-9c5a. Proof for review. The normalized last kernel gives bounded score moments. To use those on several length scales we need the response to a whole slowly varying pin, with no volume loss in the quadratic error. The score below is that of the **actual marginal**. In particular we retain the finite-coupling Hessian in the linear term.

## 1. Local Taylor estimate

Use the setting and notation of [the intermediate marginal](meso.md), including comparable $\kappa_j/B$, $g=B^{-1/2}$, $h=2^J\asymp B^a$, $0<a<1/4$, and $S_h$ the negative log density after $J$ centered 81-shift steps on the homogeneous periodic SU(2) Wilson lattice. Here there is no restriction involving $b$ from that result. $P$ means a changing polynomial in $1+\log B$. Negligible means $O_D(B^{-D})$ for every fixed $D$. The argument uses the local estimates (7)–(16) there. In particular fix
\[
             d_F=B^{2\zeta}g h^2,\qquad d_0=B^{2\zeta}g h^{1/3}
\]
for sufficiently small fixed $\zeta>0$, so both tend to zero by powers.

Use an auxiliary cubic intermediate torus of **odd** period $L\asymp B^5$ (bare period $h L$), with the same precisions. Define its translation invariant convolution matrix
\[
        H_*(x-y)= B^{-1} D_xD_y S_h(1).
\]
Here the entries include all link directions and colors, and $D$ acts by left multiplication. The order is immaterial at identity by color invariance.

Take a lifted box of polynomial size much smaller than $L$, with room for a collar of width $M=\lceil(1+\log B)^A\rceil$, $A$ a sufficiently large fixed constant. Suppose that in some site gauges the intermediate pin $V$ has $\eta_e=\log V_e$ bounded by $\delta\le d_0$ on this box. Outside it neither the gauges nor the pins are restricted. Extend the logs by zero onto the auxiliary torus, or by any values of norm at most $\delta$. Write $J_e=g D_e S_h$ in these gauges. Then, at links at distance at least $M$ from the box exterior,
\[
 \boxed{\displaystyle
      J_e=(H_* \eta)_e/g+O(P\delta^2/g)+\text{negligible error}.}
 \tag{1}
\]
We may use $\operatorname{Im} V$ in place of $\eta$ on the right. A frame may depend on the field in this assertion. All differentiation defining $J$ is at fixed gauges. Constants are independent of the original periods. The box is required to embed with its stated collar. The same conclusion holds on a globally small auxiliary field without any margin.

### Replacement of the exterior

In the original variables, $B^{-1}D_e S_h$ is the conditional expectation given $V$ of $T_e$, the left gradient of the final negative log kernel divided by $B$, holding its input fixed. In the free logarithms of (7) of the intermediate marginal, $T_e$ is a smooth local function of bounded size. On the chart it uses only the last input, a bounded stencil, and the output, and its derivatives to second order in the free cells and terminal logs are bounded by $P$. It has an extension with these bounds to arbitrary free variables via the affine prescription (7) and exponential links, since the output differential only acts on the linear term of the log likelihood.

We first justify the good interior charts for **prescribed** pins. Apply (4) of [the graded collar](collar.md) with $m=h$ there to any cell separated from the edge of the small box by at least $M/8$, taking $A>1$. The conditional energy there, in the notation of that estimate, is at most
\[
                C\left(h^4/B+\delta^2+e^{-c M/8}\right)+B^\zeta h^4/B
\]
except with negligible probability. The Bessel cost in that estimate is nonnegative. Use the deterministic argument for (9) of the intermediate marginal, with the necessary bounded enlargement, starting with terminal logs of size at most $d_0$. We obtain $|u[x]|\le d_F/10$ in the free residual variables simultaneously on the required interior, still with negligible failure. All unions are of polynomial size. On the auxiliary torus with a globally small pin there is no boundary and the same assertion holds everywhere, using balls of radius $M$.

The product-ball restrictions, estimate (12) there and the subsequent boundary stability now apply to these prescribed pins. More explicitly, about a specified link take a smaller box with margin $M/2$ for the test and a fixed enlarged collar. In the conditional law its collar and the product restriction are good except with negligible probability. For good exteriors the inside distribution *upon restriction* is exactly the small density with that exterior. Conditional means inside vary negligibly as the good collar varies, by (12) there. Integrating over exteriors and bounding the discarded mass thus identifies the mean of $T_e$ up to negligible error using any one such restricted measure. The two systems agree on all local data and prescriptions used in that comparison. This proves the replacement by the auxiliary torus. It also works for products of two nearby tests. For distant tests the same argument at one support bounds the covariance if the other is a function of the exterior cells. The local ranges here are in units of $h$ and are independent of $J$.

### A globally convex comparison on the auxiliary torus

Let $\mathcal A=\mathcal E+\mathfrak p/B$ in (8) of the intermediate marginal. Extend each local-cell term, as a function of **both** its free and terminal log arguments, by its quadratic Taylor polynomial at zero plus the Taylor remainder cut off when any one argument cell exceeds $2d_F$. Use smooth radial cutoffs equal to one through $d_F$ with derivatives of order $i$ bounded by $C_i d_F^{-i}$ for $i\le3$. Terminal link arguments can be cut off individually. All cells in a term number at most a fixed constant. The local derivative bounds (10) there show that the resulting function $A(u,\eta)$ satisfies
\[
 \begin{split}
    P^{-1}I\le A_{uu}\le P I,\qquad
    \|A^{(2)}_x\|+\|A^{(3)}_x\|&\le P,\qquad
    \|A_{uu}-\mathcal E_{uu}(0,0)\|\le P(d_F+h^4/B).
 \end{split}
 \tag{2}
\]
The subscripts $x$ in the middle denote the individual local terms. These are operator bounds in cell second norms, independent of their dimension, with fixed range. Indeed three derivatives of the remainder cost at most $P$ since $h^4/B=o(1)$, so its lower derivatives after cutoff have the corresponding remaining powers of $d_F$. Coercivity follows from (11) there. The gradient vanishes at $(0,0)$, including the Haar and Bessel terms.

For clarity the probability proportional to $\exp(-BA)$ also concentrates on the agreement region. Strong convexity gives variance at most $P/B$ for every unit linear functional. It gives Gaussian concentration at the same scale for any 1-Lipschitz function, by the uniformly convex log-Sobolev inequality and the exponential moment argument. Let $\mu=\mathbb E u$. Since the free dimension in a cell is $O(h^4)$,
\[
  \mathbb E|u[x]-\mu[x]|^2\le P h^4/B,\quad
          \|\nabla_{u[x]}A(\mu,\eta)\|\le P h^4/B .
\]
For the second estimate use stationarity $\mathbb E\nabla_u A=0$, Taylor and the local third derivative bound. At $u=0$ this gradient is $O(P\delta)$. The integrated free Hessian on the segment to $\mu$ has cell-block inverse row sums bounded by $P$: the geometric series in $I-A_{uu}/P'$ with $P'$ a sufficiently large polynomial gives block decay $P\exp(-d(x,y)/P)$ also for the integrated Hessian, and distance shells have polynomial growth. Thus $|\mu[x]|\le P(\delta+h^4/B)$. This and $P h^2 g$ are $o(d_F)$, since $a>0$. Apply concentration to the norm in each cell and take a union bound. Both probabilities concentrate on the common region with negligible complement, and conditional on it they coincide by the exact Jacobian in (8) there. In particular their bounded test means agree up to negligible errors.


### Variation of the pinned mean

For the extension, vary $\eta$ along the line $t\theta$, $\|\theta\|_\infty\le1$, with the sup over links. Evolve
\[
        du_s=-\nabla_u A(u_s,t\theta)\,ds+\sqrt{2/B}\,dW_s,\qquad u_0=0
\]
using the same Brownian motion for the whole line. For finite time the first variation solves
\[
          \partial_s v_s=-A_{uu}v_s-A_{u\eta}\theta .
\]
The second variation solves the same linear equation with forcing $-\nabla_u A^{(2)}[(v_s,\theta),(v_s,\theta)]$, meaning the third derivative with one free slot. Both start at zero. These equations follow by ordinary differentiation of the integral equation with additive forcing, using (2). The propagator from $s'$ to $s$ for the homogeneous equation has block norm at $x,y$ bounded by
\[
             \exp\{- (s-s')/P-\operatorname{dist}(x,y)/P\}.
\]
Indeed conjugate by the weights $\exp(\alpha\operatorname{dist}(x,y))$ at each row $x$ with $y$ fixed, $\alpha$ sufficiently small inverse polynomial. The change of operator norm is at most $C\alpha P$ by the range and block bounds, so at least half the uniform coercivity remains. Integrating the row sums in time costs $P$. Consequently both variations are bounded cellwise by $P$ uniformly in time, since the forcing of the second equation is bounded locally using the first. These bounds are pathwise. The two derivatives of the finite-time expectation of $T_e$ are therefore at most $P$.

Pass the finite-time differences to the stationary limit, which exists by strict convexity or synchronous contraction. In particular the difference between a difference quotient on $[0,t]$ and one on $[0,\epsilon]$ is at most $P(|t|+\epsilon)$ for $0<\epsilon\le d_0$. The respective **increments** for the actual auxiliary compact integral and the stationary extension differ negligibly by the preceding comparison. To identify the linear term, take $\epsilon=B^{-C}$ with $C$ arbitrarily large. The actual $B^{-1}D_e S_h$ on the auxiliary torus has polynomially bounded second derivative along this line. Differentiating under the integral gives moments of bounded derivatives of the last kernels, with at most polynomial powers of $B$ and $L^4$. Thus its difference quotient at $\epsilon$ differs from its derivative at zero by at most a fixed polynomial times $\epsilon$. For any desired power choose $C$ and then the negligible-error accuracy accordingly. Comparing the increment at $t$ with $t$ times this quotient proves a Taylor bound $P t^2$ plus negligible error for the true mean. Its value at zero is zero by global color symmetry, its derivative is $H_*\theta$. Take $t=\delta$. This proves (1) for logs, with the conversion to imaginary parts following from the row bound below. This proof avoids taking a derivative of an unspecified small error at a single pin.

## 2. Long-wave ellipticity

Let $H_0=H_{\rm cl}$ be the **classical** minimum Hessian on the same auxiliary torus, without $\mathfrak p$. Use positive orientation link bases $x$ and fields $e^{iqx}v$. Put $l_i=e^{iq_i}-1$, $s=l^*l$, $\Pi=I-ll^*/s$. Suppress the identical color blocks, scalar in color by global symmetry. Both $H_0$ and $H_*$ annihilate $l$ at every grid momentum by the exact site symmetry and the zero score at identity. We claim that on the nonzero Fourier grid
\[
     c s\Pi\ \le\ H_*(q)\ \le\ C s\Pi,\qquad
               \|H_*(q)-H_0(q)\|\le B^{-c'} s
 \tag{3}
\]
for some $c'>0$. The value at zero is negligible. We use the same letters for Fourier symbols.

First, for each fixed integer $k\ge0$, in position space,
\[
 \sum_x (1+|x|)^k(\|H_0(x)\|+\|H_*(x)\|)\le P_k,\qquad
 \sum_x (1+|x|)^k\|H_*(x)-H_0(x)\|\le B^{-c_1}
 \tag{4}
\]
for large $B$ with $c_1>0$ independent of fixed $k$. Use the centered representatives of the odd torus. The tails beyond $C M$ are negligible to every power for these sums. In fact (13)–(16) of the intermediate marginal apply at the deterministic identity pin by the good-set bound already proved. To detail the specialization, one may restrict the entire auxiliary integral to the product of the small balls. Its mass outside even the half balls is negligible by the collar. The restricted covariance is exponentially small in distance times a polynomial for distant last scores by (12) there. For the comparison of nearby entries, integration by parts with the interior cutoff and Poincaré give (15) there directly on the whole torus; the dimension is polynomial and the half-ball failure is negligible. Linearization of the last input scores and the Schur formula (16) then give a negative-power error per entry. The same geometric series bounds the classical tail. Summing over the polylogarithmic neighborhood and reducing the exponent proves (4). The classical bounds
\[
                       c s\Pi\le H_0(q)\le C s\Pi
\]
follow by linearizing the two pathwise inequalities of [the classical comparison](classical.md) at identity, or by (1)–(2) of [the Gaussian calculation](gaussian.md) with bounded noise ratios. In the latter calculation only the positive bounds are needed, obtained by bounding each covariance noise term between the constant-ratio extremes.

Interpolate either kernel by its centered trigonometric polynomial. At grid points it obeys
\[
 H(q)l(q)=0,\qquad
 H(-q)=\operatorname{diag}(e^{-iq_i})H(q)\operatorname{diag}(e^{iq_i}).
 \tag{5}
\]
For the second identity the inverted link generator is $-v_{-x-e_i,i}$ at identity. Full inversion is a symmetry of the centered shift kernel, including the reversed endpoints and connector law, and of the Wilson action. Off grid the defects in (5) and all fixed derivatives are negligible. Indeed multiplying by the displayed phases shifts frequencies by at most two. Aliasing then involves only modes within two of the outer frequency boundary, negligible with any polynomial weights by (4). Reduction modulo $L$ gives the zero polynomial since the grid values vanish. Differentiating the first identity at zero shows $H(0)$ negligible. Differentiating the second gives the same for its first derivatives at zero. Taylor's formula with (4) now proves (3), since the smallest nonzero $s$ is of polynomial order $L^{-2}$. This is why a comparison of individual entries suffices here.

On the continuous torus where $|q|\ge c_2/h$ for any fixed $c_2>0$, the Hermitian matrix $H_*(q)+ll^*$ has spectrum between $c s$ and $C s$, by (3), the derivative bound and mesh $O(B^{-5})$. The filled-in trigonometric polynomial is Hermitian by symmetry of its coefficient pairs. For any fixed order $k$ its derivatives of order $k$ are bounded by $P_k |q|^{2-k}$ by (4)–(5). Consequently the symbol
\[
           K(q)=(H_*(q)+ll^*)^{-1}
\]
has bounds $P_k |q|^{-2-k}$ at those orders by differentiating the inverse. On this portion of the grid $K H_*=\Pi$ exactly.

Suppose $\varphi_d$ is a smooth shell cutoff supported at $|q|\asymp 1/d$, $1\le d\le h$, with derivatives of order $k$ bounded by $C_k d^k$. Include a periodic high-frequency end piece for $d=1$. Then the exact grid convolution kernel obeys
\[
             |(\varphi_d K)^\vee(x)|\le
                 P_N d^{-2}(1+|x|/d)^{-N}
 \tag{6}
\]
for each fixed $N$ (take the shell inside the preceding region). Integrate by parts in the continuous inverse Fourier integral, using volume $O(d^{-4})$ and derivatives bounded by $P_k d^{2+k}$, then periodize the rapidly decreasing bounds. We will use both the $O(P)$ second norm and the $O(Pd^2)$ first norm. A nonlocal perturbation $-\varepsilon\Pi$ illustrates the need for locality in (3). Even a local Hermitian first-order transverse term with broken inversion can defeat ellipticity. A finite-range example in three of the directions is in `response_checks.py`.


## 3. Tests of the score in moving frames

This useful moment estimate needs no Hessian localization. Consider a polynomial-size set of intermediate links $e$, smooth three-color coefficients $v_e(V)$ in the original coordinates and deterministic envelopes $a_e$ with
\[
       |v_e|\le a_e,\qquad \|a\|_2\le P .
\]
Suppose on an event of negligible complement,
\[
    |D_f v_e|\le a_e p_{ef},\qquad
    \sum_e a_e p_{ee}+\sum_{e,f}a_e a_f p_{ef}\le P/g
 \tag{7}
\]
for nonnegative deterministic $p$, using operator norms and permitting polynomial bounds for the derivatives off the event. Then for each fixed $k$,
\[
             \left\|\sum_e v_e\cdot J_e\right\|_k\le P_k .
 \tag{8}
\]
The $J$ here are in original coordinates. For example rotate the deterministic test in (6) back by the smooth frames to apply this to the score in those frames, working on their unit event.

In fact let $s_e$ be the last negative log score scaled by $g$ at **fixed input**, and set $Y=\sum v_e\cdot s_e$, $X=g\sum v_e D_e$. Jensen suffices since the conditional mean of $Y$ given $V$ is the left side test. Apply integration by parts **only in the independent last draws**, obtaining for even $n\ge2$
\[
        \mathbb E Y^n
         =\mathbb E[(\operatorname{div} X)Y^{n-1}]
              +(n-1)\mathbb E[Y^{n-2} X Y].
\]
The divergence has $L^n$ norm at most $P_n$ by (7). Differentiating the scores in $XY$ costs $C\sum a_e^2$, since $g D_f s_e$ vanishes off the diagonal and is bounded at the same link even for zero mean parameter. Differentiating the coefficients costs in $L^n$ at most $C_n g\sum a_f a_e p_{ef}$ on the good event by the spherical score moment bound. Only negligible errors arise off the event by polynomial bounds. Hölder proves (8). The term with the divergence can be large if only a second-norm bound on the test is used. This argument applies also to a last draw made on just a finite set of links.

`response_checks.py` checks a conditional nonlinear small-field Taylor coefficient by independent quadrature, a dimension-dependent determinant counterexample, the inverse on actual centered Maxwell symbols, the two failures of relative perturbation control and a moving-coefficient divergence in independent circular draws. These tests concern specific finite formulas. The uniform estimates above use the small-field comparison, exact symmetries and integration by parts. They do not assume a Gaussian marginal at finite $B$.
