# Two-copy step matching for the centered kernel

30 December 2026, w-9c5a. Proof and numerical tests for review. `replica_checks.py` includes rational tree bounds, path enumeration, a nonlinear Jacobian check, a damped two-copy integral and a signed-error comparison test. In this note “two copies” means two independently randomized blockings of a **single bare field**. These are unrelated to the neutral thermal trace ratio.

## 1. The matching problem

Consider homogeneous periodic four-dimensional SU(2) Wilson fields at $\beta=\beta_N$ with the centered 81-shift kernel, $\kappa_j/\beta\to\gamma>0$ at each fixed initial step as $\beta\to\infty$. The cubic period $L_N$ satisfies $\log\beta=o(L_N)$ and has the necessary dyadic divisibility. Write $j=0$ for the bare lattice, $m=2^j$ for the stride, and $V^j_p$ for a fixed positive plaquette based at the common origin. Use
\[
 h_m(r)=(m-|r|)_+/m^2,\quad b_m=\mathbf1_{\{0,\ldots,m-1\}}*h_m,\quad
 H_m(p)=|\widehat h_m(p)|^2,\quad W_m(p)=|\widehat b_m(p)|^2 .
\]
In formulas with four momenta $s_i=2-2\cos p_i$, $s=\sum_i s_i$. Define
\[
 M_m=\int W_m(p_1)W_m(p_2)H_m(p_3)H_m(p_4)
                    \frac{s_1+s_2}{s}\,\frac{d^4p}{(2\pi)^4},
 \qquad
 N_j=\gamma^{-1}\sum_{\ell<j}v(2^\ell),
 \tag{1}
\]
where $v(n)$ is the explicit polynomial in $1/n^2$ in (11) of [the collapse criterion](collapse.md). The integral is on a full Brillouin zone. These constants have **uniformly positive** $M_m$, uniformly bounded $M_m+N_j$, $M_1=1/2$, and $N_0=0$. Indeed the region $1/(2m)\le p_i\le 1/m$ contributes at least a positive constant, by the geometric sum formula. For the upper bound, integrate without the ratio and use $\sum b_m^2\le m$, $\sum h_m^2\le1/m$.

For every fixed $j$,
\[
 \lim_{\beta\to\infty}\frac{\beta}{3}\mathbb E|1-V_p^j|^2=M_{2^j}+N_j.
 \tag{2}
\]
The [bare local limit and energy equality](entropy_rate.md) and the [linearized stochastic recursion](reflection.md) give the distributional limit. The two in-plane averaging factors are the length-$m$ sums of the triangular filter, the transverse factors are triangular, and the Maxwell projection has diagonal $(s_1+s_2)/s$. The fresh curl noise has exactly the indicated accumulated variance. To pass to second moments, at the bare level the equality of limiting second moments gives uniform integrability of the scaled squared chords. At every fixed step the output chord is bounded by a constant times the sum of a fixed finite set of input chords and four link errors on the event of means of length at least $1/2$. This follows by finite loop fillings and normalization of the means. A short mean itself requires a fixed positive sum of input chords and can be charged the entire chord 2. For the other links $\beta|V-\widehat M|^2$ has a uniform exponential tail by the one-link spherical integral at $\kappa |M|\ge c\beta$. This propagates uniform integrability for each fixed number of steps.

**First obstruction.** The raw plaquette prescription $Y_j^{\rm raw}=3/(2\mathbb E|1-V_p^j|^2)$ cannot have even $Y_{j+1}^{\rm raw}-Y_j^{\rm raw}=O(1)$ at both initial steps for any single fixed leading strength $\gamma$. Matching the two steps would require
\[
 \gamma=\frac4{1/2-M_2}\in(9.9423,9.9427),\qquad
 \gamma=\frac{4321/1024}{1/2-M_4}\in(9.7235,9.7286).
 \tag{3}
\]
The intervals are disjoint. This is an order-$\beta$ transient on the actual lattice. It concerns a particular coupling definition. A running coefficient extracted from a local effective action or a scale-calibrated observable need not have this transient.

**Rational bounds for (3).** For order $d=64$ put $x=s/4$ and use
\[
 R_d(s)=\left(\frac{2(1-T_d(1-x/2))}{x d^2}\right)^3
       =\left(\frac{\sin(d\theta)}{d\sin\theta}\right)^6,\qquad
          \sin^2\theta=s/16 ,
\]
where $T_d$ is Chebyshev's first polynomial of degree $d$. Then $(1-R_d(s))/s$ is a polynomial and
$0\le R_d(s)\le\min(1,(16/(d^2s))^3)$. Replace $1/s$ in (1) by that polynomial for a lower bound. Since $W_m\le m^2$, $H_m\le1$ and $s\ge4|p|^2/\pi^2$, the error is bounded by
\[
 m^4\int_{\mathbb R^4}\min(1,(2\pi/(d|p|))^6)
                   \frac{d^4p}{(2\pi)^4}
   =\frac{3\pi^2m^4}{2d^4}.
\]
The polynomial integral uses integer moments
$\int e^{irp}(2-2\cos p)^k\,dp/(2\pi)=(-1)^r\binom{2k}{k+r}$,
and the binomial theorem to combine independent coordinates. With $\pi<22/7$ this gives $0.0976787<M_2<0.0976929$ and $0.0660290<M_4<0.0662552$. No quadrature or fitting is needed for the incompatibility.

## 2. Exact local injectivity at every finite depth

For a nonzero integrable function of the outputs on a finite lifted patch, its conditional expectation given the entire input cannot vanish identically if the required stencil lifts without identifications and $0<\kappa<\infty$. This holds for each component of a vector observable that is nonzero in Haar measure. The proof uses the **radial** degrees of freedom of the 81-shift means.

**Local submersion.** Regard each output mean as a quaternion in $\mathbb R^4$. On the infinite cover choose the period-two fine background
\[
 U_{y,\mu}=\exp(\epsilon\,\mathbf i\,\alpha_\mu(y)),\qquad
 \alpha_\mu(y)=(-1)^{y_{\mu+1}},
 \tag{4}
\]
with axes cyclic modulo four. We claim that the Jacobian from fine links to the means restricted to **any finite set** of coarse links has full real row rank for all sufficiently small nonzero $\epsilon$.

First check the zero coarse frequency. Vary the fine exponents by the twelve constant direction-color fields and four imaginary-$\mathbf i$ fields $f^\mu$ that equal $\alpha$ in direction $\mu$ and vanish otherwise. At $\epsilon=0$ the first twelve variations give twice the identity on imaginary components. The others have zero mean path sum. For the real components use that a product along a path has real part $1-\frac12|\sum X_e|^2+O(\max |X_e|^3)$ with signed exponents $X_e$ on the path. The derivative with respect to a variation divided by $-\epsilon$ therefore tends to the average product of the path sums of $\alpha$ and the variation in its color. It vanishes for constant variations, since the path sum of $\alpha$ has zero mean.

For clarity, in coarse direction $\nu$, given shift $z$, the middle sum for the background is $2(-1)^{z_{\nu+1}}$. The connectors are independent draws of a path and a translated reverse path, so their total is a centered difference conditional on $z$. Thus the real derivative matrix on the four oscillatory variations after rescaling is
\[
 4I_4+\mathbf1 w^{\mathsf T},\qquad
 w_\mu=2\sum_z w_z\,{\rm Cov}_{\rm order}
                 (A_z(\alpha),A_z(f^\mu)),
 \tag{5}
\]
where $A_z$ is the signed connector sum on one ordered shortest path. The weights are $w_z=2^{-4-\sum |z_i|}$. The common row is independent of $\nu$ by period two of the background. Its sum is twice a weighted variance and is nonnegative. In particular (5) is invertible. Exact enumeration of all 10,473 path pairs gives the row $(1/2,1/2,1/2,1/2)$ and determinant 384. Continuity proves full row rank of the period-two Jacobian for all sufficiently small nonzero $\epsilon$.

The full cover Jacobian is translation invariant in coarse cells with finite support. Its matrix symbol is a Laurent polynomial, with full row rank on an open neighborhood of zero frequency by the preceding calculation. Any finite row dependence would give a trigonometric polynomial in its left kernel, vanishing on this neighborhood and hence everywhere. Thus there is no finite row dependence. For a patch embedded with its stencil in a periodic lattice the very same rows occur, and the claim follows. This argument needs no lower singular-value bound on the rest of the frequency torus. At the identity itself the first-order real rows all vanish, so just counting the number of fine variables there would fail.

**Conditional expectation.** If a scalar function $g$ on this patch has zero conditional expectation almost everywhere under a full-support input, continuity in the input gives zero everywhere. Multiply away the positive one-link normalizers. The entire Laplace transform
\[
 F(m)=\int g(v)\,\exp\!\left(\kappa\sum_e v_e\cdot m_e\right)
               \prod_e dv_e
\]
then vanishes on an open real set by the submersion. Real analyticity gives zero everywhere. Differentiation at zero and density of polynomials on the product of spheres imply $g=0$ Haar-almost everywhere. Iteration applies to a terminal plaquette when each terminal period is at least four. A side of length one has backward extent at most $3\cdot2^\ell-2$ in the grid $\ell$ levels finer, strictly less than its period. All intermediate laws have full support. This is an exact statement at any finite depth, with no small-field condition on the sampled law.

**Second obstruction.** There is no bounded inverse of this expectation operator on unrestricted Haar $L^2$ observables, even on a single plaquette at one fixed step. The normalized-Haar norm of the spin-$n/2$ plaquette character is one. Integrate one of its links. Polynomials of degree $<n$ in its quaternion coordinates have zero pairing with this character by SU(2) tensor powers and orthogonality. Subtract the degree $n-1$ Taylor polynomial of its one-link exponential. The response in conditional sup norm is bounded above by $e^\kappa\kappa^n/n!$, since $z\ge1$ and the Haar $L^1$ norm of the rotated character is at most one. At $\kappa=8$ and $n=75$ this bound is below $7\cdot10^{-39}$. Injectivity gives no depth-uniform strength of signal.


## 3. A damped two-copy observable with no noise floor

Use the deterministic schedule $B_n=c\log(L_{\rm ref}2^n)+z\log\log(L_{\rm ref}2^n)-C_*$, with $c=11/(3\pi^2)$ and $z=51c/121$, in the range $n\ge b$ where it is large and positive. Write $\beta_N=B_N$. Use $\kappa_j=\gamma B_{N-j-1}$ for the transition from $j$ to $j+1$. Fix $t>0$ and set $\varphi(x)=x e^{-t|x|^2}$. For two independent normalized kernel histories conditional on one Wilson field $U$ set
\[
 X_j^{(u)}=B_{N-j}^{-1/2}\,
       \varphi\!\left(\sqrt{B_{N-j}}\operatorname{Im}(V^{j,(u)})_p\right),
 \qquad
 P_{j,N}=\mathbb E[X_j^{(1)}\cdot X_j^{(2)}]
        =\mathbb E\big|\mathbb E[X_j^{(1)}\mid U]\big|^2.
 \tag{6}
\]
The scalar is gauge invariant by using the same base vertex in both copies. It is positive by Section 2 at every finite depth on the stated boxes, and $B_{N-j}P_{j,N}\le1/(2et)$. Define
\[
 R_j=\frac{3 M_{2^j}}
 {\big[(1+2t N_j)(1+2t(N_j+2M_{2^j}))\big]^{5/2}} .
 \tag{7}
\]
These fixed constants are bounded above and bounded away from zero, uniformly in $j$. At every fixed $j$, $\beta_N P_{j,N}\to R_j$. Indeed the two limiting vectors have independent color pairs with covariance matrices of diagonal $M_{2^j}+N_j$ and off-diagonal $M_{2^j}$. Only the incoming Maxwell part is shared. The determinant of $I+2t\Sigma$ for this two-by-two covariance is the product inside (7), and the off-diagonal of $\Sigma(I+2t\Sigma)^{-1}$ is $M_{2^j}$ divided by that determinant. This gives (7) by the Gaussian integral. The bounded damping permits taking weak limits directly. In particular the normalization removes the initial transient (3) at **leading order**. It does not prove an $O(1)$ subleading matching error.

Under (M) and the neutral trace hypothesis of [the collapse criterion](collapse.md), if the physical gaps are unbounded then
\[
 B_b P_{N-b,N}\longrightarrow0
 \tag{8}
\]
on the slow collapse diagonals of that theorem. To check the joint assertion, take a subsequential joint limit of the two histories on boxes about the same origin. In each history separately choose frames by paths based at that origin. The recursion of the collapse proof holds simultaneously in the two histories, with independent limiting fresh noises for all fixed steps and copies. This follows by conditioning on both pasts before each step and using the rotation-invariant noise limits. Common coarser frames may be inherited within each copy, and the origin frame is fixed to identity in both. The incoming terms $\ell$ levels back are bounded in mean square at the chosen face by $C v(2^\ell)$ in each history by (10) of that proof. Letting $\ell\to\infty$ thus leaves **independent** copies of the pure-noise law regardless of the earlier correlations. The odd bounded function $\varphi$ has zero expectation under each. This proves (8) with no uniform integrability assumption beyond (M).

## 4. A one-sided step-scaling target with signed errors

Set $Y_0=\beta_N$ by definition, and for $j\ge1$ use $Y_j=R_j/P_{j,N}$. The step from $Y_0$ includes the full initial matching error. Let $a=c\log2$ and define the actual defects
\[
 e_{j,N}=Y_{j+1}-Y_j+a+\frac{a z}{Y_j}.
 \tag{9}
\]
The coefficient $a z=17\log2/(3\pi^4)$ is the two-loop coefficient in the Wilson $\beta$ convention. Positivity in Section 2 makes all terms well-defined. Equation (9) is a definition of a test, not a computation of the interacting drift.

**Sufficient condition.** In addition to (M) and the stated neutral assumption on the cubic physical sequence, suppose there is a constant $C$ and arbitrarily large $b$ for which, for all sufficiently large $N$,
\[
 \max_{0\le k\le N-b}\ \sum_{j<k} e_{j,N}\ \le C B_b .
 \tag{10}
\]
Then $\sup_N m_N<\infty$. The usual two-loop bound $|e_{j,N}|\le C'/Y_j^2$ would more than suffice. Indeed (6)–(7) give $Y_j\ge c_t B_{N-j}$ uniformly, so its sum is $O(1/B_b)$ away from the initial matching term. Even a bounded initial term and bounded signed prefix sums suffice.

**Proof.** Write $F(y)=y-a-a z/y$. The deterministic residual $r_n=B_{n-1}-F(B_n)$ is $O(\log n/n^2)$ by expanding the difference of the logarithms in $B_n$. For $y,u>0$,
\[
 F(y)-F(u)\le(y-u)+\frac{a z}{u^2}(y-u)_+ .
\]
Put $d_j=Y_j-B_{N-j}$. Sum the comparison from zero to any $k\le N-b$ and use the prefix estimate:
\[
 (d_k)_+\le C B_b+\sum_{n>b}|r_n|
       +\sum_{j<k}\frac{a z}{B_{N-j}^2}(d_j)_+ .
\]
The discrete Gronwall factor is at most $\exp(\sum_{n>b} a z/B_n^2)$, uniformly bounded. Thus $Y_{N-b}\le C_1 B_b$, and $B_b P_{N-b,N}\ge \inf_j R_j/C_1>0$. If the gaps were unbounded choose a slow collapse diagonal using the unbounded set of admissible $b$ in (10). This contradicts (8).

The use of signed prefix sums is intentional. Alternating fixed-size errors can have a bounded prefix maximum while their absolute sum grows linearly. A one-sided bound permitting a small $1/Y_j$ error of consistent positive sign does not by itself give a bounded prefix as $N\to\infty$ at fixed $b$. A beta-function computation must also specify the measurement and its initial matching. In particular a one-copy floor, an exact inverse at fixed depth and the two-loop tuning of the **bare** coefficient do not prove (10). The actual Wilson estimate in (10) remains open.
