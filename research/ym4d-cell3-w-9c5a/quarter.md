# A quarter-power transfer bound and a larger centered Wilson window

30 December 2026, w-9c5a. Proof for review. This strengthens [the first growing-depth estimate](window.md). The model is the unmodified homogeneous periodic isotropic four-dimensional SU(2) Wilson lattice. We use the same conventions for the transfer, tree frame, imaginary quaternion coordinates, differences and stencil. `quarter_checks.py` tests higher-order open-word identities, time convexity, the non-Abelian cube cancellation, kernel sums and powers. The argument is analytic.

## 1. Result

For every fixed $c>0$, on spatial three-tori of periods at least $c\beta^{5/16}$,
\[
                  \gamma_{\rm lat}\le C_c\,\beta^{-1/4}
 \tag{1}
\]
at large $\beta$. Here $\gamma_{\rm lat}=-\log\|T_{\rm bare}-P\|$ is the dimensionless gap of the positive Wilson transfer with vacuum eigenvalue one. This requires no input about the thermal trace on a simultaneous cubic sequence.

More precisely, take dyadic $R=2^K\to\infty$ and $\min_i L_i/R^{5/4}\to\infty$.

* If $R^2/\sqrt\beta\to0$, the **bare** framed magnetic curvature averaged by the linear centered mask of stride $R$, with the same tenth spatial difference as in (2) of [the first estimate](window.md), has the joint Maxwell limit (25) there. The corresponding bounded squares have strictly positive limiting covariance at lag $4R$. The averaging here is applied directly to the original non-Abelian plaquettes after transport. The gauge-invariant tests are supported in disjoint bare time slabs.
* If $R^2\log(2R)/\sqrt\beta\to0$, the same conclusion holds for the **actual $K$-step compact normalized kernel** with $\kappa_j/\beta\to\gamma\in(0,\infty)$ uniformly, adding the independent Gaussian link-noise curls of the first estimate. This includes any fixed multiple of $\log\beta$ steps satisfying the displayed scale restriction. The extra noise has zero covariance at the selected separation. Full-lattice blocking uses the usual divisibility of periods by $R$. Finite patch sampling as in the first estimate needs no such assumption.

The distinction between the two tests permits (1) without a logarithmic loss. These scales are polynomial in $\beta$. The physical target under two-loop tuning is exponential in $\beta$.

## 2. Higher moments of an open word and sums of axial links

Let $W$ be an open path word on $m$ distinct spatial links, including either orientation. Use the identification of two adjacent slices $X,Y$ by their normal links. We prove, for each fixed finite $p\ge1$ and $1\le m\le\beta$,
\[
 \|W(X)-W(Y)\|_{L^p}\le C_p\sqrt{m/\beta}.
 \tag{2}
\]
Use the positive product kernel $K$ and the positive complementary kernel of Section 2 of [the first estimate](window.md). In the ambient quaternion coordinates the former extends as a constant times $\exp(\beta X\cdot Y)$. For a real component polynomial $f$ of $W$ and an **odd** positive integer $k$ apply in both arguments the operator
\[
 L_{k,X}=\sum_{j=0}^k\binom kj(-f(X))^{k-j}f(\partial_X/\beta)^j .
\]
The differentiations are to the right of the multiplications. Iterating the un-ordered first-order expression would produce other terms. Write $\partial_Y$ on $f(Y)-f(X)$ with $X$ held fixed, and likewise at $X$. The exact result divided by $K$ is
\[
 \sum_{\alpha}\frac{\beta^{-|\alpha|}}{\alpha!}
   \partial_Y^\alpha(f(Y)-f(X))^k\,
   \partial_X^\alpha(f(X)-f(Y))^k .
\]
This follows by the product rule for the two constant-coefficient derivative polynomials before summing $j$. The factors $f(X)$ belonging to the multipliers at $X$ and $f(Y)$ belonging to the multipliers at $Y$ are frozen in that calculation. The two-sided result is positive semidefinite, since the same linear differential functional is applied at both ends of a Gram kernel. The term $\alpha=0$ is $-|f(X)-f(Y)|^{2k}$. Even $k$ would give the wrong sign.

On unit quaternion inputs any positive-order derivative of one word component is bounded by 1, since it replaces selected factors by coordinate vectors and vanishes for repeated use of a link. Differentiating the $k$ factors gives at order $s$ at most $k^s$ terms with at least $(k-s)_+$ undifferentiated factors. There are $4m$ active coordinates. Integrating against the positive complementary kernel as in the first estimate, with $D=|f(X)-f(Y)|$, gives
\[
 \mathbb E D^{2k}
 \le C_k\sum_{s\ge1}\frac{(4mk^2/\beta)^s}{s!}
                     \mathbb E D^{2(k-s)_+}.
\]
A factor at most $2^{2k}$ absorbs any additional undifferentiated factors. Put $u=(\mathbb E D^{2k})^{1/k}$ and $t=m/\beta\le1$. Hölder bounds the right side by $C'_k\sum_{s=1}^k t^s u^{k-s}$, including the higher-order tail in the last term. Thus $u\le C''_k t$. Take $2k\ge p$ and sum components. This proves (2).

For a separation of $l$ slices identified by open time transport there is also
\[
 \mathbb E|W(X_0)-W(X_l)|^2\le C l m/\beta .
 \tag{3}
\]
Indeed in temporal gauge with a seam outside the interval, the correlation $C(l)=\mathbb E[W(X_0)\cdot W(X_l)]$ is a sum over the four component multipliers $f$ of
$\operatorname{Tr}(P_G T_0^{L-l} f T_0^l f)/\operatorname{Tr}(P_G T_0^L)$.
Here $T_0$ is the **unprojected** positive spatially weighted joining operator, $P_G$ the commuting gauge projection, and $L$ the period along the chosen time axis. This follows by setting the open joining links to one by Haar changes of variables and averaging the remaining seam transformation. In a simultaneous eigenbasis the trace is a sum of nonnegative multiples of $\lambda_i^{L-l}\lambda_j^l$. Each such sequence has nonnegative second differences by $(\lambda_i-\lambda_j)^2\ge0$. Since $C(0)=1$, $1-C(l)\le l(1-C(1))$. Apply (2) for $p=2$. The projection is placed on the complement only, as the word may carry open color.

Use the same rooted coordinate tree as before. For the magnetic $12$ plane use time first and axis 2 last. Write $\bar U_e$ for the framed links, $a_e=\operatorname{Im}\bar U_e$, $A_e=\sqrt\beta\,a_e$, $\delta_e=|1-\bar U_e|$, $F_p=\sqrt\beta\operatorname{Im}\bar U_p$ and $F=d A+Q$. On a box $|x|\le C H$, $1\le H\le C R^{5/4}$, (2) applied to tree strips and the single-plaquette bound give
\[
 \|\delta_e\|_{L^p}\le C_p\sqrt{H/\beta},\quad
 \|F_p\|_{L^p}\le C_p,\quad \|Q_p\|_{L^p}\le C_p H/\sqrt\beta .
 \tag{4}
\]
Here and below, numerical constants in box radii may be enlarged a fixed number of times.

We need a gain over adding the link norms. For any consecutive length-$l$ segment in its **own** link direction $i$, inside the box,
\[
 \left\|\sum_{j<l} A_{x+j e_i,i}\right\|_{L^2}
       \le C\left(\sqrt{l H}+l^2 H/\sqrt\beta\right).
 \tag{5}
\]
The product of the framed links is the mismatch of the same transverse word of length $O(H)$ on slices $l$ apart. The paths before direction $i$ cancel, and the tail after direction $i$ is the transverse word. This holds also if the segment crosses coordinate zero. Apply (3) and use the product estimate
$|\operatorname{Im}\prod U_j-\sum\operatorname{Im}U_j|\le C(\sum |1-U_j|)^2$.
It follows by telescoping unit factors, with a constant independent of length. Equation (4) with $p=4$ bounds its $L^2$ cost. This proves (5), including for every partial segment. No decorrelation between the links has been assumed.

## 3. Simultaneously using the score and the cube identity

Write $d$ for the link-to-face differential and $d_2$ for the next one. For a pair $g=(v,w)$ of a link and a three-form direction put
$\mathcal D g=d v+d_2^*w$.
At a link based at $x$ let $X_{e,c}$ be the unscaled left derivative in direction $\operatorname{Ad}_{g_x}^{-1} e_c$ from the tree frame $g_x$ as in [the first estimate](window.md). Put $\partial_v=\beta^{-1/2}\sum v_e^c X_{e,c}$ and $\mathcal S(v)=\partial_v(\beta S)$.

There is a **fixed local bilinear map** $B(a,g)$, a sum of translates of cross products of a link $a_l$ with a direction component within bounded distance, such that
\[
 \mathcal S(v)=\langle F,\mathcal D g+B(a,g)\rangle+\mathcal E(g),
 \qquad
 \mathbb E|\mathcal E(g)|\le C(H/\beta)\sum_x\|g_x\|_{L^2}
 \tag{6}
\]
for arbitrary possibly field-dependent directions supported in a box of radius $O(H)$. In the sum on the right, $g_x$ denotes the direction components, unrelated to the site frames. For $v$ this is exactly (12) of the first estimate with its quadratic remainder and (4). We describe the $w$ part to make the order of the noncommuting terms unambiguous.

For any ordered pair of directions set
\[
 P_{jk}(x)=\bar U_j(x)\bar U_k(x+e_j)-\bar U_k(x)\bar U_j(x+e_k)
          =(\bar U_{jk}(x)-1)\bar U_k(x)\bar U_j(x+e_k).
\]
Then
\[
 \sum_{(i,j,k)\ {\rm cyclic}}
    [\,\bar U_i(x) P_{jk}(x+e_i)
             -P_{jk}(x)\bar U_i(x+e_j+e_k)\,]=0 .
 \tag{7}
\]
The six directed three-edge words cancel pairwise. Multiply the imaginary part by $\sqrt\beta$. The leading part is $d_2 F$. For each term, the correction from multiplying the face by links on its left is the sum of their $a_l\times F_p$, and on its right the sum of $F_p\times a_l$, with the displayed signs. Reversing the order of a face takes its quaternion to its inverse. Pair (7) with $w$ and move the cross products to the coefficient of $F$ by the scalar triple-product identity. Adding this zero to the score defines $B$. Terms left over are bounded by local sums of $C|F_p|\delta_l^2$ and $C\sqrt\beta |1-\bar U_p|^2\delta_l$ in magnitude, since the real part of $\bar U_p-1$ only contributes to the imaginary result with another imaginary factor. Their $L^2$ norms are bounded by $C H/\beta$ by (4) and (5) of the first estimate. This proves (6). The cancellation is local, with no choice of logarithms.


## 4. Two corrections of the test direction

### 4.1 The deterministic inverse

Use the centered mask on magnetic faces from [the first estimate](window.md), with the tenth difference as in (2) there. A test $\phi$ is any fixed finite linear combination with bounded coefficients at fixed terminal times. Its spatial and time support is contained in $|x|\le C R$, its sup norm is $O(R^{-2})$ and its first ordinary unit differences are $O(R^{-3})$. These bounds follow from the linear interpolation weights $h_R$ and their length sums $b_R$. The individual arrays before the tenth differences obey the same bounds.

We allow the more general real random variable
\[
 Z=\langle F,\phi_F\rangle+\langle dA,\phi_A\rangle,\qquad
 \phi=\phi_F+\phi_A ,
 \tag{8}
\]
with both tests as above. We prove that its characteristic function is within $o(1)$ on compact frequency intervals of the centered normal with variance $\langle\phi,\Pi\phi\rangle$, $\Pi=d d^*\Delta^{-1}$. We will use the second term to compare the actual nonlinear trajectory. The proof includes the case $\phi=0$.

Let $K=(d^*,d_2)\Delta^{-1}$ on the infinite lattice, with $\Delta=d d^*+d_2^*d_2$ the scalar Laplacian on faces. Thus $\mathcal D K=I$, and
$|\nabla^j K(x)|\le C_j(1+|x|)^{-3-j}$ by the annular Fourier argument in the first estimate. In this section the letter $K$ in an operator expression denotes this inverse. Cut off $K\phi$ by a smooth cutoff at $T=\lceil R^{5/4}\rceil$, equal to one up to $T/2$. Call the result $g^{(0)}$. By telescoping the tenth differences, the far kernel bound is $C_j R^{12}|x|^{-13-j}$ outside a sufficiently large multiple of $R$. Therefore
\[
 \|\phi-\mathcal D g^{(0)}\|_1\le C R^{12}/T^{10}=o(1).
 \tag{9}
\]
The error uses just the derivative of the cutoff. Split $g^{(0)}$ by a smooth dyadic partition into $g_H$ on scales $H=R,2R,4R,\ldots,O(T)$, allowing a fixed expansion of the first ball to include the tests. Write $w_H=(R/H)^{12}$. We have
\[
 |\nabla^j g_H|\le C w_H H^{-1-j}\quad(j=0,1)
 \tag{10}
\]
on a box of size $O(H)$. Near the tests, sum $|K|$ over radius $O(R)$, moving the first difference to $\phi$. On the outer shells use the far bound and the partition derivatives.

There is one more local term in (8). Since direction 2 is last in the tree, all framed links in that direction are 1. Set $u=\bar U_1(x+e_2)$. Then
\[
 (dA)_{12}(x)=\sqrt\beta\operatorname{Im}[(\bar U_{12}(x)-1)u]
   = F_{12}(x)+ F_{12}(x)\times a_{x+e_2,1}
                  +\text{error}.
\]
The error has $L^1$ norm $O(R/\beta)$ on the test support, as in (6). Thus $Z=\langle F,\phi+B_A\rangle+o_{L^1}(1)$ with
$(B_A)_{12}(x)=a_{x+e_2,1}\times(\phi_A)_{12}(x)$, others zero. The coefficient of this extra cross product satisfies (10) at $H=R$, with an extra factor $1/R$.

### 4.2 First random correction and the gain from (5)

For a shell $H$ put $K_H(x)=\chi(x/H)K(x)$ with a fixed smooth compact cutoff equal to one near zero. The convolution kernel $E_H=I-\mathcal D K_H$ is supported on an annulus of radii comparable to $H$ and satisfies $|\nabla^j E_H|\le C_j H^{-4-j}$. Define, separately on each shell,
\[
 b_1=B(a,g_H)-\mathbf1_{\{H=R\}}B_A,\quad
 g_1=K_H b_1,\quad r_1=E_H b_1,\quad
 b_2=B(a,g_1),\quad g_2=K_H b_2,\quad r_2=E_H b_2 .
 \tag{11}
\]
All supports stay within $O(H)$. Let $\lambda_H=H^2/\sqrt\beta$. Write $\|u\|_{\infty,p}=\sup_x(\mathbb E|u_x|^p)^{1/p}$. First, for each fixed $p<\infty$,
\[
 \|g_1\|_{\infty,p}\le C_p w_H\sqrt{H/\beta},\qquad
 \|g_2\|_{\infty,p}\le C_p w_H H^2/\beta .
 \tag{12}
\]
Use (4), (10), $\|K_H\|_1\le C H$ and Hölder. The sharper estimates are
\[
 \|g_1\|_{\infty,2}\le C w_H (1+\lambda_H)/\sqrt\beta,\qquad
 \|\nabla^j r_1\|_{\infty,2}
       \le C_j w_H H^{-1-j}(1+\lambda_H)/\sqrt\beta,\quad j=0,1,2 .
 \tag{13}
\]
To prove these, split the kernel for $g_1$ into smooth distance scales $1\le l\le C H$ dyadically. On a ball or annulus of size $l$ the kernel and first differences are bounded by $C l^{-3}$ and $C l^{-4}$. In each term of $b_1$ sum the link $a_i$ **along its own direction**. There are $O(l^3)$ lines to consider for a fixed output. Along each line the deterministic coefficient has sup norm plus total variation at most $C l^{-3}w_H/H$ by (10), also when its argument is shifted a bounded number of sites. Sum by parts on each line using (5) divided by $\sqrt\beta$. The result in $L^2$ is at most
\[
 C\frac{w_H}{H}
       \left(\sqrt{l H/\beta}+l^2 H/\beta\right).
\]
Sum geometrically up to $C H$. For $\nabla^j r_1$ the same argument uses the one distance scale $H$ and kernel bounds $C H^{-4-j}$ and $C H^{-5-j}$. This proves (13). The use of the line sum at this point is important. The first bound in (12) alone would lose a factor $H^{1/2}$ in the small-$\lambda_H$ regime.

### 4.3 Residual estimates

We record the estimates in detail because the first random correction and the field are correlated. If a random face array $r$ is supported in the same enlarged box and
$\|\nabla^j r\|_{\infty,2}\le D H^{-j}$ for $j=0,1,2$, then
\[
 \mathbb E|\langle F,r\rangle|\le C H^3 D(1+\lambda_H).
 \tag{14}
\]
Indeed the $Q$ term from $F=d A+Q$ costs $C H^4 D H/\sqrt\beta$ by (4). For $\langle A,d^*r\rangle$ use (5) on each line parallel to its link, and apply Cauchy–Schwarz **after** summation by parts. Each partial sum of $A$ has $L^2$ norm at most $C H(1+\lambda_H)$ and the sum of the $L^2$ norms of the coefficient differences plus endpoint cost is at most $C D/H$. Sum over $O(H^3)$ lines. This proves (14) without an independence assumption.

Apply (14) with (13), then with
$\|\nabla^j r_2\|_{\infty,2}\le C_j H^{-j}w_H H/\beta$
from (12), (4) and the bounds on $E_H$. The two results are
\[
 \mathbb E|\langle F,r_1\rangle|\le C w_H\lambda_H(1+\lambda_H)^2,\qquad
 \mathbb E|\langle F,r_2\rangle|\le C w_H\lambda_H^2(1+\lambda_H).
 \tag{15}
\]
For the final bilinear term use Hölder in a different order. From (4) and (13),
\[
 \|g_2\|_{\infty,4/3}\le C H\sqrt{H/\beta}\,\|g_1\|_{\infty,2}
    \le C w_H H^{3/2}(1+\lambda_H)/\beta .
\]
Local products of $F$ and $a$ have $L^4$ norm $O(\sqrt{H/\beta})$ by (4) with $p=8$. Thus
\[
 \mathbb E|\langle F,B(a,g_2)\rangle|
        \le C w_H\lambda_H^3(1+\lambda_H).
 \tag{16}
\]
The three remainders in (6) for $g_H,g_1,g_2$ are bounded together in $L^1$ by
$C w_H(H^4/\beta +H^5(1+\lambda_H)/\beta^{3/2}+H^7/\beta^2)$
using (10), (12), (13).

Let $v_*$ be the link component of $\sum_H(g_H-g_1+g_2)$. Combining (6), (9) and (11), the residual face terms in $\mathcal S(v_*)-Z$ are, up to the already bounded errors, precisely
$\sum_H\langle F,r_1-r_2+B(a,g_2)\rangle$.
In all these bounds each positive power $\lambda_H^a$ has $a\le4$ and
$\sum_H w_H\lambda_H^a\le C_a\lambda_R^a$.
Thus
\[
                       \mathbb E|\mathcal S(v_*)-Z|=o(1).
 \tag{17}
\]
No smallness at the largest cutoff $T$ is needed for $\lambda_T$ itself.


## 5. Differentiating the random directions

There are two costs in integration by parts. The link directions depend on the sample, and the test includes tree transports. We bound both explicitly.

For an edge $l$ let $\mathcal P(l)$ consist of $l$ and the two root paths to its endpoints. It lies on a bounded number of axis segments. As in (17) of the first estimate,
\[
 X_{e,c}a_l=0\quad(e\notin\mathcal P(l)),\qquad
 X_{e,c}a_l=m_{le}e_c+O(\delta_l)\quad(e\in\mathcal P(l))
 \tag{18}
\]
with $|m_{le}|\le3$ independent of color. For $k(x)=(1+|x|)^{-3}$ we use
\[
 \sup_{y,l}\sum_{e\in\mathcal P(l)} k(e-y)\le C,\qquad
 \sup_{y,l}\sum_{e\in\mathcal P(l)}\sum_z k(e-z)k(z-y)\le C .
 \tag{19}
\]
In these expressions an edge stands for its base. For the second bound the convolution is at most $C(1+|e-y|)^{-2}$ by splitting near each endpoint, the comparable-distance region and the dyadic far annuli. Both powers are summable on a line. Bounded shifts of the arguments change only the constants.

Compute the divergence of $\partial_{v_*}$ in the original Haar variables. The deterministic direction contributes zero. For $g_1$ the term proportional to $e_c$ in (18) disappears in the trace because the product is a cross product with a deterministic direction and the kernels do not mix colors. For each source location $y$ in $b_1$, sum the absolute kernel over the possible differentiated links $e$ by the first estimate in (19). With the factor $\beta^{-1/2}$ for the derivative, (4) and (10) bound the expected absolute divergence contribution by $C w_H H^{7/2}/\beta$.

For $g_2$ there are two cases. A derivative hitting the outer $a$ in $B(a,g_1)$ is bounded by a constant on its path set. Use the first estimate of (19) again, now with (13) for $g_1$, for a total of $C w_H H^4(1+\lambda_H)/\beta$. A derivative hitting the $a$ in $b_1$ passes through two kernels. Use the second estimate of (19) and the first moment of the remaining outer $a$ from (4). The contribution is at most $C w_H H^{7/2}/\beta$. The sums over shells are $o(1)$, so
\[
             \mathbb E|\operatorname{div}\partial_{v_*}|=o(1).
 \tag{20}
\]
Bounding the support of the differentiated frame by an entire four-dimensional ball would lose (19).

For the test derivative first consider the deterministic link component $v$ of $g^{(0)}$. For $\phi_F$ use (19) of the first estimate. For $\phi_A$ write the pairing as $\langle A,d^*\phi_A\rangle$, with $\|d^*\phi_A\|_1\le C R$ by the unit difference bound. In differentiating $A_l$ the constant part in (18) gives the link direction plus a gradient from the two endpoint paths. The latter pairs to zero against $d^*\phi_A$. The remaining error in the derivative is bounded at $l$ by $C\delta_l R\|v\|_\infty$ on the support, since the paths there have length $O(R)$. Its expected cost in the pairing is at most $C R^{3/2}/\sqrt\beta$ using $\|v\|_\infty\le C/R$. Since the cutoff is one on the support, altogether
\[
 \mathbb E|\partial_v Z-\langle\phi,\Pi\phi\rangle|=o(1).
\]
For any random link direction $u$ the first estimate's test derivative bound and (18) give
\[
 \mathbb E|\partial_u Z|
      \le C R^2(1+R/\sqrt\beta)\|u\|_{\infty,2}.
\]
For the $A$ part it suffices to bound the derivative before the pairing by $C R\|u\|_{\infty,2}$ in first moment. Apply (13) and (12) to the two random directions. The total error is at most a constant times
$(1+R/\sqrt\beta)(\lambda_R(1+\lambda_R)+\lambda_R^2)=o(1)$.
Thus the same characteristic-function equation as in Section 3.3 of the first estimate follows from (17) and (20). This proves the assertion for (8). In particular $F$ and $dA$ may be interchanged in these magnetic tests up to $o_P(1)$, by taking $\phi_F=-\phi_A$.

## 6. Bare transfer consequence

For a finite set of magnetic times, apply the result to the linearly averaged bare $F$ with $\phi_A=0$. The limiting covariance is (25) of [the first estimate](window.md) by the very same Fourier sum. In particular the positive lag-four integral is unchanged. On each time slab the squared norm is gauge invariant and can be formed within the slab. Indeed all paths use the time coordinate **first**. Their common temporal transport to the central time can be factored out of the norm, cancelling backtracks if necessary. This leaves the interval $[Rt-(R-1),Rt+(R-1)]$. Times 0 and 4 therefore give a strictly positive limiting covariance of the bounded exponentials of minus the squared norms with clear bare gap $2R+2$.

If $\gamma_{\rm lat}\beta^{1/4}$ were unbounded on the stated spatial tori, choose a divergent subsequence and dyadic $R\to\infty$ so that $R=o(\beta^{1/4})$ and $R\gamma_{\rm lat}\to\infty$. For instance divide $\beta^{1/4}$ by the square root of $\min(\beta^{1/4},\beta^{1/4}\gamma_{\rm lat})$ before dyadic rounding. Then the spatial period condition holds. For each spatial transfer take the time period sufficiently large that the thermal error tends to zero and the time condition holds too. The bare slab estimate of [the transfer argument](ward.md) contradicts the positive limit. This proves (1). No period divisibility is needed for the bare test.

## 7. The compact stochastic trajectory

We now assume $R^2\log(2R)/\sqrt\beta\to0$. In Section 4 of [the first estimate](window.md) use the same event $\mathcal E$ requiring all the relevant framed bare chords and truncated fresh rotation chords at most $\epsilon/R$. By (4) with $p=10$ and the bounded scaled tenth moments of the truncated noises,
\[
 \Pr(\mathcal E^c)\le C_\epsilon(R^{19}+R^{14})/\beta^5=o(1).
\]
The deterministic argument there gives the identity chart and $\sup\delta^j\le A\epsilon n/R$ at every stride $n=2^j$. We improve the moment bound to
\[
   z_j=\sup_e\|\mathbf1_{\mathcal E}\delta^j_e\|_{L^2}
                   \le C\sqrt{n R/\beta}.
 \tag{21}
\]
Here all the needed paths lie in a fixed multiple of the box of size $R$, independent of the larger cutoff used for the score.

To see this, first consider the linear part from the input. Write $C_1$ for the full linearized link map including its connector gradient, and $S_1$ for its shifted straight summation. The input term $S_1^j a$ is a convex average of length-$n$ straight sums along the original fine links. This follows by concatenation and averaging of the translated paths, or directly from the triangular mask formula. By (5) divided by $\sqrt\beta$ it has $L^2$ norm at most
$C(\sqrt{nR/\beta}+n^2 R/\beta)\le C'\sqrt{nR/\beta}$
since $n\le R$ and $\lambda_R\to0$. The gradient corrections in (21) of the first estimate are bounded by a constant times the sum of these bounds at shorter dyadic lengths, which is geometric. Thus $C_1^j a$ has the same bound. The linear fresh inputs contribute at most $C n/\sqrt\beta$ by the absolute row bound there and their individual $L^2$ estimates.

Finally the nonlinear errors at stride $l$ on $\mathcal E$ have individual $L^2$ norms at most $C A\epsilon(l/R)z_{\log_2 l}+C\epsilon/(R\sqrt\beta)$. Iteration of the absolute row bound, followed by division by $\sqrt{nR/\beta}$, costs at most
\[
 C A\epsilon\,\frac{n}{R}
       \sum_{l<n}^{\rm dyadic}\sqrt{l/n}\,
       \max_{j\le K}\frac{z_j}{\sqrt{2^j R/\beta}}
\]
plus a bounded term. Decrease $\epsilon$ to absorb this contribution. This proves (21).

The truncated first moment of a nonlinear error at stride $n$ is now at most $C n R/\beta$. Propagated to the terminal reading and multiplied by $\sqrt\beta$, the sum is bounded by
\[
 C\sqrt\beta\sum_{n<R}^{\rm dyadic}\frac{R}{n}\frac{nR}{\beta}
 \le C R^2\log(2R)/\sqrt\beta=o(1).
\]
The final curl and the fixed terminal parallel transports cost at most $C R^2/\sqrt\beta$ by (21). This leaves the linear incoming test of $dA$ and the accumulated fresh noises. The former is handled by (8), including the extra cross product in Section 4.1. For the latter the martingale second-moment tail and the conditional spherical limit of the last finitely many levels in the first estimate apply without change. This proves the claimed actual centered-window result.

**What limits the scale here.** The second correction leaves terms of order $R^4/\beta$ and the stochastic history proof sums a possible $R^2/\sqrt\beta$ error over the octaves. Neither is controlled at $R\asymp1/a$. The positive lattice result does not assert physical non-collapse, nonlinear polymer convergence, or a computation of two-loop running.
