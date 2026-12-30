# A one-loop step for the actual nonlinear terminal density at growing stride

30 December 2026, w-9c5a. Proof for review. We combine the [connected expansion](localized.md), [flux identity](flux.md) and [uniform flux coefficients](jets.md). The result below concerns finite-$\beta$ densities of the normalized centered 81-shift hierarchy on the homogeneous periodic four-dimensional SU(2) Wilson lattice. The observable of the effective action is a constant Abelian flux comparison with exact tree subtraction.

## 1. Result

Put $B=\beta$, $m=2^K$, $k=1+K$, $K\ge1$, $\lambda_j=\kappa_j/B\in[c_0,C_0]$ for fixed positive endpoints. Here the $\lambda_j$ are the **actual** ratios, and the auxiliary one-loop coefficient $b_K^{(1)}(\boldsymbol\lambda)$ is evaluated with those ratios as parameters. Denote by $L$ the shortest terminal period, $N$ the terminal volume, and use the quantized terminal Abelian flux $V(F)$ of Section 1 of the flux identity. In particular $F L_1 L_2\in2\pi\mathbb Z$ on the terminal 12-plane. Use the true density $I_K$ at that terminal pin.

**Theorem.** There exist $C,p<\infty$ depending only on the endpoints such that, for
\[
                 B\ge C m^4 k^p,\qquad L\ge C k^p,\qquad
                              |F|\le (C k^p)^{-1},
 \tag{1}
\]
\[
 \begin{split}
    -\frac1N\log\frac{I_K(V(F))}{I_K(V(0))}
         &=B m^4(1-\cos(F/m^2))
                      +\tfrac12 b_K^{(1)}(\boldsymbol\lambda) F^2+\mathcal R,\\
          |\mathcal R|&\le C\left(F^4+e^{-c L}+k^p m^4/B\right).
 \end{split}
 \tag{2}
\]
A common exponent can be increased in these bounds. In using them, the exponents for the temperature, small-field domain and error may be separated as in Section 5.

For nonzero $F$ define
\[
      Y_{B,K}(F)=B+\frac{2}{F^2}\left[
       -\frac1N\log\frac{I_K(V(F))}{I_K(V(0))}
                                  -B m^4(1-\cos(F/m^2))\right].
 \tag{3}
\]
Use the same original lattice and ratios for two successive depths $K,K+1$ with compatible terminal flux at both depths. Let $L$ refer to the shorter final period, $k=2+K$ and $\delta_\lambda=\max_{i<K}|\lambda_{i+1}-\lambda_i|$. Under (1) at both depths,
\[
 \left|Y_{B,K+1}(F)-Y_{B,K}(F)+\frac{11}{3\pi^2}\log2\right|
       \le C\left[k4^{-K}+\delta_\lambda+F^2
                +\frac{e^{-c L}+k^p 16^{K+1}/B}{F^2}\right].
 \tag{4}
\]
For example at any fixed power stride $m$ comparable to $B^\alpha$ with $0<\alpha<1/4$, periods sufficiently large and $\delta_\lambda=o(1)$, the right side can be made $o(1)$ with quantized fluxes. This includes the initial part of the logarithmic plus two-loop log-log precision schedule. The coefficient here is the one-loop coefficient of a calibrated background stiffness. Error $o(1)$ does not resolve an order-$1/B$ term.

## 2. Why the saddle shift needs a separate estimate

For $V(F)$ choose as reference $R_j$ the stationary Abelian history, so that the classical minimizer is at $r=0$ in the interpolated residual coordinates of [the action estimate](residual.md). These coordinates use $z_K=0$ and
\[
         U^j=\exp(z_j)R_j,\qquad z_j=\mathcal I_j z_{j+1}+r_j ,
 \tag{5}
\]
with $r_j=0$ on the even-rooted block trees, and the transported half interpolation $\mathcal I_j$ of that estimate. Let $\mathcal E=S+\sum_j\lambda_j\sum_e D_e$ be the classical energy, $H(r)=\mathcal E''(r)$, $\mathfrak p$ the sum of the normalization losses and negative free Haar log Jacobians, and
\[
                  S_{\rm adj}(r)=B\mathcal E(r)+\mathfrak p(r)
                                              +\tfrac12\log\det H(r).
\]
Write $D_0=147(m^4-1)/15$ for the free real dimension per terminal cell in this note. Use $P$ in bounds for a polynomial in $k$ allowed to change a finite number of times. $P$ carries no power of $m$ or $B$.

The connected expansion at its adjusted stationary point $b$ gives
\[
                -\log I_K(V(F))={\rm const}+S_{\rm adj}(b)
                                            +O(P N m^4/B).
 \tag{6}
\]
The constant is the same at $F=0$. The reference is smooth on lifted boxes and has the path and norm properties used for that expansion. The proof for a fixed pin does not require comparing the arbitrary site frames of the flux family for different pins. All uniform assumptions on the multipliers and periods are those of (1).

A mere rank bound of order $P D_0$ on the local gradient of $\log\det H$ would give a possible optimization error of order $P D_0^2/B$ per cell. We prove instead
\[
            \left\|(\nabla S_{\rm adj}(0))_x\right\|_2
                                \le P(1+m^2 |F|)
 \tag{7}
\]
for every cell $x$. The norm is the full Euclidean norm on its free variables. Since $S_{\rm adj}''\ge B/P$ throughout the small convex ball containing $b,0$ by Section 2 of the connected expansion, (7) implies
\[
       0\le S_{\rm adj}(0)-S_{\rm adj}(b)
          \le (P/B)\|\nabla S_{\rm adj}(0)\|_2^2
          \le P N m^4/B .
 \tag{8}
\]
The proof below pays one factor $m$ from a Hessian variation and one from a covariance variation. It removes the trace at flat local data by color symmetry with the tested slot held fixed.

## 3. Scale-resolved operator estimates

All estimates in this section may be restricted to a lifted box of terminal side polynomial in $k$, with fixed support margins. The number of entries at spacing $h_j=2^j/m$ is at most $P h_j^{-4}$. Principal compressions of the matrices below are allowed. Pass to a common radial frame on the box. Then $|R_j-1|\le P h_j |F|$. Identify the free triples with the corresponding flat triples in this frame. The frame changes on free coordinates are orthogonal.

For $i\ge j$, let $L_{ji}$ be the map from the free variables of level $i$ to the full $z_j$ rows in (5), and $L_{ji}^0$ its flat counterpart. Put $d=2^{i-j}$. Then
\[
   \|L_{ji}\|_{2\to2}\le d,\qquad
   \max_e\|(L_{ji})_e\|_2\le C/d,\qquad
   \max_e\|(L_{ji}-L_{ji}^0)_e\|_2\le P h_j |F| .
 \tag{9}
\]
For the first two inequalities use the second-norm bound 2 per interpolation and scalar row sum $1/2$ with orthogonal transports. For the last use the product expansion along each interpolation path. Its rotation differs from the identity by at most $P |F|\sum_{l=j}^{i-1} h_l\le P h_i |F|$. The total coefficient $1/d$ converts $h_i$ to $h_j$. All path lengths at their own grid units are bounded. This also covers restrictions by a fixed stencil. For the whole row map $L_j$ from all free coordinates, summing over the at most $k$ scales introduces polynomial factors only. In particular
\[
   \|L_j v\|_2\le P m\|v\|_2,\qquad
   \|L_j-L_j^0\|_{\rm HS}\le P h_j^{-1}|F|\le P m |F| .
 \tag{10}
\]
The first inequality is purposely a crude second-norm bound. Coarser variations may be large in that norm.

We will repeatedly use a contraction estimate. Index an elementary term $\alpha$ by a bounded set of links at adjacent levels $j,j+1$ (or just the bare level). Each such link occurs in a bounded number of terms at these levels. If a matrix $A$ on the log links comes by summing local matrices of operator norm at most $|w_\alpha|$, then
\[
                               \|L^* A L\|_{\rm HS}
                                           \le P\|w\|_2 .
 \tag{11}
\]
Here $L$ assembles (5) on the needed grids. Split into pairs of source levels $i,l$ and pairs of terminal row levels $j,j'$ with $|j-j'|\le1$. Their refinement factors are $d=2^{i-j}$ and $d'=2^{l-j'}$. If $d\le d'$, use the operator norm $d$ on the left map, and
$\|A_{j j'}L_{j'l}\|_{\rm HS}\le C\|w\|_2/d'$
on the right by the row estimate in (9) and bounded incidence. For $d>d'$ take the adjoint first. Summing over the levels proves (11). Using two growing operator norms in place of this split would miss the bound.

For $v$ supported in a cell with $\|v\|_2=1$, let $T[v]$ be the matrix $\mathcal E^{(3)}(0)[v,\cdot,\cdot]$ at the actual reference. It is supported within a fixed cell distance. The elementary third derivatives in the log links are uniformly bounded at these fields. Taking $w_\alpha$ a constant times the sum of $|(L v)_e|$ on their incident rows gives, by (10)–(11),
\[
                              \|T[v]\|_{\rm HS}\le P m .
 \tag{12}
\]

For the Hessian on a polynomial comparison box we claim
\[
                \|H(0)-H_{\rm flat}\|_{\rm HS}\le P m |F| .
 \tag{13}
\]
Use the squared-defect representation $\mathcal E=\tfrac12\|\mathcal F\|^2$, taking the bare face differences and $\sqrt{\lambda_j |M|}(Y-\widehat M)$ in quaternion coordinates for the transitions. Only the terms incident to the comparison variables need be included. The first derivative $J=\mathcal F'(0)$ has operator norm at most $P$ by (11) of the action estimate, including at flat data. In each scalar row, the change from its flat value is bounded by $P h_j |F|$ by (9) and the smooth change of the local derivative coefficients with the nearby reference links. Thus $\|J-J_{\rm flat}\|_{\rm HS}\le P m |F|$ by the row count. This proves (13) for $J^*J$. The remaining Hessian terms are $\sum_\alpha \mathcal F_\alpha\mathcal F_\alpha''$. They obey (11) with weights $C|\mathcal F_\alpha|$. The second norm of these weights is at most $P |F|$ because the transition discrepancies vanish and the bare face errors are at most $h_0^2|F|$. The corresponding flat terms vanish. This proves (13).

For later use (13) implies, on the same principal box,
\[
              \|H(0)^{-1}-H_{\rm flat}^{-1}\|_{\rm HS}
                                                     \le P m |F| .
 \tag{14}
\]
The inverses in this formula are taken **after** compression, by the inverse identity and the common polynomial spectral bounds from the action estimate. In the central fixed stencil the block of the true inverse differs from the corresponding restricted inverse by at most $P D_0^{-4}$ in operator norm when the comparison box is sufficiently large polynomial. Indeed approximate both inverses by the same truncated contraction series in the Hessian, of degree polynomial in $k$ since $\log D_0=O(k)$. On the central stencil they agree through that degree by finite propagation. Choose the box before the final smallness and period bounds. In particular the comparison handles global flux holonomies without assuming that the inverse is local.

## 4. Color cancellation and the actual integral

Differentiate $S_{\rm adj}$ at zero. The classical gradient vanishes. For $\mathfrak p$ the Haar part has zero first derivative. The length of an aligned mean has zero first derivative, and the derivatives of the log normalizer as a function of the length are uniformly bounded near length one. This follows by the spherical cap moment bounds for $\log g$ with $g(t)=e^t/(2 I_1(t)/t)$. Hence each log-link derivative of the normalization loss is at most $P h_j |F|$ by comparison with flat links. Pair with $w=L v$. The count and (10) give
\[
            \sum_{j,e} h_j |w_{j,e}|
                 \le \left(\sum_{j,e}h_j^2\right)^{1/2}
                       \left(\sum_{j,e}|w_{j,e}|^2\right)^{1/2}
                 \le P m^2
 \tag{15}
\]
on the affected patch. This proves the required bound for $\mathfrak p$.

The other derivative is half the trace of $T[v]$ against the covariance. Restrict to the polynomial comparison box as in (14), at cost at most $P$ by (12), the dimension $O(P D_0)$ and the inverse approximation error. Replace the restricted covariance by the flat restricted covariance at cost $P m^2 |F|$ by (12)–(14). Now leave the test vectors $w=L v$ at their **actual values in the log-link slots**. In each elementary third derivative compare the local coefficient and the remaining two log rows to the exactly flat coefficient and rows. Each coefficient changes by at most $P h_j|F|$ and the row differences have the same bound by (9). The rows themselves are bounded by $P$. The trace against the flat covariance is a bounded sum of contractions of two such rows, at cost at most the polynomial covariance operator norm times their lengths. Thus by (15) the replacement costs at most $P m^2 |F|$, without a trace-dimension factor.

The resulting flat expression is zero for **every** choice of the testing vectors $w$. For each elementary scalar energy term at flat data the third derivative is invariant under simultaneous color conjugation in its algebra slots. The two flat row maps and the compressed covariance commute with this rotation, as whole color triples are retained. Contraction leaves a rotation-invariant linear functional on a sum of color triples, necessarily zero. In this argument the elementary energy means a full squared quaternion norm or the scalar $D$, with all components summed. This cancellation avoids estimating the first-slot difference $(L-L^0)v$ in the first norm. We have proved (7), and therefore (8).

Apply (6)–(8) at the two terminal fields. At $r=0$ the Haar log losses vanish and
\[
        \log g(\kappa_j)-\log g(\kappa_j\rho)
                       =-\tfrac32\log\rho+O(1/B)
\]
uniformly for the mean lengths here by Laplace expansion of the polar integral, or the usual $I_1$ expansion with bounded first remainder for arguments bounded below by a constant times $B$. The sum of the errors per terminal cell is $O(m^4/B)$. The Hessian determinant at zero factors exactly into the tree Schur determinants in Section 2 of the flux calculation with the **actual** ratios. To see that the coordinate choices agree, at the stationary field the Hessians transform by congruence. Between the prescribed tree coordinates and the fixed-background tree slice the differential changes each free link by a linear function of coarser variables plus the original free increment, since the tree targets depend only on coarser variables. All tree gauge corrections at the same level depend only on those targets. The map is triangular with identity diagonal on the free triples. Thus the determinants agree.

This proves, for the nonclassical part of the left side of (2), the expression
\[
       \sum_{j=0}^{K-1}16^{K-1-j}
                     \big(E_j(4^{j-K}F)-E_j(0)\big)
                                  +O(P m^4/B+e^{-cL}).
\]
We have used the infinite-volume $E_j$ here. The periodization error on each output grid is at most $C\exp(-c\,2^{K-j-1}L)$ by Section 6 of the uniform coefficient proof, including the genuine magnetic identifications. The weighted sum is at most $C' e^{-c'L}$. By (4) of that proof the quartic remainders sum to at most
$C F^4\sum_{d\ge0}16^d4^{-4(d+1)}$.
The quadratic terms are precisely $\tfrac12 b_K^{(1)}F^2$ by (8) of the flux calculation. This proves (2) and then (4) by the uniform step bound.

## 5. An explicit range and checks

The various polynomial exponents in (1)–(2) are fixed before choosing a sequence. For example suppose $2^K$ is comparable to $B^\alpha$ with $0<\alpha<1/4$ and choose $0<\zeta\le(1-4\alpha)/4$. Take terminal periods at $K+1$ all at least $B^{\zeta+1}$, and choose the nearest allowed nonzero flux to $B^{-\zeta}$ there. The quantization step is $O(B^{-2\zeta-2})$ and that flux is also allowed at $K$. Alternatively a finer quantization is available on the macroscopic tori of the physical problem. The right side of (4) is
\[
              O\left(k\,4^{-K}+\delta_\lambda+
                             k^p B^{-(1-4\alpha)/2}\right)
\]
when $\zeta=(1-4\alpha)/4$. In particular $\delta_\lambda=O(1/B)$ suffices. The same comparison gives $Y_{B,K}=B-c\log m+O(1)$ with $c=11/(3\pi^2)$. The definition (3) subtracts the exact classical term because the uncorrected stiffness has an extra error of order $B F^2/m^4$. That term need not be small in this range.

`finite_flux_checks.py` tests the row and operator estimates on explicit multilinear maps and the two-sided scale split of (11). It gives a color contraction attaining order $m^2$ and shows the extra power from a scalar contraction. It checks the polar approximation and uses high precision to exhibit the finite-flux tree bias. At $B=m^8$, $F=1/m$ the bias approaches $-m^2/12$ to leading order. All examples test ingredients separately.

There are three different issues with continuation. The **error of this proof** at fixed nonzero flux still contains $P m^4/B$. At the next order the precision drift itself can contribute at order $1/B$. And typical fine configurations in a physical cell have extensive raw cost by [the history obstruction](fibre.md). The result neither identifies the two-loop coefficient nor justifies applying the uniform Gaussian gap when the terminal-to-bare precision ratio vanishes.
