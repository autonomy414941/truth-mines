# Smooth elliptic comparison for the invariant equation

## 1. Preparing the sequence

Start with (1) in [the theorem](README.md). Choose a smooth invariant future unit timelike field $U_0$ in the indicated span with $g_0(U_0,T)<0$. Locally freeze a timelike combination and adjust its $T$ coefficient as in [Gauge §1](../BoundarySpin/Gauge.md). Patch by a partition of unity, average in the torus algebra and normalize. The inequalities are convex before normalization. Thus $U_0$ is a smooth invariant combination even where orbit type changes. As before, $D_0$ denotes the derivative along $U_0$, which costs order zero on invariant tensors.

Run [Gauge](../BoundarySpin/Gauge.md), [Collar](../BoundarySpin/Collar.md) and [Average](../BoundarySpin/Average.md), with their equations (5)–(18). These steps require only the stated properties of $U_0$. In the compact-action version of the linear kernel argument, use a spatial metric invariant under the entire torus. A distance-minimizing segment starting orthogonally from the invariant boundary is orthogonal to every torus generator throughout by conservation, so the tangent ball face in [the continuation argument](../LocalCharges/Extensions.md#2-a-compact-spatial-action-instead-of-a-product-sweep) is timelike at contact by (1). Local analyticity still follows by freezing the full timelike combination. The assumption of nonextension implies $E>0$ in (11) of Collar since otherwise the compact gauge realizes the action.

Suppress the sequence index and continue using $a,r,L,E$ for the full gauge and $b,h$ for the compact gauge. For clarity set
$$
                 m=g_0+a=P g_1,\qquad g_1=m+r .
$$
They are defined on the trimmed domain $D_*$. In a fixed collar reaching the boundary, $a\to0$ smoothly and $\|r\|_{H^1}=O(L)=o(E)$. The compact gauge changes $m,r$ only there. By (18) and [Flux §1](../BoundarySpin/Flux.md), for fixed smooth invariant test tensors on $D_*$,
$$
     \operatorname{Ric}(b)=\tfrac14 Dq:Dq+o(E^2),\qquad
     \operatorname{Ein}(b)=\tfrac14 Dq:Dq+o(E^2) .                \tag{5}
$$
The expression on the right has components $(D_a q):(D_b q)/4$, where $q$ is the spatial part of $h$ in the frame given by $U_0$. For Einstein use the algebraic $b$-dependent test version of the Ricci formula and the trace estimate in (18). The same formulas hold for $m$ on compactly supported interior tests. Indeed apply the proof of Flux §1 to $m,r$ instead, with the derivative bounds (14), (18) there and $\|h-r\|_{H^1}=o(E)$. No boundary integration is needed. After averaging the right side, (5) suffices also for arbitrary fixed test tensors by invariance.

The positive tensors $P(Dq:Dq)/(4E^2)$ have bounded mass in fixed norms and mass bounded below by a positive constant by (13), (16) and (18) of boundary spin. Their mass in the collar is $o(1)$. Take a weak measure limit on $\overline D_*$. It gives a nonzero $S$, positive, invariant, stationary and supported away from the boundary. It annihilates $T$ by stationarity and $L/E\to0$, and has zero trace by (18). Extending by zero to $D$ gives (2) because $b$ is vacuum outside the compact gauge's possible failure of symmetry. Formula (4) follows by the same momentum pairing as [Flux §2](../BoundarySpin/Flux.md), now without replacing $X$ by the timelike combination.

In fact $E\to0$. Test (5) for $m$ against a fixed nonnegative cutoff times $U_0\otimes U_0$ equal to this product off the collar. The right side bounds $E^2$ from below up to a positive factor and $o(E^2)$ by equipartition. For the left side a linear term can be integrated by parts twice to cost $o(1)$. Nonlinear terms cost $C\|Da\|_{2,\mathrm{loc}}^2+o(1)$ by one integration by parts over a slightly larger compact set. The unweighted test at the end of [Average §1](../BoundarySpin/Average.md#1-a-weighted-mean-estimate) with arbitrary $E$ gives
$$
           \|Da\|_{2,\mathrm{loc}}^2\le o(1)(1+E^2).
$$
Indeed with fixed cutoff the derivative norm of $a+r$ costs $M+E$ in that argument and every product of two such derivatives has the small coefficient. Combining proves the claim, and in particular $\|Da\|_{2}\to0$ using the collar bounds.

## 2. Fixed elliptic projection

Use the invariant **full** mean $m$ to keep the gauge equation linear. There is an equivariant second-order quasilinear elliptic system $\mathcal H(a)$ with smooth coefficients on the full vector bundle of symmetric tensors, with the following properties.

* $\mathcal H(0)=0$ and $\mathcal H'(0)$ is a Dirichlet isomorphism.
* When $a$ is invariant and in gauge, $\mathcal H(a)$ consists of a fixed algebraic selection of components of $\operatorname{Ric}(m),\operatorname{Ein}(m)$ plus a fixed smoothing finite-rank linear map $J a$.
* The nonlinear terms in $\mathcal H$ are the same selected components of the nonlinear curvature remainders (10) of Collar.

Here is one construction. Use independent variables $z=\operatorname{tr}_S q$, $v$, $u$, and $q^\circ$ trace free. Select the first three equations of (9) of Collar and the trace-free part of the fourth. In their linear terms only, replace $d,s$ by the finite-rank right sides of the gauge, $D_i v_i$ by $D_0 z/2-s$, and $D_0$ acting on invariant tensors by the zeroth-order formulas from their vanishing Lie derivatives. Keep the exact lower terms. This defines a linear extension to all sections using the resulting invariant coefficients. Add the original selected nonlinear curvature remainders without change. The diagonal principal part is $-\Delta_S$ on every variable, with a lower triangular off-diagonal second-order block from $u,z$ into $q^\circ$. All finite-rank maps have smooth kernels. Rescale the last component in the bundle inner product by a small fixed weight, making the off-diagonal principal term small relative to the positive diagonal gradient energy. Thus the linear operator $A$ so far satisfies
$$
            \langle A v,v\rangle\ \ge\
             c\|v\|_{H^1}^2-C\|v\|_2^2,\qquad v|_{\partial D_*}=0,
$$
by direct integration by parts. All choices are invariant. Add a smooth finite-rank orthogonal projection $J$ times a positive constant to make it coercive on $H^1_0$. For example project onto all eigenvalues below a sufficiently large cutoff of a positive invariant Dirichlet connection Laplacian plus identity, so the remaining $L^2$ norm squared is at most $c/(2(C+1))$ times the squared $H^1$ norm. Include the constant in $J$. This defines $\mathcal H$ and gives all three properties. The resulting isomorphism works from $H^1_0$ to $H^{-1}$ and from zero-Dirichlet $C^{2,\beta}$ to $C^{0,\beta}$ by elliptic regularity. The adjoint also has the smooth Dirichlet estimates.

## 3. The two bounds

Define $a_*$ by
$$
                \mathcal H(a_*)=J a,\qquad
                      a_*|_{\partial D_*}=a|_{\partial D_*}.     \tag{6}
$$
The data tend to zero smoothly by the collar bounds and finite rank. The elliptic implicit function theorem gives a small solution tending to zero smoothly up to the boundary, invariant by uniqueness. For smooth convergence first use $C^{2,\beta}$ and then differentiate, or apply the same inverse theorem at each fixed higher order. Set
$$
               m_*=g_0+a_*,\qquad w=a-a_* .
$$
The comparison $m_*$ need not solve Einstein's equations or the gauge. We claim
$$
             \|w\|_{H^1}=o(E),\qquad
             \left|\int w\cdot\varphi\right|
                       \le C E^2\|\varphi\|_{C^k}                \tag{7}
$$
for some fixed finite $k$ and all smooth tests on the closure.

To verify the claim write
$$
                   \mathcal H(a)-\mathcal H(a_*)=P(\operatorname{div} U+V).
                                                                    \tag{8}
$$
The left side is the selected curvature of $m$ by construction. Since $g_1=m+r$ is vacuum and the variation linear in $r$ has mean zero, this equals the negative averaged curvature remainder beyond the first variation in $r$ at $m$. Using fixed reference derivatives, one can arrange
$$
 \begin{aligned}
  |U|&\le C |r| R,\qquad |V|\le C R^2,\\
                         R&=|Dr|+|r|(1+|Da|),\qquad \|R\|_2\le C E .
 \end{aligned}
$$
Indeed put curvature in divergence form plus products of first derivatives with smooth algebraic coefficients, including in the Einstein trace term. Subtracting the constant and linear terms yields exactly these bounds by Taylor's formula and (14). Equivariance can be used throughout, with fixed smooth connections. Thus $\|U\|_2=o(E)$ and $\|U\|_1+\|V\|_1\le C E^2$.

Let $A_*=\mathcal H'(a_*)$. In the expansion of the left side of (8) as $A_* w$ plus a remainder, that remainder also has the form $\operatorname{div} U_*+V_*$ with
$$
        |U_*|\le C|w|(|Dw|+|w|),\qquad
        |V_*|\le C(|Dw|+|w|)^2 ,
$$
by smooth bounds on the comparison. The inverse for $A_*$ and its adjoint remains uniformly bounded by smooth convergence. The systems are triangular at top order at zero and a small strongly elliptic perturbation after the fixed rescaling above. For smooth coefficients this also gives the fixed Dirichlet estimates used below.

Coercivity of $A_*$ in this fixed pairing persists. Test the equation for $A_*w$ directly by $w$, which is invariant with zero boundary data. We obtain
$$
  c\|w\|_{H^1}^2
  \le \big(o(E)+o(1)\|w\|_{H^1}\big)\|w\|_{H^1}
                +o(1)\big(E^2+\|w\|_{H^1}^2\big)
$$
since $\|w\|_\infty=o(1)$. This proves the first bound. For the second use $A_*^*p=\varphi$ with zero boundary data. Fixed smooth coefficient estimates give $\|p\|_{C^1}\le C\|\varphi\|_{C^k}$, for example with $k=2$. All remainders then cost at most $C(E^2+\|w\|_{H^1}^2)\|p\|_{C^1}$, proving (7). Both integrations with the Dirichlet adjoint have zero boundary term, as $p$ and $w$ vanish on the boundary.

## 4. Conservation

For a fixed compactly supported stationary vector field $Z$ define the weak Bianchi pairing with metric $m_*$
$$
   \mathcal B_{m_*}(S,Z)
        =\int \langle S,\mathcal L_Z m_*\rangle_{m_*}\,dV_{m_*}
$$
per unit time. It vanishes for $\operatorname{Ein}(m_*)$. The difference
$$
 \operatorname{Ein}(m)-\operatorname{Ein}(m_*)-
                              \operatorname{Ein}'_{m_*}w
$$
contributes $o(E^2)$ to this pairing by the same divergence expansion and (7). Its flux costs $C\|w\|_2\|w\|_{H^1}$ in $L^1$ and its lower part costs $C\|w\|_{H^1}^2$.

Differentiate the exact identity
$\mathcal B_{m_*+s w}(\operatorname{Ein}(m_*+s w),Z)=0$
at zero. The contribution from $\operatorname{Ein}'_{m_*}w$ is therefore the negative of terms linear in $w,Dw$ with smooth coefficients containing $\operatorname{Ein}(m_*)$. These coefficients tend smoothly to zero since $m_*\to g_0$ smoothly and the reference is vacuum. Integrate by parts in $Dw$ and use the **second** estimate of (7). This gives
$$
                     \mathcal B_{m_*}(\operatorname{Ein}(m),Z)
                                           =o(E^2).
$$
Finally replace $m_*$ in the test by $g_0$. The error divided by $E^2$ tends to zero, since the tests converge smoothly and the normalized tensors on compact interior tests in (5) are bounded as distributions. Equivalently use (5) directly with these smoothly varying tests, for which the bounds are uniform. Passing to the limit proves $\mathcal B_{g_0}(S,Z)=0$. Arbitrary compactly supported spacetime tests reduce to stationary ones by integrating their components in $t$. This proves conservation throughout, since $S$ is supported off the boundary collar.

No estimate on a derivative of $\operatorname{Ein}(m)$ or on the product $|Dm|\cdot|\operatorname{Ric}(m)|$ was used.
