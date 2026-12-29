# Smooth continuation of the second rotation at an extremal ring

Let the reference be **any** balanced extremal Pomeransky–Sen'kov black ring. Use its future horizon with the exterior side and normalize the affine Killing generator to have coefficient one in stationary time. The projected stationary field on the cut is denoted by $S$. It does not vanish. Even when $S$ is periodic, the leading angular form on its annihilator has a negative direction. In particular the strict and critical inequalities in [Degenerate collar](../DegenerateCollar/README.md) and [Critical](../Critical/README.md) both fail.

## Smooth theorem

Use the stationary cut, vacuum and horizon assumptions and the constant first trace Gaussian null coordinates of [Critical](../Critical/README.md), with no sign or periodicity requirement. Thus
$$
 g=2du\,dr+r^2 Fdu^2+2r h_i\,du\,dx^i+\gamma_{ij}dx^i dx^j,\qquad
 T=\partial_u+S,\qquad \partial_u g=O(r^\infty)
$$
on the exterior side $r>0$. Identify the cut with the reference cut, taking the same $S$. Require that the triples $(\gamma,h,F)$ have the same coefficients of orders zero and one in $r$ as the reference and sufficiently close coefficients of order two in $C^4$ on the cut. All higher derivatives can be arbitrary subject to smoothness and the vacuum and stationarity assumptions. Use the reference normalization of $\Gamma,c,K$ as in Critical. By [Intrinsic jets](../IntrinsicJets/README.md), the full jets are invariant under the two-torus generated jointly by $S,K$.

**Theorem.** If $\partial_u$ is already Killing on a collar, the entire two-torus acts by isometries on a smaller collar, commuting with $T$. There is no analyticity or small-divisor condition on the remaining rotation. In particular even for periodic $S$ the intrinsic rotation $K$ extends smoothly. If two such metrics with Killing $\partial_u$ have identical full jets in these coordinates, they coincide on a smaller collar.

The two-jet assumption on the triples concerns the metric **after** factoring the displayed powers of $r$. It is local data, not a bound on the metric on an exterior neighborhood. The theorem also applies to identical full jets of the ring itself. It concerns genuine unknown smooth metrics and has no hypothesis that the isometry group away from the horizon has the reference dimension. When $S$ is dense and $\partial_u$ is Killing, existence of the two rotations is immediate by closure. The comparison assertion still has content there.

## A criterion for also obtaining the affine symmetry

Drop the assumption that $\partial_u$ is Killing. Use the smooth change $(\rho=r/\Gamma,\omega)\mapsto(w=e^{-\sigma},\omega')$ constructed from the **reference alone** in [Coordinates](Coordinates.md), taking the identity at the cut. At $u=0$ let $b$ be the angular metric $\gamma$ minus its two-torus mean. Transfer $y=e^{-s/2}b$, $s=-\log\rho$, to the new cylinder with the cut bundle identification there. Let $j$ run through torus characters. Write $im_j,in_j$ for the infinitesimal actions of $S$ and $B$ on $j$, where $B=\pm\partial_\phi$ is fixed by the regular extension in Coordinates. Write $\chi_j=e^\sigma m_j/c$.

There are constants $0<d_0<1<D_0$ such that only the following characters need be tested on the cut at $\sigma$:
$$
     \mathcal B(\sigma)=
     \{ j:\ \chi_j n_j<0,\quad
         d_0 e^{-2\sigma}|n_j|\le |\chi_j|\le D_0|n_j|\}.           \tag{1}
$$
Put $b_{\rm test}(\sigma)=\sum_{j\in\mathcal B(\sigma)} y_j(\sigma)$. Norms are on the cut with its fixed positive metric. Neither radial derivatives of this sharp projection nor differentiability of the moving subset are required.

**Theorem.** The affine field $\partial_u$ and both rotations are Killing on a smaller collar if either of the following holds.

1. $b_{\rm test}=0$ for all sufficiently large $\sigma$.
2. For constants $C,c_0,\delta>0$ and $0\le\beta<3/2$, for sufficiently large $\sigma$ and every $k\ge1$,
$$
 \|b_{\rm test}\|\le C\exp[-\exp(c_0 e^{\delta\sigma})],\qquad
 \|\mathcal L_B^k b_{\rm test}\|\le C^{k+1} k!\log(e+k)^{\beta k}.
$$
These estimates are needed only on (1). There is also a criterion requiring **just angular decay** on (1). Suppose the line of $S$ is periodic or satisfies $|m_j|\ge c_1(1+|n_j|)^{-p}$ whenever $m_j\ne0$, for some finite $p\ge0$ and $c_1>0$. It suffices that for some sufficiently large finite $A$,
$$
            \sup_{\sigma\gg1}\sum_{j\in\mathcal B(\sigma)}
                     e^{2A|n_j|}\|y_j(\sigma)\|^2<\infty .           \tag{2}
$$
No bounds of these kinds are required on the rest of $b$, on $h,F$ or on a curvature variation. The geometric hypotheses alone are not known here to give (1) empty of defect or to imply either quantitative bound. A physical ring has $b=0$.

## Argument

* [Coordinates](Coordinates.md) uses the actual separated inverse metric at zero stationary energy, including horizon-regular angles. On the covectors also annihilating $S$, the first derivative of the radial potential at the degenerate horizon vanishes. The **second** derivative is strictly positive. This is a different regime from positive leading form and from a favorable first correction to a nonnegative form.
* [Operator](Operator.md) implements the change for the metric equations. The first-order remainder is small because of the exact limiting tensor operator. The second derivatives with coefficients of order $w^2$ cannot all be put in the error. We keep a symmetric principal part and track the rotation derivatives as Lie derivatives, including at the axes.
* [Estimate](Estimate.md) proves the comparison and the assertion with $b_{\rm test}=0$. It uses the sign of the second-order term with a small multiplier proportional to $w^2$. For the stationary problem it leaves an explicit loss only on (1).
* [Rates](Rates.md) proves the two quantitative criteria. [Checks](Checks.md) describes the comparisons with prior work and the scope of the algebraic verification.

These are local paper results. The extra rotation in the first theorem assumes a genuine first symmetry. The second theorem has a spectral hypothesis. Neither the general degenerate horizon problem nor global smooth rigidity is proved here.
