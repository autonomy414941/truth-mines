# Varying the transverse speed

The strict second inequality of [Weight (1)](Weight.md) depends on the foliation used for the estimate. At a compact stationary face the following condition suffices in its place. Use the same first inequality, with $g=dr^2+h_r$ in Gaussian gauge and $T$ spacelike. Suppose some smooth stationary $w>0$ on the face satisfies
$$
        w\, q''_0(\xi) +2(D^2_{h_0}w)(V,V)>0,
 \qquad V=h_0^{-1}\xi,\qquad 0\ne\xi\in\operatorname{Ann}(T),
              \quad q_0(\xi)=q'_0(\xi)=0. \tag{1}
$$
Then the extension and comparison conclusions of [System §§2–3](System.md) still hold. Hessians in (1) are intrinsic to the given timelike face.

Extend $w$ constantly in $r$ and use the metric $\tilde g=w^{-2}g$ to define Gaussian coordinates $(s,z)$ from the same face, with positive normal $w\partial_r$. Stationarity is preserved. At $s=0$ in the old coordinates the second derivative of a normal geodesic has radial component zero and tangential component $-w\operatorname{grad}_{h_0}w$, by the conformal connection formula. Thus
$$
     r=sw+O(s^3),\qquad x=z-\tfrac12s^2 w\operatorname{grad}_{h_0} w+O(s^3)
$$
in tangential coordinates $x$. The induced metric is
$$
 \tilde h_s=w^{-2}\left(h_0+sw h'_0+
   \tfrac12 s^2(w^2h''_0-2wD^2_{h_0} w)
            +s^2|dw|_{h_0}^2 h_0\right)+O(s^3).
$$
Indeed the two first-order $dr$ factors on the slice cancel the $-dw\otimes dw$ in $-\mathcal L_{w\operatorname{grad}w}h_0/2$. Inverting gives
$$
 \tilde q_0=w^2 q_0,\qquad \tilde q_0'=w^3 q_0',\qquad
 \tilde q_0''(\xi)=w^4 q_0''(\xi)+2w^3(D^2_{h_0} w)(V,V)
                        \quad(q_0(\xi)=0).
$$
Consequently the hypotheses of Weight hold for $\tilde g$. The estimate applies to the original scalar wave operator too since the principal parts agree up to a smooth positive factor. The metric used in the vacuum equations is still $g$. Express the original system in the new variables. Its transport field $\partial_r$ satisfies $\partial_r s>c>0$ on a small collar. Integration of $(\partial_r s^{1-2\tau})|u|^2$ by parts absorbs the bounded divergence term and gives (6) of Weight with $s^{-\tau}$ and $\partial_r$. The flat product estimate applies in $(s,z)$. No conformal invariance of the Einstein equations is used.

## A compact criterion when the second derivative is nonnegative

Suppose $q''_0\ge0$ on the unit directions with $q_0=q_0'=0$, and let $E$ be the closed subset there with $q''_0=0$, in the stationary quotient. Condition (1) holds if and only if there is **no** probability measure $\mu$ on $E$ such that
$$
        \int_E (D_{h_0}^2 f)(V,V)\,d\mu=0
$$
for every smooth stationary $f$ on the face. For $E=\varnothing$ take $w=1$. Otherwise if the measure exists, integrate (1) to get a contradiction. Conversely the image of the linear map $f\mapsto D^2_{h_0} f(V,V)|_E$ in $C(E)$ must meet the open cone of strictly positive functions, by separating a linear subspace from this open convex cone and applying the Riesz representation theorem. Indeed any separating functional is nonzero, nonnegative and annihilates the subspace, so could be normalized to give the prohibited measure. For $f$ in the preimage of this cone take $w=1+\epsilon f$. The Hessian is strictly positive on a neighborhood of $E$ in the tested directions, and $q_0''$ has a positive lower bound on the rest. A small fixed $\epsilon>0$ gives (1).

A closed projected orbit of an affinely parametrized null geodesic of the face supported entirely on these zero directions, with periodic projected velocity and constant auxiliary speed, provides such a measure by integrating the second derivative along the orbit. The criterion concerns this choice of foliation. In particular [Boost](Boost.md) gives actual uniqueness in examples with just such closed rays.
