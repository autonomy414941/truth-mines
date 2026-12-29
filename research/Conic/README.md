# Smooth comparison at a degenerate vacuum horizon with a timelike symmetry span

## Theorem

Use the affine Gaussian null coordinates
$$
  g=2du\,dr+r^2F\,du^2+2r h_a\,du\,dx^a+\gamma_{ab}\,dx^a dx^b
$$
on a collar of a closed connected spacelike section $M$ of a smooth degenerate Killing horizon. The fields are independent of $u$ and the generator is $U=\partial_u$. Use the same coordinates and normalization for a second metric $g_0$. Assume both are smooth and Ricci flat and have the same transverse Taylor coefficients at zero to all orders. Suppose both are invariant under the same section vector field $S$, extended independently of $u,r$. Write starred quantities for the limiting coefficients and assume
$$
 K^\flat=d\Gamma+\Gamma h_*,\quad K\Gamma=0,\quad
 \mathcal L_K\gamma_*=0,\quad
 \Gamma F_*-|K|^2/\Gamma=-c,\qquad \Gamma>0,\quad c>0 ,
$$
where $S$ preserves $\Gamma$ and hence commutes with $K$. As in [Preparation](../DegenerateCollar/Preparation.md) these data hold for non-gradient vacuum horizon data with the intrinsic choice of scale. Impose
$$
        \xi(K)^2<c\Gamma|\xi|_{\gamma_*}^2
        \qquad\text{for every }\xi\ne0\text{ with }\xi(S)=0 . \tag{1}
$$
**Then $g=g_0$ on a smaller collar on each side where both are given.** This is an infinite-order uniqueness result. No convergence of the individual Taylor series or bound on the order needed to determine a metric is assumed or deduced. The proof of comparison works in every section dimension at least two.

The argument combines two calculations.

1. [Radial](Radial.md) uses the exact equations in Gaussian null gauge. The three radial equations bound the trace, divergence correction, mixed term and $du^2$ term. This avoids estimating a third angular derivative of the metric. The remaining equation has scalar principal part. After a radial change and half-density factor its full limiting operator is
$$
 -(\partial_s+Z)^2+Z^2+2\mathcal H/c+1/4,\qquad
 s=-\log|r/\Gamma|,\quad Z=\mathcal L_K/c ,
$$
where $\mathcal H$ is the fixed symmetric angular operator of [Indicial (6)](../IntrinsicJets/Indicial.md).
2. [Estimate](Estimate.md) adds $-\lambda\mathcal L_S^2$, which vanishes on the difference. This makes the operator uniformly elliptic under (1). A slightly convex weight of asymptotically constant slope and the exact commutation of the limiting terms absorb the smooth perturbations. The proof uses neither a spectral gap nor compactness in the affine time variable.

## Smooth rotation consequence in five spacetime dimensions

Take the hypotheses of [Degenerate collar](../DegenerateCollar/README.md), including (1), on a smooth rotating zero-mean component. **The whole joint torus generated on the section by $S$ and $K$ acts isometrically on a collar, commuting with the stationary field $T$.** In particular if $K,S$ are linearly independent as fields there are two independent rotational circles on the collar, even if $S$ has closed orbits.

First obtain the actual generator $U$ by that smooth collar argument. The fields $U,T$ generate commuting flows, with $T=U+S$ in the affine coordinates. Pass to the [constant-trace cut](../IntrinsicJets/Cut.md). The cut change is $S$-invariant and made on all translates along $U$. Both actual flows preserve the new geodesic construction. Thus $U,S$ still extend as the fixed coordinate fields, and (1), which concerns just the leading data, is unchanged.

By the [transverse identities](../IntrinsicJets/README.md) the full Taylor jet in these coordinates is invariant under $K$. Compare $g$ with its pullback by any member of the closure of the $K$ flow acting on the section, keeping $r,u$ fixed. The pulled-back metric is vacuum and still invariant under $U,S$. It has exactly the same jets by the intrinsic result and commutation. Comparison proves equality on a smaller collar. The collar can be chosen uniformly, since all derivatives of the data required in the proof are bounded uniformly over this compact isometry group. Equivalently one may compare a finite set of torus elements generating a dense subgroup and use continuity on the resulting common collar. The action is effective since it is effective on the cut. Rank is at most two by the transitive torus argument of [Degenerate collar](../DegenerateCollar/README.md). A primitive lattice basis gives two circle actions in rank two. There is no requirement that $K$ itself have a period.

For example in the physical extremal Myers–Perry data with two unequal nonzero spin magnitudes, one may orient the axes to have $a,b>0$. Then $S$ is proportional to $(1,1)$, $K$ proportional to $(1/a,1/b)$, and the normalized gap in (1) is at least $4ab/(a+b)^2$, by [Examples](../DegenerateCollar/Examples.md). The conclusion uses only these horizon data for the bound and independence, with no smallness requirement on the higher coefficients. Independence and the strict estimate persist for sufficiently close data at fixed $a\ne b$. For equal spins the vectors in this test are proportional. The physical extremal doubly spinning ring data have ratio $4/3$ somewhere and violate (1), including for some periodic $S$. They show why the present elliptic proof does not cover all vacuum horizons.

At each small fixed $\rho=r/\Gamma\ne0$, the span now contains the Killing field $U-\rho K$ with the coefficient fixed at that level. Its squared norm there is $-c\Gamma\rho^2+O(|\rho|^3)$. This gives strictly stationary analytic patches in the open collar. It does not establish analytic extension to zero.

Under the exterior hypotheses and (L) of [Flight](../Flight/README.md), the entire torus extends globally using a constant small positive $\rho$ cylinder. The squared norm of its conormal is $\rho^2(c/\Gamma+O(\rho))>0$. Completeness and agreement of periods follow as in [Realization §3](../IntrinsicJets/Realization.md#3-global-consequences). In particular it suffices for this global implication to have logarithmic regularity $\mathcal C_{3/2}$ on the open exterior. The local result requires only smoothness through the horizon. Smooth unrestricted global continuation is still open here.

## Comparisons and checks

- [Zhou v2, §2, (2.6)–(2.12)](https://arxiv.org/abs/2611.11495v2) gives the radial equations and common angular operator, with his scalar $A=-c$ and operator twice $\mathcal H$. His graph condition (2.3) is equivalent to $A>0$ and forces a positive cosmological constant. His smooth comparison in §3 is hyperbolic at the end. In the Ricci-flat application here $A<0$. The angular scalar shift can meet the spectrum at arbitrarily high energies as the order grows, so that argument for finite determination does not apply. See also [Katona–Lucietti, Appendix A](https://arxiv.org/abs/2309.04238) for the Gaussian null equations.
- Compare [De Ponti–Pigola–Veronelli](https://arxiv.org/abs/2401.12367) for scalar Carleman estimates at warped cylindrical ends. Here the full limiting angular terms on section tensors, a possibly nonzero commuting radial shift and the radial constraints enter the estimate.
- [EndEstimate.lean](EndEstimate.lean) verifies the half-density identity and the integrated limiting commutator as an identity on a common invariant domain, using the product commutators and adjoint relations. [check.py](check.py) computes the nonlinear Ricci tensor from nine off-horizon metric two-jets at positive and negative radii in dimensions four, five and six, without imposing the field equations. It tests all four blocks of (1) in [Radial](Radial.md), the shift and the commutator. These supplement the paper estimates.
