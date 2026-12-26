# Initial mean curvature and the double-null exterior input

**External-input audit.** The exterior estimates used in these papers are taken from [D. Shen, *Exterior stability of Minkowski spacetime with borderline decay*, arXiv:2405.00735v2](https://arxiv.org/pdf/2405.00735v2), with that version's numbering throughout. The point of this appendix is the possible ambiguity on p. 2 about whether the initial hypersurface has to be maximal. We use Theorem 3.3 with the initial size verified below, **without** requiring that hypothesis. Here are the explicit statement and proof dependencies for that use. We rely on the cited mathematical argument as an external PDE input. This appendix is neither a new proof of exterior stability nor a machine verification of the source.

## 1. Data, frames and initial norms

The description of $k$ on p. 2 uses the adjective “traceless”. The two constraint equations immediately there retain $\operatorname{tr} k$. Definition 1.1 separately defines maximal data by (1.3), reducing the constraints to (1.4). Theorems 1.3 and 1.4 in the survey of earlier results expressly impose maximality. The statements of Theorems 1.6 and 3.3 instead specify Definition 1.2, and Theorem 3.3 specifies (3.3). The relevant decay is case (1.6) of that definition, $s=1,q=3$ in its indices. The data of the present papers have
$$
            g-I=O_8(\rho^{-\lambda}),\qquad
            k=O_7(\rho^{-1-\lambda}),\qquad \lambda>1/2 ,
$$
with extra inverse powers per derivative. They satisfy those little-oh requirements with room. The initial functional $J_0$ in the earlier discussion on p. 3 does not occur in (3.3).

Section 2.1, (2.1)–(2.7), starts on a spacelike initial hypersurface with a radial foliation. Use $w$ the area radius of the coordinate spheres in the initial Cartesian end and $N$ their outward spatial unit normal. Thus $4\pi w^2$ is the area, as also required for the flat model of the last term of §3.1.4. Formula (2.3) as printed in v2 omits the square on the radius. Write $v$ for the underlined optical function. The construction uses
$$
  -\nabla u=N(w)(T_\Sigma+N),\qquad
  -\nabla v=N(w)(T_\Sigma-N),\qquad
                    \Omega=(2N(w))^{-1}
$$
initially. This follows from nullity and the actual initial conditions $u=-w,v=w$, given after (2.6). Use $e_3=-2\nabla v,\ e_4=-2\Omega^2\nabla u$. The initial pair is $2N(w)(T_\Sigma-N)$ and $(T_\Sigma+N)/(2N(w))$. Neither null expansion is assumed to equal its Minkowski value. For example with $k(X,Y)=-\mathbf g(\nabla_X T_\Sigma,Y)$ and initial surface second form $A(X,Y)=g(D_XN,Y)$ on the sphere, their second forms are
$$
           2N(w)(-k|_S-A),\qquad
                       \frac{-k|_S+A}{2N(w)} .
$$
This gives the two leading traces $-4/r,1/r$ and includes the errors from **all** components of $k$.

Measure lengths on the exterior $w\ge W$ in units of $W$. On each annulus of physical radius $l\gtrsim W$ rescale again to unit annular size. The metric and second form in rescaled orthonormal norms are within $O(l^{-\lambda})$ of the flat data in $C^8,C^7$. The area integral and its derivatives give the same bound on the error of the rescaled $w$ and of $N(w)$ from the radial model at the needed orders. In Gaussian normal coordinates near the initial slice the evolution rows are
$$
          \partial_t g=-2k,\qquad
          \partial_t k=\mathrm{Ric}(g)+(\operatorname{tr}_g k)k-2 k^2 .
$$
Differentiating these rows computes the required mixed spacetime jets without an elliptic gauge on the initial hypersurface. Each eikonal equation determines the temporal derivative from the positive spatial norm, bounded away from zero on the scaled annulus, and then the higher jets by differentiation. Compute derivatives of the area radius by the corresponding variations of the area form. The auxiliary transported scalar in Definition 2.11, when used, has zero initial value and its transverse derivative is fixed by that transport equation.

Consequently the three connection groups of Definition 3.1, including the scaled derivatives of order at most three in §3.1.4, are bounded initially by $C l^{-\lambda}/r$ in the $W$ units. Every curvature component with up to two scaled derivatives is bounded by $C l^{-\lambda}/r^2$, including the middle components independently of the extreme ones. Here $r=w/W$ initially. For the renormalized components use the lower products of connection terms in their definitions, subtracting the flat value. The orders above require at most five ordinary derivatives after rescaling, with room in the data for the additional differentiations of the optical jets. These are pointwise bounds, hence also the normalized sphere bounds in Definition 2.10. The last term of §3.1.4 vanishes by $2r=v-u$ initially in the scaled units. We may therefore take $I_{(0)}\le C W^{-\lambda}$ in (3.3). This also verifies the initial $L^4$ norms and the unnormalized curvature size used in Lemma 5.6 directly.

## 2. Where an initial trace condition could enter

For clarity the same check works if one interprets the introductory sentence as a convention on the scope of the word “data” and applies the two bootstrap estimates on the actual double-null region. The following is the interface with the proof of Theorem 3.3.

* **Start and continuation, §§3.3–3.4, pp. 14–15.** Theorem 3.4 assumes (3.5), namely initial size and the two bootstrap norms. Theorem 3.5 assumes (3.7), replacing the curvature bootstrap by its improved size. Definitions 3.6–3.7 concern the optical region and (3.9). The small first triangle is obtained by ordinary local Cauchy evolution and the initial bounds above. The proof uses the curvature improvement first and the connection improvement second, followed by characteristic local existence ([20] there, Luk's Theorem 1) and continuity. A new constant-mean-curvature slice is never solved for at the advancing boundary. The local solutions in this argument use either the spacelike vacuum constraints in general form or characteristic constraints on null hypersurfaces.
* **Angular and spacetime estimates, §4, pp. 15–18.** Formulae (4.2)–(4.3), Lemmas 4.2 and 4.4 and Remark 4.5 are consequences of the optical bootstrap and definitions. Propositions 4.6–4.7 commute angular derivatives with $e_4$ and $\Omega^2 e_3$. They use the connection on the two-surfaces. Propositions 4.8–4.9 are the schematic forms of the null structure, mass aspect and Bianchi equations in §2, in particular Propositions 2.12–2.13. These are vacuum curvature and commutation identities. No component is defined by a maximal foliation. Proposition 4.10 is a null-cone trace inequality starting on $S(u,|u|)$ or $S(-v,v)$, so its initial terms are covered by the annulus estimates. Propositions 4.11–4.12 are the Sobolev and elliptic estimates on the two-surfaces. Their operators are the intrinsic two-dimensional gradient, Laplacian and Hodge operators. In particular references there to works employing maximal foliations do not require the application here of a three-dimensional elliptic lapse estimate.
* **Hyperbolic estimates, §5.** The weighted product estimate, Bianchi pairs and divergence identities through Remark 5.5 use only the double-null norms, the commutators and the vacuum equations. The initial contribution in Lemma 5.6 for $p<1$ follows even directly from the pointwise estimate of §1. In $W$ units the coarea density of the initial radial foliation is $N(w)^{-1}$ times the sphere area element, uniformly comparable to it. Thus for each of the indicated components,
$$
        \int_{\Sigma\cap V(u,v)} r^p |R^{(2)}|^2
          \le C W^{-2\lambda}\int_{|u|}^{\infty}r^{p-2}\,dr
          =\frac{C W^{-2\lambda}}{(1-p)|u|^{1-p}} .
$$
In Proposition 5.7 the initial flux coefficients are $-\mathbf g(e_3,T_\Sigma)=2N(w)$ and $-\mathbf g(e_4,T_\Sigma)=1/(2N(w))$. Retaining these two factors rather than identifying the initial flux with an unweighted sum gives the same **upper bound** used in (5.11)–(5.12), since both factors are positive and bounded. Neither involves the derivative of $T_\Sigma$. Propositions 5.8–5.11 use this estimate for the four curvature pairs and their commutations. There are no additional spatial boundary conditions on $k$ in these steps.
* **Connection estimates, §6, pp. 27–38.** Lemma 6.1 propagates from the same two families of initial spheres. Lemma 6.2 uses the curvature flux integrals. Propositions 6.3–6.17 use these flux, transport, trace, angular commutator and Hodge estimates for the curvature, connection and auxiliary variables, including the lapse and area radius. The traces and angular derivatives used as initial terms are among those estimated in §1. In particular the lapse being estimated is the null lapse from (2.6), with initial value already fixed by the spatial radial function. Its transport is independent of any spacelike slicing lapse. The Gauss equation in the final curvature estimate is on $S(u,v)$.

Thus passing from trace-free to general initial second form introduces no missing initial estimate or equation in these applications. All initial estimates above use general smooth vacuum data. As usual one fixes the small losses in §3.1.2 before taking $W$ large, and uses the theorem on overlapping exteriors with agreement by uniqueness of the initial optical rays. The identification with the given maximal development and the initial shadow argument are given in IntegrableExterior.md §1.1. For the specific flux conversions and lapse comparisons see NarrowBands.md §2, ExteriorDelay.md §2 and ObliqueExterior.md §3. This audit concerns the issue of maximality. It does not attempt a rederivation of all the nonlinear estimates of the referenced theorem.
