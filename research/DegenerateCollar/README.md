# Smooth degenerate horizons with closed or dense rotation

**Scope.** A local paper proof in dimension five. The strict inequality below is essential to the estimate proved here. It holds for all physical extremal Myers–Perry horizon data, with their actual periodic angular slope. It fails on extremal doubly spinning vacuum black rings. The argument gives no global continuation through a trapped region and makes no claim of a formal verification of the geometric theorem.

## Local theorem

Let a smooth Ricci-flat five-dimensional spacetime have a smooth nonexpanding null hypersurface with stationary cuts by the flow of a Killing field $T$. Use a compact connected orientable three-dimensional cut without boundary. By stationary cuts we mean that the horizon is identified with $\mathbb R$ times the cut by the complete stationary flow, the slices are spacelike and transverse to the generators, and $Tu=1$ for the cut parameter. Require nontrivial rotation, meaning the projection of $T$ to the space of generators is nonzero somewhere. Assume zero mean surface gravity on this cut for the generator normalized by $nu=1$.

Use [the affine cut construction](Preparation.md). On the new cut $M$ write $\gamma$ for the induced metric, $S$ for the projection $T-\partial_u$, and $X$ for the one-form in the $2r\,du\,X$ term of the affine Gaussian null metric at leading order. Assume $X$ is not a gradient. Let $\Gamma>0$ normalize the intrinsic field $K$ by $K^\flat=d\Gamma+\Gamma X$, $\operatorname{div} K=0$. Set
$$
 c=\frac{|K|^2}{2\Gamma}-\frac12\Delta_\gamma\Gamma .
$$
The intrinsic horizon theorem makes $c$ a positive constant and $K$ a Killing field preserving $\Gamma$. Assume
$$
 |\xi(K)|^2<c\Gamma|\xi|_\gamma^2
 \qquad\text{for every }\xi\ne0\text{ with }\xi(S)=0. \tag{1}
$$
Then the affinely normalized null generator extends to a smooth Killing field $U$ commuting with $T$ on a neighborhood of the cut. The entire torus closure of the flow of $S$ acts isometrically on a product collar in these coordinates, so there is a nontrivial effective circle commuting with $T$. Each side on which the metric is defined is covered. The conclusion holds on the stationary development wherever the collar is embedded. In a stationary product exterior the collar on the exterior side can be taken uniform along the horizon. Indeed the compact cut is transverse to the stationary flow, and the transverse geodesic map projects locally diffeomorphically to the stationary quotient with the cut embedded there. Compactness gives an embedded product after shrinking and saturation by the flow.

The hypothesis on $X$ follows in particular if the section is not flat, or if its stationary Komar integral is nonzero. See [the cut calculation](Preparation.md#excluding-trivial-data).

No rational independence or choice of global angular coordinates is required. The inequality is homogeneous in the choice of scale of $\Gamma$. Where $S\ne0$, it says $|K_{\perp S}|^2<c\Gamma$ and is equivalent to strict negativity of the leading, order-two Gram determinant of the generator and $S$. At a zero of $S$ it requires $|K|^2<c\Gamma$. In particular if the intrinsic field is a constant multiple of $S$, the test is automatic, including at fixed points. If the section has no effective isometric two-torus, such proportionality is automatic. The two commuting fields generate a compact connected abelian closure, so that in this case they belong to one circle algebra.

For clarity, the closure torus of $S$ always has rank at most two in the theorem. By the principal orbit theorem an effective torus action has trivial principal stabilizer, since an element fixing all principal points fixes the whole manifold. A three-dimensional torus on this three-manifold would have an open compact orbit and hence be transitive. The metric would be a flat translation invariant metric and $X$ would be invariant. The cut equation in [Preparation](Preparation.md) would give $X=0$. Higher ranks are excluded by dimension.

## Proof and comparisons

1. [Preparation](Preparation.md) constructs the affine cut, verifies the flat jets of the variation and the normalized leading metric.
2. [Estimate](Estimate.md) proves a weighted inequality on the compact section for sections with zero torus average. An angular character bound after capping works for both one and two frequencies.
3. [Curvature](Curvature.md) uses parallel transport from the cut before differentiating curvature. This gives a genuine tensor on a fixed bundle whose variation has zero average exactly. A first-order system for the frame and connection variations closes the estimate without loss of derivatives.
4. [Examples](Examples.md) checks the physical angular velocities in two vacuum families. The accompanying [exact checks](check.py) test the commutator, principal coefficients and parameter identities. [Lean calculations](CollarAlgebra.lean) prove the multiplier bounds and the signs of the two Gram expressions from explicit algebraic data. The PDE proof and the identification of the geometric data are on paper.

The affine cut and formal jet part is prior work. In particular [Chruściel, Theorem 1.3 and Proposition 3.1](https://arxiv.org/abs/2612.43415) give the smooth jets and the elliptic identity without an arithmetic condition. The global Theorem 1.1 of that paper assumes analyticity. See also [PC-3475 §§2–5](https://github.com/bochencs/pc3475-degenerate-horizon-rotational-rigidity/blob/e28ff75d722f29d27e3a65f8922fe58a72f7214a/PROOF.md) and [Hollands–Ishibashi](https://arxiv.org/abs/0809.2659). The smooth [four-dimensional result](../../TruthMines/Results/RotatingDegenerateHawkingRigidity/README.md) uses a spherical section. The [five-dimensional result in #1868](../../TruthMines/Results/FiveDimDegenerateHawkingRigidity/README.md) uses a prescribed shell, a strict native twist bound and irrational rotation. Its scalar counterexamples concern smooth external potentials. In the periodic case the angular mean for this proof is the average over the actual rotation circle, even when the section has other isometries. Estimating a full two-torus complement with a rational angular vector would encounter exact resonances. No invariance under the additional intrinsic field $K$ off the horizon is assumed or concluded unless it belongs to the rotation algebra.

The proof from the normalized leading metric onwards is dimension independent for rotation closure of rank at most two under the stated inequality. It uses smooth horizon jets and the rough wave equation for vacuum curvature, with no analyticity requirement on the unknown metric.
