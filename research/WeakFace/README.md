# Smooth vacuum continuation at weakly null-convex stationary cylinders

These are one-sided results for **smooth** metrics. They concern the region where the stationary Killing field is spacelike. The results include interfaces with tangent null geodesics closing in the stationary quotient. They do not prove continuation at an arbitrary timelike contact.

Let a smooth timelike cylinder be stationary under a nonzero spacelike Killing field $T$. Work in a stationary product about it,
$$
      g=dr^2+h_r,\qquad (t,y)\in\mathbb R\times M,\qquad
      T=\partial_t,\qquad M\ \text{closed},
$$
using outward spacelike unit normal geodesics and $r=0$ on the interface. The positive side is the side to be entered. Assume vacuum. Write $q_r=h_r^{-1}|_{\operatorname{Ann}(T)}$ for the Lorentz form on angular covectors, and differentiate it at fixed covector. Equality of two metrics here means equality in **the same Gaussian gauge**, after identifying their boundary cylinders, orientation of normal and stationary flow. Assume for the first two theorems the weak null inequality
$$
               q'_0(\xi)\ge 0\qquad\text{if }q_0(\xi)=0. \tag{W}
$$
Equivalently the second fundamental form in the chosen normal is nonpositive on the null tangents orthogonal to $T$.

## Results

1. **Second derivative test.** Suppose $q''_0(\xi)>0$ on all nonzero null covectors with $q'_0(\xi)=0$. Then every Killing field commuting with $T$ on a negative collar of the whole cylinder extends through it. A commuting formal Killing field on the whole cylinder also has a realization on the positive side. Two stationary vacuum metrics with the same first and second fundamental forms at the cylinder coincide on a smaller positive collar. It suffices more generally that there be a positive smooth function on the spatial section satisfying [the transverse speed test](Lapse.md). There is a [proper patch version](Patch.md), including isolated first-order degeneracy of arbitrary second sign.
2. **Translation-invariant data.** Suppose $M$ is a torus and the two prescribed forms have constant entries in the translation frame. Then (W) alone implies that the metric on a smaller positive collar equals the homogeneous vacuum metric determined by these data. The competing solution is assumed invariant under $T$ alone. In particular all translations on the torus are isometries there. No sign condition on higher normal derivatives is necessary.
3. **An angular block with varying transverse data.** Suppose the prescribed forms have the [block symmetry](Block.md#1-data-and-conclusion) on a product of an angular torus and a closed manifold. The angular metric is conformal to a fixed Lorentz form in the stated coframe, and the normalized transverse inverse form increases strictly at zero. Then that full angular symmetry persists on a smaller positive collar. A choice of symmetric vacuum extension on the unknown side is unnecessary.

These results use a stationary face compact modulo the stationary flow, or in the first case a patch with the specified behavior up to the edge. These assertions do not require an asymptotic end, global hyperbolicity or a horizon. The application to a smooth black-hole problem would need an argument arranging such contacts or another way past the contacts of the opposite sign.

## Argument

* [Weight](Weight.md) gives a singular weighted wave estimate using the first two tests, including construction of a multiplier with controlled derivatives in the absence of a prescribed smooth selection on the interface. [Lapse](Lapse.md) varies the speed of the normal foliation, with an obstruction in terms of stationary Hessians and a positive measure. [Patch](Patch.md) treats a variable speed vanishing at the edge of a bounded part of the spatial face.
* [Failure](Failure.md) shows that a nonempty failure set on a weakly convex stationary face would have to contain a complete causal curve in the quotient, with velocities in the convex hull of the tangent null directions of equality. It also gives a measure constraint involving the second derivative.
* [System](System.md) uses Gaussian gauge and a parallel frame to obtain the linearized curvature and transport equations. [Products](Products.md) proves that for a smooth flat difference, the product of any two fixed derivatives in the weighted norm is smaller than any inverse power of the weight parameter times the norm of the undifferentiated difference. This permits an arbitrary **fixed finite** derivative loss in a linearized estimate.
* [Boost](Boost.md) constructs the homogeneous reference and proves the symbol bounds even at persistent tangential null directions. For each angular mode it changes Lorentz frame at a polynomial cost in frequency. It is essential to control the transformed connection as well as the frequency. No Lorentz transformation of the actual torus is required. The finite loss can then be paid on the quadratic Ricci error.
* [Block](Block.md) projects onto a symmetric reference built from the given solution. Both the projected Ricci tensor and the linearized error are quadratic, so the same device works after a partial Fourier transform with variable transverse coefficients.
* [Examples](Examples.md) includes a nonflat Ricci-flat metric with two closed projected null directions on every radial level, a case of strictly positive second derivative at first-order equality, a family of varying data satisfying the vacuum constraints and an opposite-sign vacuum example. The first example admits no strictly favorable stationary supporting face there, even locally.

## Checks and comparisons

[WeakFace.lean](WeakFace.lean) verifies the singular mass coefficient bound, the scalar product interpolation, the normal Taylor lower and upper bounds and the boost scaling inequality. [check.py](check.py) independently checks the graph derivative identity, the full variable-coefficient commutator in two transverse variables, the Lorentz change and the vacuum examples in exact arithmetic. The geometric arguments, PDE estimates and use of Fourier analysis are paper proofs.

[Chruściel–Delay, Theorem 1.1](https://arxiv.org/abs/1102.0114) assumes a strictly timelike stationary direction near the interface. Here $T$ is spacelike on both sides. Compare [Alexakis, §1](https://arxiv.org/abs/0902.1131) and [Ionescu–Klainerman, Theorem 1.2](https://arxiv.org/abs/1108.3575) for continuation using strong pseudoconvexity, and [Ionescu–Klainerman, §2](https://arxiv.org/abs/1501.01587) for the wave and transport method. The null conditions and the role of the tangential Hessian are also related to the generalized null convexity test of [Chatzikaleas–Shao, (3.1)](https://arxiv.org/abs/2201.06010) and the use of boundary functions in [Holzegel–Shao](https://arxiv.org/abs/1608.07521) for a different problem at anti-de Sitter infinity. Local scalar wave counterexamples with freely varying potentials such as [Hörmander, Theorem 1](https://doi.org/10.4310/MRL.2000.v7.n5.a7) do not address a closed face with the vacuum equations.

For the broader rigidity target, compare the hypothesis (L) of [Flight](../Flight/README.md). Neither (W) nor the special boundary data of results 2–3 are automatic for the timelike deformations used there. This leaves global continuation unresolved in the unrestricted smooth setting.
