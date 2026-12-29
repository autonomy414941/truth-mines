# Comparisons, checks and limitations

The starting geometry for the two-angle example is [Pomeransky–Sen'kov](https://arxiv.org/abs/hep-th/0612005), in [Durkee's coordinates](https://arxiv.org/abs/0812.0235). See [Chruściel–Cortier–García-Parrado §§3 and 5](https://arxiv.org/abs/0911.0802) for the principal exterior and [the earlier ring calculation](../TimelikeTubes/Rings.md) for our conventions and the explicit polynomials. One must use the sum of the shift square and the angular term when evaluating the Gram matrix at an ergosurface. The cubic test has no denominator vanishing there.

Reduction by an *existing* isometry group is classical, for example the stationary and axisymmetric analysis of [Chruściel–Costa §6](https://arxiv.org/abs/0806.0016). Here the angular fields in (1) are prescribed as coordinate fields on the entire region. Their isometry property is given only on an open part. The block form and angle-independence of the horizontal metric are strong hypotheses even when just one circle is prescribed. The two-angle argument uses angle-independence of the determinant too. In particular it is not justified to impose these conditions as gauge on arbitrary stationary vacuum metrics.

The unique continuation in Two uses the classical scalar-principal elliptic inequality (Aronszajn, *A unique continuation theorem for solutions of elliptic partial differential equations or inequalities of second order*, 1957). The same scalar Carleman estimate applies to each entry because the same smooth positive principal matrix occurs in every equation. The analytic elliptic regularity in Rings §3 is the interior theorem for analytic systems of Morrey, *On the analyticity of the solutions of analytic non-linear elliptic systems of partial differential equations*, Part I (1958). There are no high order angular regularity bounds on the other side of the interface.

Possible obstructions are important here.

* In three fiber dimensions the intrinsic Ricci tensor can have nonzero trace-free part. For example on a product of a timelike line with a surface of nonzero Gaussian curvature the Ricci tensor vanishes on the line and is a nonzero multiple of the surface metric on the other block. The argument of Two does not close that system.
* Constant orbit data have $\Delta\equiv0$, even for a flat vacuum product. One cannot infer (5) from the vacuum equations alone. The test also does not follow from nonzero $\det\Lambda$.
* The [stationary examples](../TurningPocket/README.md) admit nontrivial compactly supported scalar waves for arbitrarily small smooth perturbations with (1), same base and determinant. They change angular symmetry in the rectangle. Therefore under sufficiently small perturbation the base and mixed Ricci equations cannot all hold there, independently of the fiber calculation used in that construction. A scalar continuation estimate alone would miss the first-order information in (9).

## Reproducible portions

Use Python with SymPy. Both scripts raise on failed checks even with optimization enabled.

* [jets.py](jets.py) uses the full coordinate connection and Ricci tensor and their first variation, checking symmetry too. It tests (3) with the base Ricci error retained, and the trace-free identity, on twelve jets with general two-dimensional fiber dependence. On twenty-four further jets including null angular covectors it tests the base Ricci equation and its variation and the mixed variation, retaining the varying trace. There are 144 mixed, 96 base and 96 varied-base component comparisons. The formal Fourier derivative is represented by $p$ with its scalar frequency factor removed.
* [rings.py](rings.py) derives the exact universal polynomial, tests the orbit determinant, verifies the extremal fixed factors, and computes the two exact gcds. For the rectangle test it substitutes $(L+Wu)/D$ for each variable, and uses the coefficient $\binom{j}{i}/\binom{n}{i}$ at index $j$ in the degree $n$ Bernstein expansion of $u^i$. The same positive factor $n!D^n$ is used on all entries for each variable.
* [Constraints.lean](Constraints.lean) proves the adjugate identity, annihilation at a common homogeneous root, the differentiated determinant factor, and the inequality at the one-sided weighted maximum. The latter uses the derivative of the component with its sign adjusted to make it positive.

The tests concern algebra and individual jets. The estimates, extension argument and geometric conclusions are paper proofs. No conclusion for unrestricted smooth black-hole rigidity is inferred.
