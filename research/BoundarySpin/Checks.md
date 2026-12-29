# Comparisons and checks

## 1. Scope

The result is compatible with the following tests.

* A small stationary diffeomorphism supported inside $K$ can give an angle-dependent metric in the original coordinates. The boundary flux of a transformed symmetric vacuum metric remains zero. This requires the change of coordinates in (3).
* The whole invariant part may change by much more than the noninvariant part. Varying the parameters of the reference ring gives $F_X=0$ and zero noninvariant part. An error bound in terms of the **whole** variation would not establish (3).
* A stationary null covector $\xi$ orthogonal to $T$ can give a nonzero tensor $\xi\otimes\xi$ with zero $T$-current. But $(\xi\otimes\xi)(n_0,X)>0$ for every such nonzero covector under (1), since $n_0$ and $X+\alpha T$ are both future timelike. Trapping does not change this inequality. Neither this sign nor (3) forbids a positive period. In particular zero stationary Komar flux across the region does not supply the sign needed for the angular momentum.
* No analogous theorem for arbitrary stationary metric perturbations follows from wave evolution alone. See the [example with compactly supported waves](../TurningPocket/README.md). The mean Ricci equation in (19) uses the vacuum equation beyond the principal wave part.

The quadratic source is related to high-frequency gravitational wave stress. Compare [Green–Wald, Theorems 1–2](https://arxiv.org/abs/1011.4920), [Huneau–Luk, Theorem 1.5](https://arxiv.org/abs/2403.03470) and [their survey](https://arxiv.org/abs/2404.07659). No transport conclusion for the normalized stress under the rough hypotheses is made. The positivity here uses a time direction in the reference symmetry span and the **unshifted**, torus averaged Ricci equation. Unlike the shifted frequencies in [flat defects](../FlatDefect/README.md), its leading terms are ordinary real squares.

For the second-order charge method and the gauge kernel, see also [the comparisons in local charges](../LocalCharges/Ring.md#2-relation-to-earlier-arguments) and [Hollands–Wald, §2.4](https://arxiv.org/abs/1201.0463). The relevant first variation here vanishes by the torus projection at the actual average, which need not be vacuum. The elliptic facts used for the coordinate change are Dirichlet regularity for strongly elliptic smooth systems, including the first-derivative divergence estimate, and ordinary interior Schauder estimates. The only continuation used for an unknown in the limit is distributional, for the linearized equations at the reference. In particular no smallness-to-analyticity statement for the changed metric is presumed.

## 2. Independent algebra checks

[check.py](check.py) uses exact symbolic arithmetic in dimensions three through five. It computes the Ricci symbol from the differentiated Christoffel formula, substitutes a general coordinate strain in (5) and checks (6) and every component of (9). It verifies the product expansion (20) for an arbitrary symmetric first jet including all time derivatives, with 50 component identities. Finally it uses a general trace-free tensor in the three-dimensional screen of a stationary null covector. Its time normal is tilted relative to $X+T$ but orthogonal to $X$. This checks the coefficient and sign in (21) for all five screen polarizations including mixed products. The normal/spatial momentum sign and the ring parameters are separately tested in [the previous computation](../LocalCharges/check.py).

[Spin.lean](Spin.lean) checks the principal time cancellation, weighted absorption, symmetric and skew product cancellation, factor of four, tilted positivity with equipartition error, uniform absorption and zero-flux implication as scalar calculations. These checks do not formalize the geometric theorem or the PDE estimates.
