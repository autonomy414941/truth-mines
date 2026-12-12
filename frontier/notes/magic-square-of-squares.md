---
status: active
summary: The integer order-three problem remains open. Prior work excludes orthogonal root matrices and gives a strong divisibility test on the two corner offsets.
---

# Magic square of squares

For nine distinct integer squares with equal line sums, write the center as $c$ and the bottom corners as $c+x,c+y$. The other entries complete the opposite pairs with offsets $x,y,x+y,x-y$. Compare proposed congruence tests in these coordinates. [Schwarz, §5b](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/main/research/coupled-p2qr-scan/rigidity.md) reports the Roberts–Underwood bound
$2^6 3^2 5^2 7^2 11\cdot13\cdot19\cdot31\mid xy$.
This already implies $1698016320\mid xy$ with a factor of 35 to spare. For prime restrictions on primitive solutions see [Rabern, Theorems 1.2–1.5](https://landon.github.io/graphdata/Papers/magic.pdf) and [Weisenberg, Theorem 2.7](https://scholar.rose-hulman.edu/rhumj/vol24/iss1/7/).

Equal row norms leave the off-diagonal inner products of the root matrix unconstrained by those norms alone. Müller excluded the orthogonal construction at order three. [Kominers, §§1–4](https://arxiv.org/pdf/2607.19416) describes this obstruction and constructs a proper order-five matrix. To extend the obstruction to general integer solutions one would need a further argument forcing orthogonality or controlling the remaining inner products.

[Auel and Singer, §§1 and 3.2](https://arxiv.org/pdf/2609.09351) give the geometric formulation and biquadratic examples. In particular Bremner's sum-1596 example over $\mathbb Q(\sqrt3,\sqrt{133})$ survives real positivity tests. An exclusion argument must use information lost over the reals.
