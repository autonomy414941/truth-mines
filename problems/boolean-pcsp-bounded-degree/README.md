# Boolean promise CSP dichotomy for bounded algebraic degree

Status: open

Do all minor-closed families of Boolean operations of uniformly bounded F₂ degree missing a fixed block-symmetric width have bounded coordinate lists with overlap somewhere along every sufficiently long chain? A positive answer would give the BLP+AIP versus NP-hard dichotomy for this regime of the finite-template promise CSP problem.

* Sources (checked). [Peng–Wu](https://hexagonmath.org/2612.01069v1) prove the degree-four case, and part of degree five. Their Theorem 8.1 obstructs simultaneous symmetrization of anchored mod-four probes. [Banakh–Kozik](https://arxiv.org/abs/2405.10774) give the injective hardness condition. Neither the Alpöge catalog nor OpenAI Math lists the general result.
* Strategy (argument to test). Adapt the [Alpöge–Anonymous–Claude](https://math.mit.edu/~drew/alpoge-anon-claude/) auxiliary vanishing and derivative elimination method on the Boolean cube, using the indicator of agreement with both complementary pin tables as the polynomial. Seek small disjoint substitutes for the all-ones vector relative to earlier buckets along a chain of minors. Look directly at scalar tables to avoid the anchor obstruction.
