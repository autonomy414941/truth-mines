# Deterministic Exact Matching

Status: open

Can one decide in deterministic polynomial time whether a graph with red and blue edges has a perfect matching using exactly k red edges? An unconditional quasipolynomial algorithm even for the bipartite case would change the frontier.

* Literature. [Goel](https://arxiv.org/abs/2612.04427) uses permanent hardness to derive a 2^(n^o(1)) deterministic algorithm; the quantitative bound using [OpenAI Family 379](https://github.com/openai/math/blob/main/CONTENTS.md#family-379) still has two exponentials. The [bipartite polynomial-time claim](https://arxiv.org/abs/2604.01571) was withdrawn. Family 120 addresses cardinality, without the red count prescription.
* Strategy (argument to test). A target coefficient of a symbolic Pfaffian is multilinear in the edge variables. This matters for reconstructing a generator polynomial from an alleged vanishing identity. Examine the low-degree witness before the permanent projection in the tensor-price argument, and try to replace the full seed grid with tests of bounded support or special structure. Look for an algorithm avoiding a separate reconstruction cost at every edge. Check both cases of the expansion dichotomy.

## Exploring the modular obstruction

* Literature. [Silina](https://arxiv.org/abs/2511.03863) handles avoiding a single residue by the linear matching lattice. The abstract of [Shevtsov](https://doi.org/10.5281/zenodo.24951127) reports a classification and a polynomial algorithm for a prescribed residue modulo three on bipartite graphs. [Goel](https://arxiv.org/abs/2612.04427) identifies the first nonbinary group as a previously intractable target in general graphs. Check for newer claims on nonbipartite graphs.
* Argument to test. Over the field of three elements the indicator of a prescribed residue of w·x is a quadratic polynomial in the matching vector x. The span of the second tensor powers of these vectors would suffice. Explore whether one can detect the missing rank-one quadratic by linear tests on faces, avoiding the seed-grid growth in a generic permanent-based reconstruction.
