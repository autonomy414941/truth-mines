---
status: settled
---

# Artin holomorphy implies both Dedekind quotient statements

Assuming Artin holomorphy, both the extension quotient and the compositum/intersection quotient of Dedekind zeta functions extend to entire functions. Rubinstein states both implications explicitly for Alpöge's formulations. [Rubinstein, §IV.2](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/)

For the compositum, take a common Galois closure and let the subgroups fixing the two fields be $H$ and $J$. For each irreducible representation $V$, Frobenius reciprocity gives the multiplicity in the quotient character as

$$
\dim V^{H\cap J}-\dim(V^H+V^J).
$$

The sum of the two fixed spaces lies in $V^{H\cap J}$, so this multiplicity is nonnegative. It vanishes for the trivial representation. Artin formalism therefore expresses the quotient as a product of nontrivial irreducible Artin $L$-functions with nonnegative exponents. [Goel, Lemma 4.1](https://hexagonmath.org/pdf/2612.01114v1)

A separate open step for the proposed $A_5$ partner-residue obstruction is to identify the local terms of the Gram determinant with the finite-group average used in the Lean calculation. The published construction allows the auxiliary twist to depend on the place while applying the product formula to one fixed determinant. [Rubinstein, §§8 and 14](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf) · [Compiled proof and audit](https://github.com/tomato414941/truth-mines/pull/28#issuecomment-7606581458)
