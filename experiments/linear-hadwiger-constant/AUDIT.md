# Audit of the explicit linear Hadwiger bound

Three separate Claude Opus 5.5 sessions examined the separation, the recursion and the combined proof. The two verifier authors received Wood's paper and mathematical specifications in separate directories. Each wrote a Python implementation without seeing the author's code or the other implementation.

## The separation

The first referee accepted the use of two coloring bounds in Proposition 8.1. The union of the newly chosen pieces has order at most $2M\tau b(\log b)^{3/2}$. For the accumulated core the larger order bound $24M^2\tau b(\log b)^2$ is needed. The referee traced every use of the coloring estimate in the invariant, the construction of the pieces and the extraction of the two disjoint subgraphs.

The independent implementation reproduces Wood's original coefficient of 1,118,430. Keeping his original recursion and changing only the separation gives 766,131. It rejected all 24 mutations. These include charging the accumulated core to the short-set bound, omitting the fallback below the bootstrap threshold, and removing the factor two needed to allow for the ceiling of the number of pieces. The exponential estimates use rational partial sums and a geometric tail bound.

## The recursion

The second referee accepted the weaving lemma and the coefficient of 493,000 assuming the separation proved above. The independent implementation checks each linear piece of the recursive inequalities, the integer rounding, the extraction of connected subgraphs and the conversion from the excluded minor order to the Hadwiger number. It reports 49 passed checks and rejects 13 negative controls. Two of the 49 entries record immediate graph-theoretic or definitional facts. Its test of integer ceilings over 300 ranks complements the proof by residue classes. Doubling the discount, omitting the rounding allowance and assigning the wrong multiplicity to a child all fail. A complementary finite test uses every top rank from 12 through 240 and the three larger ranks 600, 2,000 and 10,007. The general proof uses the exact inequalities on the full interval.

## Verification scope

The author's verifier passes 73 exact checks and rejects eight mutations at the intended inequality. All three scripts run using the standard library from the commands in the [proof](README.md). Their arithmetic certifies the explicit bounds. The graph-theoretic deductions are given in the proof and use the stated results of Wood. Wood's Lean development establishes the earlier constant. The present extension has a written proof and exact arithmetic verifiers.

## Manuscript review

The third referee checked both modifications against Wood's proof, including the initial and final stages of the separation, the hypotheses of the recursive calls, the assignments of roots to the three children and the end cases. The final verdict was **ACCEPT** after the proof specified the inputs of the bootstrap, displayed the last density inequality, and supplied the reproducible release files. The referee read the standalone programs. The author reran all three on a separate machine from the final sources, obtaining the counts above.
