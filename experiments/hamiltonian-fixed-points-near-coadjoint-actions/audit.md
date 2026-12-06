# Verification

## Blind geometric rederivation

A Claude Opus 5.5 reviewer received the proposed general statement, the permitted flag and perturbation lemmas, and the request to look for counterexamples. The reviewer had neither the manuscript nor the calculation code. Verdict: **ACCEPT** on the mathematics. The reviewer derived the pointwise lower bound by putting the graph of the rotation on the zero section and restricting the resulting closed one-form to each fixed flag. This reverses the choice of zero section in the manuscript. The review also recovered the double-coset count and two proofs of the face inequality, one using the lower semicontinuity of the sharp local minimum and the other a height Hamiltonian. In type $G_2$ it independently identified the connected three-dimensional $SU(3)$ flag at the minimizing vertex for $G_2/P_2$. The reviewer made no literature-priority judgment.

## Exact checks

The author verifier enumerates roots in simple-root coordinates, retains every root integral at a given vertex, and builds each component orbit using reflections in **all** retained positive roots. It checks all nine exceptional score rows and the associated first Chern numbers, 28 type A Grassmannians, and all choices of product vertices through five factors for $G_2/P_2$. For type C it certifies the three polynomial identities on unisolvent integer grids and checks the central edge separately. Controls include projective-space equality, strict interior excess, its reversal at a Lagrangian endpoint, and the failure of restricting to involutions in $G_2$.

A Gemini reviewer received the root-system conventions and the quantity to calculate, without the manuscript, expected values or either verifier. Its program starts with integral Gram matrices, deletes the finite node from the extended simple generators, and generates the subsystem and component orbits by reflections. It counts both signs of each nonorthogonal root and checks that this number is constant at every weight in a component. All nine output vectors agreed entry by entry. This code is included in `independent.py` with a comparison against the reported rows and a control that deleting the affine generator in type $G_2$ changes the subsystem.

An additional blinded Claude Opus 5.5 reviewer produced an audit-only implementation comparing abstract root coordinates with Euclidean root models. Its replay under optimized Python reported 3,177 exact checks and zero failures, including the same nine vertex-score vectors. It tested changes to root lengths, omission of the affine generator, and counting weights in place of components.

## Type C equality

A Gemini reviewer independently examined the classification of minimizing group elements. Verdict: **ACCEPT**. The reviewer obtained a nonnegative expression for the excess on the open edge between the central vertices, namely $k(k-1)(n-k)+\binom{k}{3}$, verified the two-step flag decomposition there, and checked the projective-space exception $k=1$.

A separate blind Claude Opus 5.5 calculation recovered the product decomposition at involutions and supplied an independent signed-weight enumeration of components. It optimized the maximum in its supplemental analysis. We use its component enumeration alone to test the minimum against every split in ranks one through six (112 scores).

## Manuscript review

A separate Claude Opus 5.5 session received the manuscript and primary-source excerpts. Verdict: **ACCEPT**. The review checked the clean-intersection lower bound, exact local realization, face specialization, the three type C polynomial identities, all nine exceptional rows and the product formula. It suggested clarifying the ordering of the two symplectic eigenspaces, the support and Hamiltonian character of the perturbations, the use of the flag critical-number lemma, and the scope of the cup-length conclusion. These clarifications are included. The reviewer did not run the code or check the full text of references beyond the excerpts. The cited propositions and Gong's Appendix A were checked separately against the original PDFs.
