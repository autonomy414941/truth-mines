# Independent checks

## Blind rederivation of the disproof

A Claude Opus 5.5 session received the star definition and direct-sum question without the manuscript, witness, dimension, search output or tools. It independently minimized the endpoint expression on a transposition edge against a three-cycle edge, finding the excluded range $0<b<1/16$. At $b=1/24$, $a=1/30$ it obtained the stronger witness-specific identity
$$
 p((1-t)B_b+tA_a)-(1-t)p(B_b)-tp(A_a)=t(1-t^2)/43200.
$$
A simultaneous relabeling puts its transposition on the first two vertices. The identity gives a violation at every interior chord parameter. The main exact verifier checks it by cubic interpolation.

A separate blind Opus 5.5 session, given only $B=J_2\oplus[1]$ and the defining inequality, derived a proof for that nonpermutation star using its own coordinates and face estimates. The submitted elementary proof is in [central-block.md](central-block.md).

## Source and manuscript review

An independent read-only Opus 5.5 reviewer recomputed the witness by integer products and evaluated both the mixed-minor definition and the printed polynomial in the 1998 paper's equation (2.1). Both give $-1/25000$. The reviewer checked the probabilistic identity proof, padding, edge exclusions and central-block estimates. It flagged a thesis author's given name. The citation was corrected against the original title page and the reviewer returned **ACCEPT** on this scope. [Primary sources](sources.md)

An independent Opus 5.5 manuscript review of the [isolation theorem](isolated-permutations.md) returned **ACCEPT**. It derived the second-order coefficient directly from permutations of support at most two, checked both signs of the feasible perturbation on sparse supports, the intersection of finitely many neighborhoods, and the isolation and disconnectedness conclusions.

A separate blind session received only the star definition and the claim that permutations are isolated. It independently handled a supported cycle of length two by choosing a third vertex and reversing the perturbation. For a longer supported cycle it instead moved flow onto the reverse cycle. This direction has zero diagonal and contributes a negative product on each pair of consecutive vertices to the curvature at the identity. Both arguments give isolation in the full polytope.

## Transposition edge

The independent manuscript reviewer returned **ACCEPT** for the sharp edge classification, subject to an exact replay of the coefficients. The reviewer rederived the two radial conditions, symmetry reduction, interval and simplex polarizations, subdivision formulas and cover of the boundary faces. Following the review, the main verifier compares the face polynomial against the mixed permanental minors on an interpolating grid and extracts the cycle curvature from permanents with two perturbed rows.

A clean-room Opus 5.5 implementation received the definition of $F$, the face and tree conventions, and the expected counts, with no manuscript or existing checker. It directly symmetrizes products of entries in the permanent and two-by-two minors on each leaf. The main checker instead evaluates a coordinate polynomial on the initial faces and subdivides its Bernstein coefficients. The independent implementation returned 240, 4,560, 5,280 and 240 nonnegative coefficients on the four pieces. Both implementations verify all 10,320. The archived [independent implementation](independent.py) includes three replay controls. Dropping all splits on the first face produces a negative coefficient, and removing or appending a leaf token to its valid tree triggers the corresponding structural error.
