# Witnesses and tightness for budgeted wire scores

The [six formal claims](../../TruthMines/Results/BudgetedLocality/README.md) concern the entire score class. This companion gives further paper arguments and finite tests. Only the six named claims are checked in Lean.

## An explicit gap at finite budgets

Take r ≥ 1 and t ≥ 0. Use independent bits x, z_i, u_i for 1 ≤ i ≤ r, y_0 through y_r and t disjoint pairs a_j,b_j. Define

    q = Σ_j a_j b_j
    F = q + x y_0 + Σ_i z_i (u_i + x y_i).

Here all sums are XOR. Then C_AND(F) = t+2r+1, while every r-local score with b ≥ max(t+r,r+2) is at most t+2r on F. In particular for every b ≥ max(2r,r+2), choosing t=b−2r gives a function of true cost b+1 which no such score can certify above b. This is a finite loss of completeness in that range. The interval between one spare dimension and this sufficient failure range is not claimed to be classified.

**True cost.** If a function has the form H(X)+Σ Y_i P_i(X), with m coefficients independent modulo constants, it costs at least m ANDs. The first gate with a Y-dependent operand has that operand equal to g(X)+Σ c_i Y_i, with g available before the gate. Solve for a pivot Y_j of coefficient one to set this operand to zero. The gate disappears. Earlier gates can be kept and the substitution used at every later occurrence. Remaining coefficients P_i+c_i P_j are still independent modulo constants. If no such gate exists, all Y coefficients of the output are constant. This proves the bound inductively, allowing the residual H to change. Apply this to Y=(b,y,u), whose coefficients are a_j, x, xz_i and z_i, distinct nonconstant monomials. The defining expression attains the bound.

**Score.** Consider the r+1 wires q+x y_0 and x y_i. Every subspace of their span modulo affine functions of dimension at most r is obtainable inside an actual circuit of cost ≤t+r, since each required basis vector uses q or zero plus x times one affine form. The full span therefore scores at most t+r. Adjoin z_i(u_i+x y_i), add it into the running sum, and forget the consumed x y_i and temporary product by monotonicity. The accumulator starts at q+x y_0. No step uses more than r+2 dimensions. This proves the gap even though the scores are allowed to depend on F.

For r=1,t=0 this is a two-bit-address multiplexer up to free linear changes. The finite script independently rules out every two-AND computation on five variables for this target. It represents a truth table modulo the affine function agreeing at zero and the five unit vectors. Constants in operands may be dropped because they change the product by an old wire. There are 156 attainable affine cosets after at most one gate and 28,304 after at most two. The script also checks all 1,012 star hyperplanes for r=1 through 8, 28,544 assignments of padded examples, the first 77 packing cases starting at n=4, and exact sketch decoding on 268 supports. The packing case n=4 has largest k=1, an exception to k≥n−2.

## Counting the strength of growing locality

Here is a converse at the level of worst-case functions. Fix b ≥ r+2 and r ≥ 1. Use the quotient by affine functions. Let D=2^n−n−1. Start with the zero subspace at round zero. In each round retain every previously accepted space and accept every space of dimension at most r contained in V+⟨uv⟩ where the extension is legal and every subspace of V of dimension at most r was accepted in the preceding round. Products use actual representatives from the full preimage of V. These families are downward closed.

Fix a horizon T. Give each small space its first accepted round, capped at T+1, assigning T+1 also to unaccepted spaces. Score an arbitrary legal space by the maximum of its small subspace scores. This is an r-local score: a predecessor of score t<T has all its small subspaces accepted at round t, so its extension scores at most t+1. For t≥T the cap suffices. Conversely induction bounds every admissible score by t on every small space accepted by round t. Thus the process exactly tests the existence of a certificate above T.

Let M_t be the number of ordered r-tuples of quotient elements whose span is accepted by round t. Then M_0=1 and

    log₂ M_t ≤ (r+2n+2)(r/2) ((1+2/r)^t−1).

Indeed represent an accepted tuple by w_i + c_i uv where w_i are in V. There are at most 2^(r+2n+2) choices for the mask c and the affine parts of u,v relative to fixed representatives. Each projection of the r+2 tuple (w_1,...,w_r,[u],[v]) onto r positions is counted by M_t at the previous round. The coordinate projection inequality of Shearer bounds the number of such tuples by M_t^((r+2)/r). To see it, take the uniform law on the possible tuples and expand each projection entropy by the chain rule in the original coordinate order. Conditioning on all previous coordinates can only lower each conditional entropy. Each coordinate occurs in the same fraction r/(r+2) of projections. The projected entropies are each at most log₂ M_t. This yields the recurrence and its stated solution. Previously accepted tuples are covered by choosing the zero product.

Padding a singleton by zero coordinates shows that if the displayed bound is <D, at least one singleton has a valid score above t. For polynomially bounded r and t=⌊c r n⌋ with fixed 0<c<(ln 2)/2, almost every singleton works for large n. Together with the formal ceiling this gives worst-case uncapped score Θ(rn). Certification up to a budget only distinguishes scores up to b+1. This counting argument does not construct a hard explicit family, and no polynomial-time evaluation of the accepting rounds is claimed.

There is also a finite completeness region beyond the one-spare result. If a small space of dimension m is accepted by round t with

    m + 2 max(0,t−r) ≤ r,

then a real circuit of at most t gates contains it. First, dimensions accepted by round j are at most min(j,r), by induction: when j≤r a predecessor of dimension ≥j would contain an impossible j-dimensional witness at round j−1. Thus through round r each needed predecessor is itself small. For t>r, restrict the predecessor to the m old parts of a basis and the two operands. This takes at most m+2 dimensions, is accepted by round t−1, and still satisfies the displayed induction hypothesis. Add the product. The reverse inclusion for t≤b follows from the step rule along an actual circuit. In particular singleton completeness still holds up to min(b,r+⌊(r−1)/2⌋). The two-spare ceiling is a universal upper bound, not a claim of immediate singleton incompleteness at every b=r+2.
