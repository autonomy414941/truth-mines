# The bounded-degree Boolean promise CSP dichotomy

For each degree bound $d$ and odd arity $k$ there are bounds $B,N$ and a single assignment of lists of at most $B$ coordinates to Boolean operations. Start with **any** Boolean operation of algebraic degree at most $d$ over $\mathbb F_2$ with no symmetric $k$-ary minor. Along **every** chain of $N$ ordinary minor maps starting there, some adjacent map sends a listed coordinate to a listed coordinate.

This is [bounded_degree_lists](Solution.lean) (claims in [Statement.lean](Statement.lean)). A minor map can identify inputs, permute them or add unused slots. There is no injectivity restriction. The lists depend on the operations, independently of the chain. The proof gives existence without a practical bound on $N$.

[boolean_pcsp_alternative](Solution.lean) gives an equivalent classification for finite Boolean promise templates with one uniform bound on the degrees of *all* positive-arity polymorphisms. Exactly one of the following holds.

* There is a symmetric polymorphism at every odd arity.
* The polymorphisms have bounded lists with the adjacent overlap property above.

Here the hypothesis uses the squarefree polynomial representation directly. [DegreeLE.low](Algebraic.lean) proves the implication to the iterated difference formulation used in the proof. A symmetric operation is a function of Hamming weight. A polymorphism takes any list of strict tuples coordinatewise to a weak tuple. In the first case a permutation of a sufficiently large symmetric operation moves its entire list off itself, excluding the second case.

## Relation to the decision problem

The classification supplies both sides of the decision dichotomy using established complexity transfers. [Brakensiek, Guruswami, Wrochna and Živný, Theorem 2](https://arxiv.org/abs/1907.04383) apply the combined basic LP and affine integer relaxation to symmetric polymorphisms of unbounded arities. In the other case [Banakh and Kozik, Theorem 3.1](https://arxiv.org/abs/2405.10774) give decision NP-hardness. Take $M\ge\max(B,N+1)$ there and use the first $N$ arrows of each injective chain. Empty lists may be padded to size one in positive arities. These complexity transfers are outside the Lean theorem.

In particular, missing symmetry on blocks of sizes $s,s+1$ rules out full symmetry at arity $2s+1$. The hard side therefore covers every missing width. [Peng and Wu, Table 1 and §8](https://hexagonmath.org/2612.01069v1) obtained the degree-four classification and part of degree five. Their anchored matching obstructs one method of making the intermediate readings symmetric. The proof here works on the scalar function at every degree. General Boolean templates without the uniform degree bound remain outside the result.

## Proof

### Disjoint realizations and small lists

[Tree](Tree.lean) describes a branching hierarchy of minors, related to the avoiding minors of Peng and Wu, §6.1. At a node one may choose any child and set all coordinates outside it to a common bit. The child's output must be independent of that bit. After any number of steps the original operation has the same output on the resulting input.

A joint table of boundedly many degree-bounded readings can be matched on a small support. Multiply the Boolean agreement indicators, then take a point of smallest weight where the product is nonzero. A coordinate difference and induction bound this weight in terms of the degree. This [auxiliary polynomial](Sparse.lean) compresses every realization of a fixed tree to boundedly many active coordinates.

If there are enough disjoint realizations one can combine them into a taller tree. Otherwise [Packing](Packing.lean) gives a small set meeting all realizations. Mark this set and the support of one compressed witness whenever available, at every height up to the cutoff. If an arrow has disjoint lists, a target witness pulls back to a source witness avoiding the marks. Thus a chain with no overlap forces a tall tree. The central claim is that sufficiently tall and wide trees force a symmetric minor.

### Two limiting translations

Suppose there were counterexamples of every height $n$, with branching $2+3^n(d+1)$. Follow a branch. At depth $i$ let $A_i$ flip the entire remaining subtree. Choose a small pulse $B_i$ supported there that has the same effect on the output as $A_i$ at every history of earlier moves. Each earlier depth contributes either no move, a flip or a pulse. There are at most $3^i$ histories, so the same auxiliary polynomial leaves an untouched child for the next step. See [Stage](Stage.lean), [Select](Select.lean) and [Run](Run.lean).

Take an ultrafilter limit of the counterexamples, obtaining a degree-bounded function on the product of their cubes. On functions of bounded degree form the operators $A,B$ by taking the coordinatewise limits of translation by $A_i,B_i$ as $i$ grows. The two operators need not commute. For either operator $T$, the defect $T-1$ lowers the degree. Products preserve this property, and Frobenius squaring gives period dividing $2^{d+1}$ for every word. [Translation](Translation.lean) proves this directly and turns the operators into permutations.

The defect argument adapts the method of raising errors through a filtration by prime powers in [Alpöge–Anonymous–Claude](https://math.mit.edu/~drew/alpoge-anon-claude/), in particular the checked reading-edition proof of [defectIdeal_le_sq_sup_p and its iteration](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/CoordinateModels/W/WittLiftsAndAdditivityDefects.lean#L118-L144). Here the filtration measures the drop of Boolean degree. For each fixed product, squaring its defect in characteristic two needs no commutativity between different operators. The auxiliary vanishing test and support reduction also draw on [the level elimination scheme](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/AuxiliaryPolynomials/A/AuxiliaryPolynomialLevelReduction.lean#L54-L85) and Peng and Wu's sparse table argument. All required facts are proved here.

Evaluate a word by applying it to the limiting function and reading at zero. Inserting $AA$ on the left has no effect, because two nested initial flips only change discarded default bits. On the right one may exchange $A$ and $B$ by agreement on earlier histories. Thus a trailing $C=A^{-1}B$ is invisible. [Left](Left.lean) and [Right](Right.lean) establish these identities for arbitrary words.

### A closed walk producing full symmetry

Fix a reference slot. A transition from slot $i$ to slot $j$ contributes $A^{x_i\oplus x_j}$. A pulse contributes $B^{x_i\oplus x_j}$ while keeping the reference at $i$. Reversing an edge with inverse label is realizable by an odd number of forward and backward traversals. Consequently $C$ also gives transitions. Let $t$ be the number of bits different from the reference, scaled by the inverse of $k$ modulo $2^{d+1}$. Opposite choices of reference replace $t$ by $1-t$ modulo this period.

Define
$$q(t)= A^{2t-1} B^{1-t} C^{2t-1} B^{-t},\qquad P(t)=q(t)^t B^t.$$

[Reflection](Reflection.lean) proves in a noncommutative group that
$$P(1-t)=A^{1-2t}P(t)C^{1-2t}.$$
When the reference bit is one, there is a leading $A$. The reflected expression then differs from the original by an even initial power of $A$ and a trailing power of $C$. Its readout therefore depends only on the weight of the input.

To implement $q$ controlled by a bit $v$ relative to the reference, traverse triangles. Each triangle contributes exponent $z+v-(z\oplus v)=2zv$ for another relative bit $z$. Summing and taking one inverse edge produces exponent $(2t-1)v$ on the way out using $A$ and on the way back using $C$. Between them perform the pulses at the new reference and finally undo the old pulses. This gives the identity when $v=0$ and exactly $q(t)$ when $v=1$. Multiplication over the controls and scaling give $q(t)^t$. See [Triangles](Triangles.lean), [Plan](Plan.lean) and [Readout](Readout.lean).

Finally [Projection](Projection.lean) and [Realize](Realize.lean) specialize the limiting walk with one choice of depths for all rows. At a transition the remaining coordinates change from one projection to another. At a pulse the changed coordinates leave the active subtree before the next move. Each finite input coordinate therefore reads one actual input slot. Specializing the outer limit supplies a single finite symmetric minor, contradicting the counterexample assumption.
