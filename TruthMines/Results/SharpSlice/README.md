# The sharp slice-rank loss under scalar extension

Fix a finite field $F$, its algebraic closure $E$, and an order $d\ge2$.
The best constant in

$$
 \operatorname{srk}_F(T)\le C\,\operatorname{srk}_E(T_E)
$$

is **exactly $d/2$**, even for tensors with the same dimension in every slot.

## New lower bound

[Statement.lean](Statement.lean) states and [Solution.lean](Solution.lean) (via [Sharp.lean](Sharp.lean)) proves that for every $n\ge1$, with $L=dn$,
there is a scalar $d$-tensor over $F$ of format $L^2\times\cdots\times L^2$
satisfying

$$
 \operatorname{srk}_F(T)\ge L^2-dL,\qquad
 \operatorname{srk}_{E}(T_E)\le L(2n+1).
$$

The same upper bound holds over **every** finite extension of degree
divisible by $L$. The ratio of the two bounds is $d(n-1)/(2n+1)$.
The theorem `sharp` quantifies directly over all real $0\le c<d/2$,
producing a tensor with $\operatorname{srk}_F(T)>c\operatorname{srk}_E(T_E)$.
This establishes optimality as a supremum. There is no claim of attainment.

## Matching literature bound

For perfect fields, [Derksen, Theorem 2.5](https://arxiv.org/pdf/2002.08435#page=7)
gives invariance of $G$-stable rank under extension and
[Proposition 4.9](https://arxiv.org/pdf/2002.08435#page=16) gives the
comparison with slice rank. Together with the upper bound on $G$-stable
rank by slice rank this gives $C=d/2$, as recorded in
[Chen and Ye, Remark 5.5, (22)](https://arxiv.org/pdf/2409.04034v4#page=19).
This upper bound is from the literature. Lean verifies the matching lower
bound independently. The perfect-field hypothesis applies to every ground
field considered here.

This concerns ordinary slice rank. Extension invariance for *asymptotic*
slice rank in [Barez](https://hexagonmath.org/pdf/2612.01299v1#page=2) is compatible with
the result. The unbounded losses for imperfect fields in
[InseparableSlice](../InseparableSlice/README.md) do not apply to finite fields.

## Proof

[SliceRank.lean](../../Core/Algebra/SliceRank.lean) defines rank as the minimum sum of codimensions
of input subspaces on whose product the multilinear form vanishes. This
is the usual slice rank. A slice decomposition gives such a product by
intersecting kernels of the linear factors in each slot. Conversely, in
bases adapted to the subspaces, every nonzero coefficient uses an outside
basis index. Grouping by the first such slot and its outside index gives
at most the sum of codimensions many slices.

Use the output span of the [cyclic cover construction](../CyclicCover/README.md)
with **all $d$ slots as inputs**. It provides a vector-valued multilinear
map $B$ with few common ground zeros, and a product of large subspaces
of common zeros over the splitting field. We need a single scalar form
in this span whose ground slice rank is still large. Counting the common
zeros alone only controls simultaneous vanishing. To pass to a single
form, average a signed sum.

Write $q=|F|$ and $w(t)=q\,1_{t=0}-1$. For any product $U$ of subspaces,
let $M(T,U)=\sum_{x\in U}w(T(x))$.

1. For a linear form the sum of $w$ is nonnegative, and is zero if the
   form is nonzero. See [Orthogonality.lean](Orthogonality.lean).
2. Enlarging one subspace can only increase $M$. Indeed, summing first
   over a different slot expresses the increment as a sum of nonnegative
   contributions via the slotwise partial functionals in
   [SliceRank.lean](../../Core/Algebra/SliceRank.lean). A vanishing product of cost $r$
   therefore implies $M(T,\mathrm{full})\ge(q-1)q^{dL^2-r}$. See [Mass.lean](Mass.lean).
3. For a uniform linear functional $c$, the expected full sum of
   $c\circ B$ equals $(q-1)$ times the number of common zeros of $B$.
   [Projection.lean](Projection.lean) and [Lower.lean](Lower.lean)
   select a functional whose sum is at most that average. The cyclic
   cover count bounds the number of zeros by
   $2^{dL}q^{dL^2-L^2}$, giving $r\ge L^2-dL$.
4. Over the splitting field, the first $w_j=\max(2n-j,0)$ Frobenius
   coordinates at each vertex $j$ are linear functionals. Their joint
   kernels give a product of subspaces of total cost at most $L(2n+1)$.
   [Upper.lean](Upper.lean) checks that the entire output span vanishes
   there, so the chosen scalar form does too.
