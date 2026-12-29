# A bound of 2.209ⁿ for recovering pairs

Let $\mathcal A,\mathcal B$ be two families of subsets of an $n$-element
set. Suppose that over **all** pairs, $A\setminus B$ determines $A$ and
$B\setminus A$ determines $B$. Then

$$
|\mathcal A|\,|\mathcal B|\le (2209/1000)^n.
$$

[Statement.lean](Statement.lean) gives the definition of recovering and [Solution.lean](Solution.lean) (via [Bound.lean](Bound.lean)) proves `recovering_pair_bound` and `recovering_pair_bound_nat`. The
latter is the integer inequality after clearing denominators. Empty families
and $n=0$ are included. Complementary subcubes give product $2^n$, the
conjectured optimum in Simonyi's sandglass problem.

## Comparison

[Mond, Souza and Versteegen](https://arxiv.org/abs/2508.21819) separated
the bounds on recovering and cancellative pairs.
[Fang and Huang](https://arxiv.org/abs/2609.01483) proved the sharp
base $9/4$ for cancellative pairs using a noisy union.
[Costa](https://arxiv.org/abs/2610.03851) obtained $2.23949$ for recovering
pairs. The [Agentic Information Theory problem page](https://www.gokhanmergen.com/agentic-information-theory/problems/sandglass-conjecture.html)
also lists two unverified attempts, with bases $2.2368$ (December 12,
2026) and $2.2257$ (December 13). The former combines a projection argument
and a noisy union with an independent-law comparison. The latter optimizes
the prefix order in an entropy argument.

Here the two directed differences and the noisy union are coupled at the
level of the **same conditional bit probabilities**. Two independent draws
from one conditional family let us charge the residual uncertainty of the
other family to coordinates avoided twice. The conditional mask entropies
are also estimated at these bit probabilities. The proof in Lean uses no
external combinatorial bounds.

## Coupling

Use natural logarithms and binary entropy $h$. Assume both families are
nonempty. Put $\lambda=13/7$ and scale the positive matrix
$(1+\lambda)^{n-|A\cup B|}$ by row and column factors $u_A,v_B$ to make
both marginals uniform. [Scaling.lean](Scaling.lean) proves existence by
minimizing total mass subject to each product of factors being one and
then normalizing. Each vacant coordinate enters a mask $C$ independently
with probability $13/20$. Equivalently, the joint mass is

$$
u_A v_B \lambda^{|C|} \mathbf 1_{C\cap(A\cup B)=\varnothing}.
$$

Thus $A,B$ are independent given $C$. At coordinate $i$ let $a,b$ be
their respective absence probabilities given the mask. Write $E_i f$
for the expectation of $f(a,b)$ times the indicator of $i\notin C$.
The ratio of the mass of a mask with $i$ inserted to its original mass
is $\lambda ab$. Consequently, with $p,q$ the respective probabilities
of $i$ in the directed differences and $z$ its probability in $C$,

$$
E_i(1+\lambda ab)=1,\qquad
p=E_i((1-a)b),\quad q=E_i((1-b)a),\quad z=E_i(\lambda ab).
$$

For the unconditional absence probabilities $u,v$,
$u-v=q-p$ and $u+v=p+q+40z/13$. See [Coupling](Coupling.lean),
[Slices](Slices.lean) and [Linear](Linear.lean).

## Three estimates for the same law

Put $R=\log(|\mathcal A|\,|\mathcal B|)$, $K=H(A\mid C)+H(B\mid C)$ and
$V=H(A\setminus B\mid A,C)+H(B\setminus A\mid B,C)$.

1. [Packing](Packing.lean) gives $R+V\le\sum_i[h(p)+h(q)]$ since each
   difference identifies its first set. To bound $K-V$, fix $C$ and
   draw $A,A'$ independently of each other and of $B$ under this
   conditioning. Given $A$ and $A\setminus B$ we know $B$ inside $A$.
   To learn $B$ it suffices to learn $B\setminus A'$. Hence only bits
   outside **both** $A$ and $A'$ need be sent. Subadditivity and
   averaging give

   $$K-V\le\sum_i E_i[a^2 h(b)+b^2 h(a)].$$

   The one-draw version gives $K\le\sum_i E_i[a h(b)+b h(a)]$.
   Both are in [Projection](Projection.lean).
2. The chain rule gives
   $R=2H(C)+K-H(C\mid A)-H(C\mid B)$.
   Lower bound $H(C\mid A)$ by the sum of the bit entropies conditioned
   on $A$ and all other bits of $C$. If $A$ avoids $i$, the conditional
   insertion odds are $\lambda b$, otherwise zero. Pairing masks before
   and after insertion gives
   $H(C\mid A)\ge\sum_i E_i[a\phi(\lambda b)]$ for
   $\phi(t)=(1+t)\log(1+t)-t\log t$, and likewise with roles exchanged.
   See [SubsetEntropy](../../Core/InformationTheory/SubsetEntropy.lean) and [Noise](Noise.lean).
3. [Comparison](Comparison.lean) uses nonnegative relative entropy of the
   independent uniform law with respect to the scaled joint law. Their
   marginals agree, so the row and column costs cancel. This yields
   $R\le H(C)+K+\sum_i[z\log\lambda-uv\log(1+\lambda)]$.

## Checking the scalar bound

Combine the three estimates with weights $0.212,0.488,0.300$.
The coefficient of $K-V$ is $0.212$ and that of the remaining $K$
is $0.576$. Use $H(C)\le\sum_i h(z)$ and entropy tangents at
$0.195$ for $p,q$ and $0.307$ for $z$. Keeping a quadratic remainder
in the first two tangents absorbs $(p-q)^2/4$ in the estimate

$$
uv \ge \tfrac23(u+v)-\tfrac49-\tfrac14(p-q)^2.
$$

[Aggregate](Aggregate.lean) and [Linear](Linear.lean) reduce the cost of
a coordinate to at most
$0.699890+0.090619(p+q)+0.578565z+E_i[L(a,b)+L(b,a)]$ where

$$
L(a,b)=(0.576a+0.212a^2)h(b)-0.488a\phi(\lambda b).
$$

[Mesh](Mesh.lean) and [Certificate](Certificate.lean) prove that the
last three terms sum to at most $0.092649$. Substitute the expressions
for $p,q,z$ and use $E_i(1+\lambda ab)=1$. On each interval of a 36-knot
mesh, bound $h$ above by a tangent and $\phi$ below by a chord.
The resulting comparison is separately convex, so all pairs of endpoints
suffice. [DyadicLog](../../Core/InformationTheory/DyadicLog.lean) justifies integer checks of both directions
of the log bounds by repeated squaring with downward rounding.
The Lean kernel checks the data and the interpolation argument.
Finally $0.699890+0.092649\le\log(2.209)$.
