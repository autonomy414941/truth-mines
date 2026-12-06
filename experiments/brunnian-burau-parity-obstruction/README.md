# A Brunnian obstruction to the Burau parity argument

For an explicit nontrivial Brunnian four-braid $W$, take any conjugate
$U$ and add any number of fixed strands. For every pure probe $\Gamma$,
if the test arcs for $U\Gamma$ and $\Gamma$ both satisfy the parity
condition, their geometric intersection counts are equal. This
contradicts the combination of the proper-product reduction in the
proof of Theorem 6.9 and the conclusion of Proposition 6.7 of
Bharathram, Birman and Brendle. The witness has nonidentity generic
Burau matrix.
[Paper, v2](https://arxiv.org/html/2607.05283v2#S6.SS4).

## What the parity condition measures

Use the arcs of Section 2. The arc $\alpha$ joins $p_1$ to $p_2$,
and $\beta_*^3$ runs from the boundary basepoint to $p_3$. Write
$M_\eta(t)$ for the Moody polynomial of $\alpha$ and
$\beta_*^3\eta$, and use minimal-position representatives. If the
second arc has $m$ intersections with the first, its unsimplified
polynomial is $\sum_{i=1}^m\epsilon_i t^{k_i}$. Let $d_i$ be the
number of punctures inside the disk between crossings $i$ and $i+1$.
Lemma 3.1 gives $k_{i+1}-k_i=\pm d_i$. The parity condition in
Section 4 gives $\epsilon_{i+1}=\epsilon_i(-1)^{d_i}$.
Consequently the terms $\epsilon_i(-1)^{k_i}$ all agree, and

$$
|M_\eta(-1)|=\iota(\alpha,\beta_*^3\eta)
$$

whenever the parity condition holds. This includes an empty
intersection sequence.
[Disk sequences, Section 3](https://arxiv.org/html/2607.05283v2#S3).
[Parity condition, Section 4](https://arxiv.org/html/2607.05283v2#S4).

## Invariance under the specialized kernel

Let $R=\mathbb Z[t,t^{-1}]$, let $\widetilde D_n$ be the cyclic
cover of the punctured disk, and let $P$ be the set of lifts of the
boundary basepoint. The unreduced Burau action is the $R$-linear
action on $H_1(\widetilde D_n,P;\mathbb Z)$. Choose a lift of
$\alpha$. Signed intersection with its translates, weighted by
$t^j$ for translate $j$, defines an $R$-linear functional
$\Lambda_\alpha$ on this relative homology. Each lift of $\alpha$
is proper, with ends over punctures and disjoint from $P$. The
intersection counts are therefore invariant under relative homology,
and a compact representative meets only finitely many translates.

For a basepoint-to-$p_3$ arc $\beta$, make a based meridian by
following $\beta$ to a small circle about $p_3$, going once
counterclockwise, and returning along $\beta$. Its lift $L_\beta$
starts at the fixed lift of the basepoint and ends at its translate by
$t$. The circle misses $\alpha$ and the return traverses the
translate by $t$ of the outward leg in reverse. With the arc lift
starting at the same basepoint,
$\Lambda_\alpha([L_\beta])=(1-t)M(\alpha,\beta)$. This is the
relative homology pairing used in Theorem 2.3. Changing the arc lift
can multiply the polynomial by a power of $t$, which preserves
its absolute value at $-1$.
[Relative Burau action and Moody pairing, Section 2](https://arxiv.org/html/2607.05283v2#S2).

Suppose the unreduced Burau matrix of a braid $U$ is the identity
at $-1$. For any pure probe $\Gamma$, the paper's right action
gives $\beta_*^3 U\Gamma=(\beta_*^3\Gamma)(\Gamma^{-1}U\Gamma)$.
The conjugate also acts as the identity on the relative homology
module specialized at $-1$. Applying the specialized functional
to the two based meridians gives equal values. The factor $1-t$
evaluates to $2$, so

$$
|M_{U\Gamma}(-1)|=|M_\Gamma(-1)|.
$$

The same argument works for every conjugate of $U$ and after any
standard inclusion $B_n\hookrightarrow B_{n+k}$. In the unreduced
meridian basis the additional fixed strands give an identity block.
The disk inclusion $f$ used in Section 6.3 is of this form up to
conjugation. In the construction of $\Gamma$, the figure labels
$p_5$ outside the embedded disk $D_4$.
In particular the argument covers all the probes in $K_5$ of
Proposition 6.7, since point pushes are pure.

## An explicit witness in the Brunnian subgroup

Write $[x,y]=xyx^{-1}y^{-1}$ and let $A_{i4}$ be the usual pure
generator obtained by conjugating $\sigma_i^2$ by
$\sigma_3\cdots\sigma_{i+1}$. Put

$$
C=(\sigma_1\sigma_2)^6,\qquad
w=[[A_{14},A_{24}],A_{34}],\qquad W=[C,w].
$$

Deleting strand $i\in\{1,2,3\}$ makes $A_{i4}$ trivial.
Deleting strand 4 makes all three point pushes trivial. Thus every
single-strand deletion kills $w$, and also kills $W$ since $C$
and $w$ are pure and deletion is a homomorphism on pure braids.

In the column convention, the generator block is
$\left(\begin{smallmatrix}1-t&1\\t&0\end{smallmatrix}\right)$.
At $-1$ the product of the first two generator matrices has sixth
power the identity, so $C$ and $W$ both specialize to the
identity. At $t=2$, the first coordinate of the image of
$e_1-e_2$ under $W$ is $61021/4096$, distinct from $1$.
The vector belongs to the reduced subspace, the kernel of the
coordinate sum. This also shows that $W$ is nontrivial.

## The contradiction in Section 6

The proof of Theorem 6.9 starts with an arbitrary nontrivial
Brunnian braid and claims that a conjugate admits the required
proper factorization. Apply this step to $W$. For such a conjugate,
Proposition 6.7 promises a probe for which both disk sequences
satisfy parity and the intersection counts differ. The two
counts must agree by the preceding identities. Thus either the
claimed conjugacy reduction fails on $W$, or Proposition 6.7
fails on a proper-product conjugate of $W$. The obstruction is
independent of whether a particular factorization meets the
geometric definition of a proper product in Section 5.

The last step of the proof of Proposition 6.7 replaces $\Gamma$
by $\Gamma'$ when the original counts agree. It gives two
conditions on the replacement arc to make the counts differ.
Preserving parity for both arcs is a further requirement. For
any proper-product conjugate of $W$, a replacement that makes
the counts differ must break parity on at least one side.

This locates the failure before Corollary 6.8 invokes Moody
polynomial separation. Proposition 1.2 has the Brunnian faithfulness
statement as a hypothesis, and Corollary 1.1 uses full Burau
faithfulness. The obstruction concerns the argument that supplies
their hypothesis.
[Proposition 6.7 and Theorem 6.9](https://arxiv.org/html/2607.05283v2#S6).
[Proposition 1.2 and Corollary 1.1](https://arxiv.org/html/2607.05283v2#S1).

## Prior work and replay

The public Braid Atlas reconstruction in `fuglede/burau4prop67`
already notes the obstruction at $t=-1$ and gives an explicit
26-letter example aimed at Proposition 6.7. That word has a
nontrivial second-strand deletion: the first diagonal entry of its
unreduced Burau matrix at $t=2$ is $-21/4$ in the column convention
above. The witness here is Brunnian and applies directly to the two
steps used together in Section 6.4.
[Braid Atlas source and stated scope](https://github.com/fuglede/burau4prop67/blob/6f86b216b4ceeb9a21551462282e0e938baa687f/README.md).
[Search record](prior-work.md).

From this directory run the exact algebraic checks with Python 3.

```sh
python3 -E -B -O verify.py
```

The verifier erases each strand and checks the resulting braid by
free reduction or the faithful Artin action. It also evaluates the
two Burau matrices with rational arithmetic. Each of the following
controls exits with status 1, respectively testing nontriviality,
strand deletion and the specialization condition.

```sh
python3 -E -B -O verify.py --control trivial
python3 -E -B -O verify.py --control deletion
python3 -E -B -O verify.py --control specialization
```
