# Irrational geometric phases in complete mutually unbiased bases

Suppose $d\equiv 2\pmod 4$ and none of $d,2d,3d,6d$ is a square. This
includes 10, 14, 22, 26, 30 and every $2p$ with $p$ prime and $p\ge5$.
Let $x$ be **any** ray of a complete set of $d+1$ complex mutually
unbiased orthonormal bases in dimension $d$. There are rays $y,z$
from two other, distinct bases for which the normalized Bargmann invariant

$$
b(x,y,z)=d^{3/2}\langle x,y\rangle\langle y,z\rangle\langle z,x\rangle
$$

has modulus one and lies outside $\mu_\infty\,\mathbb Q(i)$. Thus it has
infinite order, and even rotating it through any rational multiple of
$\pi$ cannot make both coordinates rational. Changing the unit
representative of any ray leaves the three-point product unchanged.

[Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean)) proves this as `complete_mub_irrational_phase`.
The stronger `marked_ray_irrational_phase` only needs the $d$ bases
outside $x$ and the single vector $x$ unbiased to them. Both use
Mathlib's `OrthonormalBasis` and the usual complex inner product, with
unbiasedness expressed as $d|\langle u,v\rangle|^2=1$.

## Scope and comparison

[McNulty and Weigert, Problem 1.1 and Conjecture 1.1](https://doi.org/10.22331/q-2026-04-01-2051)
ask about complete families outside prime-power dimensions. The
existence question stays open in the dimensions above. The result
excludes, all at once, every construction in which the normalized
transition entries between all bases can be chosen in
$\mu_\infty\mathbb Q(i)$, even with no bound on orders or denominators.
It suffices to control just the triangles through one ray. Conversely,
given such control, phasing the other rays towards that ray puts the
normalized transitions among them in the same group.

The distinction between two uses of the Butson condition matters here.
In the terminology of [Kharaghani, Pender, Van’t Land and Zaitsev, §2](https://hrcak.srce.hr/file/450588),
the normalized *products* between unbiased Butson matrices are also
Butson matrices. Their constructions concern square orders. In the
weaker coordinate restriction discussed by [McNulty and Weigert, §§7 and 9](https://arxiv.org/abs/2410.23997),
the entries relative to one reference basis are roots of unity after
scaling. This alone gives no such hypothesis on all the other
transitions. Our proof does not exclude that entire weaker class.

[Yang, Liu, Li and Deng](https://arxiv.org/abs/2611.21188) rule out the
Fourier pair and a triple of product bases in a complete set in
dimension ten. Here neither a prescribed pair nor a tensor decomposition
is needed. Their [dimension-seven classification](https://arxiv.org/abs/2612.23626)
studies local valuations of dephased two-basis cross-ratios. Our
restriction concerns the cyclic products of *three* bases across an
infinite family of dimensions.

## Proof

1. **Eliminate the coordinates.** Set $q=\sqrt d$. Replace each of
   the $d^2$ external unit vectors $y$ by $q\langle y,x\rangle y$.
   The Gram matrix $G$ of the resulting vectors satisfies
   $G^2=dG$ and $G\mathbf1=d\mathbf1$ by resolution of the identity.
   The off-block entries of $b=q(G-I)$ are the invariants above.
   Assume they all have the forbidden form. Write
   $mb_{ij}=\zeta_{ij}(a_{ij}+i c_{ij})$ with $a_{ij},c_{ij}$
   integers, $a_{ij}^2+c_{ij}^2=m^2$, and a common odd $m$.
   Oddness follows by halving any even hypotenuse and both legs.
   Take $\zeta=0$ within each block. All other $\zeta$ have orders
   dividing some common $N$ divisible by 24. Only $q$ and the entries
   of $b$ have to be algebraic. See [Bases](Bases.lean),
   [Coordinates](Coordinates.lean), [Algebraic](Algebraic.lean) and
   [Transfer](Transfer.lean).

2. **Choose conflicting twists.** Every Galois conjugate of $G$
   remains Hermitian. Each rational circle factor goes to itself or
   its conjugate, and each nonzero root remains on the circle. An
   automorphism fixing the 24th roots negates $q$. Indeed, if no such
   automorphism existed, successively removing the stabilizers of
   $i,\sqrt2,\sqrt{-3}$ would make $q$ times a subproduct rational,
   violating the square-class hypotheses. Let $a$ be its exponent on
   the $N$th roots.

   For $r=2,4$ take a unit $k$ modulo $N$ with $k=r-1\pmod 8$.
   At each odd prime dividing $N$ take $k=1$ unless $a=-1$ modulo
   that prime, in which case take $k=2$. This latter case cannot
   occur at 3. Both $(k+1)/r$ and $(ak+1)/r$ are then units.
   Invert the first to get $v$ and form the pair of exponents
   $(kv,v)$. Repeat with $ak$. The sums are $r$ modulo $N$.
   Lift the two pairs to automorphisms $(\sigma,\tau)$ and
   $(\sigma',\tau')$ using the same ratio automorphism in the second
   pair composed with the sign reversal. Thus
   $\sigma(q)\tau(q)=-\sigma'(q)\tau'(q)$.
   At $r=2$ both exponents of each pair are 1 modulo 4.
   At $r=4$ the exponents are opposite modulo 4. In both pairs the
   entrywise products of conjugates of $b$ therefore equal $b_{ij}^2$
   for $r=2$ and $\zeta_{ij}^4$ for $r=4$.
   See [Quadratic](Quadratic.lean), [Powers](Powers.lean),
   [Residues](Residues.lean), [Opposite](Opposite.lean) and
   [Rotated](Rotated.lean).

3. **Force equality in a Hilbert-space estimate.** Put
   $H_\sigma=G^\sigma-J/d$, with $J$ all ones, and
   $P=H_\sigma H_\tau^{\mathsf T}$. The diagonal entries of $P$
   are the row sums of the entrywise products in step 2 divided by
   $\sigma(q)\tau(q)$. They change sign for the other pair.
   Each centered frame squares to $d$ times itself. Cyclicity of
   trace gives $\operatorname{tr}(P^*P)=d^2\operatorname{tr}(P)$.
   The two nonnegative squared norms add to zero, so both matrices
   vanish. In every row we have $\sum b_j^2=\sum\zeta_j^4=0$.
   See [Frame](Frame.lean) and [Vanishing](Vanishing.lean).

4. **Read the Witt carries.** Set $S_r=\sum_j(mb_j)^r$ in one row.
   Then $S_1=m(d-1)q$ and $S_2=0$. Each $(a+ic)^2$ is $m^2$
   modulo 2, so $(a+ic)^4$ is $m^4$ modulo 4. Hence $S_4$ is a
   multiple of 4 in the algebraic integers. The sum of the
   Teichmüller lifts of $mb_j$ has first three 2-typical ghost
   components $S_1,0,S_4$. If the next two Witt coordinates are
   $u,v$, then $S_1^2+2u=0$ and $S_1^4+2u^2+4v=S_4$.
   Thus $3S_1^4=2S_4-8v$ is a multiple of 8. This would make the
   integer $3m^4(d-1)^4d^2$ divisible by 8, impossible since $m$ is
   odd and $d=2\pmod 4$. See [Ghost](Ghost.lean).

## Arithmetic sources

The proof adapts two ideas from the [Alpöge–Anonymous–Claude suite](https://math.mit.edu/~drew/alpoge-anon-claude/).
The checked reading edition's
[Witt lifts and additivity defects](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/CoordinateModels/W/WittLiftsAndAdditivityDefects.lean)
sends a formal multiplicative generator to its Teichmüller lift and
tests divisibility of additive defects in Witt coordinates. Here the
input is a row of phases and only two carries in characteristic zero
are needed. The use of a Galois-twisted Gram lower bound draws on
[Galois vanishing-weight Gram bounds](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/AuxiliaryBounds/G/GaloisVanishingWeightGramBounds.lean).
The finite centered trace identity, the two-ratio choice and their
combination with the ghost equations are proved here. No external
proof suite is imported.
