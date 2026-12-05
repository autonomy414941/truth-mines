# Spherical structures from fusion rules

Every fusion category with the fusion rules of $\mathrm{PSU}(2)_k$ is
spherical. This removes the pivotality hypothesis from the even-level
$\mathrm{SO}(3)$ classification in Etingof and Ostrik's *On semisimplification
of tensor categories*, Theorem A.3, and answers Remark A.4(ii). It also
settles the $k=12$ hypothesis in Vercleyen and Slingerland's census of
complex multiplicity-free fusion categories through rank seven.
[Classification, Theorem A.3 and Remark A.4](https://arxiv.org/pdf/1801.04409)
· [Census, §5.2](https://doi.org/10.1007/s00220-026-05705-2)

Sphericality also holds for every categorification of a finite parity
subring of a product of $\mathrm{SU}(2)$ fusion rings. This includes the
finite $\mathrm{SO}(4)$-type rules in Copeland and Edie-Michell's pivotal
classification. The proof uses an adjoint-subcategory criterion and one
lifted square per grading component. [Graded extensions](GRADED-EXTENSIONS.md)

Sébastien Palcoux excluded complex fusion categorifications of
$\mathrm{FR}^{9,0}_{38}$ ($R9\_1\_41$) in October 2026 using sphericalization,
signed associativity and formal codegrees. This is the ring Vercleyen and
Slingerland singled out as a possible source of a nonpivotal category of
rank at most nine. We give a shorter proof of the sphericality step via
categorical square normalization and a rank-18 calculation over
$\mathbb F_2$. The characteristic-zero conclusion follows by descent to
the complex case.
[Census, Remark 4.3](https://doi.org/10.1007/s00220-026-05705-2)
· [AnyonWiki multiplication table](https://anyonwiki.github.io/pages/FRPages/FR_9_1_0_38.html)
· [Palcoux, rank-nine proof, 23 October 2026](https://github.com/sebastienpalcoux/grothendieck-ring-classification/blob/65605b45ba03026280f2bdc8b886ee1d40e324d3/evidence/rank9_rank10_m1_20261023/work/rank9_bridge/proof.tex)

We work over an algebraically closed field of characteristic zero.
The conclusions concern these fusion rules and leave ENO Conjecture 2.8
open in general.
[ENO, *On fusion categories*](https://arxiv.org/abs/math/0203060)

## Choosing lifts in the sphericalization

Write $F:\widetilde{\mathcal C}\to\mathcal C$ for the canonical
sphericalization. In the pair construction, a lift of a simple $Y$ is
$(Y,f)$ where $f:Y\to Y^{**}$ satisfies the fourth-dual compatibility.
On a simple $Y$, one can rescale any isomorphism $Y\cong Y^{**}$ to
satisfy this compatibility by taking a square root in the ground field.
There are two possibilities $f,-f$. Tensoring with the central invertible
sign object $\varepsilon$ interchanges the two lifts and
$\varepsilon^2\cong\mathbf 1$. Indeed, $\varepsilon$ is the unit with the
negative of its unit isomorphism, so either left or right tensoring by it
changes $f$ to $-f$ via the unit constraints. The two lifts have opposite
nonzero spherical dimensions. If $Y$ is self-dual, both lifts are
self-dual since the dual must have the same spherical dimension.
[EGNO, *Tensor Categories*, Definition 7.21.9, Corollary 7.21.10
and Proposition 7.21.14](https://math.mit.edu/~etingof/egnobookfinal.pdf)

Suppose $A$ occurs in $B\otimes B^*$ and $B^*\otimes Y$ is multiplicity-free
for every simple $Y$. Choose a lift $\widetilde B$ and a lift $\widetilde A$
occurring in $\widetilde B\otimes\widetilde B^*$. For any lift
$\widetilde Y$, put $W=\widetilde B^*\otimes\widetilde Y$. Each simple of
$\mathcal C$ occurs at most once in $F(W)$, so $W$ and
$\varepsilon\otimes W$ have disjoint simple supports. By rigidity
and the centrality of $\varepsilon$,
$$
\operatorname{Hom}(\varepsilon\otimes\widetilde Y,
      \widetilde B\otimes\widetilde B^*\otimes\widetilde Y)
\cong \operatorname{Hom}(\varepsilon\otimes W,W)=0.
$$
Every summand over $Y$ in $\widetilde A\otimes\widetilde Y$ is therefore
isomorphic to $\widetilde Y$. This holds for both choices of $\widetilde Y$.

In what follows, a collection containing the tensor unit and one lift
of each simple gives a spherical structure if it is closed under
duals and the simple summands of tensor products. Its additive span is
a full spherical fusion subcategory. The restricted $F$ is a tensor
equivalence because it is bijective on simple classes and induces
isomorphisms on their morphism spaces.

## A tree criterion and the even-level classification

**Theorem.** Let $A$ be a self-dual simple such that each $A\otimes Y$ is
multiplicity-free. Form its left fusion graph on all the simples, with an
edge from $Y$ to $Z$ when $Z$ occurs in $A\otimes Y$. Assume that deleting
the loops leaves a tree. If there is a loop, assume also that some simple
$B$ satisfies the hypotheses of the preceding argument for $A$.
Then $\mathcal C$ is spherical.

Choose $\widetilde A$ as above if there are loops. In the loopless case
either lift works. Root the tree at the tensor unit and choose its unit
lift. For each edge to a child, choose the lift of the child occurring
in $\widetilde A$ tensored with the chosen lift of the parent.
Multiplicity one makes this unique. The edge from the unit to $A$
selects $\widetilde A$. If $A$ is the unit, the connected graph has
only one vertex and the result holds directly.

Since $\widetilde A$ is self-dual, rigidity gives the reverse edge
between the same chosen lifts. The loop argument gives the corresponding
closure at each loop. Thus tensoring on the left by $\widetilde A$
preserves the chosen collection. Each chosen lift occurs in a tensor
power of $\widetilde A$, by its path from the root, and every summand
of every power is a chosen lift, by induction. Powers of the same
self-dual object are self-dual and closed under tensoring, so their
simple summands give the required spherical subcategory.

**Application.** The $\mathrm{PSU}(2)_k$ labels are
$0,2,\ldots,2\lfloor k/2\rfloor$. The product of labels $a,b$ contains,
with multiplicity one, the labels from $|a-b|$ to
$\min(a+b,2k-a-b)$ in steps of two. For $A=2$ the off-diagonal graph is a
path. At $k=2$ there are no loops. At $k\ge3$ one has
$2\subset 2\otimes 2$, so take $B=A$. At $k=0,1$ only the unit occurs.
For $k\ge3$ the resulting pivotal structure is unique. Any tensor
automorphism of the identity acts by a scalar $u_A$ on $A$. The
inclusion $A\subset A\otimes A$ gives $u_A=u_A^2$, so $u_A=1$ and
generation by $A$ forces every scalar to be one.

For $k=2\ell$ with $\ell>2$ these are exactly the rules of $K_\ell$
in Theorem A.3. Its classification by $\operatorname{Rep}(SO(3)_q)$
therefore applies without a pivotality hypothesis over the same
algebraically closed field of characteristic zero as in Appendix A.
Level four and the odd levels are
already covered by the classifications cited in Remark A.4.
The graph argument does not need a choice of braiding or associator
data. The same tree proof with the label $1$ applies to the loopless
$\mathrm{SU}(2)_k$ path.
[Etingof and Ostrik, Appendix A](https://arxiv.org/pdf/1801.04409)

## Associativity modulo four

Palcoux uses the signed Grothendieck ring of the sphericalization in
studies of sphericality in ranks four and six. The square normalization
in rank four follows from associativity by comparing
$\sum_k t_{iik}t_{jjk}$ with $\sum_k t_{ijk}^2$ when
$|t_{ijk}|=n_{ijk}$. That comparison also works in higher rank. We use
the categorical argument above for the same normalization, then solve
a binary system for the remaining signs.
[Palcoux, rank four, Lemma 2.3](https://hexagonmath.org/pdf/2611.00645v1#page=5)
· [Rank six, §2.2](https://hexagonmath.org/pdf/2611.01078v2)

Suppose that all simples are self-dual and every fusion multiplicity
is zero or one. For each simple $X$ occurring in a square, fix one
simple $B$ with $X\subset B\otimes B$ and choose $\widetilde X$ in
$\widetilde B\otimes\widetilde B$. Both lifts of $B$ give the same
square because $\varepsilon$ is central and $\varepsilon^2\cong\mathbf 1$.
Now let $Y$ be any simple with $X\subset Y\otimes Y$. Rigidity gives
$Y\subset X\otimes Y$. Apply the lift argument with $A=X$ and the
fixed $B$. It gives $\widetilde Y\subset\widetilde X\otimes\widetilde Y$
for either lift of $Y$. Rigidity and self-duality upstairs give
$\widetilde X\subset\widetilde Y\otimes\widetilde Y$.
For a simple that occurs in no square, choose either lift. This rule
selects the tensor unit lift for the unit, by rigidity upstairs.

Let $n_{ijk}$ be the ordinary tensor multiplicity of $k$ in $ij$.
The signed tensor multiplicity $t_{ijk}$ is zero when $n_{ijk}=0$.
When $n_{ijk}=1$, it is $+1$ if the chosen lift of $k$ appears
in the product of the chosen lifts of $i,j$, and $-1$ if the other
lift appears. These are the structure constants in
$K_0(\widetilde{\mathcal C})/([\varepsilon]+1)$, which is free over
$\mathbb Z$ on the chosen lifts since multiplication by
$[\varepsilon]$ pairs the original basis elements. In particular
they are associative. The constants are symmetric in $i,j,k$:
dualizing reverses the order of the factors since all lifts are
self-dual, and rigidity exchanges an output with an input.
The square normalization forces $t_{ijk}=+1$ on every supported
triple with a repeated entry. Triples containing the unit are
also normalized.

On each supported triple write $t_{ijk}=1-2b_{ijk}$ with
$b_{ijk}\in\{0,1\}$. The normalized bits are zero. For four labels
$a,b,c,d$ the coefficient of $d$ in $(ab)c$ is
$\sum_m t_{abm}t_{cdm}$. Each product of two nonzero terms is
$1-2(b_{abm}+b_{cdm})$ modulo four. Unsigned associativity gives
equal constant terms for all three pairings. Thus the binary linear
form
$$
L(ab,cd)=\sum_{m:\,n_{abm}=n_{cdm}=1}(b_{abm}+b_{cdm})
$$
must satisfy $L(ab,cd)=L(ac,bd)=L(ad,bc)$ in $\mathbb F_2$.
If the resulting system on the unnormalized bits has full column
rank, every sign is positive. The chosen lifts then give the full
spherical fusion subcategory described above.

### The ring singled out by the pivotal Drinfeld center criterion

For $\mathrm{FR}^{9,0}_{38}$ the system has 18 unnormalized bits and
rank 18. The exact checker reads the AnyonWiki table, validates the
multiplicities, the unit, self-duality, symmetry, and unsigned
associativity, then builds the two pairing comparisons for every
multiset of four labels and performs elimination over $\mathbb F_2$.
Consequently any categorification would be spherical.
Vercleyen and Slingerland's pivotal Drinfeld center obstruction
excludes pivotal categorifications of this exact ring (Remark 4.3).
Palcoux's rank-nine proof uses the same obstruction after checking the
signed associativity equations. Here is a direct computation of the formal
codegrees used in that obstruction.

Let $M_i$ be the matrix of multiplication by label $i$ in the
ordinary fusion ring, and put $D=\sum_i M_i^2$. Since the ring is
commutative and self-dual, the eigenvalues of $D$ are the formal
codegrees. Partition the coordinates into
$\{1,2\}$, $\{3,4\}$ and $\{5,6,7,8,9\}$. The checker verifies
that the $(i,j)$ block of $D$ is constant with the following block
values, with $2I$, $15I$ and $15I$ added to the three diagonal blocks,
respectively.
$$
\begin{pmatrix}7&1&4\\1&2&8\\4&8&17\end{pmatrix}.
$$
On the sum-zero subspaces of the three blocks the eigenvalues are
$2,15,15$ with multiplicities $1,1,4$. On the space of
block-constant vectors the matrix is
$$
\begin{pmatrix}16&2&20\\2&19&40\\8&16&100\end{pmatrix},
$$
with characteristic polynomial $(x-15)(x^2-120x+1200)$.

By the pivotal Drinfeld center criterion, a complex pivotal
categorification requires a formal codegree $f_0$ such that $f_0/f$
is an algebraic integer for every formal codegree $f$. The values $2$
and $15$ fail against one another.
Each of the two remaining values $60\pm20\sqrt6$ fails against $15$,
since the norm of the ratio to $15$ is $16/3$. Thus the ring has no
complex categorification. Over an algebraically closed field of
characteristic zero, choose bases for the fusion spaces. The
associativity, unit and rigidity maps and their defining identities
use finitely many coefficients. The subfield generated by the
coefficients of these maps and their inverses where applicable embeds
into $\mathbb C$. Transporting the matrices along this embedding
gives a complex categorification with the same fusion spaces and
simple labels. This excludes categorifications over any algebraically
closed field of characteristic zero.
[Liu, Palcoux and Ren, Theorem 2.3](https://arxiv.org/abs/2010.10264)

From this directory run

```sh
python3 -E -B -O verify.py
```

The checker also runs a negative control without the square
normalization. This gives 47 sign bits and rank 38, so associativity
modulo four alone leaves nine free bits. This check uses integer
arithmetic and the Python standard library. The table is the unmodified
AnyonWiki CSV, with SHA-256
`6643aa88709ac92382c2827b8c70711b0d5d94a606573a58eda6171c8ef2dfe9`.
[AnyonWiki CSV](https://anyonwiki.github.io/data/FusionRings/FR_9_1_0_38/multtab.csv)
