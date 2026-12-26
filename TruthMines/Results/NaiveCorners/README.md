# Popular differences for naive corners

[Tim Austin, *Ajtai–Szemerédi theorems over quasirandom groups*](https://arxiv.org/abs/1503.08746)
asks in Question 1 whether the popular differences of Theorem B form a
uniformly syndetic set. The Lean proof answers this for **all finite groups**
with a polynomial covering bound.

Let $G$ be a finite group whose nontrivial complex irreducible representations
have dimension at least $n$. Let $A$ be a subset of $G^2$ of density $δ$. Given
$ε>0$, set

$$
P = \{t\in G : \mathbb P_{x,y}[(x,y),(tx,y),(x,ty)\in A]\ge δ^3-ε\}.
$$

If $n\ge 5(2/ε)^8$, then at most $n^3$ left translates of $P$ cover $G$.
In particular one can take $n=\lceil 5(2/ε)^8\rceil$ independently of the
group and the set. The identity is allowed as in Austin's Theorem B.

Theorem B bounds the measure of $P$. The covering result controls how
the exceptional steps can be arranged. Austin proves a covering conclusion
for BMZ corners in Theorem D and explains the obstruction for naive corners in
Remark 3. Changing either arm's multiplication order changes the question.
[Green's Problem 18](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
asks for a density bound in arbitrary finite groups, without the
quasirandomness assumption. That problem remains outside the conclusion here.

## Proof

Use independent uniform samples $r,a,b\in G^n$. Test the steps
$r_i a_j b_k g$ with uniform indices. The crucial point is that $g$ can
be any function of all three samples.

Write $f=1_A$ and expand the two moving factors by subtracting their
respective fibre means, one at a time. The term with two means is at least
$δ^3$ by the three-edge path inequality. Each error, after interchanging
the coordinates if necessary, has the form

$$
\mathbb E_{x,y} f(x,y)u(tx,y)v(x,ty),\qquad
\mathbb E_x u(x,y)=0,
$$

where all three functions have absolute value at most one.

Cauchy–Schwarz leaves the average over $i$ inside the first square. The
result involves pairs of translates $F(x,y)=u(r_i x,y)u(r_{i'}x,y)$ and
$H(x,y)=v(x,r_i y)v(x,r_{i'} y)$. For $s=a_j b_k g$ the inner average becomes

$$
\mathbb E_{x,y} H(x,y) F(sx,s^{-1}y).
$$

Keep $j$ outside the next square and $k$ inside. For columns $k,l$, reindex
using the first copy of $F$. The second copy has relative shifts

$$
\left(a_j(b_l b_k^{-1})a_j^{-1},\quad g^{-1}b_l^{-1}b_k g\right).
$$

Only the first shift depends on the row index $j$. Average over $j$, then
square once more to remove the first copy of $F$. In the resulting second
moment the second shift disappears by translation invariance in $y$.
This is the step that makes the bound uniform in $g$.

Sampling the rows costs at most $1/n$ for equal indices. Sampling the
columns costs another $1/n$. For distinct columns $h=b_l b_k^{-1}$ is
uniform, so the remaining average is bounded by

$$
\mathbb E_{h,x,y}\left(\mathbb E_{z} F(zhz^{-1}x,y)\right)^2
\le 1/n + \mathbb E_y\left(\mathbb E_x F(x,y)\right)^2.
$$

On an irreducible space the conjugacy average is scalar, and ordinary
matrix-coefficient orthogonality bounds its mean square. Finally the last
term costs $1/n$ for equal outer indices and at most $1/n$ for distinct
indices by the mean-zero hypothesis and ordinary quasirandom mixing.

Thus the eighth power of each averaged error is at most $5/n$. If every
sample failed to cover, one could choose a failing $g$ for each sample.
Every tested step would then fall strictly below $δ^3-ε$, contradicting
the average bound.

## Lean entry points

- [Statement](Statement.lean) defines quasirandomness using invariant subspaces of
  the mean-zero regular representation, as well as density and the corner count.
- [Spectral](Spectral.lean) proves both mixing estimates from this definition.
- [Sampling](Sampling.lean) and [Grid](Grid.lean) prove the sampling and
  conjugacy bounds, including the relative-shift identity.
- [Probe](Probe.lean) proves the uniform eighth-power bound for an arbitrary selector.
- [MainTerm](MainTerm.lean) proves the path inequality.
- [Solution](Solution.lean) gives the explicit bound in `syndetic_bound`
  and the uniform quantifiers in `popular_naive_corners_syndetic`.
