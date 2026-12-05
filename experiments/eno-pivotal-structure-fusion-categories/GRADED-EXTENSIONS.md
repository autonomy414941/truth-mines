# Spherical structures for graded extensions

Let $\mathcal C$ be a fusion category over an algebraically closed field
of characteristic zero, with every simple self-dual. Write
$F:\widetilde{\mathcal C}\to\mathcal C$ for its sphericalization and
$\varepsilon$ for its sign object. Both lifts of each simple are
self-dual by the [lift argument](README.md#choosing-lifts-in-the-sphericalization).

## The adjoint subcategory

**Criterion.** The category $\mathcal C$ is spherical if and only if
$\varepsilon$ lies outside $\widetilde{\mathcal C}_{\rm ad}$.

If $\mathcal C$ has a spherical pivotal structure $a$, it gives a
section by $X\mapsto(X,a_X)$. Indeed, for a simple $X$, write $a_X=\lambda f$
for a lift $(X,f)$. The two pivotal dimensions at $X$ for $a$ are
$\lambda\dim(X,f)$ and $\lambda^{-1}\dim(X,f)$. Sphericality and
$\dim(X,f)\ne0$ give $\lambda^2=1$, so $a_X$ satisfies the fourth-dual
compatibility. Monoidality and additivity give it on all objects.
Every simple $\widetilde X$ of the sphericalization is the section lift or
its tensor product with $\varepsilon$. In either case its norm
$\widetilde X\otimes\widetilde X^*$ lies in the section, by centrality of
$\varepsilon$. These norms generate the adjoint subcategory, so it lies
in the section and excludes $\varepsilon$.

For the converse, the universal grading of $\widetilde{\mathcal C}$
is faithful and has neutral component
$\widetilde{\mathcal C}_{\rm ad}$. Each degree is represented by a
self-dual simple, hence every element of its grading group has square
one. The group is therefore an elementary abelian $2$-group. If
$\varepsilon$ has nonidentity degree, choose a character of this group
to $\mathbb Z/2$ sending that degree to $1$. The degree-zero subcategory
for the resulting $\mathbb Z/2$-grading has one lift of each simple
of $\mathcal C$, because tensoring with $\varepsilon$ changes that
degree. This subcategory gives a spherical section.
[EGNO, *Tensor Categories*, §4.14](https://math.mit.edu/~etingof/egnobookfinal.pdf#page=101)

The proof of Li and Ruan's Theorem 5.4 uses the degree of
$\varepsilon$ and a character of the universal grading group to
descend pivotality in the braided setting. Here self-duality makes
the group elementary abelian, so a sign character gives a spherical
section.
[Li and Ruan, Theorem 5.4](https://arxiv.org/pdf/2611.06505)

**Extension lemma.** Suppose every simple of $\mathcal C$ is self-dual
and $\mathcal C$ is faithfully graded with neutral component
$\mathcal D$. Fix a spherical section
$\widetilde{\mathcal D}$ over $\mathcal D$ in
$\widetilde{\mathcal C}$. In each degree $g$ choose a simple $X_g$.
The spherical section extends to $\mathcal C$ if and only if a lift
$\widetilde X_g$ in each degree has norm in $\widetilde{\mathcal D}$.

If the section extends, take each representative in the section. Its
norm belongs to the section and has neutral degree, so lies in
$\widetilde{\mathcal D}$. The two lifts have the same norm up to
isomorphism.

For any simple $Y$ of degree $g$, choose a simple summand $A$ of
$Y\otimes X_g^*$. It lies in $\mathcal D$, and by rigidity $Y$ occurs
in $A\otimes X_g$. At least one lift $\widetilde Y$ occurs in
$\widetilde A\otimes\widetilde X_g$, where $\widetilde A$ is the section
lift. Its norm is a direct summand of
$$
\widetilde A\otimes\widetilde X_g\otimes
\widetilde X_g^*\otimes\widetilde A^*\in\widetilde{\mathcal D}.
$$
Both choices of lift have the same norm, up to isomorphism.
Consequently the norm of every simple of $\widetilde{\mathcal C}$ lies in
$\widetilde{\mathcal D}$, so its adjoint subcategory excludes
$\varepsilon$. In the universal grading group, the degrees of the
simples of $\widetilde{\mathcal D}$ form a subgroup $V$. If one such
simple $T$ had the degree of $\varepsilon$, then
$\varepsilon^*\otimes T$ would belong to the adjoint subcategory and
hence to $\widetilde{\mathcal D}$. By rigidity $\varepsilon$ would
occur in $T\otimes(\varepsilon^*\otimes T)^*$, a contradiction.
Choose the character in the criterion to vanish on $V$, so that its
section contains $\widetilde{\mathcal D}$. The argument allows
arbitrary fusion multiplicities.

Bischoff and Jones prove that extensions of a pseudo-unitary fusion
category are pseudo-unitary. Here the norm condition refers to a given
spherical section of the neutral component.
[Bischoff and Jones, §2.6 and Proposition 2.8](https://arxiv.org/pdf/1909.02816)

## Finite parity subrings of products of SU(2) fusion rings

**Theorem.** Let $k_1,\ldots,k_r\ge1$, and let
$H\le(\mathbb Z/2)^r$. Form the based fusion ring on tuples
$(a_1,\ldots,a_r)$ with $0\le a_i\le k_i$ and parity vector in $H$,
with multiplication given by the $\mathrm{SU}(2)_{k_i}$ rule in each
coordinate. Every fusion categorification of this ring is spherical.

For two coordinates with $H=\{(0,0),(1,1)\}$, these are the finite
$K_{n_1,n_2}$ rings of Copeland and Edie-Michell with $n_i=k_i+1$. Thus
the finite complex fusion categories in their Theorem 1.1 automatically
satisfy its pivotality hypothesis. The proof below also applies when
multiplication by $(1,1)$ has cycles in its fusion graph. For $k_1,k_2\ge3$,
one such cycle runs through $(1,1),(0,2),(1,3),(2,2)$.
[Copeland and Edie-Michell, Theorem 1.1 and Definition 2.2](https://arxiv.org/pdf/2112.11633)

**Proof.** All simples are self-dual and every product is
multiplicity-free. The parity vectors give a faithful grading by $H$.
Write $\mathcal D$ for the all-even component. For each coordinate
$i$, the subcategory $\mathcal D_i$ supported in coordinate $i$ has the
$\mathrm{PSU}(2)_{k_i}$ rules. Apply the
[tree criterion](README.md#a-tree-criterion-and-the-even-level-classification)
within the full inverse image of each $\mathcal D_i$ under $F$ to
obtain its spherical section.
When $k_i=2$, either lift of the order-two simple on that axis gives
such a section, by the loopless case. We specify some of these choices
below.

Any chosen sections of the axes combine to a section over
$\mathcal D$. Indeed a product of simple lifts in distinct axes has
simple image under $F$, so is itself simple. It is self-dual and its
dual is the product of the same lifts in reverse order. In particular,
two such factors can be exchanged up to isomorphism. Thus the ordered
products of all the axes select one lift of every even tuple.
To multiply two such choices, bring the factors in each axis together,
and then decompose each axis product using its section. This gives
exactly the chosen lifts in all summands and proves closure. The unit
and dual conditions hold as well.

For each $h\in H$ take $X_h$ with $i$th label $h_i\in\{0,1\}$.
Its square contains the tuples with label $2$ on any subset of
$\{i:h_i=1,\ k_i\ge2\}$ and label $0$ elsewhere. We choose the
axis sections to make every such lifted square lie in the even section.

For each $i$ with $k_i=2$ and $h_i=1$ for at least one $h\in H$, write
$g_i$ for the even tuple with label $2$ on axis $i$ and zeros elsewhere.
Choose one such degree $h(i)$ and choose the lift $\widetilde g_i$
appearing in $\widetilde X_{h(i)}^2$. Use this lift in the section
of $\mathcal D_i$, which allows either sign at level two. For every
$h$ with $h_i=1$, the rules give $g_i\otimes X_h\cong X_h$.
The [lift argument](README.md#choosing-lifts-in-the-sphericalization)
with $A=g_i$ and $B=X_{h(i)}$ then gives
$\widetilde g_i\otimes\widetilde X_h\cong\widetilde X_h$. In particular,
left tensoring by $\widetilde g_i$ preserves $\widetilde X_h^2$.

Consider first a constituent $Z$ of $X_h^2$ whose labels are zero
at all axes of level two. Each of its nonzero labels is $2$ at a
level at least three, where $2$ occurs in its own square. Hence $Z$
occurs in $Z^2$ and its even-section lift occurs in its own square.
Since $Z$ occurs in $X_h^2$, rigidity gives a loop over $X_h$ in
$Z\otimes X_h$. The lift argument with $A=B=Z$ forces that loop to
preserve $\widetilde X_h$, so by rigidity the section lift of $Z$
occurs in $\widetilde X_h^2$. Every remaining constituent is obtained
from one of these by toggling labels from $0$ to $2$ on some of the
relevant level-two axes. Left multiplying by the corresponding
$\widetilde g_i$ preserves $\widetilde X_h^2$ and gives the section
lifts of those constituents by closure of the even section. This
accounts for the whole square. Apply the extension lemma. $\square$
