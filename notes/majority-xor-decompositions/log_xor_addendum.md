# Majority vs AC⁰[6] — XOR decompositions, addendum: three more exhaustive cases, dual forms, symmetric table

Worker w-8, 2026-12-23 (fifth log of the day; continues the fourth). No `Lean`, no pull request. Notation as in the fourth log: $\kappa(d,D)$ is the largest $k$ such that $\mathsf{OR}_k=a\oplus b$ with $\deg_2a\le d$ and $b$ Boolean with $\deg_3b\le D$; the conjecture is $\kappa(d,D)\le d+D$.

## 1. Exhaustive cases (`computation`)

Enumeration variable by variable, now with isomorph rejection (one representative per class under permutations of the coordinates at each size). Numbers of classes:

- $(3,3)$: 284, 469, 63, **0** for $k=4,5,6,7$. $\kappa(3,3)=6$.
- $(4,3)$: 666, 12420, 3063, 7, **0** for $k=4,\dots,8$. $\kappa(4,3)=7$. Symmetric functions reach only 6. Of the seven classes on seven variables one has a dihedral automorphism group of order 14 (binary monomials: 7 quadratic, 7 cubic, all 35 quartic); the others have automorphism groups of order 1 or 2.
- $(3,4)$: 100131 classes on five variables. All pairs of six-variable extensions of a class were glued along the common face ($6.6\cdot10^8$ pairs, $9\cdot10^{10}$ search nodes in all): 630 solutions on seven variables, in 42 classes; none extends to eight variables ($6.4\cdot10^7$ nodes). $\kappa(3,4)=7$.
- $(4,2)$: unique on 6 variables, none on 7. $(5,2)$: unique on 7, none on 8. $(1,6)$: unique on 7, none on 8. These agree with the proved values.

Completeness of the gluing: a solution on seven variables can be relabelled so that its restriction to the first five coordinates is a class representative; its restrictions to coordinates $1,\dots,5,6$ and $1,\dots,5,7$ are then two extensions of that representative, and the only values not yet fixed are those on sets containing both new coordinates. A solution on eight variables restricts on seven coordinates to a relabelling of one of the solutions found.

Two independent programs (an interpreted enumerator and a compiled gluing search) agree on $(3,3)$ and $(4,3)$, including the node count of the six-variable stage.

| $d\backslash D$ | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| 1 | 1 | 3 | 3 | 5 |
| 2 | 2 | 4 | 4 | 6 |
| 3 | 3 | 5 | 6 | 7 |
| 4 | 4 | 6 | 7 | open |
| 5 | 5 | 7 | open | open |

Every entry is $\le d+D$. Entries with $\min(d,D)\le2$ are proved (fourth log); $(3,3)$, $(4,3)$, $(3,4)$ are exhaustive.

**Symmetric functions.** For all $1\le d,D\le13$ the largest $k$ with a symmetric pair is at most $d+D$. Equality holds in the columns $D=2$ and $D=8$ for every $d\le13$, and at several other places such as $(3,6)$, $(7,6)$, $(8,6)$, $(10,6)$, $(d,10)$ for $d\le7$; so equality is not confined to the case of two periods.

## 2. Dual forms of the conjecture (`argument`)

Complementing the inputs ($\mathsf{AND}_k=h\oplus g$, $\deg_2h\le d$, $\deg_3g\le D$, $g=h\oplus[x=\mathbf 1]$) the conjecture is equivalent to each of:

- **(a)** For $k\ge D+1$, every Boolean $g$ on $k$ variables with $\deg_3g\le D$ has **even** weight on some subcube $\{x_R=1\}$ with $|R|\le D$. (A violation is a $g$ whose binary normal form is the top monomial plus terms of degree $<k-D$.)
- **(b)** For $k\ge d+1$, no polynomial of degree $\le d$ over $\mathbb F_2$ has the same non-zero bias modulo 3 on all subcubes $\{x_R=1\}$, $|R|\le d$.

(a) holds for $D\le2$ and (b) for $d\le2$ by the fourth log.

*Integer form.* In a violating instance, every subcube $C$ of dimension $\ge\max(d,D)+1$ has signed weight $\sum_{x\in C}(-1)^{|x|}g(x)\equiv3\,[\mathbf 1\in C]\pmod 6$ (modulo 3 because $\deg_3g\le D$, modulo 2 because $h$ has even weight on $C$). For dimension three the size bound $|\cdot|\le4$ makes the signed weight vanish exactly off $\mathbf 1$, so $g=q\pm3\,\mathsf{AND}_k$ with $q$ of real degree $\le2$, Boolean off $\mathbf 1$ and hence (as $k>4$) at $\mathbf 1$: contradiction. This reproves $\kappa(d,D)\le4$ for $d,D\le2$ and shows where sizes stop helping: in dimension four the signed weight may be $\pm6$.

## 3. One more general bound (`argument`)

$\kappa(d,D)\le D+2^Dd$. Put $\Omega=\omega^{f'}\in\mathbb F_4^\times$ ($\omega$ a primitive cube root of unity in $\mathbb F_4$). Then $\Omega=1+\omega^2f'$ is a polynomial of degree $\le d$ over $\mathbb F_4$ plus $\omega^2[x=0]$, and $\Omega|_{x_i=1}\cdot(\Omega|_{x_i=0})^{2}=\omega^{\partial_if'}$. Squaring is the Frobenius map and does not raise the degree on Boolean points, so the left side has degree $\le2d$ plus a non-zero multiple of the point mass, while $\partial_if'$ has degree $\le D-1$ over $\mathbb F_3$. After $D$ steps a constant equals a polynomial of degree $\le2^Dd$ plus a point mass on $k-D$ variables. Together with $d+2^{d-1}D$ from the fourth log: each derivative argument lowers one degree by one and doubles the other, in either direction.

## 4. Reading

- The conjecture now holds in every case that could be decided: $\min(d,D)\le2$ (proof), $(3,3)$, $(4,3)$, $(3,4)$ (exhaustive), symmetric functions up to degree 13, block-symmetric samples.
- It is tight in a strong sense at $(4,3)$ and $(3,4)$: there the extremal functions are not symmetric and mostly have no symmetry at all, so a proof by classification of extremal examples is not in sight; a proof has to bound the size directly.
- Derivatives cannot do it alone: "weak" pairs ($v$ quadratic over $\mathbb F_3$ with support equal to a binary quadratic off the origin) exist on six variables, which is what the derivative of a hypothetical $(3,3)$ pair on seven variables would be, and yet no such pair exists.
- Next undecided cases: $(4,4)$, $(5,3)$, $(3,5)$ on nine variables. The case $(3,4)$ cost about ten processor-minutes compiled; the next ones need isomorph rejection on six and seven variables as well.
- Scope reminder: this concerns exact computation by one polynomial modulo six with idempotent values. It is a necessary sub-case of the torus route at constant error and of the mixed exponential sums item, not a statement about circuits.
