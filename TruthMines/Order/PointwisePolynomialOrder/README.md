# A countable order that nonnegative polynomials cannot represent

[Luchnikov, Wittebol and Zuiddam](https://arxiv.org/abs/2512.05357),
Section 10, ask in problem (1) of the polynomial paragraph whether
pointwise order on a spectral interval $[s,t]$, $1<s<t$, is countably
universal for polynomials with coefficients in
$\{0,1\}\cup\mathbb Q_{\ge 2}$. The finite case works and suggests
an alternative route to their graph universality theorem.

**The answer is no.** [Theorem.lean](Theorem.lean) gives one
countable partial order that fails to embed for **every** $0\le s<t$,
even allowing **all nonnegative real coefficients**. The restriction
on signs matters. [Hubička and Nešetřil, Theorem 2.4](https://arxiv.org/abs/1002.1633)
state universality for unrestricted rational coefficients on $(0,1)$.

## The obstruction

Take the finite and cofinite subsets of $\mathbb N\times\{0,1\}$,
together with the two rows, ordered by inclusion. Suppose $A\mapsto P_A$
preserves and reflects this order on $[s,t]$.

* For each atom $i$, the singleton is not contained in its complement.
  At some $x_i$ its polynomial exceeds the complement's polynomial
  by a gap $d_i>0$. At the same point every polynomial of a set
  containing $i$ exceeds every polynomial of a set omitting $i$ by at
  least $d_i$. All the $x_i$ are distinct.
* The difference of the two row polynomials takes opposite signs at
  the two witnesses of each column. It has only finitely many roots.
  In each column the smaller witness lies below one of these roots
  strictly below $t$. Thus infinitely many witnesses lie in a **fixed**
  $[0,u]$ with $u<t$.
* Keep one such witness $x_*$ as an anchor. For any $n$, sort another
  $2n$ witnesses and take the finite set $A$ containing the anchor's
  atom and every other selected atom. Then $P_A-P_{A^c}$ has at least
  $n$ distinct zeros in $[0,u]$ and is at least $d_*$ at $x_*$.

For nonnegative coefficients, inclusion under the full set bounds the
modulus of every $P_A$ on the complex circle of radius $t$ by a common
$M$, the top polynomial's value at $t$. The last difference therefore
has modulus at most $2M$ there. Reflecting each of its $n$ real zeros
across the circle gives

$$
0<d_*\le |P_A(x_*)-P_{A^c}(x_*)|\le 2M (u/t)^n,
$$

which is impossible. In detail, replacing a factor $X-y$ by
$t^2-yX$ multiplies the boundary modulus by $t$. For $x,y\in[0,u]$
we have $t^2|x-y|\le u|t^2-yx|$. After the replacements, apply the
maximum modulus principle. This argument also covers zeros at zero.

For the specified coefficient set and $t>1$, boundedness below the
top already bounds the degree. The complex disk argument proves the
obstruction when both that degree bound and a lower bound on nonzero
coefficients are unavailable. In fact, any polynomial representation
of the test order must be unbounded on the circle, regardless of signs.

## Lean statements

* [Statement.lean](Statement.lean) defines `Bounded`, `Atom`, `family`, `Test`, `Realizes`,
  `Allowed`, `Universal`, and declares `Claim.unbounded`, `Claim.no_embedding`, and
  `Claim.not_universal`.
* [the countable-pattern section](Proof/DiskOscillation.lean) establishes countability of `Test` and extracts witnesses with a
  gap. [the alternating-sign section](Proof/DiskOscillation.lean) constructs the roots while preserving the anchor.
* [the disk-estimate section](Proof/DiskOscillation.lean) proves the degree-independent estimate.
* [Theorem.lean](Theorem.lean) proves the disk obstruction `unbounded`, the
  nonnegative-coefficient theorem `no_embedding`, and the exact negative answer `not_universal`.
  The latter even rules out maps that only preserve and reflect order without requiring
  injectivity.

This rules out the proposed polynomial route. The graph universality
theorem itself and the separate Kneser normalization question are
unaffected.

## Migration and provenance

This concept preserves the accepted proof of [PR #588](https://github.com/tomato414941/truth-mines/pull/588) and the exact three legacy claim propositions. The three former implementation modules are co-located in dependency order in `Proof/DiskOscillation.lean`, retaining their original lexical sections and proof bodies; there are no public proof-to-proof import edges. This is a layout-only move, not a new result.
