# Limiting Stanley depths from compact faces

Status: solved

## Target

Determine the limits of both Stanley depths for the symbolic powers of every nonzero proper squarefree monomial ideal, [Seyed Fakhari, Question 4.8](https://arxiv.org/pdf/1906.00262#page=14). The same dilation theorem also applies to [Conjecture 2.8](https://arxiv.org/pdf/1906.00262#page=5) for ordinary powers of polymatroidal ideals.

## Central gap

Take a Newton polyhedron in $n$ variables and write $d$ for its largest compact face dimension. The eventual Stanley depths of the lattice ideal of each sufficiently large positive real dilation and its quotient are $n-d$ and $n-d-1$. [#587](https://github.com/tomato414941/truth-mines/pull/587) gives lower bounds at integer scale. The main work is the matching upper bounds, especially on the quotient side.

## Resolution

A simplex on a largest compact face gives $H^d$ distinct minimal exponents inside a box of side $O(H)$ at scale $(d+1)H$. An ideal space covering a minimal monomial must start there. A quotient partition has a different constraint. On the unit box below a minimal exponent $x$, all corners except $x$ are standard, hence some space covers an odd number of them. On every free coordinate it must start exactly at $x_i$, by pairing those corners. Its base on the fixed coordinates differs by at most one.

No ideal exponent can be strictly below $x$ on all fixed coordinates, since otherwise the quotient space would hit the ideal. Thus one may encode fixed values of $x$ minus their minimum and recover the minimum by this prohibition. Equal fixed values, free set and binary differences force two spaces to intersect and hence coincide. Partitions beating either bound give only $O(H^{d-1})$ codes. The case $d=0$ follows directly.

Below any positive scale the minimal exponents are bounded in a fixed box. Closedness then gives a short left interval of constancy. For any fixed scale $a$ and all large scales $r$, put $t=\lfloor r/a\rfloor+1$. The inverse image under multiplication by $t$ recovers the family at $a$ since $r/t$ lies in that interval. Nonempty preimages preserve all free coordinates. This transfers the lower bounds to every positive scale and the upper bounds to every large scale.

For symbolic powers the external dictionary is [Hà–Nguyễn, Lemma 2.4, Corollary 4.5 and Theorem 5.4](https://arxiv.org/pdf/2111.00681). Scale the symbolic polyhedron by a common denominator $c$ to get a Newton polyhedron, then use scale $k/c$ and $d=\ell_s(I)-1$. For integral closures of ordinary powers take $a=k$, $d=\ell(I)-1$. In particular [polymatroidal ideals are normal](https://arxiv.org/pdf/1109.5834#page=9).

## Ruled out

* Argument. The minimal-generator count for the ideal alone gives no matching bound on the quotient. A quotient summand cannot contain a minimal generator.
* Lean. The parity and diagonal arguments together rule out any larger eventual value. Independent computation checked the corner argument for 978 antichains of nonzero vectors in the three-variable box with maximum coordinate two.

## Next

Both target formulas are proved. The transfer argument for ordinary powers without normality would require controlling holes in the lattice family. That is a different question.

## Branch / PR

[Ready PR #594](https://github.com/tomato414941/truth-mines/pull/594), branch `stanley-depth-limits`. The theorem `TruthMines.StanleyLimits.eventual_depths` is in the exponent model, with the algebraic formulas identified externally. All 15 scoped Lean targets passed the build, compiled verification and static submission checks.
