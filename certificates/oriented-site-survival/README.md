# Survival for two-dimensional oriented site percolation

On the square lattice, direct edges east and north. Each site is open
independently with probability $p$. At $p=577/800=0.72125$, conditional on
an open origin, the probability of an infinite open path from it is at
least $1/2$. Consequently **$p_c \le 0.72125$**.

[Hartarsky and Szabó, Section 5.7.2](https://arxiv.org/pdf/2103.15621v1)
give the earlier upper bound $0.7491$ of Balister, Bollobás and Stacey.
See also [the historical discussion on p. 5](https://ftp.gwdg.de/pub/misc/EMIS/journals/JIPAM/images/252_05_JIPAM/252_05.pdf)
about the corrected misprint. The exact threshold remains open.
The general ideas of half-line matrix products, local correctors and
checking drift over multiple generations are inspired by proposals
for [oriented bond percolation](https://github.com/lefttosolve2/open-math-agents/pull/295318),
[an earlier bond calculation](https://github.com/lefttosolve2/open-math-agents/pull/273163)
and [the contact process](https://github.com/lefttosolve2/open-math-agents/pull/295780).
The site calculation here uses one transfer per bit, one bit of
intermediate memory and a bilinear form at each cut. The tables,
implementation and Lean proofs are specific to this argument.

## Model and conclusion

Successive diagonals of the first quadrant are finite rows. Start with
one wet site. The slots of the next row correspond to adjacent bits
after adjoining one dry bit at either end. A slot with **either** parent
wet becomes wet with probability $p$, independently across slots.
This includes the case of two wet parents. See [`Statement.lean`](../../TruthMines/Results/OrientedSiteSurvival/Statement.lean) for the
precise recursive expectation and [`Solution.lean`](../../TruthMines/Results/OrientedSiteSurvival/Solution.lean) for the conclusion.

Lean uses the infimum of all finite-horizon reaching probabilities for
survival. The identification with the infinite-path event uses the usual
continuity from above and finite branching, outside Lean. Reaching every
diagonal gives open paths of arbitrarily large length, hence an infinite
one by König's lemma. Conversely an infinite path visits every diagonal.
Conditioning on an open origin only removes a factor $p$ from the
unconditional probability and does not change the critical value.

## Moving a cut

Write $\pi_{ab}$ for the law of the child of bits $a,b$. Let $o=e_0$,
let $m$ sum a column's entries and define

$$
H(w)=m(T_{w_1}\cdots T_{w_n}o),\qquad
Q_{st}=\sum_z\pi_{st}(z)T_z.
$$

The cone below gives $H\ge 0$. The dry transfer fixes $o$ and preserves
$m$, so $H=1$ on dry rows. The wet singleton has $H\le 1/2$.
All that remains is to prove that the expected value of $H$ after two
generations is at most its current value.

At a cut before $b$ with original bits $\ldots a\mid b c\ldots$,
read the prefix into a column $x$ by applying transfers from left to right.
Read the suffix from the right, retaining the current intermediate bit
$s$. One backward step turns the pair of columns $y(t)$ at the next
cut into $\sum_t\pi_{bc}(t)Q_{st} y(t)$. The terminal pair is $(o,o)$.
The mixed value pairs $x$ with this backward step via $D_{abs}$,
averaging over $s$ with law $\pi_{ab}$. Its increment in moving past $b$ is

$$
\sum_{s,t,z}\pi_{ab}(s)\pi_{bc}(t)\pi_{st}(z)
\left[D_{bct}(T_bx,y(t))-D_{abs}(x,T_z y(t))\right].
$$

`Local.lean` expresses this as `gap`. The checker groups terms by $t$
and verifies the sign on generators with short contexts.
`Sweep.lean` telescopes the resulting nonnegative increments.
At either dry end $D_{000}$ against $o$ is a common positive multiple
of mass. On the left this gives the expected new potential. On the
right the prefix was read in reverse matrix order. Both transfers are
self-adjoint for the uncorrected form $G$ below, so this gives the old
potential. The common factor cancels. Iterating and using monotonicity
of reaching probabilities gives the stated result for every horizon.

## The finite replay

[`TruthMines.Results.OrientedSiteSurvival.oriented_site_survival`](../../TruthMines/Results/OrientedSiteSurvival/Solution.lean) (statement in [`Statement.lean`](../../TruthMines/Results/OrientedSiteSurvival/Statement.lean)) proves the
implication from `Table.Tests`. The independent integer replay
`verify.py` discharges exactly those finite hypotheses using
`tables.json`. The table search used floating point optimization with
linearized constraints. No optimizer or numerical tolerance is used to
verify the result.

* **Columns.** Divide `transfer[b][j][i]` by `column_scale` for row $i$
  of column $j<7$ of $T_b$. For $j\ge 7$ use the three entries
  $\tau,1-2\tau,\tau$ centered at $j$, where $\tau$ is `step` divided by
  `column_scale`. All omitted coordinates are zero.
* **Forms.** Divide `height`, `forms` and `diagonals` by `form_scale`.
  Extend the height $g$ past 7 with unit increments. Set
  $G_{ij}=g(\min(i,j))$. For both indices below 7, $D_{abs}$ is
  `forms[4*a+2*b+s]`. Elsewhere use $G$ plus entry $3+j-i$ of
  `diagonals`, taken as zero beyond that array. Unused arguments of
  the raw table functions in Lean may be filled with zero.
* **Boundary.** The checker verifies the two dry boundary identities,
  the wet singleton inequality, height preservation on columns 0 through
  7 and self-adjointness on the first 12 basis elements. The unit
  increments and common stencil handle the infinite tail.
  `Commutation.lean` proves that each bracket in the increment vanishes
  on basis pairs if either index is at least 12. Far apart, the forms
  reduce to height on the shorter side. In the common tail, translating
  both indices by one adds one to the kernel and preserves the band term.
* **Cone.** Its rays are $o$ and $v_k=\sum_{i=1}^k w_i e_i$ for
  $w_i=i-9/20$. The checker tests $T_b$ on rays 0 through 7 and also
  tests $T_bv_8-v_8+\tau w_9 e_8-\tau w_8 e_9$. This last column
  is unchanged on replacing 8 by any larger endpoint.
  `Cone.lean` restores the upper endpoint by a nonnegative combination
  of three consecutive rays, using $9\tau\le4$. To witness `Small`,
  take the origin coefficient $x_0$ and positive-index coefficients
  $x_i/w_i-x_{i+1}/w_{i+1}$ with a zero beyond the last coordinate.
  Their signs are checked by cross multiplication. The checker scales
  all rays by 20, including the origin ray.
* **Windows.** Enumerate all four bits on the left ending in $a$, the bit
  $b$, and four on the right starting with $c$. Apply the four left
  transfers to each ray of index 0 through 16. On the right put a ray of
  index 0 through 15 in either one of the two terminal slots, zero in
  the other, and propagate backwards through three adjacent pairs.
  `Cutoff.lean` and `Extension.lean` prove completeness by bilinearity,
  cone generation and the fact that a tail index can decrease by at most
  one per step. Only after propagation do we project to the first 12
  coordinates. This gives $2^9\cdot 17\cdot 2\cdot 16=278528$ sign tests.

For $A=$ `column_scale`, $E=$ `form_scale` and $q=800$, the residual
matrices use denominator $q^3AE$. The two endpoint factors have
denominators $20A^4$ and $20(q^2 A)^3$. All are positive. Negative
controls perturb one height or run the same drift test at $p=0.69$.
