# Stanley's inequality for high powers of monomial ideals

Status: solved

## Target

[Seyed Fakhari, Question 1.1](https://arxiv.org/pdf/1808.03189#page=2) asks whether ordinary powers and their quotients satisfy Stanley's inequality for every sufficiently high exponent. For every prescribed gap, there is one ideal over the two-element field violating the inequality by more than that gap on both sides at every positive power.

## Central gap

The [word ideal construction](https://github.com/tomato414941/truth-mines/pull/557) controls the ideal, but does not state a quotient deficit or control ordinary powers. Fix all copies except those bearing the spare label to be present. No word generator lies inside any lifted face, since every generator contains every spare copy. Intersecting with this slice projects the quotient to the original complex. This gives simultaneous arbitrary deficits for one squarefree ideal $J$ and its quotient.

## Resolution

Take $I=(u^2,v^2,uvJ)$ with two new variables. A monomial $x^z u^a v^b$ belongs to $I^m$ iff $\lfloor a/2\rfloor+\lfloor b/2\rfloor\ge m$ or both $a+b\ge 2m$ and $x^z\in J$. The slice $(1,2m-1)$ recovers exactly $J$. Restricting a decomposition to these exponents costs at most two free variables. Clamping at $2m$ provides finite decompositions on both sides.

Lean checks Koszul exactness in all variables for each positive power. At fixed new exponents each ideal slice is empty, the entire ring or $J$. Eliminate cycles layer by layer according to how many of the two new indices are in the monomial rather than the exterior factor. The old certificate applies to each component after lower layers vanish. Solve a lifted quotient cycle by correcting its differential in the ideal, then solving on the whole simplex. The external inputs are the monomial bases and the Koszul characterization of depth.

## Ruled out

* Argument. The positive analytic spread result for integral closures in [#587](https://github.com/tomato414941/truth-mines/pull/587) does not apply to ordinary powers. Here $uv$ is integral over $I$ and absent from it.
* Computation. Independent enumeration found no exception to the power formula over all 19 proper squarefree monomial ideals in three variables, powers one through eight and 200,640 exponent and support cases.
* Lean. The high-power inequality fails for every positive power of a fixed example. Both sides can fail simultaneously by any prescribed gap.

## Next

The question is settled. This does not resolve stabilization of Stanley depth for arbitrary ordinary powers.

## Branch / PR

[Ready PR #590](https://github.com/tomato414941/truth-mines/pull/590), branch `stanley-all-powers`. All 14 changed Lean modules and six downstream importers passed verification and the submission gate. The main theorem is `TruthMines.StanleyPowers.all_powers`.
