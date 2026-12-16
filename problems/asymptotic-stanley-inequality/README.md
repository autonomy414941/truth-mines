# Stanley's inequality for high powers of monomial ideals

Status: open

## Target

[Seyed Fakhari, Question 1.1](https://arxiv.org/pdf/1808.03189#page=2) asks whether the ordinary powers $I^m$ and the quotients by them satisfy Stanley's inequality for all sufficiently large $m$. Aim for a single monomial ideal with gaps exceeding any prescribed constant on both sides for every positive power.

## Central gap

Preserve a large Stanley deficit at arbitrarily high powers without losing the depth bound. Try $I=(u^2,v^2,uvJ)$ with $J$ a squarefree monomial ideal on the old variables. For $I^m$, fixing the exponents of $u,v$ at $(1,2m-1)$ should recover $J$. Every slice of the quotient should be free on the old variables, zero, or a copy of the old quotient. A regular sequence for the old quotient and the old polynomial ring then survives on the new quotient.

Need the same $J$ to provide simultaneous deficits. The word construction in [#557](https://github.com/tomato414941/truth-mines/pull/557) includes an unused label. Setting all copies except this spare label to one should induce the whole original complex on a slice of the quotient, while the ideal obstruction and its Koszul certificate persist.

## Ruled out

* Argument. The positive analytic spread result for integral closures in [#587](https://github.com/tomato414941/truth-mines/pull/587) does not apply to ordinary powers. Here $uv$ is integral over $I$ and absent from it for proper $J$.

## Next

Verify the slice construction for all powers and the spare-label projection. Formalize the depth lower bound via Koszul exactness on each slice and the Stanley upper bounds by restricting all natural exponents.

## Branch / PR

Branch `stanley-all-powers`. No submission yet.
