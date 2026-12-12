---
status: settled
related: [effective-mordell-conjecture]
summary: Prior work identifies the plane Mordell height bounds, the sharp-to-weak uniform count implication, and the maximal schedule for effective Faltings.
---

# Known implications among the Mordell height and point-count statements

The plane clause of `EffectiveMordell` bounds each coordinate by the same expression that `MordellPlaneCurves` uses for their maximum. The separate `PlaneGenus` clause asks for a comparison of the function-field and geometric genus predicates. The Waterloo commentary identifies the repeated bound and singles out the genus comparison. [Sections 14–15](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-MordellPlaneCurves)

The same commentary derives the weaker uniform point count from the smaller Ackermann bound in `UniformMordellCountSharp.Count`. For `EffectiveFaltings`, it gives the maximal computable schedule and explains why increasing the schedule preserves the height inequality. Existence of addition laws remains a separate assertion. [Section 23](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-UniformMordellCountSharp) · [Section 20](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-EffectiveFaltings)

For genus at least two, the all-degrees Mordell bound applies to every point considered by the Siegel clause. Each prime ideal norm is at least one, so the additional logarithmic conductor term only increases the Siegel upper bound. Thus, assuming the Mordell bound, the independent Siegel cases have genus zero with at least three points at infinity, or genus one with at least one. [Section 16(c–d)](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-EffectiveMordellSharp) · [Compiled Lean audit](https://github.com/tomato414941/truth-mines/pull/88#issuecomment-7625374123)

## Rational plane curves and the genus comparison

For the [genus consistency clause in §15](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-EffectiveMordell), a nonconstant rational parametrization over the algebraic closure of the rationals makes both genus-at-least-two predicates false. Both require irreducibility. In the irreducible case the parametrization embeds the curve's function field in k(t), so Lüroth's theorem makes it rational. Its unique smooth proper model is the projective line by [Stacks, Theorem 53.2.6](https://stacks.math.columbia.edu/tag/0BXX).

On that line the normalized places correspond to the closed points, all of degree one. Every divisor of degree n is equivalent to n times infinity, so for n ≥ 0 its Riemann–Roch space has dimension n + 1. This forces the eventual genus parameter to be zero. A regular differential on the affine chart has the form f(t) dt for a polynomial f. At infinity it becomes −f(1/u) du/u², which has a pole unless f vanishes. Thus the differential genus is also zero. Adding further rational families leaves every genus-at-least-two height case untouched.

## Squarefree Weierstrass models

Over the algebraic closure of the rationals, the change z = 2y + P(x) identifies y² + P(x)y = Q(x) with z² = P(x)² + 4Q(x). For squarefree right-hand side of degree d ≥ 1, the smooth completion has genus g = floor((d − 1)/2) and one puncture for odd d or two for even d. The regular differential basis gives the geometric genus, and Riemann–Roch gives dimension deg D + 1 − g for every divisor of degree at least 2g − 1. See [Stoll, Arithmetic of Hyperelliptic Curves, §2, Theorem 4.12 and Lemma 6.3](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf).

By uniqueness of the smooth proper model, both genus predicates therefore hold exactly when d ≥ 5. A nonconstant polynomial parametrization would force genus zero by Lüroth and at most one puncture because the extended map from the projective line is surjective and only infinity can map to a puncture. This leaves exactly d = 1, where solving for x in terms of z gives the parametrization. [PR #203](https://github.com/tomato414941/truth-mines/pull/203) contains Lean constructions for this family. The effective height bound remains open even after identifying the genus threshold.
