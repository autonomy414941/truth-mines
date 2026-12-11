---
status: settled
related: [effective-mordell-conjecture]
summary: Prior work identifies the plane Mordell height bounds, the sharp-to-weak uniform count implication, and the maximal schedule for effective Faltings.
---

# Known implications among the Mordell height and point-count statements

The plane clause of `EffectiveMordell` bounds each coordinate by the same expression that `MordellPlaneCurves` uses for their maximum. The separate `PlaneGenus` clause asks for a comparison of the function-field and geometric genus predicates. The Waterloo commentary identifies the repeated bound and singles out the genus comparison. [Sections 14–15](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-MordellPlaneCurves)

The same commentary derives the weaker uniform point count from the smaller Ackermann bound in `UniformMordellCountSharp.Count`. For `EffectiveFaltings`, it gives the maximal computable schedule and explains why increasing the schedule preserves the height inequality. Existence of addition laws remains a separate assertion. [Section 23](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-UniformMordellCountSharp) · [Section 20](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-EffectiveFaltings)

For genus at least two, the all-degrees Mordell bound applies to every point considered by the Siegel clause. Each prime ideal norm is at least one, so the additional logarithmic conductor term only increases the Siegel upper bound. Thus, assuming the Mordell bound, the independent Siegel cases have genus zero with at least three points at infinity, or genus one with at least one. [Section 16(c–d)](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-EffectiveMordellSharp) · [Compiled Lean audit](https://github.com/tomato414941/truth-mines/pull/88#issuecomment-7625374123)
