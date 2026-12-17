# Full coverage of the distinct-site mixed-phase quotient

This closes the remaining low collar in the stationary quotient
for the mixed-phase, distinct-site 2+3 pole of the one-primary,
five-satellite angular problem. It is a contribution to that
boundary obstruction, not a statement about all positive masses.

The new negative-collar continuation
`node verify-coorbital-mixed-middle-height.js --negative-join`
checks seven panels, taking 67,605, 18,811, 3,861, 48,837,
27,681, 4,221 and 79 tests respectively. Two leaves transfer
to the previously excluded simple branch point near -.411575.
These panels deliberately leave two windows; they do not
omit unresolved boxes. The separate exact Taylor/Cauchy
negative-corner certificate covers the window around 1-sqrt(2).
It counts all three quotient sheets by exact Rouché inequalities
and bounds the actual phase and energy functions on the
distinguished sheet. The reciprocal sector certificate and its
exact real-energy factor cover the entire other window.

The geometry can be checked independently of the root
continuation code: run
`python3 verify-coorbital-mixed-quotient-cover.py`.
It checks all 105 elementary cells in the common partition of
21 closed central rectangles. The central target is
`[-2,2] + i[0,6]`, and reflection gives its lower half.
The horizontal and side caps already cover the complement.
The real trace is excluded by the separate real-axis proof,
which uses the additional necessary coefficient where needed.
The invariant axes where d is not a valid coordinate are
covered by the earlier cubic quotient and axis analysis.

In particular this claim concerns candidates satisfying the
physical pole's necessary conditions, including the stronger
real-axis test where used. It is not the assertion that the
first-coefficient equations alone have no real solutions.
It does not follow that a positive-dimensional exceptional
mass stratum in the interior of the mass simplex must meet the
one-primary boundary. There is no such implication in this work.

Review priorities: audit the passage from a physical fibre to a
signed constant-energy pole, the reduction to positive reciprocal
normals, and both normalisations used in the reciprocal chart.
Re-run the constituent leaf certificates as well as the small
cover checker; the geometry check does not certify their arithmetic.
The new exact local verifiers provide reproducible root counts,
jets and strict remainder inequalities, not a Lean proof of the
physical reduction. An independent review is still needed.
