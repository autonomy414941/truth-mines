# Two consequences of the arbitrary-real-scales candidate

Assume the theorem and exact block exclusions in the new manuscript
are correct. The statements below are separate from its arithmetic
all-fibre conclusion.

## Relative algebraic genericity throughout the small orthant

Let \(B=(0,\eta_0)^3\) be the real light mass box with fixed
heavy masses \(1,1,1/4\). The bad set of parameters whose
positive physical normalized fibre is infinite is semialgebraic:
the normal equations and positivity conditions are semialgebraic,
and fibre dimension for semialgebraic sets is semialgebraic in
the parameter. In this setting infinitude is positive dimension.
The rational triples with prescribed 7-adic orders \(1,6,35\)
are dense in \(B\) (the single-coordinate values can be chosen
independently by rationals with denominators prime to 7).
Every one of those triples has finite fibre. The bad set has
empty interior in the box.

Choose a quantifier-free polynomial sign description of the bad
set in the box. Away from the zero sets of its finitely many
nonzero polynomials, those signs are locally unchanged; any
bad point there would give an open set of bad parameters.
The product of those nonzero polynomials therefore vanishes
on every bad parameter in the box. This gives finiteness on a
relative Zariski-open dense portion of the small **real** box,
with no p-adic condition on that portion. It does not imply
finiteness at all real points in the box or genericity on the
whole fixed-quarter slice outside that box.

## Effective threshold, not an evaluated threshold

One can make the existence of a uniform real threshold effective
without numerically locating a discriminant. Form the finite
semialgebraic disjunction of the block systems used in the pole
proof, with light masses \(0<m_i<t\), physical
\(0<U<300\) and \(MU^3\ge A^3\). Use reciprocal signed-distance
variables to make the squared metric ties and force equations
polynomial. Include the finite middle-bond alternative and, for
double attachment, the finite signs and reciprocal square-root
variables in torque (T); a positive real square root of the
opposite binary mass ratio is imposed by one polynomial equality
and positivity. Real and imaginary components are taken throughout.
The conversion does not assert that a semialgebraic solution
lifts to a six-body curve: it deliberately relaxes the hypothesis.

The Puiseux exclusions prove that this disjunction is infeasible
for all sufficiently small \(t>0\), even after the p-adic
hypothesis is dropped at the block level. Eliminate all
variables except \(t\) by real quantifier elimination. For
each nonzero output polynomial, clear denominators and remove
any power of \(t\). If the resulting constant coefficient is
nonzero and \(H\) is the sum of absolute values of its
nonconstant integer coefficients, it has no positive root below
\(1/(1+H)\), by comparison of the constant and nonconstant
parts. Taking the minimum of these rational bounds and \(1/100\)
gives a computable positive admissible interval. If the output
list is empty, the truth value is constant on the chosen interval.
No such full elimination has been run. This argument makes the
uniform threshold effectively computable; it does not supply an
evaluated value or practical running-time claim.
