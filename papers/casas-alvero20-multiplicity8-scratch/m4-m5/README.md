# Further scratch: masks 399, 1103, 287

This records a provisional coverage argument for three more masks of the
degree-20, exact-multiplicity-eight case. The shared proof still needs
independent verification of the valuation reductions and an integrated
certificate; this is not a Ready submission.

The generic outer m=4 calculation uses the Newton divided differences
starting at ratio 1. The ratio of H11 is recovered via two linear equations.
In the generic three-distinct-other-ratios chart, evaluate the resultant
over a cubic extension of F19 at enough distinct points for the degree
bound, interpolate, check descent to F19, and factor. The degree is 1247.
Replay covers the first nonzero denominator and tests the third root when
the alternate denominator is used. Degree 459 is the largest factor. The
smaller-chart output feeds the rational and quadratic lifts. Exact alias
cases use degree-preserving resultant gcd tests at 101. Tools with
superseded names or a debug suffix are not the final run; use
mult8_m4_generic_replay2.cpp for the denominator fallback.

For mask 287 the H1 leading forms after each actual alias are linear,
a nonzero multiple of a square, a cube, and a fourth power. This disposes of
the H12 ratio if it is a nonzero simple residual root or if its ratio is
zero and the root polynomial has nonzero constant. A zero ratio need
not be an actual center root when the constant vanishes.

For a nonzero multiple H12 ratio, set it to 1 and impose Q(1)=Q'(1)=0.
The other low Hasse equations then give two linear constraints on the
coefficient z=q3. The H11 ratio d obeys d^2-2d+10z=0; take the norm of the
remainder of Q modulo that quadratic and keep the separate possibility
d=0. The degree-1910 resultant leaves at most a few charts after computing
gcd(Q,H8) and checking the zero ratio separately. In the generic replay
the degree-two V-gcd at label 26 has only c=16 with b=8. The linear
equations for z specialize to (18z+13,17z+4); these have no joint solution.
The rational exception at (7,1,7,1,1) with separate actual H11 root uses
mult8_m5_rational_7_half.py, including its order-four contradiction.

For a zero multiple-or-ambiguous H12 ratio, the chart with H8 outer has a
second linear constraint from H8 at ratio 1; use two bivariate
determinants and test d^2+10z=0. The chart H8 inner but H9 outer uses q1=0
instead. H9 inner and some low witness outer is excluded by the small-tail
argument or the equation at d when H10 is outer. If all low witnesses are
inner, the weighted quintic profiles are computed before H1. The residual
zero charts with lowest term t^2 and H8/H9 both inner reduce again by the
small-tail argument. In the other profiles the H12 root is simple (or
absent at zero), and the H1 square is nonzero when H16 is the same witness.
The surviving test scales are 1 and 1/2. Use precision 20 for the e=1
lift in mult8_m5_quintic_lift.py; earlier precision 8 exhausted digits
before checking the last nonzero residual.

Build the C++ files with a C++ compiler and libFLINT, for example
g++ -O2 mult8_m4_outer_234_norm.cpp -o mult8_m4_outer_234_norm -lflint.
The Python files need SymPy and the supporting scripts in the parent
directory (keep them on PYTHONPATH or copy them into a private work area).
Some exploratory scripts are retained, not all are proof entry points.

Remaining exact-multiplicity-eight mask: 447, m=6. Lower root
multiplicities and full proof audit are not covered.
