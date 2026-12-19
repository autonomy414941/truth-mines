# Multiplicity 7, mask 575: third author checkpoint

Not an independent verification or a complete mask exclusion. For the angular case
f=0, q0=0, and a,b,c,d,e all nonzero, normalize a=1. The generic projection
uses Q(d)=Q(e)=0 outside d=e=1 and solves q2 from one nonzero denominator;
the other two angular tests are H9(c)/c² and H8(b)/b. The atlas emits no CASE,
extension request, zero polynomial or common-denominator exception. The
separate unit projection treats exactly one or both of d,e equal to 1; its
atlas reports DONE and no CASE or extension. Run the shape Python script
to its matching log, then build/run the generic projection and atlas in
order (C++20, FLINT; redirect stdout to matching log at each stage).
For the unit chart run the Python unit projection into its matching log,
then build/run the unit atlas; likewise for the repeated-a1 simple chart.

The repeated-a1 simple chart (a=f=1, d/e=0/1 and the other not, c nonzero)
is a partial author-side scan. Its four denominator consistency gcds are
units. A full proof still requires c angular zero, the special-special
intersections, dense d/e, a angular distinct from f, and the nested
all-inner zero cluster. The dense repeated-a1 source is exploratory and
not a proof. No Ready PR is claimed.
