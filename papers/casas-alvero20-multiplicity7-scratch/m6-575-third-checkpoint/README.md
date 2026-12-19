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

Later author checkpoint: the a=f=1 angular chart with f repeated is now
closed, including the formerly pending pieces of this chart. For c=0
use Q(0)=q2=0 directly; the two scripts for sparse and dense d/e return
unit gcds after the expressly separated e=0,1 or d=0,1 charts. For c≠0,
the four special-special cases are reconstructed by the corner atlas.
For dense d/e the elimination projection has degree 2236 and no shared
factor; the only extension notice EEXT 10 2 is resolved by the degree-20
tower rerun, using irreducible X^20+X+2 over F19. Rerun the dense Python
shape, dense projection, dense atlas and dense tower in that order,
recording stdout in their matching logs. Zero-case scripts and corner
Python/C++ run separately. All charts keep K≠0 and reject only after
simultaneously imposing the marked-root equations. Only this angular
chart is closed: a≠f and the all-inner zero cluster remain.
