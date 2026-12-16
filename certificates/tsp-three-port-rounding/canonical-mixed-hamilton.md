# Canonical mixed laws for Hamilton-decomposable path cores

Let x be a path subtour point with terminals s,t, with core weight
w obtained by deleting both terminals. Write alpha_i=x_si and
beta_i=x_ti. If w is a convex combination of Hamilton paths,
then x has a canonical mixed law. The terminal odd set is {s,t}
with probability 2/3, and empty otherwise. Each terminal chooses
a single attachment label in each mode with its fractional
marginal; it uses that edge once or twice, respectively. The
expected multiplicity of every edge is exactly (4/3)x, and every
unit edge is used in every state.

There is no bound on the number of vertices, core cycle rank,
or exchanges between component Hamilton paths. This is a structural
sufficient condition, not an assertion that all path subtour cores
are Hamilton-decomposable. A strictly positive subdivided K4
example in this PR shows that implication is false.

## Two Hamilton paths, arbitrary endpoints

Let P and Q be spanning Hamilton paths, with both endpoints of P
attached to s at half weight, and both endpoints of Q attached
to t at half weight. The core weight is (P+Q)/2. Choose A to be
P or Q fairly, called the base, and B the other. Denote the two
base endpoints a,b; orient B so a precedes b. Write its path
as the consecutive intervals U (start of B to a), M (a to b),
and V (b to end of B). The intervals U and V may be empty.

Conditional on this base, in odd mode take either A+U or A+V
with equal probability. In A+U the remaining base odd vertex
is b, and the other odd vertex is the start of B. Attach them
once to their respective terminals. In A+V do the analogous
thing with a and the end of B. The two terminal profiles
are both uniform on their own two labels. In even mode take
A+M; it is Eulerian. Independently sample a uniform label at
each terminal and attach it twice. Both modes remain connected
because every state contains its spanning base A. Common
edges always appear, even if used twice by the added interval.
The rule also works when endpoints are shared.

Conditional on the base, the expected core vector is

    (2/3)(A+(U+V)/2)+(1/3)(A+M)
      = A + (1/3) B.

Averaging the two base choices yields (2/3)(P+Q), exactly
(4/3) times the fractional core. The terminal charges are
(2/3) times the label law plus (1/3) times the doubled label
law, also exactly four-thirds. The proof uses no finite atlas
or optimization.

## General terminal profiles by mixing

Given a Hamilton-path convex combination for w, its total
probability of an endpoint at index i is its fractional
core degree deficit alpha_i+beta_i. In each sampled path
colour each endpoint i independently S with probability
alpha_i/(alpha_i+beta_i) when the denominator is positive,
and T otherwise. This realizes precisely the required
terminal incidence profiles in expectation. The expected
number of S endpoints is one, so the total probability of
all-S paths equals that of all-T paths.

A component with one endpoint of each colour is a feasible
integral s-t path after adding those terminal edges, and can
be used once or doubled. Couple the all-S and all-T path
masses arbitrarily. Every equal-mass pair gives the
half-mixture above and yields its exact canonical rule.
Combining those laws preserves the unconditional
fractional margins in both modes because they all have
the same 2/3 and 1/3 mode probabilities. Any edge of core
weight one appears in every Hamilton path of the decomposition
and hence in every output state. A terminal edge of weight
one is the unique label of its terminal.

## Consequences and scope

The direct vertex-split application to an ordinary tour point
does not by itself give a new tour class. If its vertex-deleted
core already decomposes into Hamilton paths, their end labels
have exactly the weights of the deleted vertex's incident
edges. Adding that vertex back to each sampled path is already
a decomposition of x into Hamilton cycles, at factor one.

A nontrivial assembly instead uses a ring of path blocks with
unit seam edges, connecting each t to the next s. Synchronize
the blocks' odd/even modes. In odd mode use every seam once;
in even mode omit one seam and use the others twice. Both
modes produce connected Eulerian states and charge each seam
at most four thirds. This can round points not in the
Hamilton-cycle hull: include the standard two-rail path gadget
with each rail of length at least two. Any Hamilton cycle of
the ring would give a Hamilton s-t path inside that block,
which its support does not have. Indeed the two rail parities
must differ for an s-t path, and a Hamilton path uses no edges
of the even rail, leaving its interior unvisited. The ring is
fractionally feasible by the usual terminal cut check.

The relevant condition reduces to actual Hamilton decomposition
of the fractional core, not merely to its graphic and degree
bounds. In particular it subsumes the non-direct theta argument
once matroid intersection produces that decomposition, and
subsumes bounded-exchange reductions for Hamilton-decomposable
cores. It does not replace the fractional-deficit analysis for
cores outside the Hamilton hull. There is no claim here about
the computational cost of finding the initial decomposition.

The supplied verifier exercises the explicit two-path rule,
including common and distinct endpoints, and rejects a corrupted
mode. Exact expected equality, conditional terminal margins,
mandatory common edges, parity and connectivity are checked.
The arbitrary-size proof is analytic, not inferred from those
finite checks and not Lean-formalized.
