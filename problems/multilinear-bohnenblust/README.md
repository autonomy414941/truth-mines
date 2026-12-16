# The sharp real multilinear Bohnenblust–Hille constants

Status: open

## Target

Resolve the sharp values in the [Pellegrino–Teixeira Universality
Conjecture](https://arxiv.org/abs/1604.07595), namely
B(R,m)=2^(1−1/m) for every m. Also seek an unrestricted improvement for
[optimization problem 26b](https://teorth.github.io/optimizationproblems/constants/26b.html).
Here each monomial uses exactly one sign in each of m disjoint groups
of variables. This differs essentially from 26a.

## Starting point and strategy

By reading the sources, the known lower bound for the supremum is 2,
and the listed improvements concern upper bounds. The Boolean lower
bound in [#689](https://github.com/tomato414941/truth-mines/pull/689)
relies on common vertices in adjacent groups. Simply identifying such
variables would destroy multilinearity in the required disjoint groups.

Seek a new disjoint group construction, or a proof using sharp
vector-valued inequalities. First test dimension-m codes of disjoint
events, each fixing one private selector per group with no two events
using the same list of selectors. This could create ternary forms on
which to iterate a four-copy selector. Track both the proposed sharp
bound and the uniform value, and seek an unrestricted result.

## Branch / PR

None.
