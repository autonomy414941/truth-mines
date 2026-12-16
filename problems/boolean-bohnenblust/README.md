# Bohnenblust–Hille constants on the Boolean cube

Status: open

## Target

For every complex Walsh polynomial of degree at most d on an
arbitrary fair Boolean cube, how fast must the dimension-free
constant bounding the ℓ^(2d/(d+1)) norm of its Fourier coefficients
by the supremum norm grow? Seek an unrestricted improvement in the
growth order or a lower bound proving divergence.

## Starting point

Literature checked by reading the papers. [Ivanisvili](https://arxiv.org/abs/2609.12427)
proved polynomial growth. [Slote, Tseng and Volberg](https://arxiv.org/abs/2609.21144)
use weighted low-degree bounds and balanced random partitions.
[Barbosa et al.](https://arxiv.org/abs/2610.15363), Theorem A, give
O(d^(5/2) (1+log d)^3) for the Boolean cube. The exponent reflects
a d^(3/2) estimate for the second level and a further factor d from
hypercontractivity in their induction.

## Strategy

Test whether the quadratic coefficient estimate can be made linear
in d, and whether projections with one coordinate deleted allow a
direct recurrence. Seek a simpler route to the whole bound using
entropy of ordered supports and mixed coefficient norms. No
auxiliary restriction of the polynomial class is intended.

## Branch / PR

No submission.
