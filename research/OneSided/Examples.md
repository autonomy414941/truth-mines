# Arithmetic, angular bounds and checks

## 1. Arbitrary orders of approximation on the favorable side

Take the [example of Dense](../Dense/Tests.md) from the extremal
Kerr string at mass one, but take circle length $2\pi L$ with
$L=2/(\sqrt3\,\theta)$. Here $\theta\in(1,2)$ is irrational.
Using its $S=\Lambda S_0$ and $K/c$, for integral characters
$(p',q')$ this gives
$$
               m=\Lambda(-p'+\theta q'),\qquad n=p' .
$$
The equality at the equator and sign of the first correction in
[Critical, Example](../Critical/Example.md) are unchanged.
The adjustment of $L$ just makes a local isometry with a different
period. The change of $\Lambda$ does not change the real line
of $S$, the affine generator or the normalized jets.

Here is a choice with **vanishing two-sided product limit
inferior at any speed**, and satisfying (2) for sufficiently
large speed. Use a simple continued fraction
$$
   \theta=[1; A_1,1,A_3,1,A_5,1,\ldots],\qquad
                    A_{k+1}=Q_k^{k+2}+1\quad(k\text{ even}),
$$
where $P_k/Q_k$ denotes the convergent through index $k$,
starting at $P_0/Q_0=1$. These choices are recursive on earlier
denominators. Even convergents are below $\theta$ and satisfy
$$
  0<\theta-P_k/Q_k<1/(A_{k+1}Q_k^2)<Q_k^{-(k+4)}.
$$
Thus $mn>0$ and $|mn|$ tends to zero on that sequence, with
approximations of arbitrarily high order.

On the other hand every $q'>0$ with $p'/q'>\theta$ satisfies
$$
                       q'(p'-\theta q')\ge1/3 .
$$
Indeed reduce the fraction first. If it is not a convergent,
Legendre's continued fraction theorem gives a lower bound $1/2$.
An upper convergent has odd index $k$, next partial quotient
one, and the complete-quotient formula gives
$Q_k^2|P_k/Q_k-\theta|>1/3$ since the complete quotient is
less than two and $Q_{k-1}/Q_k\le1$. Multiples only increase the
product. For small $|m|$ one may take $q'>0$ by sign reversal,
and then $p'>0$. So the adverse sign $mn<0$ gives
$$
                  |mn|=\Lambda p'(p'-\theta q')\ge\Lambda/3.
$$
The threshold $D$ for the resulting fixed geometry and line
is independent of $\Lambda\ge1$ by [Forms](Forms.md) and the
choice of $D$ in [Improvement](Improvement.md). Thus (2) holds
for all sufficiently large $\Lambda$. This is a genuine vacuum
example with the angular hypotheses of the new smooth theorem,
excluded by the arithmetic hypothesis in Dense. The string is
already symmetric. The example does not distinguish conclusions
of the theorems on a nonsymmetric solution. It uses a compact
extra dimension, and the adjusted $T$ need not be timelike at
the end. One cannot in general change the speed of the given
stationary field of a black hole. Exchanging the roles of the
odd and even large partial quotients also shows why even the
one-sided gap cannot be deduced from (1) of the statement.

## 2. Alternative tests and how sparse the moving band is

For $p\le P\le D$, the first line in (3) can use angular
derivative bounds on the sum of $b_j(s)$ in the band there.
Indeed a bound $C B^k(k!)^t$ on the $L^2$ norm of the $k$-th
Lie derivative by $K/c$ gives every individual coefficient
the bound $C v^{-k} B^k(k!)^t$. Taking $k$ the integer part of
$(v/(2B))^{1/t}$ gives exponential decay of order $v^{1/t}$
for $t>0$. For $t=2$ choose $B$ sufficiently small and for
$t<2$ allow arbitrary $B$. Exactly the same argument with $t=1$
and small $B$ on the second sector, for the triple, pays the
second line of (3) for every $s$. The projections are orthogonal
on each cut. No derivative of a moving cutoff in $s$ is taken.

There is a simple counting distinction between the band and
a whole cone. The frequencies in (11) of First or (19) of
Improvement satisfy
$$
       d e^s\le |n|\le M e^s,\qquad |m|\le (D/d)e^{-s}.
$$
Up to multiples and sign only a bounded number of **lines**
can occur on a cut. In fact $(e^s m,e^{-s}n)$ belong to a
fixed disk of radius $R$ in a lattice of fixed covolume $V$.
Independent pairs have determinant at least $V$ in absolute value.
If two lines occur, every nonzero lattice point in the disk has
length at least $V/R$ by pairing with a vector from a different
line. Differences of points in that disk have the same lower
bound if shorter than $R$ (then they too are in the disk).
Packing gives the result. If there is only one line, a long
list of multiples is possible when very small products occur.
On any [positive one-sided product floor](README.md) imposed
as $|m|\to0$, even that list in the adverse band is bounded
at large $s$ by taking its primitive vector, since the product
scales quadratically. Uniform counts per cut were not needed
in the proof.

The moving-band condition may hold for functions that do not
have an exponential radial rate as in Dense. For instance on
an invariant cut coordinate patch with free torus action,
multiply one fixed character supported in that patch (using
a smooth base cutoff) by $\exp(-\rho^{-1/3})$. This is smooth
and flat and meets the large-character tests, while its norm
times $\exp(A/\sqrt\rho)$ is unbounded for every $A>0$.
It is a test of the distinction between bounds, without
satisfying a vacuum equation.

## 3. Verification and comparisons

[Sectors.lean](Sectors.lean) verifies the two signs of the
mixed term, mass at the taper, the band discriminant, the
two parts of the additional slope, the exponent in the source,
the small-$y$ absorption and the final one-sided product bound.
[check.py](check.py) uses Python and SymPy with exact arithmetic.
It tests the radial differentiated expressions including
the primitive for the price of the additional slope, three
relative derivatives and the mass correction, as well as
continued fraction bracketing and the first ten thousand
positive denominators on the upper side. The infinite arithmetic
claim follows from §1. The tests do not establish the angular
or radial estimates for metrics. See also the independent
[Ricci block computations](../Critical/check.py).

The prescribed-shell theorem in
[the earlier five-dimensional result](../../TruthMines/Results/FiveDimDegenerateHawkingRigidity/README.md)
takes a strict transverse bound. The [periodic theorem](../Critical/README.md)
uses an actual period and includes the first-correction test.
The [previous dense proof](../Dense/README.md) pays for the
order-$v$ term on both signs to obtain a common large rate or
assumes such a rate at the start. The present argument only
pays for this term on one sign, can start at a small rate, and
uses the quadratic source estimate while changing the slope on
very small adverse products. The [sector of the extremal ring](../RingCollar/README.md)
has a different limiting form and different hypotheses.
