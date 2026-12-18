# Polynomial inscriptions on winding arcs

The theorem [polynomial_inscriptions](Inscription.lean) inscribes any $2d+2$
distinct concyclic points by a complex polynomial of degree **exactly** $d$,
for each $d\ge 1$. The images are distinct and can all be required to lie in
any prescribed tail of a single winding arc.

## Precise hypotheses

For the given nodes there is a number $0<\mu<1$. Take continuous real
functions $r,\theta$ with $r>0$ on $[0,\infty)$ and $r(t)\to0$. Assume
there are no $C,a>0$ with $r(t)\le C e^{-at}$ eventually. For some finite
$M$ require the following inequalities for $s,t\ge0$.

* If the two radii are within a factor of two, then
  $|(\theta(t)-t)-(\theta(s)-s)|\le M$.
* If $t\ge s+M$, then $\mu r(t)^2\le r(s)^2$.

For any $T\ge0$ on whose tail $r(t)e^{i\theta(t)}$ is injective, the
polynomial sends the nodes to distinct points of this tail. Angles are in
radians. The functions in Lean are continuous on the real line. Constant
extension to the left suffices.

In particular, one may take $\theta(t)=t$ and any strictly decreasing
radius with the stated decay. An oscillating example for given nodes is
$r(t)=(1+\varepsilon\cos t)/\sqrt{1+t}$, with $\varepsilon>0$ small enough
that $\mu(1+\varepsilon)^2\le(1-\varepsilon)^2$. Equal arguments modulo
$2\pi$ give the same numerator and strictly ordered radii at distinct
times. This example has radial increases on arbitrarily late turns.
The theorem gives a tolerance uniform in $M$, with no uniformity asserted
as nodes coalesce.

## Relation to the inscription problems

[Greene and Lobb](https://arxiv.org/abs/2412.09546) conjecture in
Conjecture 1.1 that any such nodes admit a nonconstant polynomial
inscription of degree at most $d$ into every smooth Jordan curve.
Their Theorems 1.2 and 1.5 treat $d=2$ and the pinwheel configurations,
respectively. They raise the question of nonsmooth target curves just
after Theorem 1.5. Here the target has a different hypothesis. The
conclusion is local to one arc, covers all degrees and cyclic configurations
and requires injectivity on the nodes. At $d=1$ it places every cyclic
quadrilateral up to direct similarity. The general smooth conjecture
and the unrestricted square peg problem remain open in this work.

[Paloviita](https://doi.org/10.5281/zenodo.24784987) treats squares on
monotone spirals. [Jandhyala](https://doi.org/10.5281/zenodo.25166552)
proves the no-exponential-bound theorem for rectangles in Theorem 1.5,
and gives a robustness result in Lemma 15.1. See also the October notes
credited in §1.4 there. We use the idea of sliding angular windows with
opposite radial comparisons and the distinction between slow losses and
recurring substantial drops. For rectangles the comparison is equality
of two drops of squared radius. Arbitrary cyclic nodes give unequal
weights, with no pairing assumed. The arguments below handle the
resulting weighted equation, including the stability of its signs.

## Proof guide

### 1. Eliminate the radii

Normalize the nodes to the unit circle. Use $P(z)=z^d S(z)$ there,
where $S$ has exponents $-d,\ldots,0$ and real constant term.
[Reflection](Reflection.lean) clears negative powers. The two expressions
$z^d\,2\operatorname{Re} S(z)$ and $z^d|S(z)|^2$ both come from
polynomials of degree at most $2d$. The first retains every parameter
of $S$ in its coefficient slices. On deleting *any* node, evaluation of
$2\operatorname{Re}S$ is therefore a real linear isomorphism by the root
bound and dimension. Interpolate on that deletion, then evaluate the
error at the deleted node.

This gives a single real relation $\sum w_i y_i=0$, with
$\sum w_i=0$ and every $w_i\ne0$. It holds for the full nonlinear
measurements $y_i=|S(z_i)|^2$ because the two cleared polynomials
agree everywhere once they agree at $2d+1$ points. See
[Sampling](Sampling.lean) and [Certificate](Certificate.lean).
At $S=1$ the first map is also the derivative of the second.
[Local](Local.lean) and [Chart](Chart.lean) apply the inverse function
theorem on a deletion and use the exact relation to fill the missing
coordinate. This produces a continuous local choice, with positive
leading coefficient and continuous phases. Clipping extends the choice
to trial measurements outside the neighborhood.

The construction adapts the finite-support elimination method from
[Alpöge–Anonymous–Claude](https://math.mit.edu/~drew/alpoge-anon-claude/).
The relevant checked reading-edition modules are
[VanishingPolynomialViaCounting](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/AuxiliaryPolynomials/V/VanishingPolynomialViaCounting.lean#L195-L205)
for coefficient recovery and [its support argument](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/AuxiliaryPolynomials/V/VanishingPolynomialViaCounting.lean#L295-L319)
for substitution constraints, and
[GridExtensionAndEliminationDescent](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/Elimination/G/GridExtensionAndEliminationDescent.lean#L192)
for propagation of vanishing from bounded degrees. Here the dimension
argument is dualized to produce an annihilator on samples and the
support bound is shared by the tangent and quadratic substitutions.
All required polynomial arguments are proved locally.

### 2. Make the weighted relation change sign

[Envelope](Envelope.lean) takes the tail maximum $f$ of the squared
radius. It is continuous and nonincreasing, with
$\mu f(t+M)\le r(t)^2\le f(t-M)$.
[Flatness](Flatness.lean) turns the decay hypothesis into arbitrarily
late flat intervals of any fixed length. Up to reversing all signs, put
one positive weight early, the other positive weights late, and all
negative weights in the middle. Normalize positive mass to one, with
shares $p,q>0$. We need the sign of

$$p f(t-a)+q f(t+b)-f(t)$$

to change even under independent bounded errors in time and small fixed
relative errors in the heights. [Selection](Selection.lean) is the
uniform selection theorem.

* **Small local losses.** If the signs never reverse, translation of
  levels must nearly preserve the order of weighted means.
  [Parabola](Parabola.lean) and [Transfer](Transfer.lean) test the excess
  above a line plus a small concave quadratic at a positive maximum.
  Two nearby levels with almost the same weighted mean give a strict
  contradiction by the quadratic gap. At the last occurrence of a
  given drop factor over a time $H$, this bounds all later one-step
  translations from above. The last occurrence itself supplies the
  lower bound. [Powers](Powers.lean) iterates these estimates a fixed
  number of times. [Discrete](Discrete.lean) and [Gentle](Gentle.lean)
  use the same integer offsets at two different last drops to force
  opposite signs.
* **Recurring drops.** After dilation there are recurring fixed losses
  over length four. Choose the last long flat interval before such a
  loss. [Stretch](Stretch.lean) bounds the time to the next prescribed
  drop by geometric decay over the intervening blocks.
  [Rates](Rates.lean) chooses two exponents on opposite sides of the
  weighted comparison. [Force](Force.lean) uses exponential barriers
  and a maximum principle to force both strict signs, with the time
  bound paying for relative errors in the second comparison.
  [Recurrent](Recurrent.lean) rescales to the desired time tolerance.

### 3. Match all angles and radii at once

[Balance](Balance.lean) exploits that throughout the slide at least
one side of the window stays flat. At weighted balance this forces
*all* relative heights into the neighborhood of the local inverse.
[Phase](Phase.lean) assigns disjoint time slots even to nodes with
identical $d$th powers. [Anchor](Anchor.lean) subtracts a common
angular error and clips the residuals during the search. Clipping
is inactive at a solution since the radii are then comparable.
[Matching](Matching.lean) solves the weighted relation and all phase
equations in a single box using the repository's existing Brouwer
theorem. [UnitCircle](UnitCircle.lean) recovers the polynomial, and
[Inscription](Inscription.lean) removes the normalization.
