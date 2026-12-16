# Kaplansky's zero-divisor conjecture in characteristic zero

Status: open

## Target

Determine whether a torsion-free group can have nonzero zero
divisors in its integral or complex group algebra. See
[Lee and Miasnikov, Question 10.1](https://arxiv.org/pdf/2612.02155#page=72)
for the random-group route. This is separate from questions on units
and idempotents.

## Evidence and route

**Published argument.** The positive-characteristic constructions use
paired letters to identify products in a quotient. Constant nonzero
cross-intersections of link sets over the coefficient field would give
zero divisors via signed cancellation. [Mghirbi and Douglas, Section
8](https://arxiv.org/pdf/2611.04599#page=32) rule out rank one
over the complex numbers for any diagonal letter weighting supported
on inverse pairs, assuming squared-turn decay on both sides. Each
incidence matrix has rank greater than half the active alphabet.

**Argument to explore.** Instead of a diagonal weight fixed on
letters, study signed cancellation as a flow on the product of two
labelled graphs. Weight on an edge can depend on finite matching
data. Try to make the divergence a nonzero decomposable tensor on
the two vertex sets while retaining the collision estimate, or
derive a new obstruction to the full cancellation mechanism. The
ultimate target is the characteristic-zero problem.

## Turn 1, revised strategy

**Lean.** A stronger target than excluding
letter weights is to rule out cancellation by *every* finite
simultaneous component in a matching model, even when the components
can have arbitrary shapes. Split occurrences of each letter into
ports. Match opposite occurrences of each port. Type frequencies
are positive and the two ends of each port have equal masses.
For each oriented letter let U_t be its type-by-port incidence,
normalized by square roots of vertex mass over port mass. Thus U_t
is isometric. Take arbitrary complex vertex weights on both sides.
Assume square-summed reduced path decay in this model, with the
matrix products of successive U_inv(t)^* U_s recording paths.
This includes the one-port squared-turn model. It allows hidden
matching states with different conditional transition laws.

**Lean.** Every directed pair of ports admits a finite branch,
since otherwise a nonbacktracking paired path would persist to
every depth, violating decay by Cauchy-Schwarz. If every finite
product tree balances, glue any branch to a fixed branch at the
other end of its incoming edge. Every branch with the same incoming
port pair has identical total, and reversal negates it. The product
of the vertex weights then equals a sum of arbitrary blocks
U_t D_t V_t^*, up to nonsingular diagonal scalings, with inverse
blocks negating one another. This flow reduction does not assume
regularity or a preassigned local cancellation rule.

**Lean.** On each side form the controllability Gramians
F_t from reduced path products. H = I + sum U_t F_t U_t^*
satisfies U_t^* H U_t = F_t + F_inv(t). For arbitrary nonzero
paired subspaces L_t = L_inv(t), W = span U_t L_t has dimension
strictly greater than half their total dimension. To see this,
compress H to W and take its inverse Z on W, zero off W.
The trace of ZH equals dim W. For J with columns a basis of
L_t, Z dominates U_t J (J^* (F_t+F_inv(t)) J)^(-1) J^* U_t^*.
Taking traces against U_t F_t U_t^* and summing each inverse
pair gives at least dim L_t. The identity term contributes a
strict gain. Apply to the ranges and row spaces of the D_t and
use Sylvester's rank bound to exclude rank one.

This obstructs the finite-state component mechanism. It
does not exclude extra equalities in a particular quotient, or
coefficients depending on the entire outcome of a matching.

**Lean.** The finite tests theorem gives a single list of component
profiles that catches *all* pairs of complex type weightings, with one
test per root type pair and one per pair of ports of a generator.
Summability of the observed squared word probabilities suffices,
summing over the hidden matching states before squaring. A six-letter
two-colour example with all cross-intersections nonempty has decay
ratio 8/9.

**Next argument.** Advance from potential trees to actual finite
random matchings. Expose one of the finite tests adaptively by
requesting simultaneous steps to unused vertices of specified types.
While a positive fraction of every type remains, permutation switching
bounds each conditional success probability below by a uniform
constant. Repeat linearly many times for exponentially small failure.
A realized test should force its total to vanish if all synchronized
components balance, by telescoping the flow. This would exclude even
type weightings selected after seeing the whole matching, with an
error small enough to handle subexponential conditioning.
