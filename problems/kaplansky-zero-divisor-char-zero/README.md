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

**Lean, primary result.** [PR 716](https://github.com/tomato414941/truth-mines/pull/716),
`TruthMines.PairedTrees.rare_cancellation`, passed the selected
build and compiled and static audits. In the actual independent
uniform matching model there is a constant K depending only on the two
reference models. If every type in each population of size n has
at least ρn+2mK+1 copies, 0<ρ≤1, the exceptional fraction is at most
J(1−(ρ²)^K)^m. Here J counts root pairs plus pairs of ports of
each generator. Exceptional means some pair of nonzero complex type
weightings balances *every* connected component of simultaneous
steps. The functions may be chosen after seeing both matchings and
can have zero entries. The reference distributions certify observed
word decay and need not equal actual proportions.

**Lean, proof of the probability bound.** Expose one test adaptively.
Each request for a common step to a fresh pair of prescribed types
has conditional probability at least ρ² by a switching injection.
A successful exposure forces the test to vanish under any balancing
by telescoping the flow. Repetition and a union bound over the
finite tests work simultaneously for all complex coefficient choices.
For fixed positive type proportions this gives an exponential bound
in the smaller population. The consequence for conditioning of
subexponential cost follows by ordinary division (argument).

## Remaining questions

The central characteristic-zero conjecture is open. The proof
leaves room for exceptional configurations, extra product
identifications in the quotient, or separate coefficients at
individual copies of a type. In particular it does not give a new
zero-divisor-free group. A promising separate question is whether
the cone quotient has sufficiently few additional product
identifications for an imbalance witness to survive. No such
control was used in the theorem.

