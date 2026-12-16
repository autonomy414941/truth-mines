# Left continuity on fraction graphs

Status: solved

## Result

**Lean** ([Ready PR #694](https://github.com/tomato414941/truth-mines/pull/694),
commit 603b7681). Negative answer to
[de Boer, Buys and Zuiddam, Problem 7.1](https://arxiv.org/pdf/2404.16763#page=41).
The parameters (5n+2)/(2n+1) increase to 5/2 but the asymptotic
spectrum distance to the pentagon stays bounded below by a positive
constant. A single finite spectral point separates the pentagon from
all smaller fraction graphs by a uniform gap. The Lean theorems are
StrictCircle.problem_7_1 and StrictCircle.common_point. The local
build, compiled audit of all 26 modules and static gate passed.

## Method

**Lean.** Split a comparison by output copy. Writing 5x=pi+u gives
the output site and offset. Close sites (equal or adjacent), and
two-step shifts on which the offset fails to increase, force
confusability. The previous window obstruction required restrictions
on the bins. Here the site and offset maps are arbitrary functions
of the entire input word.

First bound the number of occupied output words. Keep a single
representative of each. The number of confusable ordered pairs
is at most 15^n since each input copy and word determines its own
input and at most 3^n possible neighbors. For arbitrary offsets,
on a set of density w we prove a lower bound 15^n (1+c)^n w^(4k)
with absolute c>0 and k. For the weighted count on two sets, the
proof tracks (p/w^r)^k with p the mass under the uniform close-pair
law, w the pooled density and r slightly larger than one. Revealing
one endpoint of a close pair contracts entropy, giving the small-set
bound. The sum of the residual conditional entropies after exposing
endpoints elsewhere is bounded by −p log p. A low-cost coordinate
supplies a failed distance-two comparison via a cycle of conditional
medians. Splitting at a pooled median extracts a common rectangle,
permitting induction on the derivative of the count polynomial.

**Lean.** Then pay for repeated output words. For the positive kernel
of the pentagon and the signed dual from the fractional spectrum
separation, tilt both input and output distances. When replacing
output distance by input distance, a fiber using two input sites at
one position forces every neighbor to stay close to both. The
fourth-power saving pays for the whole fiber. The two tilt costs
cancel to first order, giving exponential loss in every comparison
of powers with arbitrary auxiliary copies. Amplification and
separation give a point with uniform slack. Take an ultrafilter
limit on the targets with parameters 5j!/(2j!+1).

## Scope

The separate left continuity question for Shannon capacity is
unresolved. A spectral point with a jump need not minimize on the
pentagon. The previous exploration and method obstructions for sparse
codes are preserved in the turn log.
