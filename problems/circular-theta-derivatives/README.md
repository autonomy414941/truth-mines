# The asymmetric derivatives of Lovász theta on circular graphs

Status: solved

## Target
[Polak, PhD thesis, Chapter 9, p.120](https://ir.cwi.nl/pub/30367/30367.pdf)
conjectures left derivative +∞ and right derivative 0 at every rational
r>2 for the function r=q/p ↦ θ(C_{p,q}), confusability at cyclic
distance <p in Z/q. This is equivalent to a singularity of the integral
Turán constant on the circle. The [Ivanovs' formulas](https://ac.inf.elte.hu/Vol_033_2010/doi/219_33.pdf)
give continuity and explicit extremizers.

## Central gap

Closed in Lean. On the rational domain above 2 the left derivative
is +∞ and the right derivative is 0 at every rational.
The graph parameter uses the exact linear program of
[Bachoc, Pêcher and Thiéry, Proposition 3.1 (7)](https://arxiv.org/abs/1103.0444),
with opposite frequencies left ungrouped. Lean checks the construction
and optimality of the extremizer, the common-grid comparison, the
asymptotic rates and the passage to all reduced rational arguments.

A signed modular inverse gives a sine recursion for consecutive
moment differences. On the two sequences of Farey neighbors these
unnormalized differences are reciprocal products. A log-concavity
bound telescopes between wraps and only a bounded number of wraps
occur. The product mean tends to zero while the last product stays
bounded below. This gives both rates via a discrete Fejér comparison.

## Ruled out

- **Lean.** A finite left derivative and a positive right derivative
  are impossible at any rational above two. Neither conclusion
  requires assuming continuity or the known extremal formulas.

## Next

Review the submitted proof. The result is specific to theta.
The left-continuity question for the entire graph spectrum, including
the related problem for Shannon capacity, remains separate.

## Branch / PR

[circular-theta-derivatives, Ready PR #586](https://github.com/tomato414941/truth-mines/pull/586).
All nineteen modules passed compiled verification and the submission checks.
