# Subcubic synchronization

Status: open

## Target

Break the cubic barrier for the reset threshold of synchronizing complete deterministic automata over arbitrary alphabets. Seek an o(n³) general upper bound toward the Černý conjecture. [Szykuła, §§2.1–2.2](https://arxiv.org/abs/2608.24245) and [Gu](https://doi.org/10.5281/zenodo.25217464) describe this gap. Gu gives a conditional subcubic result and an unconditional cubic result.

## Central gap

[Draft #481](https://github.com/tomato414941/truth-mines/pull/481) reduces the goal to excluding a linear-size set S that loses at most K|w|/n² elements under every word w, for any fixed K and all sufficiently large n. It also gives an equivalent kernel certificate criterion and quantitative balance constraints on small tests. Approximate preservation of loads over short words still needs to imply a rigidity statement. Strong connectivity may be assumed in the reductions.

## Ruled out

- **Argument.** Pin–Frankl summation alone gives a cubic bound with leading coefficient 1/6.
- **Lean.** The exact balance model cannot hold even on one nonempty proper fiber. The linear span of the short translates already detects a change. The certificate allows small errors, and this step does not bound them from below.
- **Lean.** The draft's approximation on a large family of small tests already excludes proper inclusions between their short preimages. A simple change of cardinality does not contradict this.

## Next

Study the kernel criterion and the disjoint-fiber balance conditions. Look for an amplification of many tiny differences into a large weighted change. In particular examine whether imposing high occupancy simultaneously at many states can force a compression that is cheap per state lost. Check any proposed global step against Gu's short-image argument and the draft's obstruction.

## Branch / PR

Branch `subcubic-synchronization` at [Draft #481](https://github.com/tomato414941/truth-mines/pull/481). Current code at `9729422a` is structural and does not prove a subcubic bound. This is the second consecutive turn.
