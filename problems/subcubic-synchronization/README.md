# Subcubic synchronization

Status: parked

## Target

Break the cubic barrier for the reset threshold of synchronizing complete deterministic automata over arbitrary alphabets. Seek an o(n³) general upper bound toward the Černý conjecture. [Szykuła, §§2.1–2.2](https://arxiv.org/abs/2608.24245) and [Gu](https://doi.org/10.5281/zenodo.25217464) describe this gap. Gu gives a conditional subcubic result and an unconditional cubic result.

## Central gap

[Draft #481](https://github.com/tomato414941/truth-mines/pull/481) reduces the goal to excluding a linear-size set S that loses at most K|w|/n² elements under every word w, for any fixed K and all sufficiently large n. It also gives an equivalent kernel certificate criterion and quantitative balance constraints on small tests. Approximate preservation of loads over short words still needs to imply a rigidity statement. Strong connectivity may be assumed in the reductions.

## Ruled out

- **Argument.** Pin–Frankl summation alone gives a cubic bound with leading coefficient 1/6.
- **Lean.** The exact balance model cannot hold even on one nonempty proper fiber. The linear span of the short translates already detects a change. The certificate allows small errors, and this step does not bound them from below.
- **Lean.** The draft's approximation on a large family of small tests already excludes proper inclusions between their short preimages. A simple change of cardinality does not contradict this.

- **Argument.** No sufficiently large gap is possible in the joint row statistics described below. An exactly preserved coloring of ordered pairs with constant diagonal would give a common permuted partition, excluded by Gu's span argument.
- **Argument.** A fast rendezvous of many arbitrary inputs, even at every target, cannot alone disprove a cubic family. Splitting one state into n+1 copies with all lifts constant on input classes preserves the reset threshold to within one step but allows half the enlarged set to merge in one letter. It also prevents uniformly positive pointwise lower bounds on the masses in the cover dual.

## New constraints

See the second-turn log for the unformalized arguments. Take R=Qv of size m≥2. Suppose every return x↦xuv for |u|≤P, P≥n, misses at most e points of R. Put h=6(P+|v|)/n²+5e/m. Let t be the pair merging time divided by n². The distances D(x,y)=average over z in R of |t(x,z)−t(y,z)| change by at most h under each return. Their values have no gap greater than h and every row is an h-net of all realized values. This holds jointly for the laws of (t(x,z),t(y,z)) with bounded Lipschitz tests. In a putative cubic family one can take m linear and h tending to zero.

A complementary reduction takes the cost of a nonempty set to be one plus its shortest joint merger time divided by n². A uniform o(n) bound on the minimum partition cost, or equivalently on the fractional cover cost, is equivalent to subcubic synchronization. A slow set gives a dual witness. Thus it suffices to find arbitrarily many inputs per unit cost **from every subset of fixed positive density**.

## Next

Study how the homogeneous return statistics restrict the pairs encountered outside an initial image. The estimate alone allows concentration of the merger times at a common positive value. A second route is to charge joint-merging costs in covers while retaining control on the density of the input set. The unrestricted rendezvous problem could test those methods but needs an extra argument for the density condition.

## Branch / PR

Branch `subcubic-synchronization` at [Draft #481](https://github.com/tomato414941/truth-mines/pull/481). Current code at `9729422a` is structural and does not prove a subcubic bound. Parked at the second consecutive turn. The draft still records the verified reductions.
