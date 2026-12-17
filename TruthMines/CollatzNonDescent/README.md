# A two-window argument for Collatz stopping times

This is research code preserved for possible reuse. The exponent is
superseded by [Jha, v2](https://doi.org/10.5281/zenodo.25202943).
No record is claimed.

Use the shortcut Collatz map taking an even integer to half itself and
an odd integer to half its triple plus one, with the addition performed
before the division. For all sufficiently large X the number of positive
starts x through X that stay at or above x for the first
⌊377 ⌊log₂ x⌋ / 250⌋ steps is at most X^0.943.
See `long_stopping_times` and `infinite_stopping_times` in
[Counting.lean](Counting.lean).

The two-window strategy comes from [Hughes](https://mathdiscoveries.org/results/collatz-two-window-non-descent)
and [Nashida](https://doi.org/10.5281/zenodo.22986641). Here a single
estimate uses all pairwise distances. The arithmetic input comes from
the existing Lean proof of [OpenAI Math, Family 383](https://github.com/openai/math/blob/main/CONTENTS.md),
via the constant-multiple version of abc in `Core.NumberTheory.ABC`.

* `Orbit`, `Radical`, `Separation` and `Lists` prove the bounds on shifts
  and list sizes. The difference of two candidate shifts is small at the
  real place and carries divisibility by large powers at 2 and 3.
* `Prices`, `Average` and `Comparison` prove an abstract inequality for
  triples of binary words. On a paired tree a disagreement leads to a
  bonus in the logarithmic weight. The sum of squared mean spins in each
  fiber controls the attainable average bonus.
* `Windows`, `Tilts`, `Bounds`, `Scale` and `Counting` put the estimates
  together, including the integer widths and asymptotic quantifiers.

Jha obtains exponents 0.9288 at 1.5 log₂ m steps and 0.9229 at
1.91 log₂ m steps for arbitrary intervals of m consecutive integers.
The ability to split a parity word into many blocks is important to
those stronger estimates.
