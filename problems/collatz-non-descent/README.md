# Collatz non-descent exponent

Status: open

**Question.** Improve the upper bound for the number of positive integers at most X whose shortcut Collatz orbit never falls below its start. Seek an unconditional new exponent beating 0.94476.

**Baseline (literature).** Lagarias, American Mathematical Monthly 92 (1985), Theorem F, gives exponent H₂(log₃2)≈0.949956. [Hughes, ed. 6](https://mathdiscoveries.org/results/collatz-two-window-non-descent) combines a two-window collision argument with a quantitative Subspace Theorem hypothesis to give 0.94476. See that preprint for Nashida's earlier shift method. Prior work on predecessor counts concerns a different event.

**Plan (argument to investigate).** Apply the arithmetic tensor geometry abc bound (OpenAI/math Family 383) to separate congruent shifts at two places. Then price repeated parity words jointly by entropy under common high-bit variation. Test multilinear and multiple-split bounds against the two-window saddle.
