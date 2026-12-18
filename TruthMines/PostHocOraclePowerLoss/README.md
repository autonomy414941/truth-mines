# Minimax power loss for post-hoc significance levels

A test designer knows the null law $P$, the alternative law $Q$, and a nonempty menu
$A\subseteq(0,1]$. The designer chooses one nonnegative score $E$ with null expectation
at most one. At level $\alpha$, the test rejects with probability $\min(1,\alpha E)$.
Here $\pi_{Q,E}$ is the power of this test. The oracle power $\beta_{P,Q}$ optimizes over all
randomized tests at each fixed level.

Write $a=\inf A$ and $b=\sup A$. The theorem `minimax_eq` gives the exact worst-case
loss in rejection probability, after optimizing the score for each experiment,

$$
\sup_{P\sim Q}\ \inf_E\ \sup_{\alpha\in A}
\bigl(\beta_{P,Q}(\alpha)-\pi_{Q,E}(\alpha)\bigr)
=\frac{1-a/b}{4}.
$$

The supremum has the same value for experiments on at most three observations and under a uniform null on
$[0,1]$ with a smooth, positive, strictly decreasing alternative density. The menu can
omit either endpoint. The levels 0.01 and 0.05, for example, give a loss of 0.20.

## Proof

The [Neyman–Pearson module](../Core/Probability/NeymanPearson.lean) constructs nested optimal tests by
randomizing at atoms of the likelihood ratio. The pooled score averages the likelihood ratio
over the top $a$ fraction of the null and uses the remaining ranks up to $b$.
`measure_levelwise_upper` bounds its loss at every positive level between the endpoints by
$\beta_{P,Q}(b)\max(1-\alpha/b,1-a/\alpha)/4$. For the full range of levels,
`simultaneous_score` chooses the Radon–Nikodym derivative itself.

The [three-point construction](ThreePoint.lean) forces the matching loss at two levels.
For the [smooth lower bound](SmoothPower.lean), normalized logistic curves approximate
a mixture of two uniform prefix densities in $L^1$. The approximation controls the
power of every score through the same integral error.
[Experiment and analytic proof](../../experiments/post-hoc-oracle-power-loss/README.md)

## Verification

`Questions.lean` registers `PostHocMinimaxPowerLoss` and `PostHocSimultaneousPowerBound` for
`#frontier`. From the repository root, build and audit the package with

```sh
lake build TruthMines.PostHocOraclePowerLoss.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json \
  TruthMines/Core/Probability/NeymanPearson.lean TruthMines/PostHocOraclePowerLoss/*.lean
```
