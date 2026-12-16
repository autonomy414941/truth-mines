# Linear Sample Compression for VC Classes

Status: open

## Target

Settle Floyd–Warmuth linear sample compression for arbitrary binary VC classes. Use unordered labeled records and side bits of combined cost $O(d)$, with unrestricted total prediction. Recent general bounds include [Huang and Lu](https://doi.org/10.5281/zenodo.25174014) and [Li](https://doi.org/10.5281/zenodo.25236907).

## Central gap

Draft [#482](https://github.com/tomato414941/truth-mines/pull/482) on `fork/linear-sample-compression` gives a finite balance formulation. Assign each input a short visible subsample. At each visible subsample exclude balanced multisets of residual challenges of linear size. A multiset is balanced if all total predictions satisfy equally many challenges. Signed scores give unordered mistake compression. Failure yields balanced stationary flows for finite update rules.

## Progress

* [#500](https://github.com/tomato414941/truth-mines/pull/500), [#501](https://github.com/tomato414941/truth-mines/pull/501), [#505](https://github.com/tomato414941/truth-mines/pull/505), [#508](https://github.com/tomato414941/truth-mines/pull/508) resolve the three questions of Chase et al. on dual VC, Radon number and embeddings. Extremal extensions have unbounded VC cost even from intersection-closed VC at most three.
* [#515](https://github.com/tomato414941/truth-mines/pull/515) settles the cube join question. [#531](https://github.com/tomato414941/truth-mines/pull/531) gives an exact single-copy weighted coverage criterion for the asymptotic rate of unlabeled compression under repeated joins.
* [#543](https://github.com/tomato414941/truth-mines/pull/543) gives an ample class without a representation map. Optimal general unlabeled compression for ample classes remains open. Signed complexes led to [#548](https://github.com/tomato414941/truth-mines/pull/548), [#553](https://github.com/tomato414941/truth-mines/pull/553), [#557](https://github.com/tomato414941/truth-mines/pull/557) and [#559](https://github.com/tomato414941/truth-mines/pull/559) on partitionability and Stanley depth.

* [#563](https://github.com/tomato414941/truth-mines/pull/563) answers [Adiprasito's signed-measure question](https://mathoverflow.net/questions/454551/signed-measures-and-poset-inequalities) for balls negatively. Lean checks the interval and total sums and the hypotheses of Frohmader's ball criterion.

## Next

Study unrestricted unlabeled compression on ample classes. Can a construction force unshattered messages to be unusable? Investigate both exact size VC and the weighted criterion for powers. For the linear problem, continue conditional resampling at growing depth and investigate noncommuting updates.

## Ruled out

* Argument. The fourteen implications of #543 alone only bound a marginal by one half. Reversing the central label in a second copy permits equality in both of those bounds. A fractional obstruction needs more constraints.

## Fractional obstruction

Use three disjoint copies, with the central label counted in the right block. At the common mask containing all three left blocks, require at most one right block to differ from a baseline with central bit one. Each cycle needs mass at least one half away from this baseline. Lean. Exact fractional coverage of the relative complex is impossible. Separation gives signed weights. Lifting them to the whole fan charges the common subcomplex only once, recovering a negative total.

## Branch / PR

[#482](https://github.com/tomato414941/truth-mines/pull/482) is the general compression draft. The signed-ball result is in [#563](https://github.com/tomato414941/truth-mines/pull/563).
