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

## Next

Study the weighted criterion using all messages including unshattered ones. A candidate obstruction to the stronger fractional representation criterion would also answer [Adiprasito's signed-measure problem for triangulated balls](https://mathoverflow.net/questions/454551/signed-measures-and-poset-inequalities). The next step is to verify the argument. For the linear problem, continue conditional resampling at growing depth and investigate noncommuting updates.

## Ruled out

* Argument. The fourteen implications of #543 alone only bound a marginal by one half. Reversing the central label in a second copy permits equality in both of those bounds. A fractional obstruction needs more constraints.

## Current strategy

Use three disjoint copies, with the central label counted in the right block. At the common mask containing all three left blocks, require at most one right block to differ from a baseline with central bit one. Each cycle needs mass at least one half away from this baseline. Investigate converting the resulting relative obstruction to a signed witness on the whole fan of ample classes, charging the common subcomplex only once.

## Branch / PR

[#482](https://github.com/tomato414941/truth-mines/pull/482) is the general compression draft. Signed measures are under investigation.
