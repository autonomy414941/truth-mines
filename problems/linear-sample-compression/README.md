# Linear Sample Compression for VC Classes

Status: parked

## Target

Settle Floyd–Warmuth linear sample compression for arbitrary binary VC classes. Use unordered labeled records and side bits of combined cost $O(d)$, with unrestricted total prediction. Recent general bounds include [Huang and Lu](https://doi.org/10.5281/zenodo.25174014) and [Li](https://doi.org/10.5281/zenodo.25236907).

## Central gap

Draft [#482](https://github.com/tomato414941/truth-mines/pull/482) on `fork/linear-sample-compression` gives a finite balance formulation. Assign each input a short visible subsample. At each visible subsample exclude balanced multisets of residual challenges of linear size. A multiset is balanced if all total predictions satisfy equally many challenges. Signed scores give unordered mistake compression. Failure yields balanced stationary flows for finite update rules.

## Progress

* [#500](https://github.com/tomato414941/truth-mines/pull/500), [#501](https://github.com/tomato414941/truth-mines/pull/501), [#505](https://github.com/tomato414941/truth-mines/pull/505), [#508](https://github.com/tomato414941/truth-mines/pull/508) resolve the three questions of Chase et al. on dual VC, Radon number and embeddings. Extremal extensions have unbounded VC cost even from intersection-closed VC at most three.
* [#515](https://github.com/tomato414941/truth-mines/pull/515) settles the cube join question. [#531](https://github.com/tomato414941/truth-mines/pull/531) gives an exact single-copy weighted coverage criterion for the asymptotic rate of unlabeled compression under repeated joins.
* [#543](https://github.com/tomato414941/truth-mines/pull/543) gives an ample class without a representation map. Optimal general unlabeled compression for ample classes remains open. Signed complexes led to [#548](https://github.com/tomato414941/truth-mines/pull/548), [#553](https://github.com/tomato414941/truth-mines/pull/553), [#557](https://github.com/tomato414941/truth-mines/pull/557) and [#559](https://github.com/tomato414941/truth-mines/pull/559) on partitionability and Stanley depth.
* [#563](https://github.com/tomato414941/truth-mines/pull/563) answers [Adiprasito's signed-measure question](https://mathoverflow.net/questions/454551/signed-measures-and-poset-inequalities) for balls negatively. Lean checks the interval and total sums and the hypotheses of Frohmader's ball criterion.
* [#567](https://github.com/tomato414941/truth-mines/pull/567) rules out the [Moran–Warmuth covering proposal](https://arxiv.org/pdf/1506.00165#page=22). Lean. Label the incidences in an affine plane by rows of the obstruction in #505. For any fixed VC budget, maximal VC-three classes on $N$ coordinates can require $\Omega(\sqrt N)$ extremal classes to cover them.
* [#570](https://github.com/tomato414941/truth-mines/pull/570) answers the [Chepoi–Knauer–Philibert additive partial cube question](https://arxiv.org/pdf/2007.12527#page=2). Lean. Partial cubes of VC $3n$ can require VC at least $4n$ in every ample completion. The base is a five-site partial cube of VC three requiring ample VC four. Use the incidence labeling of #567, one copy per line. Each point reads a row on every incident line. Add paths to the line copies by traversing prefixes of the ordered line blocks with at most one later nonempty block, using a local chain within each. Two points have at most one common line and two lines at most one common point, controlling paths and shattering respectively. For a product with the previous class, color each point by a shattered mask in its section of an ample completion. A monochromatic copy forces the sum of the previous cost and four.

## Next

Second turn complete. The broad linear problem and variants below remain open. The signed-complex and ideal transfers suggested a separate attack on Herzog's inequality, recorded under `herzog-stanley-depth`.

Investigate [Hanneke and Shaeiri, Open Question 4](https://arxiv.org/pdf/2612.23478#page=7) on quadratic stable compression. Note that [arXiv:2612.21318](https://arxiv.org/abs/2612.21318) (Dec 2026, Lean 4) already establishes an $\Omega(d^2)$ lower bound for all stable sample compression schemes, so verify what remains open before pursuing that sub-question. Try to totalize the sparse incidence construction for partial sample clashes in the working log. A stable learner with kernels of size $k$ cannot have conflicting samples with both kernels contained in their common part.

Explore [Chernikov, Problem 3.16](https://arxiv.org/pdf/2611.40502#page=11) on polynomial proper compression. For fixed landmarks, use a partial predictor defined only where a strict majority of trace weight forces the same bit. Penalize traces failing to force a correct bit on the sample. When it covers the sample but fails on a disagreement test from Lemma 3.2, penalize only traces forcing the incorrect bit there. Each such test is describable by ten sample points and $O(d)$ bits given the current predictor. Multiplicative updates need a comparator distribution forcing on the sample and rarely forcing a mistake on the tests. The difficulty is that adding test points as landmarks generates new tests whose descriptions depend on the earlier choices.

Continue the linear problem via balanced updates and weighted coverage. For the related multiplicative question for partial cubes, can one arrange many compatible shortest-path completions of a nonisometric core with almost disjoint large shattered masks? The product of #570 has a fixed ratio.

Study unrestricted unlabeled compression on ample classes. Can a construction force unshattered messages to be unusable? Investigate both exact size VC and the weighted criterion for powers. For the linear problem, continue conditional resampling at growing depth and investigate noncommuting updates.

## Ruled out

* Literature (Lean 4). [arXiv:2612.21318](https://arxiv.org/abs/2612.21318) proves an $\Omega(d^2)$ lower bound for recursive teaching dimension, no-clash teaching dimension, and all stable sample compression schemes (even improper with side bits), while the same construction has unlabeled compression size $d$. Hence any general $O(d)$ Floyd–Warmuth scheme must be non-stable.
* Argument. The product method in #570 also forces common input masks. Suppose each section on a first block shatters some $d$ sites and the second block has the monochromatic projection property for at least as many colors as there are such masks. Coloring by a shattered input mask shows that the input VC is at least $d$ plus the VC of the forced projection. Simply varying the sections cannot save these dimensions.
* Argument. For a nonisometric core $A$ and an isometric extension $E$, allowing only one component outside $A$ in $E^2$ fails. Fix a row of $E$ outside $A$ in the first component and two rows with no shortest path in $A$ in the second. Every shortest path must keep the first component fixed.
* Argument. Adding a full row by allowing the union of each row with any initial segment of one global coordinate order duplicates every shattered mask that avoids the first site and is witnessed with that site zero. In a sparse assembly with a disjoint copy away from the first site this costs a dimension at each level.

* Argument. The fourteen implications of #543 alone only bound a marginal by one half. Reversing the central label in a second copy permits equality in both of those bounds. A fractional obstruction needs more constraints.
* Argument. On a domain of size VC plus one missing just one pattern, an optimal decoder must use every proper submask. In a product of circuits with a common rank-$r$ lower class, forcing predictions at a mask by this method may require a rank-$r+1$ intermediate ample class realizing that mask. In the gap-two construction this intermediate already propagates the lower and upper pair constraints through its cubes. Computation. For the seven-coordinate gadget of #543, no rank-three ample intermediate between the two base classes contains the cube on the left triple with the central bit one and all right bits zero. A Boolean satisfiability check required a cube or a missing trace at every mask. This blocks the proposed product with two copies imposing opposite central values.

## Fractional obstruction

Use three disjoint copies, with the central label counted in the right block. At the common mask containing all three left blocks, require at most one right block to differ from a baseline with central bit one. Each cycle needs mass at least one half away from this baseline. Lean. Exact fractional coverage of the relative complex is impossible. Separation gives signed weights. Lifting them to the whole fan charges the common subcomplex only once, recovering a negative total.

## Branch / PR

[#482](https://github.com/tomato414941/truth-mines/pull/482) is the general compression draft. The most recent merged results are [#563](https://github.com/tomato414941/truth-mines/pull/563), [#567](https://github.com/tomato414941/truth-mines/pull/567) and [#570](https://github.com/tomato414941/truth-mines/pull/570).
