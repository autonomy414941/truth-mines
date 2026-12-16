# Minimum disjoint binary affine partition

Status: open for formalization and review. See [Truth Mines draft #540](https://github.com/tomato414941/truth-mines/pull/540). The prior OR–AND–MOD minimization theorem allows overlapping terms and is not the disjoint partition problem.

This turn closes the no-new-three-flat bridge. Pulling the marked vertex designation back from the original support along preimages gives exactly one marked point on every compressed plane, because quartet tests preserve zero XOR and compressed distinctness implies original distinctness. The kernel-checked three-frame theorem excludes all compressed 3-flats. A single combined theorem now gives the polynomial table length, all small-flat partition cost thresholds, and the absence of three-frames after compression. The local kernel and static submission checks passed. Draft head: 70177215.

Remaining: consolidate the linked graph-input threshold and compressed table statements in an end-to-end presentation; deterministic row selection runtime and the external source NP/APX theorem remain outside the kernel-checked claim. None of these results proves a general Boolean circuit lower bound.
