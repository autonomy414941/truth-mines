# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 85572c70 proves the exact two-slot dichotomy for every binary d. With removed flats of dimensions at least d, a hole of size 2^(d+1) needs either two d-flats or exactly four (d-1)-flats. Character divisibility in the hole's affine span permits applying Xie, Xu and Xu's prior Fourier theorem; any d-flat in the hole would leave a single slot that completes, so the four-piece case is genuinely optimal. The noncompletable case has affine span dimension d+4, and the previous product construction proves this is the first possible ambient dimension for d>=2. Fixed-seed finite sanity checks on 5000 codimension-three packings were consistent. Static gate passed.

The external Fourier theorem is explicitly cited; this is a written corollary, not a new Boolean-function classification or a change to the graph-compression bounds. Draft unchanged.
