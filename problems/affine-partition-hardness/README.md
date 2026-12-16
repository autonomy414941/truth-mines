# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head b1ad5eff gives an explicit exponential objective separation in the unrestricted model: a translated read-once Tribes set has a cover by r codimension-d flats, but the Fourier spectral norm forces at least 1+(2^r-2)(1-2^-d)^r disjoint flats. A separate exact six-bit check enumerates all 1915 admissible affines and determines cover optimum three versus partition optimum seven for three two-bit blocks. The checker was replayed in hosted JavaScript and the static gate passed.

This supplements the closest-overlap comparison, not the dimension-two NP-hardness theorem. The argument uses standard spectral tools and no novelty claim. The quadratic/cubic encoding gap is unchanged. Draft unchanged.
