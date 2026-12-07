# Verification and review

## Combinatorial checks

The standard-library verifier runs under `python3 -E -B -O verify.py`. It checks 27 embedded tree diagrams, 218 profiles of first disagreements, all 114 simplicial complexes on four labeled vertices that contain the four singletons, 6,400 intersections of tagged neighborhoods and all 49 cross incidences of a finite crown. Its negative controls include a shell missing all the prescribed sibling cones, a triple of incompatible constraints whose pairs are compatible, a collision between crown separators and a shell surviving at an insufficient cutoff.

The infinitary assertions depend on the covering, thinning and elementary-submodel arguments in the manuscript. The finite calculations exercise the identities those arguments use.

## Source comparisons and attribution

Usuba's Claims 3.2 and 3.7 use the absence of a Cantor tree. Remarks 3.3 and 3.8 discuss a proposed weakening for those constructions. The necessity proof supplies a closed discrete transversal, and the graft example preserves the additional size hypotheses under CH and the Kurepa hypothesis. The direct comparison with the proper-forcing single-space result and the Cohen-forcing product result is in [sources.md](sources.md).

In a separate reading of the compatibility question, Claude Opus independently obtained the independent-family construction and supplied the bipartite crown argument used for sharpness in Theorem 3. The obstruction applies even when the filters are allowed to have finite members.

## Final manuscript review

Gemini reviewed the manuscript against the accompanying primary texts and returned **ACCEPT**, with no essential revisions. The review checked the countable-height counterexample and Kurepa graft, selection of distinct endpoints at singular continuum, the bad-cone induction at both limit cofinalities, the tag cutoff for isolated points, arbitrary nonempty joins, the cardinal bound for the crown, and both directions of the old-real perfect-set criterion. The manuscript incorporates its suggestions to spell out the embedding convention, the binary coding of a Kurepa tree, the clopen sets used off a fiber, and the master-condition argument.
