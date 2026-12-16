# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 9f9fb1a6 checks uniqueness of plane completion for the concrete graph geometry. Two different designated planes can share at most one label, so two distinct shared points force the same plane and the same remaining unordered pair. In particular, no XOR of two distinct graph points has three unordered representatives. Compiled in Lean 4.35.0 without warnings, standard axioms only; static gate passed.

The remaining formal step for the written quadratic bound is the global count connecting double fibers to three splittings per designated plane and bounding the total number of available nonzero sums. The cubic output theorem is already complete. Draft unchanged.
