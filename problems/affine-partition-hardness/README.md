# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 16ccd896 proves a written quadratic lower bound for any compression of the graph point sets preserving the full plane relation in both directions, even nonlinear compression. Higher pair-sum multiplicity would force two planes through the same pair, so the number of distinct pair sums is exactly binom(M,2)-3P. The containing cube must have at least one more point. The sparse checker freshly passed this count on 962 finite examples under optimization, and the static gate passed.

The output length therefore lies between quadratic and cubic for this preservation method. Whether the cubic upper bound can be improved remains open; the result does not rule out smaller alternate reductions preserving only the decision threshold. Draft still awaits independent assembled review.
