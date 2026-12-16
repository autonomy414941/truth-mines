# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 3563aa47 isolates an exact coding-theoretic form of linear compression. The prescribed subcode K is the kernel of the original point matrix, with a basis of the designated plane words. A compressed parity check must vanish on K and, after at most one extra common parity bit, its kernel must have relative minimum distance at least six outside K. Ordinary distance-six local codes enforce different conditions; indiscriminately adding K to a random kernel typically makes the sum code the entire space when dim K is much greater than the syndrome dimension. The written equivalence and obstruction leave the checked quadratic/cubic bounds unchanged. Static gate passed.

Remaining: identify a structured relative-distance construction or an obstruction beyond uniform random projections. Draft remains pending independent assembled review.
