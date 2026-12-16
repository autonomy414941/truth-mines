# A lattice construction for powers of fraction graphs

Status: open

## Target

Solve the perturbation conjecture of [Buys, Polak and Zuiddam,
§5](https://arxiv.org/abs/2506.14654) and generalize it to new
subgroup and odd-cycle bounds. Compare with
[Donahue on odd cycles](https://github.com/0thernes/erdos-142-odd-cycle-infinite-family/releases/tag/v1.0.0)
and the recent small-cycle bounds.

## Central gap

Need an integral basis matrix B of large determinant whose inverse
has minimum sup norm at least b/n on nonzero integer vectors.
Prove the required principal-minor certificate and convert to
graphs without losing cardinality.

## Ruled out

No new exclusions yet.

## Next

For n=bt+a, use diagonal t, upper entries −a b^(j−i−1) and lower
entries floor(t/b^i)b^j (zero-based). Multiply on the right by
I minus the subdiagonal shift divided by b. The result is lower
bidiagonal except for its last column. A recurrence for mixed
determinants should prove the principal-minor signs.

## Branch / PR

None.
