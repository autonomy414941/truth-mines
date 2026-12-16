# A lattice construction for powers of fraction graphs

Status: open

## Target

Solve the perturbation conjecture of [Buys, Polak and Zuiddam,
§5](https://arxiv.org/abs/2506.14654) and generalize it to new
subgroup and odd-cycle bounds. Compare with
[Donahue on odd cycles](https://github.com/0thernes/erdos-142-odd-cycle-infinite-family/releases/tag/v1.0.0)
and the recent small-cycle bounds.

## Central gap

The determinant recurrence and P0 condition have been checked locally
in Lean, as has the subgroup order. The remaining steps are the
specialization and the conversion to ordinary fraction graphs.

## Ruled out

No exclusions needed for this route.

## Next

For n=bt+a take B with diagonal t, upper entries −a b^(j−i−1) and lower
entries floor(t/b^i)b^j (zero-based). The simpler transformation
D=diag(b^(i+1)) B diag(b^(-j)) yields L−aJ where L is lower triangular
with diagonal n and strict lower entries n−b(t mod b^i). Its determinant
comes from a rank-one update. In place of mixed determinant recurrences
use a sign argument on prefix sums and continuity of principal determinants.

Prove the rounding lemma and the explicit Bohman specialization. For
b dividing t and d≥2 the short vector follows from B(b,−1,0,…)ᵀ=n e₀.

## Branch / PR

Local proof in development.
