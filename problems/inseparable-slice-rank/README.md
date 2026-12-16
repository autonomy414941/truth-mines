# Slice rank over arbitrary fields

Status: open

## Target

Resolve [Adiprasito, Kazhdan and Ziegler Conjecture 1.16](https://arxiv.org/pdf/2102.03659#page=4) on field extension for subspaces of tensors as stated for arbitrary fields. Test the claimed positive answer in [Chen and Ye Theorem 5.11](https://arxiv.org/pdf/2409.04034#page=23) on a one-dimensional subspace of trilinear forms. This issue arose in trying to descend the grouped Frobenius contraction for communication-log-rank.

## Central gap

Lean disproves the arbitrary-field bound over one fixed field, the binary rational function field in countably many variables. Each position is a quadratic multiplication with its own parameter. In 3m positions every nonzero first contraction has full rank, since after permutation it squares to a scalar proved nonzero via clearing denominators and applying Euler derivations. The ground-field slice rank is at least 8^m. Over the algebraic closure each position becomes a square-zero multiplication, and a common three-leg weight filtration gives cost at most 3(27/4)^m.

Chen–Ye's proof invokes (22), citing [Derksen](https://arxiv.org/pdf/2002.08435#page=2) who explicitly assumes a perfect field. The failure concerns the arbitrary-field statement. No perfect-field bound is challenged.

## Ruled out

* Argument. Repeating the same purely inseparable quadratic extension need not preserve maximal rank over the original field. Its tensor square already has a square-zero generator, as in [Barez Prop. 9.1](https://hexagonmath.org/pdf/2612.01299v1#page=14). Use independent parameters.

## Next

Investigate the exact field boundary in characteristic two. A finite list generating the ground field over its squares should bound the number of simple extensions required to accommodate any finite set of algebraic coefficients. For a single simple extension, use the low powers of the generator and project to leading coefficients.

## Branch / PR

[PR #639](https://github.com/tomato414941/truth-mines/pull/639) on inseparable-slice-rank. Nine scoped targets, compiled audit and submission gate passed. The main theorem is unbounded_loss.
