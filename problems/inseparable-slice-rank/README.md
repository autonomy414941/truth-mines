# Slice rank over arbitrary fields

Status: open

## Target

Resolve [Adiprasito, Kazhdan and Ziegler Conjecture 1.16](https://arxiv.org/pdf/2102.03659#page=4) on field extension for subspaces of tensors as stated for arbitrary fields. Test the claimed positive answer in [Chen and Ye Theorem 5.11](https://arxiv.org/pdf/2409.04034#page=23) on a one-dimensional subspace of trilinear forms. This issue arose in trying to descend the grouped Frobenius contraction for communication-log-rank.

## Central gap

The theorem uses an extension comparison for G-stable rank which assumes a perfect field. Use the tensor product of independent quadratic field multiplications, with the ground field in characteristic two. Over the algebraic closure, change each factor to a square-zero variable. The three-leg weight filtration predicts exponentially smaller slice rank there. Certify the unbounded ratio and the field extension in Lean.

## Ruled out

* Argument. Repeating the same purely inseparable quadratic extension need not preserve maximal rank over the original field. Its tensor square already has a square-zero generator, as in [Barez Prop. 9.1](https://hexagonmath.org/pdf/2612.01299v1#page=14). Use independent parameters.

## Next

Prove anisotropy of the diagonal square sum over a rational function field, then certify the slice-rank lower bound and filtration after scalar extension.

## Branch / PR

None yet.
