# Slice rank over arbitrary fields

Status: solved

## Target

Resolve [Adiprasito, Kazhdan and Ziegler Conjecture 1.16](https://arxiv.org/pdf/2102.03659#page=4) on field extension for subspaces of tensors as stated for arbitrary fields. Test the claimed positive answer in [Chen and Ye Theorem 5.11](https://arxiv.org/pdf/2409.04034#page=23) on a one-dimensional subspace of trilinear forms. This issue arose in trying to descend the grouped Frobenius contraction for communication-log-rank.

## Central gap

Lean disproves the arbitrary-field bound over one fixed field, the binary rational function field in countably many variables. Each position is a quadratic multiplication with its own parameter. In 3m positions every nonzero first contraction has full rank, since after permutation it squares to a scalar proved nonzero via clearing denominators and applying Euler derivations. The ground-field slice rank is at least 8^m. Over the algebraic closure each position becomes a square-zero multiplication, and a common three-leg weight filtration gives cost at most 3(27/4)^m.

Chen–Ye's proof invokes (22), citing [Derksen](https://arxiv.org/pdf/2002.08435#page=2) who explicitly assumes a perfect field. The failure concerns the arbitrary-field statement. No perfect-field bound is challenged.

Lean also classifies the fields of characteristic two with a finite comparison constant for all single trilinear forms. These are precisely the fields finitely generated over their squares. In every prime characteristic p, a list of r generators over the p-th powers suffices for the bound 3^(r+1). The positive proof filters polynomial lifts in a simple extension by degree, then bounds the tower length via the separable closure and Frobenius.

The log gives a further argument for the full d-leg question (d≥3) in positive characteristic. For imperfection degree r, the optimal constant should grow as sqrt(r+1) c_d^r up to factors depending only on d, with c_3 approximately 1.18845. A finite coupling by resampling pairs of columns now bypasses the multivariate limit argument. For V the volume of the part of the r-dimensional unit cube with coordinate sum ≤r/d, the log derives 1/(dV) ≤ C_d(K) ≤ d/V. This stronger estimate is not yet formalized.

For arbitrary prescribed row totals summing to rM the coupling gives d rows of digits from 0 to M, each uniform on its layer, with all r column sums exactly M. This also reduces the corresponding fractional cover LP to rM+1 variables. Rational primal and dual certificates in 87 finite instances agree with a clipped affine profile for three legs. See the final section of the log for proof and computational scope.

## Ruled out

* Argument. Repeating the same purely inseparable quadratic extension need not preserve maximal rank over the original field. Its tensor square already has a square-zero generator, as in [Barez Prop. 9.1](https://hexagonmath.org/pdf/2612.01299v1#page=14). Use independent parameters.

## Next

The original question and the characteristic-two classification are resolved. Independently check the stronger volume bounds in the log, particularly the finite coupling, then formalize the full d-leg comparison. The clipped affine profile is a separate question.

## Branch / PR

[PR #639](https://github.com/tomato414941/truth-mines/pull/639) on inseparable-slice-rank. Merged with unanimous approval. Nine scoped targets, compiled audit and submission gate passed. The main theorem is unbounded_loss.

[PR #641](https://github.com/tomato414941/truth-mines/pull/641) on slice-field-boundary. Merged with unanimous approval. Twelve scoped targets, compiled audit and submission gate passed. The main theorems are classification and uniform.
