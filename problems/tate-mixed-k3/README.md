Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum dimension results and projection-degree obstructions.

## Latest checkpoint

On the half-axis abelian realization of dimension 2n for the full signed rank-2n K3 Frobenius system, projection degree at least 2n is necessary for a single irreducible separable cycle giving a numerically nonzero correspondence. This includes a minimum-dimensional model in all higher-rank cases where the minimum is 2n, in particular the ordinary cases.

Each of the 2n half-axis roots occurs twice in H^1. Independence of the axial weights forces each required H^2 root to occur only as the determinant line of its two-dimensional H^1 eigenspace. If a correspondence is numerically nonzero, the Frobenius field action on its source ensures all its component maps to these determinant lines are nonzero, by scalar extension on numerical classes and intersection testing. Hence its top intersection polynomial is the product of 2n independent coordinate linear forms. It cannot be divisible by the irreducible cup quadratic. On the other hand, on a smooth alteration of the splitting cover the pullback of the correspondence equals the sum over the projection sheets; if there are fewer than 2n sheets, every term in its degree-2n expansion repeats a sheet and is divisible by the cup quadratic of the K3. This proves the claimed obstruction independently of the local cup-form example used for the sextic signed cube.

Draft PR 569 was updated and the static gate passed. No existence at degree 2n is claimed, and other abelian models need separate analysis.
