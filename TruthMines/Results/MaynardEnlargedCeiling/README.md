# The 50-site threshold for the enlarged Maynard simplex

For all integers $2\le k\le 49$ and all real $0\le\varepsilon<1$ the bound is

$$M_{k,\varepsilon}\ \le\ \frac{19999}{5000}=3.9998.$$

This concerns the supremum over **all** real square-integrable tests on the enlarged simplex. The functions may be signed and asymmetric. It answers the question of whether the strict threshold $4$ can be crossed at $k=49$ in [Polymath8b, §9, item 1](https://arxiv.org/pdf/1407.4897#page=72). The published lower bound $M_{50,1/25}>4.0043$ then makes 50 the least possible tuple size for this criterion. [Polymath8b, Theorems 3.12–3.13](https://arxiv.org/pdf/1407.4897#page=15).

## Comparison with prior work

* The uniform estimate in [Polymath8b, Proposition 6.5](https://arxiv.org/pdf/1407.4897#page=44) gives $\frac{k}{k-1}\log(2k-1)$. At 49 it is about $4.6700$. This particular estimate alone excludes $k\le 23$.
* [NeuralCert, p. 3](https://arxiv.org/pdf/2609.30296#page=3) reports a trial-family lower bound of 3.98867 at 49. A search through test functions cannot by itself rule out a better one.
* The definitions and the integral identities used here come from [the active-tube package](../TwinPrimeActiveTubeBounds/README.md). Its uniform ceiling at tuple size three uses a single symmetric dual profile. Here a distinct ratio may be chosen for each pair of coordinates. The proof retains the clipping of the integration interval.
* The [multibody calculation](../../../certificates/maynard-multibody-sieve/README.md) lower-bounds the standard constant at 53. It addresses a separate question.

In Theorem 3.12 the strict test for two hits at distribution exponent $\theta$ is $M_{k,\varepsilon}>2/\theta$. Taking $\theta$ arbitrarily close to $1/2$ from below explains the threshold $4$. The result only concerns this particular functional. It leaves other sieve criteria and the truth of any prime-gap assertion open to other methods.

## Proof and verification

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) proves `enlargedMaynardConstant_le_of_pairCertificate` in namespace `TruthMines.Results.MaynardEnlargedCeiling`. The repository uses a zero-based index. The input $m\le47$ gives tuple size $m+2$ and the conclusion bounds `enlargedMaynardConstant (m+1) ε`. The theorem has one explicit certificate hypothesis `PairCertificate ε`.

The [certificate proof](../../../certificates/maynard-enlarged-ceiling/README.md) constructs the functions in this hypothesis and proves the required one-variable inequalities by interval subdivision. It gives the complete correspondence between the Lean statement and the finite checks. Its computational verifiers run in the standard tier. The construction and numerical enclosures are external to the Lean kernel. The published lower bound at 50 is used only for comparison.

Run these commands from the repository root.

```sh
lake build TruthMines.Results.MaynardEnlargedCeiling.PairBound
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/MaynardEnlargedCeiling/PairBound.lean
python3 -E -B -O tools/verify_certificates.py certificates/maynard-enlarged-ceiling --tier standard
```
