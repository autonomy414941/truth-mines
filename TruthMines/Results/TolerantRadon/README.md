# Tolerant Radon partitions and neighborly reorientations

Every 117 labeled points in real affine 38-space admit a bipartition whose convex hulls meet after any two labels are deleted. The partition is fixed before deletion. The intersection point may depend on the deleted labels. The Lean theorem `TruthMines.Results.TolerantRadon.tolerant_radon_117` also allows repeated points.

This package proves Theorem 1 of the experiment (previously in the removed `experiments/tolerant-radon-and-neighborly-reorientations` directory). Write $V(n,t)=\sum_{j=0}^t\binom nj$. If $2V(n-1,d)V(n,t)<2^n$, then $N(d,2,t)\le n$. For $0<r<n$ and $d=n-r-1$, the same inequality gives $n\le\nu(r,t)\le\nu_{\mathbb R}(r,t)$ for uniform oriented matroids. At tolerance zero, $\nu(r,0)=\infty$.

| Dimension $d$ | Deletions $t$ | Guaranteed size $n$ |
| ---: | ---: | ---: |
| 15 | 3 | 64 |
| 38 | 2 | 117 |
| 1000 | 2 | 2236 |
| 1000 | 5 | 2387 |

The first two rows give $\nu(48,3)\ge64$ and $\nu(78,2)\ge117$. The proposed formula gives 63 and 116, respectively. [Statement.lean](Statement.lean) declares all five closed claims (`Claim.finiteTolerantRadonBounds_proved`, `Claim.not_generalizedMcMullenFormula`, `Claim.tolerant_radon_117`, `Claim.finite_radon_bounds`, `Claim.finite_neighborliness_bounds`) and [Solution.lean](Solution.lean) proves them. [Hernández-Ortiz, Knauer and Montejano, Question 1.5](https://arxiv.org/pdf/2306.00414v2)

## Proof

Fixing one sign in a complement-symmetric family reduces its shattering dimension by one. The Sauer–Shelah lemma bounds the number of sign patterns, and counting Hamming balls gives a coloring farther than $t$ flips from every bad pattern. Both arguments use [the shared counting lemmas](../../Core/Combinatorics/AntipodalShattering.lean).

For affine configurations, Radon's theorem bounds the size of a shattered set. Strong separation extends any disjoint-hull coloring of the surviving points to the full configuration. [Affine proof](Affine.lean)

For oriented matroids, a bad pattern makes a signed circuit monochromatic. Any $n-r+1$ coordinates support a cocircuit. Its signs on those coordinates prevent every circuit from becoming monochromatic, by circuit–cocircuit orthogonality. The proof uses signatures on Mathlib's actual matroid circuits and cocircuits. [Reorientation proof](Reorientation.lean) · [Dual-pair definition of orientation](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/BlandLasVergnas.pdf)

## Verification

```sh
lake build TruthMines.Results.TolerantRadon.Statement TruthMines.Results.TolerantRadon.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/TolerantRadon/*.lean
```
