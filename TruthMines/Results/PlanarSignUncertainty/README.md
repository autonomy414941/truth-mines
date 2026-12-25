# An upper bound for the planar sign uncertainty constant

The theorem `planarSignUncertaintyPlus_le` proves

$$A_+(2) \le \frac{3021}{4000} = 0.75525.$$

Here $A_+(2)$ is the infimum of $\sqrt{r(f)\,r(\widehat f)}$ over nonzero admissible functions on the plane. Both $f$ and its Fourier transform are real, integrable, nonpositive at the origin and eventually nonnegative. We use the continuous representative of $f$. The last-sign-change radius $r(g)$ is the infimum of the radii outside which $g$ is nonnegative. [Bourgain, Clozel and Kahane](https://aif.centre-mersenne.org/item/AIF_2010__60_4_1215_0/)

Cohn and Gonçalves proved the planar upper bound $0.756207$ by exact rational arithmetic. NeuralCert certified the degree-22 bound $0.756206237$. The degree-120 witness here improves that upper bound by $0.000956237$. [Cohn and Gonçalves, Section 4 and Table 2](https://link.springer.com/article/10.1007/s00222-019-00875-4) · [NeuralCert, Section III.1](https://arxiv.org/html/2609.30296v1)

The exact value remains open. A December 2026 preprint reports a complementary lower bound of $0.7546$. [Eriksson, Theorem 1.2](https://airr.science/papers/ARR-2026-2ZBSQD74VD8W5SMW/versions/v1/)

## Proof

1. A continuous, integrable self-Fourier function that is negative at the origin and nonnegative at all radii at least $R$ certifies $A_+(2)\le R$. [Definitions.lean](Definitions.lean)
2. The witness has the form $f(x)=P(2\pi\lVert x\rVert^2)e^{-\pi\lVert x\rVert^2}$. Its polynomial is a combination of the 61 even Laguerre modes of indices $0,2,\ldots,120$. Their planar Fourier transform is computed from one-dimensional Gaussian integrals by separation of variables. Each mode is fixed by the transform, so their combination is also fixed. [LaguerrePlanarEigenfunctions.lean](LaguerrePlanarEigenfunctions.lean)
3. Exact integer arithmetic checks $P(0)<0$. After an affine change of variable, a sum of squares and a remainder with nonnegative coefficients certify $P(t)\ge 0$ for $t\ge 179197/50000$. This threshold lies below $2\pi(3021/4000)^2$, so the transfer theorem applies at the claimed radius. [PolynomialRayPositivity.lean](PolynomialRayPositivity.lean) · [PlanarUpperBoundCertificate.lean](PlanarUpperBoundCertificate.lean)

The package declares `Claim.planarSignUncertaintyUpperBound_proved` in [Statement.lean](Statement.lean) and proves `planarSignUncertaintyUpperBound_proved` in [Solution.lean](Solution.lean).

## Verification

Run these commands from the repository root.

```bash
lake build TruthMines.Results.PlanarSignUncertainty.Solution
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Results/PlanarSignUncertainty/*.lean
python3 -E -B tools/check_submission.py TruthMines/Results/PlanarSignUncertainty
```
