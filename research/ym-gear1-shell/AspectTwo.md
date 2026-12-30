# Elongated descent X. A calibrated four-to-eight step at aspect two

At bare \(\beta=4\) take the IX flux test on sides \(2L,2L,L,L\), with one more side L in five dimensions. Use the same \(W=\log(Z_{34}/Z_{12+34})\) convention, \(X=W/H\) and report \(c(\bar X_8)-c(\bar X_4)\), \(c(x)=x+2\log(1+x)/\pi^2\). Average the two scan estimates before c. The two controls preceded the target. For SU(2) use the fixed classical trial costs \(H_4=9.47892888028516\) and \(H_8=9.776507927215642\) in both dimensions. For U(1) use \(2(2L^2\sin(\pi/(8L^2)))^2\).

| ensemble | center | forward | backward | within-run diagnostic |
|---|---:|---:|---:|---:|
| 4D U(1) | +.00157985 | +.00172222 | +.00143749 | .00011263 |
| 5D SU(2) | +11.83147783 | +12.35741394 | +11.30544183 | .11497760 |
| 4D SU(2) | −.25804987 | −.25577707 | −.26032311 | .01522045 |

In order of increasing L the two four-dimensional non-Abelian estimates of X are (1.52761202, 1.52441449) and (1.29169088, 1.28434168). The four cross-pairings range from −.26378 to −.25232. The first- and last-half estimates are −.27306 and −.24309, the jackknife correction gives −.25803, and the secondary estimator gives −.26315. Six batch partitions give errors between .01255 and .01523. With the IX calibration error hypothesis of 5 percent, a uniform insertion relative error below .00530 suffices for the sign in the deterministic comparison on these summaries. No such uniform stochastic error bound is asserted.

In five dimensions the difference between runs is much larger than the batch scale. All four cross-pairings are positive. This sign check does not establish magnitude accuracy. The two SU(2) ensembles have 2560 and 120 blocks per hole for 5D and 32000 and 11200 for 4D. Use the first estimator in the table. The step, in this scheme at these volumes, is a numerical observation. It supplies neither a beta-uniform slope nor the periodic replica input for propagation.

The compact non-Abelian replay uses pair2.txt beside the IX script, with NumPy. Run `python3 aspectcompact.py 2`. The separate raw archive Flux-Aspect-2-large.zip contains the controls, trial cost rows and both target streams. Its SHA-256 manifest and extraction to the same summary were checked. On those files run `python3 aspectcompact.py 2 raw` and `python3 longflux.py 2`. The following compact data are sufficient for the six batch checks and conditional tolerance.
