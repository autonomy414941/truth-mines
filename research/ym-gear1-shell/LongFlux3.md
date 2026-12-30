# Elongated descent IX. Independent longer scans on the third aspect and a joint calibration and insertion tolerance

Numerical replay at bare \(\beta=4\) on the same periodic flux pair as VIII. The two control signs had already been checked before measuring the four-dimensional target. The non-Abelian streams here use new seeds. This tests a two-volume response. It **does not** test the ordinary neutral replica excess needed to infer the infinite-volume gap.

## 1. Repeat of the direct 3 to 6 step

Take sides \(3L,3L,L,L\), and the extra side L in five dimensions. Write \(W=\log(Z_{34}/Z_{12+34})\), \(X=W/H\),
\(c(X)=X+2\log(1+X)/\pi^2\). In both non-Abelian dimensions use the **same** four-dimensional trial costs \(H_3=9.073322570974598\), \(H_6=9.699325693422773\), retaining the extra canonical factor in 5D. No change to the classical optimization. The table shows \(c(\bar X_6)-c(\bar X_3)\), with the average of the two scans taken before c. Thus a positive requested descent has a **negative** sign here.

| theory | earlier center | longer center | new forward | new backward | all four new pairings |
|---|---:|---:|---:|---:|---:|
|4D U(1)|+.006468|same control| | | |
|5D SU(2)|+8.9023|+8.91702|+9.21839|+8.61558|+8.59842 to +9.23555|
|4D SU(2)|−.14738|−.20778|−.21159|−.20396|−.22826 to −.18729|

The earlier U(1) estimate uses \(2(3L^2\sin(\pi/(18L^2)))^2\) and within-run error .000175. No new Abelian sample is counted here. In 4D SU(2) the two X estimates are 1.50351 and 1.48103 at L=3, 1.30836 and 1.29304 at L=6. At the two levels the 5D pairs are 7.81557 and 7.79880, 16.89054 and 16.27764.

## 2. Statistical diagnostics

At each removed plaquette the conditional estimator integrates its four distinct links, and a second estimator uses the measured unintegrated plaquette. The two use the **same samples**. A sample includes the same seven inner evaluations as in VIII. Sizes below count the outer steps.

| theory | L | holes | samples per hole per direction | first/subsequent warmup |
|---|---:|---:|---:|---:|
|5D SU(2)|3|27|6,400|1,600 / 400|
|5D SU(2)|6|216|400|1,000 / 250|
|4D SU(2)|3|9|64,000|4,000 / 1,000|
|4D SU(2)|6|36|12,800|3,200 / 800|

We give several sensitivities, since small within-hole errors can hide large changes with initialization.

| theory | unintegrated center | first halves | last halves | two-half jackknife on X |
|---|---:|---:|---:|---:|
|5D SU(2)|+8.89010|+8.74822|+9.08370|+8.91807|
|4D SU(2)|−.20520|−.22300|−.19189|−.20812|

Dividing the outer samples of **each** hole into 2,4,5,10,20,40 contiguous batches gives the following linearized step error estimates. Normalize each batch mean by the corresponding whole-hole mean, take the difference for the two insertions, then use sample standard deviation divided by the square root of the number of batches. Combine holes and streams in quadrature, including the derivatives of c and the averaging factors.

    5D   .08072   .06819   .06645   .05892   .05267   .04613
    4D   .02149   .02235   .02284   .02006   .01709   .01475

These errors omit dependence between successive holes and longer relaxation times. In 5D the difference .60281 between scans exceeds even seven times the largest displayed batch estimate. The earlier difference was 1.5068. The forward-minus-backward difference in W on L=6, by sixths in common order, is

    5D  −.3612   +.9790   +.6667   +.3838   −.3689   +4.6452
    4D  +.00024  −.00168  −.02416  −.01413  +.26680  −.07847

The four largest 5D absolute differences occur at indices 204,201,202,205 (zero-based); the first three 4D ones occur at 27,28,26. The last 5D sixth and the penultimate 4D sixth were also prominent in VIII. We retain both runs, without choosing one direction as equilibrated. The 4D center changed by .0604 relative to VIII. These data resolve the empirical signs more consistently than the magnitudes. There is no rigorous statistical interval.

## 3. A deterministic joint robustness calculation conditional on the sample ratios

Let \(x_i>0\) be a recorded X and \(n_i\) the number of holes. Allow the true H on each level to lie in \((1\pm r)H_i\). For each hole bound the relative difference between each exact positive insertion expectation and its recorded mean by \(t\), relative to the recorded mean. Then the change of W from the insertions is at most \(n_i\lambda\), \(\lambda=\log((1+t)/(1-t))\). For any proposed larger level j and smaller level k, a sufficient strict comparison is
\[
 x_j-x_k>r(x_j+x_k)+(1+r)\lambda(n_j/H_j+n_k/H_k).
\]
Indeed cross multiply the denominators for the two extreme values, bounding both adverse weights by \(1+r\). At the tolerances below all lower numerators remain positive. The sign is unchanged by c. For all four pairings use the minimum gap and maximum sum separately.

| r | 5D sufficient t | 4D sufficient t |
|---:|---:|---:|
|0|.16604|.01835|
|.01|.15971|.01521|
|.025|.15042|.01061|
|.05|.13547|.00324|

These numbers are rounded down from the calculation on the archived data. They are **sufficient tolerances**, not proved bounds on either the trial costs or the equilibrium expectations. In particular the 5D scan spread is evidence against treating a small batch estimate as such a guarantee.

## 4. Replay

The compact Python replay needs NumPy and the table below as pair3.txt, with the script aspectcompact.py. Run with argument 3. The raw option as a second argument recomputes and compares all table entries after extracting Flux-Aspect-3-long.zip into the calibrated package, which also supplies calrows/cost3by3 and calrows/cost3by6. This eight-file release was checked in a clean directory. In that package the auxiliary longflux.py with argument 3 gives the individual hole indices and both raw estimators. A negative dimension to aspectresume.py replays without simulation.

Generation uses elongresume.cpp with the same compiler flags as elonghole.cpp, including disabled floating point contraction, and additionally checkpoints the generators and links after a complete hole. A short interruption and restart test reproduced uninterrupted output byte for byte. All three available prefixes of the earlier incomplete long runs matched the fresh outputs over 7,454,720 bytes in 4D and 980,992 and 985,600 bytes in 5D. These prefixes were not counted as extra samples.
