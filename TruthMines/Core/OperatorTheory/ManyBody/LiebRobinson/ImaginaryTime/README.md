# Spatial clustering at positive imaginary time

**Foundation track:** quantum-many-body-info, k-local Hamiltonian spectral and
locality theorems.

`finite_volume_positive_imaginary_time_clustering` formalizes the finite-volume
case of [Nachtergaele and Sims, Theorem 4.1](https://arxiv.org/abs/0712.3318),
equations (44)–(46). There is no infinite-volume or thermodynamic-limit claim.

Take a finite spin system with arbitrary positive local dimensions. Freeze the
interaction at a chosen time and subtract the ground energy so that the
Hermitian Hamiltonian \(H\) annihilates a unit ground vector \(\Omega\). Let
\(P_0\) project orthogonally onto the full zero eigenspace and let \(\gamma>0\)
be a lower bound on the nonzero energies. The two projection conditions
\(P_0B\Omega=P_0B^*\Omega=0\) apply also when the ground space is degenerate.

Let \(K_a(x,y)=e^{-a d(x,y)}K_0(x,y)\), \(a>0\) and \(K_0\) positive and symmetric.
Let \(C>0\) be a convolution bound for \(K_a\) and \(J\) the actual finite
interaction rate for that kernel. If \(R>0\) lower bounds all distances from
the support \(X\) of \(A\) to the support \(Y\) of \(B\), set
\[
\mu=\frac{a\gamma}{4CJ+\gamma}, \qquad
D=\min\!\left\{\sum_{x\in\partial_\Phi X,y\in Y}K_0(x,y),\
                 \sum_{x\in X,y\in\partial_\Phi Y}K_0(x,y)\right\}.
\]
The boundaries here are the interaction boundaries of the frozen system.
The theorem proves, for all \(b\ge 0\) with \(b\gamma\le 2\mu R\),
\[
\left|\langle\Omega,A(e^{-bH}Be^{bH})\Omega\rangle\right|
\le \|A\|\|B\|
  \left(1+\frac{2D}{\pi C}+\frac{1}{\sqrt{\pi\mu R}}\right)
  \exp\!\left(-\mu R-\frac{\gamma^2b^2}{4\mu R}\right).
\]
The displayed bound gives (46) by bounding \(D\) by the maximum row sum of
\(K_0\) times the smaller boundary cardinality and enlarging the Gaussian
prefactor. The statement is not an equal-time estimate with an imaginary-time
operator substituted into the support hypothesis.

## Proof route

1. Specialize the existing finite-volume Lieb–Robinson estimate to the frozen
   interaction. The scalar shift has empty support and leaves pair strengths
   and boundaries unchanged. The constant-generator propagator is identified
   with the matrix exponential.
2. Expand the physical ground-state matrix elements in a Hermitian eigenbasis.
   The two projections remove zero frequencies. Parseval and Cauchy–Schwarz
   bound both sums of absolute coefficients by \(\|A\|\|B\|\).
3. For \(b>0\), evaluate the Gaussian Cauchy filter by the Laplace representation
   and Fubini, then bound the two signed-frequency errors. Split its real-time
   integral at \(2\mu R/\gamma\): the near term uses the physical commutator
   estimate, and the far term uses the Gaussian tail and the uniform norm
   bound. Continuity of the matrix correlation gives \(b=0\).

## Related formal results

The [QICLean Cauchy transform](https://github.com/LionSR/QICLean/blob/9589affe9143f826d118469c772c744adbbfd29e/QICLean/Analysis/Calculus/CauchyTransform.lean)
formalizes the analogous scalar transform; its
[negative-frequency argument](https://github.com/LionSR/QICLean/blob/9589affe9143f826d118469c772c744adbbfd29e/QICLean/ManyBody/Hamiltonian/NegativeFrequency.lean)
gives an equal-time rank-one result with a supplied locality bound.
[QICLean imaginary-time locality](https://github.com/LionSR/QICLean/blob/9589affe9143f826d118469c772c744adbbfd29e/QICLean/ManyBody/Dynamics/BoundedDegreeImaginaryTime.lean)
controls an operator conjugation norm, rather than this spatial ground-state
correlation. TNLean proves equal-time clustering on
[open squares](https://github.com/LionSR/TNLean/blob/e2af164586b40b709629e4deb2758f96c1b965cb/TNLean/PEPS/Approximation/Local/SquareClustering.lean)
and an equal-time
[degenerate-ground-space estimate](https://github.com/LionSR/TNLean/blob/e2af164586b40b709629e4deb2758f96c1b965cb/TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/MultiBlockDegenerateTransferBound.lean).
[PhysicsLogic's Nachtergaele–Sims paper model](https://github.com/xiyin137/PhysicsLogic/blob/dc28b068ae07034466638d2910aff3bb85611385/PhysicsLogic/Papers/NachtergaeleSims2006.lean#L1484-L1566)
checks the dependency chain of the earlier result with separate spectral,
Gaussian, commutator-integral, and parameter-optimization inputs. Here those
estimates are proved for the physical finite-volume interaction.

The present result proves the full finite-volume imaginary-time window from
the physical interaction. It does not claim a new mathematical estimate.
