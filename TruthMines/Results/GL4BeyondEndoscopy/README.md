# Unconditional Beyond Endoscopy Poisson-Summation Isolation of $\mathbf{1}_{\mathrm{GL}_4}$ and $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4})$ from $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ for $\mathrm{GL}_4(\mathbb{Q})$

## Theorem and scope

This package formalizes the unconditional Beyond Endoscopy Poisson-summation zero-mode isolation of
the trivial representation $\mathbf{1}_{\mathrm{GL}_4}$ and the zero-frequency principal-series
contribution $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ from the regular
elliptic part $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ of the Arthur–Selberg trace formula for
$\mathrm{GL}_4(\mathbb{Q})$, extending the zero-mode isolation identity of Altuğ
(*Compositio Math.* **151** (2015)) for $\mathrm{GL}_2(\mathbb{Q})$ and Deng & Espinosa
(`arXiv:2603.21506v2`, Theorem 6; cf. Lee, `arXiv:2607.03083v1`, Theorem 1.3) for
$\mathrm{GL}_3(\mathbb{Q})$ to $\mathrm{GL}_4(\mathbb{Q})$, advancing the first problem in
Arthur, *A stratification related to characteristic polynomials*, *Adv. Math.* **327** (2018),
425–469 ([DOI](https://doi.org/10.1016/j.aim.2017.06.020)), and the Poisson-summation
program of *Problems beyond endoscopy*, Progr. Math. 323 (2017), 23–45
([DOI](https://doi.org/10.1007/978-3-319-59728-7_2)).

The five-part original mathematical statement (unchanged) lives in `Statement.lean` and `Statement/Setup.lean`.
The assembly theorem is `TruthMines.Results.GL4BeyondEndoscopy.gl4_beyond_endoscopy_isolation`
in `Solution.lean`. It uses the actual orbital integrals, integer order series,
normalized finite Hecke operators, discriminant moments, and full Euclidean Poisson
series defined in the statement. The result is a geometric regular-elliptic
identity, not the spectral entirety of the general functorial L-function or a
resolution of Langlands functoriality.

## Mathematical Delta vs. Deng–Espinosa (`GL_3`, `arXiv:2603.21506v2`)

1. **Monogenic Yun $L$-series bypassing the quartic overorder correction problem**:
   Non-Gorenstein overorders occur already in degree three (Deng--Espinosa,
   [arXiv:2608.22431](https://arxiv.org/abs/2608.22431), §§1.3, 2 and Corollary 4.10).
   Their cubic correction factors account for them, but §1.5 points out that the same
   factors are insufficient in quartic examples. Rather than solving that new overorder
   recursion, we bypass overorder decompositions by
   applying a single-sum approximate functional equation directly to Yun's monogenic order
   $L$-function $L^{\mathrm{Yun}}(s, R_{a, \epsilon p^k}) = J_{R_{a, \epsilon p^k}}(s) /
   \zeta_{\mathbb{Q}}(s)$, whose coefficients $C_4(a, \epsilon p^k; m)$ are strictly periodic
   modulo $m$ and average at $\xi = 0$ via the shared
   `Core.NumberTheory.Arith.MonogenicIdealZeta.GlobalConvergence` theorem ($\mathbb{D}_4(w; p^k)$).
2. **Swallowtail Threshold $\operatorname{Re}(w) > -3/4$ & Multi-Stratum Derivative Smoothing**:
   The quartic discriminant moments are absolutely integrable for
   $\operatorname{Re}(w)>-3/4$ in all three real signatures. The proof in
   `QuarticChamberMoment4.lean` and `NormalizedOrbitalMoment4.lean` uses root
   coordinates (real, mixed, and two complex pairs), their actual Jacobians
   and collision bounds. This opens the primary contour window
   $\max(-1,-3/(4\alpha))<\sigma_1<-3/4$, separating all four real primary poles.
   González--Kwan--Miller--van Peski--Wong,
   [arXiv:1608.05938](https://arxiv.org/abs/1608.05938), Theorem 1.1,
   established the higher-rank smoothing of normalized real orbital integrals by
   rapidly decaying functions of the inverse discriminant; their §6 discusses
   remaining obstructions to Poisson summation. Here we need in addition
   uniform bounds for the actual arithmetic-index-dependent test functions,
   and a summable Poisson exchange over all moduli. No differentiability of
   an unintegrated orbital density is assumed. Thirteen genuine cyclic-frame charts cover every
   regular orbit; `CyclicPartition4.lean` and `OrbitalPartitionIntegral4.lean`
   use weights given by powers of their cyclic determinants. On each chart
   the coefficients act affinely, with one inverse free-frame determinant.
   `WeightedChartJets4.lean` proves uniform finite-order derivative bounds
   by increasing the partition power. `QuarticAFEFlatWeight4.lean` and
   `QuarticCoefficientFlatWeight4.lean` prove all-order flatness of the actual
   primary and dual weights on the discriminant hypersurface, including
   across signature changes. Their product absorbs the inverse discriminant
   powers, giving arbitrary negative arithmetic-index powers for every
   fixed derivative order. `UniformFourierJets4.lean`, `FiberPoisson4.lean`,
   and `ArithmeticPoissonAssembly4.lean` give the exact three-dimensional
   Fourier/Poisson identity and joint absolute summability of the whole
   completed arithmetic lattice and the nonzero dual lattice. This avoids
   appealing to a smoothness theorem for orbital integrals at singular
   elements.
3. **Three Real Cartan Tori ($T_{4, 0}, T_{2, 1}, T_{0, 2}$) & Rank-4 Sign Flip $-1/4$**:
   Unlike $\mathrm{GL}_3(\mathbb{R})$ (two Cartan classes), $\mathrm{GL}_4(\mathbb{R})$ has three
   Cartan classes with Weyl orders $24, 4, 8$ and two non-split chambers ($r_2 \in \{1, 2\}$). At
   $u = 0$, the triple zero of $\mathbb{D}_4(u; p^k)$ cancels the $r_2 = 1, 2$ Gamma poles and
   pairs with the $r_2 = 0$ triple Gamma pole and $\zeta(0)^3 = -1/8$ to isolate
   $\frac{(-1)^{4-1}}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k})) =
   -\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ (flipping sign relative to
   $+\frac{1}{3}$ in $\mathrm{GL}_3$).

## Scope, Residual Spectrum & Prior-Art Attribution

* **Known inputs in Clauses (1)–(4)**: Clauses (1)–(4) act as non-vacuity and definition-fidelity
  witnesses. For non-normal quartic fields $E = \mathbb{Q}[X]/(P(X))$ (e.g. $X^4 - 2$ with $D_4$
  closure, or generic $A_4, S_4$ quartics), holomorphy of $\zeta_E(s)/\zeta_{\mathbb{Q}}(s)$ uses
  **Uchida / van der Waall (1975)** via the solvable Galois closure $M / \mathbb{Q}$
  ($G = \operatorname{Gal}(M / \mathbb{Q}) \le S_4$): the three signed pair-partition vectors
  $(e_1 + e_2) - (e_3 + e_4)$, $(e_1 + e_3) - (e_2 + e_4)$, $(e_1 + e_4) - (e_2 + e_3)$ decompose
  the 3D augmentation representation $\operatorname{Ind}_{\operatorname{Gal}(M/E)}^G(\mathbf{1})
  \ominus \mathbf{1}_G$ into a direct sum of $1, 2,$ or $3$ monomial representations induced from
  non-trivial 1D characters on subfields of $M$. The proof in
  `QuarticPermutationRelation.lean` and `QuarticArtinDivisibility.lean` uses the
  actual permutation Artin character and the quadratic-factor identity
  `TruthMines.Core.NumberTheory.Artin.quadratic_L_factor`, followed by nontrivial
  Hecke-character holomorphy; it does not assume general Artin entireness, while $\Lambda_E(s) = \Lambda_E(1 - s)$ and local Gorenstein
  factors come from Tate (`TruthMines.Core.NumberTheory.Arith.Thesis.Test.Z_fe`, `CodifferentHaar`)
  and Yun (`arXiv:1303.2420`, Theorems 1.2 & 2.5, Corollary 4.6). (Note: `IntermediatePoleCancel.lean`
  is an internal algebraic helper analogous to Deng–Espinosa Lemma 10, not a standalone claim.)
* **Non-regular elliptic classes, Speh residual spectrum & asymptotic remainders**:
  1. Full $I_{\mathrm{ell}}(f^{p, k})$ on $\mathrm{GL}_4(\mathbb{Q})$ also contains non-regular
     elliptic classes ($Q(X)^2$ with irreducible quadratic $Q$, and central scalar classes when
     $4 \mid k$), which are outside $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$.
  2. Unlike $\mathrm{GL}_2$ and $\mathrm{GL}_3$, the non-tempered residual discrete spectrum of
     $\mathrm{GL}_4(\mathbb{A}_{\mathbb{Q}})$ (Moeglin–Waldspurger) contains Speh representations
     $J(\pi, 2)$ ($\pi$ cuspidal on $\mathrm{GL}_2$) in addition to $\mathbf{1}_{\mathrm{GL}_4}$.
     The theorem identifies the two stated terms in the zero frequency of the
     regular elliptic geometric sum. It does not give a spectral decomposition
     of the remaining terms, and in particular does not claim to identify or
     eliminate Speh representations. Nonregular classes, the full trace
     formula, and asymptotic estimates of the nonzero-frequency and contour
     remainders as $k\to\infty$ are outside this theorem.

## Normalizations and induced-character identification

* **Finite places.** The ambient Haar is normalized by hyperspecial volume one.
  `localCentralizerHaar4_unitMass` proves that the integral centralizer units have
  mass one; `orbitalIntegerUnitSubgroup4_carrier` identifies those units with the
  units of the product of the actual characteristic-field local integer rings.
  Core `Place.dmul_units` has the same unit normalization, so their product has
  mass one on this compact open subgroup. The Haar uniqueness comparison is
  the usual local one under the characteristic-field centralizer isomorphism.
  `yunOrbitalIntegral4` and `globalFiniteOrbitalFactor4` compute the exact orbital
  mass, with `quarticShellWeight4_dilation` giving the matching real-dilation
  factor. The pointwise test and Hecke vector agree by `beLocalHecke4_symbol`,
  including the unramified unit away from $p$.
* **Infinite places.** Core `Place.Infinity.dmul_real` and
  `Place.Infinity.dmul_complex` give $dx/|x|$ and $2\,dx\,dy/|z|^2$,
  respectively. Their unit logarithmic norm shells have masses $2$ and
  $2\pi$; hence the three product calibrations are $16$, $8\pi$, $4\pi^2$.
  `CartanFrameMeasure4.lean` proves the actual Weil quotient measures with
  these calibrations; Core `GodementJacquet.realGLHaar_eq_entry_determinant_density`
  gives the real ambient Haar scalar, with inverse $2\pi^4$ in rank four.
  The positive-center quotient uses the logarithmic determinant measure.
  The resulting global centralizer volume uses `Idele.classSlice`,
  built from the product of these Tate local measures, and
  `ideleClassShell_volume_eq_dedekindResidue` / `quarticCentralizerVolume4`
  prove the shell-volume and class-number residue identity.
* **Induced character.** In the standard character formula for normalized
  parabolic induction (Adams, *Computing Global Characters*, Proposition 8.1,
  equation (8.2), [preprint](https://math.umd.edu/~jda/preprints/characters.pdf);
  cf. Deng--Espinosa, Proposition 12), the trivial size-one inducing characters
  give character $24/\sqrt{D_G(t)}$ on the regular split Cartan, and zero on the
  two nonsplit Cartans. On the unit-determinant slice $D_G(t)$ is the absolute
  polynomial discriminant. Weyl integration identifies its distribution
  with $24$ times the split coefficient-space orbital integral.
  The formal definition `archPrincipalSeriesTrace4` is the corresponding
  explicit normalized Borel trace integral, with the half-modulus factor
  $\delta_B^{1/2}$, compact probability Haar and the ambient Haar scalar.
  `archPrincipalSeriesTrace4_eq_splitOrbital` proves its equality to that
  character distribution without assuming the orbital identity. The
  identification with the real induced representation uses the cited
  classical character formula as its mathematical interpretation; the
  theorem does not claim a formal construction of a complete spectral trace
  formula. Finite-place traces are actual linear-map traces on spherical lines.

## Proof map

- `NonVacuity.lean`, `HeckeShell4.lean` and
  `RepresentativeIndependence4.lean`: Clauses (1)–(3), including the
  actual real Haar normalizations and the finite-place traces.
- `LocalYun*`, `QuarticYun*`, `QuarticTraceFactorization4.lean`,
  `QuarticApproximateFunctional4.lean`, `QuarticTraceAFE4.lean`:
  the monogenic local and global arithmetic, genuine completed functional
  equation and absolutely convergent single-sum approximate functional
  equation, with reducible boundary completion.
- `ActualKernelPoisson4.lean`, `ArithmeticPoissonAssembly4.lean`:
  exact all-modulus Poisson, not an assumed Poisson property.
- `ZeroModeNormalizedKernel4.lean`, `ZeroModeMellinSeries4.lean`,
  `ZeroModeInitialContours4.lean`: actual coefficient rescaling and
  logarithmic moment integral, the full Dirichlet and Mellin Fubini
  exchanges, and both original contours.
- `PrimaryZeroModeShift4.lean`, `DualPositiveZeroModeShift4.lean`,
  `DualIndentedZeroModeShift4.lean`, `IntermediatePoleCancel.lean`:
  the real poles and central indentation, exact cancellation at $m=2$,
  and the two surviving intermediate contributions.
- `IsolationAssembly4.lean`: the final contour identity and all fifth-clause
  convergence assertions.
- `Solution.lean`: the exact five-clause assembly of the original claim.

