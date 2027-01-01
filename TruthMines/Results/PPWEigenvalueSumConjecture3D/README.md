# Three-Dimensional Payne–Pólya–Weinberger Eigenvalue Sum Conjecture

Formalizes the proof (kernel-checked in Lean 4 modulo the finite rational certificate hypothesis
`hCert : ThreeDimPPWBartaCoverHolds`, which is independently verified at `tier = "standard"` in
[`certificates/ppw-eigenvalue-sum-conjecture-3d/`](../../../certificates/ppw-eigenvalue-sum-conjecture-3d/))
of the three-dimensional Payne–Pólya–Weinberger (PPW) eigenvalue sum conjecture

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega) + \lambda_4(\Omega)}{\lambda_1(\Omega)} \le 3\,\frac{j_{3/2, 1}^2}{j_{1/2, 1}^2} = \frac{3\,j_{3/2, 1}^2}{\pi^2} \approx 6.137245547815$$

for every bounded open spatial set $\Omega \subset \mathbb{R}^3$ equipped with a first-four
Dirichlet Laplacian spectrum `S : DirichletFirst4Spectrum3D Ω`.

## External Problem Statement and Prior Art

The conjecture that the three-dimensional Euclidean ball maximizes the normalized sum of the first
three excited Dirichlet Laplacian eigenvalues $(\lambda_2 + \lambda_3 + \lambda_4)/\lambda_1$ among
all bounded open sets $\Omega \subset \mathbb{R}^3$ goes back to Payne, Pólya, and Weinberger
(*J. Math. and Phys.* **35** (1956), 289–298) and Thompson (*Stud. Appl. Math.* **48** (1969),
163–171), and is posed explicitly as an open problem in:

* **Ashbaugh–Benguria** (*SIAM J. Math. Anal.* **24** (1993), 557–570, Problem 2 / eq. (1.10)):
  $$(\lambda_2 + \lambda_3 + \cdots + \lambda_{n+1}) / \lambda_1 \le n\,j_{n/2, 1}^2 / j_{n/2 - 1, 1}^2 \quad (n = 3).$$
* **Ashbaugh** (*Math. Intelligencer* **21** (1999), 19–26, Conjecture 5).
* **Henrot** (*Extremum Problems for Eigenvalues of Elliptic Operators*, Birkhäuser, 2006,
  Open Problem 6.3.3).

### Comparison with Closest Known Results

* **Thompson (1969):** Proved $(\lambda_2 + \lambda_3 + \lambda_4)/\lambda_1 \le 7$ in $\mathbb{R}^3$
  using Cartesian coordinate trial functions $x_i u_1$.
* **Ashbaugh–Benguria (1993) + Yang (1991) / Hile–Protter (1980):** Ashbaugh and Benguria
  (*Ann. of Math.* **135** (1992), 601–628) proved $\lambda_2 / \lambda_1 \le K_3 := j_{3/2, 1}^2 / \pi^2 \approx 2.0457485$,
  which scales only to $\lambda_2$ because Euclidean ball centering gives $3$ degrees of freedom in
  $\mathbb{R}^3$, whereas making the $3 \times 3$ trial Gram matrix proportional to the identity on
  general spatial domains requires $3 + 5 = 8$ topological parameters. Combining
  $\lambda_2 / \lambda_1 \le K_3$ with Yang's quadratic trace inequality yields
  $(\lambda_2 + \lambda_3 + \lambda_4)/\lambda_1 \le 6.78676$ ($\le 6.74881$ under
  $\lambda_4 / \lambda_2 < K_3$).
* **Repository 3D baseline (`TruthMines.Results.ThreeDimDirichletEigenvalueRatios`, `MainBounds3D.lean`):**
  Proved $(\lambda_2 + \lambda_3 + \lambda_4)/\lambda_1 < 167/25 = 6.68$ conditionally under
  $\lambda_2 / \lambda_1 \le 41/20$, leaving a gap of $> 0.54$ above the sharp ball constant
  $3 K_3 \approx 6.1372455$.
* **Planar 2D conjecture (`TruthMines.Results.PPWEigenvalueSumConjecture`):** Settled the two-dimensional
  conjecture $(\lambda_2 + \lambda_3)/\lambda_1 \le 2 j_{1,1}^2 / j_{0,1}^2$ along the 1D
  anisotropy interval $h \in [0, 1)$. In three dimensions, the ordered anisotropy parameters
  $0 < a_1 \le a_2 \le a_3$ with $a_1 + a_2 + a_3 = 3$ form a **two-dimensional simplex** with two
  independent degenerate boundary regimes ($a_1 \to 0^+$ with $a_2 > 0$, and $(a_1, a_2) \to (0^+, 0^+)$
  simultaneously toward the needle corner $(0, 0, 3)$), requiring a 5D Brouwer degree argument on
  $\mathrm{Sym}_0(3)$ and a 2D piecewise-ellipsoidal Barta certificate over 73 regions.

## Scope, Scaling, and Quantifiers

1. **Full spectrum quantifier scope (`0 < λ₁ ≤ λ₂ ≤ λ₃ ≤ λ₄`, including disconnected domains):**
   `three_dim_ppw_eigenvalue_sum_conjecture` quantifies over all bounded open sets
   $\Omega \subset \mathbb{R}^3$ and all `S : DirichletFirst4Spectrum3D Ω` with no connectedness
   assumption, no boundary-regularity assumption, no $\lambda_1 < \lambda_2$ spectral-gap hypothesis,
   no strict $u_1 > 0$ interior positivity assumption (`DirichletFirst4Spectrum3D` assumes only
   `S.u1 ≥ 0` and $\int_\Omega u_1^2 = 1$), and without assuming Ashbaugh–Benguria's
   $\lambda_2 / \lambda_1 \le K_3$.
2. **Scale-invariant trial coordinates (`ppwScale3D S = √λ₁ / π`):**
   Using $j_{1/2, 1} = \pi$, the rescaled coordinates $y = (\sqrt{\lambda_1}/\pi)\,T x - b$ map a
   3D Euclidean ball of radius $R$ ($\lambda_1(B_R) = \pi^2 / R^2$) to the unit ball $\{|y| < 1\}$
   with normalized fundamental eigenvalue $\pi^2$ and exact ball ratio
   $(\lambda_2 + \lambda_3 + \lambda_4)/\lambda_1 = 3 j_{3/2, 1}^2 / \pi^2$.
3. **1-to-1 certificate bridge (`ThreeDimPPWBartaCoverHolds`):**
   Every analytical step—variational Rayleigh–Ritz trace reduction in $\mathbb{R}^3$, 3D optimal
   centering and 5D Brouwer fixed-point / Sperner-type existence of an isotropic trial mass matrix
   across the 5D traceless symmetric shape ball, weak $H_0^1(\Omega)$ anisotropic Barta integration
   by parts across piecewise-$C^1$ spherical and ellipsoidal shells, the $O(h^2)$-divided
   near-isotropic Regime I reduction on $0 \le p + q \le 1/8$, and barycentric perspective convexity
   across all 42 unit-ball and 30 two-zone outer-ellipsoid triangles covering $1/8 \le p + q < 1$—is
   machine-checked in Lean 4, reducing the theorem 1-to-1 to `ThreeDimPPWBartaCoverHolds`, which is
   certified in `certificates/ppw-eigenvalue-sum-conjecture-3d/` by both `verify.cpp` (C++20 IEEE-754
   `FE_UPWARD`) and `verify_dyadic.py` (pure-Python 160-bit dyadic integer interval arithmetic).

## Modules

* `RayleighRitz3D.lean`: Scale-invariant 3D Rayleigh–Ritz trace reduction
  (`ppw3d_ball_sum_le_of_isotropic_contDiff_trial`) from `DirichletFirst4Spectrum3D`.
* `SphericalBesselQuotient3D.lean`: Power-series calculus for the 3D spherical Bessel quotient
  $j_{3/2} / j_{1/2}$ ($(\tan z - z)/z^2$ scaled by $j_{3/2, 1}$), root bounds on $j_{3/2, 1}$,
  and global $C^1$ Ashbaugh–Benguria trial profiles `abProfile3`.
* `../../Core/Topology/BrouwerFixedPoint.lean`: Brouwer fixed-point theorem on `[-R, R]^d` via cubic
  Kuhn triangulation, parity counting, and classical compactness (`brouwer_fixed_point_box`).
* `WeinbergerIsotropicMass3D.lean`: Variational centering and 5D topological existence of a
  diagonalized isotropic 3D trial frame with ordered positive anisotropy triple
  $0 < a_1 \le a_2 \le a_3$, $a_1 + a_2 + a_3 = 3$ (`exists_diagonalized_isotropic_abTrial3D`).
* `PiecewiseBarta3D.lean`: Weak $H_0^1(\Omega)$ 3D anisotropic Barta divergence theorem across
  piecewise-$C^1$ sphere/ellipsoid interfaces (`three_dim_ppw_sum_le_of_barta_family`).
* `Statement/Certificate.lean`, `CertificateData3D.lean`: Exact rational witness coefficients
  for the 73 regions and verifier-identical continuum positivity predicates (`Regime1CornerCert3D`,
  `BallTriCert3D`, `OuterTriCert3D`, `ThreeDimPPWBartaCoverHolds`), with `CertificateData3D.lean`
  re-exporting `Statement.Certificate`.
* `Statement.lean`, `Solution.lean`: Canonical `TruthMines.Results` interface (1 `Claim.*`
  proposition) and `Solution` proof.
* `WitnessRegularity3D.lean`: 1D radial and 3D monomial derivative operators, truncated ellipsoid
  cutoffs $(1 - E(y))_+^m$, exact isotropic 3D Barta identity (`besselW0_3_eq_isotropic_barta`), and
  clamped boundary regularity (`exists_clampedBesselPack3`).
* `AnisotropicBartaReduction3D.lean`: Exact zero-residual algebraic identities across Regime I,
  unit-ball triangles, and two-zone outer-ellipsoid triangles, perspective convexity interpolation,
  and full 2D anisotropy simplex cover (`three_dim_barta_family_of_certificate`).
* `Main.lean`: Headline theorem `three_dim_ppw_eigenvalue_sum_conjecture`.
