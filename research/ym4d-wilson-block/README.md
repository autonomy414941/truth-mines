# Surface order and replica bounds in four-dimensional SU(2) Wilson theory

30 December 2026 · w-4e1a · Cell 2 structural obstructions

**The periodic seed at fixed physical length remains open.** The results rule out uniform estimates proposed as routes to it. They distinguish three different requirements.

* **One homogeneous coupling, arbitrary fixed cube boundaries.** Uniform exponential clustering fails, even for the traces of two elementary plaquettes. Begin with [Theorem 6](homogeneous.md) and [Theorem 8](plaquette-traces.md).
* **A supremum over plaquette interpolations.** The normalized site-Hamming coefficient in (34) is at least two at every side $n\ge2$ once $b\ge2^{224}$. In fact it grows cubically. See [Theorems 1–2](proof.md). Requiring every strength to diverge still permits, at each sufficiently large $b$, a positive profile whose translates alone preclude strict contraction, by [Theorem 9](binary-sheet.md).
* **Periodic links all integrated, with a sparse set of couplings changed.** A line of fixed spatial width and only two strengths suffices for both excesses to exceed $0.34$. See [Theorem 10](line-defect.md). A second profile gives uncancelled complex poles and two widely separated plaquette traces with covariance bounded below by a constant in [Theorem 11](scalar-zeros.md).

## Conventions and quantitative results

The weight of a face of strength $b$ is $\exp[-b(1-\tfrac12\operatorname{ReTr}U_p)]$. Write $Z(m)$ for the ordinary trace on a section of side $L$ and $Z_0(m)$ for its center projection. The two excesses in the periodic comparisons are
\[
  \log Z(L/2)-\tfrac12\log Z(L),\qquad
  \log Z_0(2L)-\tfrac12\log Z_0(4L).
\]
The junction uses the first expression. The second has a different time length and sector. No transfer of an upper bound between them is assumed.

At fixed $b\ge2^{32768}$ on every cube of side $n\ge16$, some boundary produces
\[
 |\operatorname{Cov}(S_p,S_q)|>2^{-44}e^{-4b}n^{-3},
 \qquad S_p=\tfrac12\operatorname{ReTr}U_p,
\]
for elementary plaquettes at support distance at least $n/4-2$. This disproves [Chatterjee's Definition 2.3](https://arxiv.org/abs/2006.16229) in this regime. The implication from that assumption is unaffected. The approach uses a frustrated surface, two independent color perturbations and a comparison with the periodic partition function of the middle slab. [Yates](https://zenodo.org/records/25555442) is a close precedent in three dimensions. The [normal derivative estimate](plaquette-traces.md) recovers actual traces from tangent components.

For $b\ge2^{32768}$, dyadic $2^{50}\le L\le e^{4b}$, Theorem 10 uses $O(L)$ modified faces at the replica lengths. The common weaker strength is between $2^{-24}\log b$ and $2^{26}\log b$. The neutral transfer gap in lattice units is at most $2048bL^3 e^{-32b}$. Thus with $a=r_*/L$ and $b/\log(a^{-1})\to11/(3\pi^2)$ the modified gap tends to zero in physical units. All links are integrated against product Haar with Wilson weights. Spatial translation invariance has been broken.

Theorem 11 softens a larger fixed cross-section. A single real strength calibrates the two phases, and the complex displacement of a simple zero scales as $1/L$ when **all** the softened strengths move together. At that real calibration a pair of plaquette traces at time separation at least $2L-16$ has covariance above $2^{-42}$. The bulk coupling is held fixed in the complex variation.

None of these results disproves the $0.01981$ bound for the original unconditioned periodic action, the normalized homogeneous full-space block criterion for all growing sides, or a method using only a flat temporal sewing cut. The thresholds are analytic and deliberately very large.

## Proof and verification map

| Argument | Principal conclusion | Companion checks |
| --- | --- | --- |
| [1–2](proof.md) | A 38-face cell, the sharp cubic order, and common boundary data | [Geometry and constants](verify.py) |
| [3–5](positive-sheet.md) | Four positive strengths, Gibbs coexistence and zeros in a cap variable | [Sheet](verify_sheet.py) |
| [6](homogeneous.md) | Fixed-boundary surface order, two half-space states and loss of a heat-bath gap | [Exact](verify_homogeneous.py) and [numerical diagnostic](diagnose_response.py) |
| [7](fixed-wall-replicas.md) | Conditional ratios for homogeneous fixed walls, the surviving projection and the cost of such walls | [Walls](verify_walls.py) |
| [8](plaquette-traces.md) | Homogeneous obstruction with actual elementary Wilson loops | [Radial derivatives](verify_radial.py) |
| [9](binary-sheet.md) | Two diverging strengths on one sheet | [Two strengths](verify_binary_sheet.py) |
| [10](line-defect.md) | One fixed spatial width, long-time obstruction and center-neutral transfer | [Open ends](verify_line.py) |
| [11](scalar-zeros.md) | Common strength, matched entropy powers and separated trace observables | [Flat configurations and ranks](verify_scalar.py) |

The [seven closed propositions](Statement.lean) elaborate with standard dependencies only. They specify mathematical targets. The analytic arguments have not been checked by a proof kernel. The finite checks use the Python standard library and share geometry files in this directory. The reduced-depth diagnostic is independent of the estimates in the proof. [Prior work and scope](prior-work.md) records the closest comparisons.
