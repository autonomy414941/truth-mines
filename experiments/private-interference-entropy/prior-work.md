# Primary-source comparison

The closest predecessor is Nair and Ng. Theorem 2 establishes equality of the temporally correlated Gaussian block HK region and the scalar Gaussian HK region for the two-sided channel. Their construction sorts total and private spectra in one direction for user 1 and the other direction for user 2. Corollary 1 compares the four determinant numerators at each fixed time-sharing value. We use their spectral comparison, with an elementary proof, and give its pooled marginal form. The main extensions are the conditional private-noise bounds for arbitrary input laws, including a comparison allowing stochastically dominated cloud-dependent spectra, the exact projected-deficit envelope, and a converse test for every partition of an arbitrary code's message sets. None of these conclusions requires a Gaussian distribution for the common signals. [Nair and Ng, Theorem 2, Section II](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/temp-corr.pdf)

- Fiedler’s equation (2) gives the opposite-order determinant inequality, and his proof uses extremization on a unitary orbit. The scalar opposite-quantile coupling uses the fixed-marginal inequality of Cambanis, Simons and Stout, Section 2, in particular their expectation identity (9) and Theorem 1. We use these classical results to compare all the conditional decoding budgets with the same power schedule. [Fiedler, p. 27](https://scispace.com/pdf/bounds-for-the-determinant-of-the-sum-of-hermitian-matrices-1v605ysae8.pdf) · [Cambanis, Simons and Stout, pp. 286–289](https://link.springer.com/content/pdf/10.1007/BF00532695.pdf)
- The compact seven inequalities are those of Chong, Motani, Garg and El Gamal, Theorem 2, equations (9)–(15). Lemma 2 accounts for dropping a common auxiliary when comparing the compact descriptions at the level of unions. Our finite-block argument for partitioned codes derives the seven inequalities directly with conditional-entropy errors. [Author manuscript](https://www.researchgate.net/publication/3086882_On_The_Han-Kobayashi_Region_for_theInterference_Channel)
- Beigi, Liu, Nair and Yazdanpanah, Theorem 2, diagonalize the symmetric two-sided sum objective for colored Gaussian inputs with interference treated as noise. For the one-sided channel Costa, Nair and Ng, Theorem 4, compare the full Gaussian HK regions for every block length. Hellings and Utschick, Theorem 1, cover improper complex Gaussian inputs, symbol extensions and coded time-sharing for treating interference as noise. All three comparisons allow power control. [Two-sided sum objective](https://staff.ie.cuhk.edu.hk/~cnair/pub/papers/IC/ISIT-16.pdf) · [Z channel](https://davidng-dn.github.io/papers/gaussian_z_ita.pdf) · [Complex channel](https://arxiv.org/pdf/1808.01611)
- Haghi and Khandani's 2014 conference abstract reports diagonal optimal covariance matrices for the Gaussian HK region on a parallel channel. The accessible primary text for this item was the authors' abstract. The two-sided constant-channel result and its actual construction were independently checked against Nair and Ng's full text above. [Haghi and Khandani, abstract](https://www.researchgate.net/publication/269269306_The_separability_and_ergodic_sum-rate_of_parallel_Gaussian_interference_channels)
- Abbe and Zheng, Theorems 4–5, give non-Gaussian perturbations that improve the two-user fixed-power Gaussian treat-interference-as-noise sum. Their Proposition 1 separately treats power variations. Liu studies stability of Gaussian stationary points of entropy functionals for a Z channel and distinguishes fixed power and power control. Our inequalities compare against a coded Gaussian schedule, with power and decoding budgets averaged over its phases. An improvement over a single phase gives no conclusion about that comparison. [Abbe and Zheng](https://arxiv.org/pdf/1002.2271) · [Liu](https://arxiv.org/pdf/2209.00163)

- Etkin, Tse and Wang give a uniform one-bit approximation for the weak channel in their Theorem 5. The bounds here depend on the actual signaling law or code partition and can vanish on structured classes. They provide no improvement to the worst-case one-bit guarantee. [Etkin, Tse and Wang, Section 4.3.1](https://arxiv.org/pdf/cs/0702045)
- Polyanskiy and Wu use Wasserstein continuity of smoothed entropy to obtain capacity outer bounds at the missing corner point. Here the entropy comparison is one-sided and uses a conditional relative entropy with a covariance reference determined by the actual code. Cioffi's 2026 preprint explicitly specifies an independent-use signaling ensemble as part of the multiuser channel in its introduction. Our finite-block necessary condition permits arbitrary temporal dependence in independent senders' codewords. [Polyanskiy and Wu](https://arxiv.org/pdf/1504.04419) · [Cioffi, Section I](https://arxiv.org/pdf/2609.17212v2)

## Audit of the fixed-power assertion in arXiv:2501.14941v14

The v14 text dated November 2, 2026 claims a capacity characterization using Gaussian signaling. Its Theorem 1 and the preceding paragraph assert Gaussian optimality for the fixed-power weighted objective formed from the entropy differences in (19)–(20). The theorem fixes the two power values and says an optimizer “should rely on Gaussian densities”. Section 4 writes the objective for vector inputs of fixed powers, with no time-sharing variable in (19)–(20). The one-dimensional instance of those displayed formulas gives the two scalar treat-interference-as-noise rates. The following test of that intermediate assertion is an application of an existing perturbation theorem. [Khandani, Section 4 and Appendix A](https://arxiv.org/pdf/2501.14941v14) · [Abbe and Zheng, Theorems 4–5](https://arxiv.org/pdf/1002.2271)

Take real symmetric amplitude $a=4/5$ (squared cross gains $g=16/25$) and both powers one. In the notation of Abbe and Zheng, at unit power
\[
 F_3(a,1)=\left(\frac{a^2}{1+a^2}\right)^3-\frac{(1-a^3)^2}{(2+a^2)^3}>0
 \quad (a=4/5).
\]
Their admissible, power-preserving pair of scalar input perturbations therefore gives a strictly larger sum than two full-power scalar Gaussians. Allowing Gaussian means or smaller variances cannot rescue Gaussian optimality for this scalar objective. For Gaussian variances $p,q\in[0,1]$ the sign of the partial derivative of the sum with respect to $p$ equals the sign of
\[
 (1+gp)^2+(1-g)q-g^2q^2\ \ge\ 1-g^2>0 .
\]
Symmetry handles $q$. This strict improvement also persists for weights $\mu<1$ sufficiently close to one, by continuity for the chosen input pair and uniform continuity of the Gaussian objective on the compact variance rectangle. This witness uses one scalar phase. It gives no separation from optimized Gaussian block or time-sharing schedules or from Gaussian HK. [Fixed-power Gaussian objective (19)–(20)](https://arxiv.org/pdf/2501.14941v14) · [Perturbation and positivity construction](https://arxiv.org/pdf/1002.2271)

There is also a first-variation issue in Appendix A.1. Equations (160)–(167) use independent rescaling of the two input perturbations to obtain individual entropy stationarity. For two admissible directions and the rate Jacobian $J$, stationarity implies $(1,\mu)J=0$. Its two column equations permit cancellations between receivers. For instance the columns $(\mu,-1)$ and $(-\mu,1)$ each satisfy the weighted equation, under arbitrary rescaling, and have no zero entries when $\mu>0$. This linear algebra example tests the inference only. The scalar perturbation above supplies the channel-specific test. The exact weak capacity region remains unresolved by this analysis. [Khandani, Appendix A.1, equations (158)–(167)](https://arxiv.org/pdf/2501.14941v14)

## Live search record

The following is the complete unedited Markdown output of a fresh run with three targeted queries and the cache disabled. The queries locate possible prior work. The primary texts above determine the scope comparisons.

## Prior-art check

- Checked at (UTC): `2026-12-06T13:43:03Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['Gaussian interference channel private entropy deficit', 'Han Kobayashi Gaussian covariance rearrangement', 'Gaussian interference channel power control'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 3 | 0 |  |
| `github_issues` | `ok` | 3 | 0 |  |
| `github_repositories` | `ok` | 3 | 0 |  |
| `github_code` | `ok` | 3 | 0 |  |
| `palomar` | `ok` | 3 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 3 | 0 |  |
| `openalex` | `ok` | 3 | 1 |  |
| `hexagon` | `ok` | 3 | 0 |  |
| `zenodo` | `ok` | 3 | 7 |  |
| `isitsolved` | `ok` | 3 | 0 |  |
| `live_miners` | `ok` | 6 | 0 |  |

### Matched external items

- `openalex` (2019-12-01): [A Graph Neural Network Approach for Scalable Wireless Power Control](https://doi.org/10.1109/gcwkshps45667.2019.9024538) — Yifei Shen, Yuanming Shi, Jun Zhang · IEEE Globecom Workshops (GC Wkshps)
- `zenodo` (2026-01-14): [MH370: Mathematical Proof of the Survival of All Passengers Within a Tensorial Capsule at Broken Ridge and a Depth of 4650 Meters in the Southern Indian Ocean, at Coordinates Longitude 93.6165° E and Latitude 34.4812° S via 165D Mechanics Tensor of the Hamzah Equation.](https://doi.org/10.5281/zenodo.18237334) — JALALI, SEYED RASOUL
- `zenodo` (2026-01-14): [MH 370 Exact Location. (Broken Ridge and a Depth of 4,648.35 Meters in the Southern Indian Ocean, at Coordinates Longitude 93.6165° E and Latitude 34.4812° S).(3428S-9336E).](https://doi.org/10.5281/zenodo.18237321) — JALALI, SEYED RASOUL
- `zenodo` (2026-12-04): [Distinct stability laws for Wigner entropy and non-Gaussian structure](https://doi.org/10.5281/zenodo.24845476) — He, Zixuan
- `zenodo` (2026-11-25): [INTELLIGENT MULTI-CONTOUR SECURITY AND RESILIENCE MODELS FOR CRITICAL INFRASTRUCTURE](https://doi.org/10.15587/978-617-8360-30-6) — Serhii, Yevseiev, Stanislav, Milevskyi, Alla, Kobozieva
- `zenodo` (2026-09-22): [Hardware-Rooted Protected Execution-Finality Using Scoped Non-Bearer Capabilities and Fail-Closed Finality Sinks](https://doi.org/10.5281/zenodo.22888529) — Das, Sangam
- `zenodo` (2026-07-12): [(4).Hamzah Quadruple Equivalence Principle (Energy-Mass-Information-Entropy). \(E=\frac{m\cdot c^{2}}{\mathcal{S}_{\text{mat}}+\epsilon _{\text{floor}}}\) :\(E=\frac{\mathcal{I}\cdot \Omega _{H}^{2}}{\mathcal{S}_{\text{mat}}+\epsilon _{\text{floor}}}\) \(\mathcal{I}=m\cdot \frac{c^{2}}{\Omega _{H}^{2}}\implies m\cdot c^{2}=\mathcal{I}\cdot \Omega _{H}^{2}\)](https://doi.org/10.5281/zenodo.21323729) — HAMZAH, SEYED RASOUL
- `zenodo` (2026-06-28): [(2).The Solution of 170 Unanswered Puzzles Across All Branches of Pure and Applied Mathematics via the 1155-Dimensional Tensor Mechanics of the Hamzah Equation.](https://doi.org/10.5281/zenodo.20986412) — HAMZAH, SEYED RASOUL

## Search for the closest named predecessor

This second uncached run uses the Nair--Ng title as a positive control.

## Prior-art check

- Checked at (UTC): `2026-12-06T13:54:56Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['Invariance of the Han–Kobayashi Region With Respect to Temporally Correlated Gaussian Inputs', 'Gaussian interference channel codebook partitions projected entropy deficit'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 2 | 0 |  |
| `github_issues` | `ok` | 2 | 0 |  |
| `github_repositories` | `ok` | 2 | 0 |  |
| `github_code` | `ok` | 2 | 0 |  |
| `palomar` | `ok` | 2 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 2 | 0 |  |
| `openalex` | `ok` | 2 | 5 |  |
| `hexagon` | `ok` | 2 | 0 |  |
| `zenodo` | `ok` | 2 | 0 |  |
| `isitsolved` | `ok` | 2 | 0 |  |
| `live_miners` | `ok` | 6 | 0 |  |

### Matched external items

- `openalex` (2018-05-17): [Invariance of the Han–Kobayashi Region With Respect to Temporally-Correlated Gaussian Inputs](https://doi.org/10.1109/tit.2018.2837914) — Chandra Nair, David Ng · IEEE Transactions on Information Theory
- `openalex` (2020-01-14): [Improper Signaling Versus Time-Sharing in the Two-User Gaussian Interference Channel With TIN](https://doi.org/10.1109/tit.2020.2966610) — Christoph Hellings, Wolfgang Utschick · IEEE Transactions on Information Theory
- `openalex` (2020-01-01): [Two-User SIMO Interference Channel With Treating Interference as Noise: Improper Signaling Versus Time-Sharing](https://doi.org/10.1109/tsp.2020.3027903) — Christoph Hellings, Ferhad Askerbeyli, Wolfgang Utschick · IEEE Transactions on Signal Processing
- `openalex` (2025-01-24): [On the Optimality of Gaussian Code-books for Signaling over a Two-Users Weak Gaussian Interference Channel](https://doi.org/10.48550/arxiv.2501.14941) — Amir Keyvan Khandani · arXiv
- `openalex` (2023-06-23): [Stability of the Gaussian Stationary Point in the Han–Kobayashi Region for Z-Interference Channels](https://doi.org/10.1109/tit.2023.3288082) — Jingbo Liu · IEEE Transactions on Information Theory
