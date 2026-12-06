# Primary-source comparison

The closest results located are Alberts–Duminil-Copin's restriction bridge decomposition and Gilbert's conjecture for the fixed-number-of-bridges ensemble. The small-window profile, the vertical stable index and the reciprocal Poisson–Dirichlet transform all have antecedents. We identify the local-time occupation measure and derive the single-bridge and fixed-clock transverse laws with their sharp tails. For the square lattice, we reduce endpoint convergence to two marginals and isolate the flat-piece obstruction in a test on individual bridges. The honeycomb application gives a height-resolved diameter estimate from the preprint strip estimates described below. The search found no earlier derivation of these endpoint laws for the restriction bridges. Database coverage limits any priority judgment.

| Primary text checked | Statement compared |
| --- | --- |
| [Alberts and Duminil-Copin, *Bridge decomposition of restriction measures*](https://www.ihes.fr/~duminil/publi/Restrictionbridges.pdf) | Definition 1.1 defines bridge points by single horizontal intersections. Proposition 3.9 prints the small-window derivative coefficient as $\pi/16$. The explicit slit map in our proof gives $\pi^2/16$ for its half-width convention. The discrepancy cancels in the normalized endpoint laws. Corollaries 4.7 and 5.3 and Proposition 5.4 supply regeneration, the stable height index and the rooted Poisson pieces. Formula (13) selects the first piece above a height threshold. Question 6.1 asks for further information about the irreducible measure. We determine its pushforward by the endpoint. |
| [Lawler, Schramm and Werner, *Conformal restriction: the chordal case*](https://arxiv.org/pdf/math/0209343) and [*On the scaling limit of planar self-avoiding walk*](https://arxiv.org/pdf/math/0204277) | Section 6 of the first paper gives restriction for $\mathrm{SLE}_{8/3}$. The second proposes its relation with the regular-lattice walk and derives predictions using the proposed scaling limit. |
| [Dyhr, Gilbert, Kennedy, Lawler and Passon, *The self-avoiding walk spanning a strip*](https://arxiv.org/pdf/1008.4321) | Section 2, equation (3) and Proposition 2.1 give the square-lattice bridge convention, unique factorization and Kesten probability. Their strip endpoint profile with exponent $5/4$ is a scaling prediction supported by simulations. |
| [Gilbert, *The fixed irreducible bridge ensemble for self-avoiding walks*](https://arxiv.org/pdf/1410.4796) | Conjecture 2.1 proposes the inverse power of the endpoint height as a bias after a fixed number of bridges. Equation (3.3) gives the normalized strip profile up to its constant. The weighted fixed-local-time continuum endpoint identity here proves its continuum endpoint counterpart and separates it from the unweighted endpoint and the single jump. |
| [James, Lijoi and Prünster, *Distributions of linear functionals of two parameter Poisson–Dirichlet random measures*](https://arxiv.org/pdf/math/0609488) | Sections 1 and 4 describe power bias of stable jump partitions and the ordinary mean. Equation (15) gives the generalized Stieltjes transform of a two-parameter mean. Its specialization to equal parameters has the reciprocal form used here. The geometric input identifies the mean law, and the inversion in the manuscript obtains the underlying transverse jump law. |
| [Duminil-Copin and Smirnov, *The connective constant of the honeycomb lattice equals* $\sqrt{2+\sqrt2}$](https://arxiv.org/pdf/1007.0575) and [Krachun and Panagiotis, *Quantitative sub-ballisticity of self-avoiding walk on the hexagonal lattice*](https://arxiv.org/pdf/2310.17299) | The former proves the exact fugacity using the parafermionic observable. The latter obtains polynomial decay of critical bridge mass and a quantitative sub-ballistic bound. Our lattice theorem uses the ordinary square-lattice renewal law and does not require a numerical value of its fugacity. |
| [Beaton, Bousquet-Mélou, de Gier, Duminil-Copin and Guttmann, *The critical fugacity for surface adsorption of self-avoiding walks on the honeycomb lattice*](https://arxiv.org/pdf/1109.0358) | Theorem 10 proves that the critical partition function for bridges of height $T$ tends to zero. It sums over horizontal endpoints. The transverse law studied here retains the signed endpoint. |
| [Gwynne and Miller, *Convergence of the self-avoiding walk on random quadrangulations*](https://arxiv.org/pdf/1608.00956) | Their scaling theorem is for random quadrangulations with a limiting quantum geometry. The lattice criterion here concerns deterministic Euclidean coordinates. |

Theorem 1.2 of the September 2026 *Cylinder amplitudes and logarithmic bridge-length windows* preprint states both bounds used in (9) for strict port bridges. Proposition 11.2 obtains $\Pr(D>r)\le Cr^{-3/4}$ by constraining all pieces of a bridge. In (8) we insert one uniquely recoverable large-diameter piece between two bounded pads to retain the height cutoff and gain $e^{-cr/h}$. We checked the definitions on page 1, the estimate on page 2 and Proposition 11.2 on page 88 of the primary PDF. The preprint's finite strip estimates are external inputs to (9) only. [Primary PDF](https://github.com/openai/math/blob/main/preprints/Cylinder-amplitudes-and-logarithmic-bridge-length-windows-on-the-honeycomb-lattice-September-26-2026/main.pdf)

Three other September 2026 honeycomb manuscripts were checked in their public PDFs. The strip paper states two-sided constant-factor bounds of order $N^{-1/4}$ on crossing mass (Theorem 1.1). The renewal paper studies spatial exponents, length changes of measure and joint increment estimates. The prescribed-chord paper studies length laws and endpoint conditioning. None of these statements is used as a hypothesis or proof step here. A bounded-factor mass exponent alone gives neither regular variation with a limiting ratio nor the transverse profile in the square-lattice criterion. [Critical strip-crossing mass](https://github.com/openai/math/blob/main/preprints/Critical-strip-crossing-mass-on-the-honeycomb-lattice-September-26-2026/main.pdf), [Renewal and changes of law](https://github.com/openai/math/blob/main/preprints/Renewal-and-changes-of-law-for-critical-honeycomb-walks-September-26-2026/main.pdf), [Critical honeycomb chords with prescribed boundary endpoints](https://github.com/openai/math/blob/main/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf).

The first uncached broad scan encountered an OpenAlex rate limit and intermittent Zenodo errors. The narrower uncached search was rerun with authenticated OpenAlex access. Its complete output follows verbatim. Additional checks included the forward citations indexed by OpenAlex for the Alberts–Duminil-Copin article and direct inspection of the primary texts above.

## Prior-art check

- Checked at (UTC): `2026-12-06T13:08:04Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['bridge decomposition of restriction measures', 'self-avoiding walk spanning a strip', 'irreducible restriction bridge endpoint law'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 3 | 0 |  |
| `github_issues` | `ok` | 3 | 0 |  |
| `github_repositories` | `ok` | 3 | 0 |  |
| `github_code` | `ok` | 3 | 7 |  |
| `palomar` | `ok` | 3 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 3 | 2 |  |
| `openalex` | `ok` | 3 | 8 |  |
| `hexagon` | `ok` | 3 | 0 |  |
| `zenodo` | `ok` | 3 | 7 |  |
| `isitsolved` | `ok` | 3 | 0 |  |
| `live_miners` | `ok` | 6 | 0 |  |

### Matched external items

- `github_code`: [HeinrichHartmann/arxiv_meta: 2010/2010-07-06.json](https://github.com/HeinrichHartmann/arxiv_meta/blob/1d3cff6680c912137a7f243d363079dd33fb5cb4/2010/2010-07-06.json) — total_matches=2
- `github_code`: [ChoCho66/My-Slides: note/SLE-Introduction/references.bib](https://github.com/ChoCho66/My-Slides/blob/88100e0bd6249eea252ef373c9f1554b7f9d32b5/note/SLE-Introduction/references.bib) — total_matches=2
- `github_code`: [openai/math: preprints/Mass-and-covering-exponents-for-fixed-length-honeycomb-walks-September-26-2026/build/references.tex](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Mass-and-covering-exponents-for-fixed-length-honeycomb-walks-September-26-2026/build/references.tex) — total_matches=29
- `github_code`: [openai/math: preprints/Disk-transfer-representations-and-confined-bridge-mass-September-26-2026/build/references.tex](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Disk-transfer-representations-and-confined-bridge-mass-September-26-2026/build/references.tex) — total_matches=29
- `github_code`: [openai/math: preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/build/references.tex](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/build/references.tex) — total_matches=29
- `github_code`: [openai/math: preprints/Renewal-and-changes-of-law-for-critical-honeycomb-walks-September-26-2026/build/references.tex](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Renewal-and-changes-of-law-for-critical-honeycomb-walks-September-26-2026/build/references.tex) — total_matches=29
- `github_code`: [Ryanna-github/stateacher: Data/UC-DS/UC-DS-Gregory-F.-Lawler.md](https://github.com/Ryanna-github/stateacher/blob/7e5db3260c29669a61c90dc5b7610c265ea0fcd9/Data/UC-DS/UC-DS-Gregory-F.-Lawler.md) — total_matches=29
- `arxiv` (2009-09-01): [Bridge Decomposition of Restriction Measures](http://arxiv.org/abs/0909.0203v2) — Tom Alberts, Hugo Duminil-Copin
- `arxiv` (2014-10-17): [The fixed irreducible bridge ensemble for self-avoiding walks](http://arxiv.org/abs/1410.4796v1) — Michael James Gilbert
- `openalex` (2010-06-05): [Bridge Decomposition of Restriction Measures](https://doi.org/10.1007/s10955-010-9999-3) — Tom Alberts, Hugo Duminil‐Copin · Journal of Statistical Physics
- `openalex` (2013-01-01): [Lattice Effects in the Scaling Limit of the Two-Dimensional Self-Avoiding Walk](https://doi.org/10.1090/conm/601/11958) — Tom Kennedy, Gregory F. Lawler · Contemporary mathematics - American Mathematical Society
- `openalex` (2013-10-13): [Self-Avoiding Walk is Sub-Ballistic](https://doi.org/10.1007/s00220-013-1811-1) — Hugo Duminil‐Copin, Alan Hammond · Communications in Mathematical Physics
- `openalex` (2011-07-01): [The Self-avoiding Walk Spanning a Strip](https://doi.org/10.1007/s10955-011-0258-z) — Ben Dyhr, Michael James Gilbert, Tom Kennedy · Journal of Statistical Physics
- `openalex` (2015-01-15): [The Fixed Irreducible Bridge Ensemble for Self-Avoiding Walks](https://doi.org/10.1007/s10955-014-1137-1) — Michael James Gilbert · Journal of Statistical Physics
- `openalex` (2013-04-27): [Self-avoiding walks in a rectangle](https://doi.org/10.1007/s10665-013-9622-0) — Anthony John Guttmann, Tom Kennedy · Journal of Engineering Mathematics
- `openalex` (2015-12-07): [Three-dimensional terminally attached self-avoiding walks and bridges](https://doi.org/10.1088/1751-8113/49/1/015004) — Nathan Clisby, Andrew R. Conway, Anthony John Guttmann · Journal of Physics A Mathematical and Theoretical
- `openalex` (2013-10-11): [A series test of the scaling limit of self-avoiding walks](https://doi.org/10.1088/1751-8113/46/43/435004) — Anthony John Guttmann, Jesper Lykke Jacobsen · Journal of Physics A Mathematical and Theoretical
- `zenodo` (2026-11-03): [Toward a Quantum Variance Formula on Compact Arithmetic Hyperbolic 3-Manifolds: Coadjoint Orbit Geometry and a Conditional Trace Formula](https://doi.org/10.5281/zenodo.23915490) — Mehennaoui, Sami
- `zenodo` (2026-10-20): [THE PUNCTURED TENSOR: HOLONOMY, TERNARY TORSORS, AND THE CONTEXTUAL STRUCTURE OF 2-TO-1 GAMES](https://doi.org/10.5281/zenodo.23510961) — Mehennaoui, Sami
- `zenodo` (2026-11-23): [Basis-Free Pattern Architecture: Public Papers, Formal Converters, and Computational Appendices](https://doi.org/10.5281/zenodo.24460008) — kim, minsu
- `zenodo` (2026-11-21): [IRS-DCE: A Structural Framework for Irreducible Representation Shifts and Dimensional Cascades in Transformer Dynamics](https://doi.org/10.5281/zenodo.24412351) — kim, minsu
- `zenodo` (2026-10-25): [A Topological Intermediate Representation, Lattice Vector Quantizer, and Cellular Sheaf Consensus Runtime for Edge-to-Workstation Heterogenous Computing {Aegis Cascade Topology}](https://doi.org/10.5281/zenodo.23651696) — Donevin Frownfelter
- `zenodo` (2026-05-31): [Burdick Crag Mass Substrate Solver v30: M51 Variant 6 Torsion Chain, SPARC175 Anchor Partition Regime Map, Macro-Torsion Operator Confirmed, and JWST Nebular Operator Ladder Closed Across Seven Real Targets](https://doi.org/10.5281/zenodo.20476598) — Burdick, Stephen Justin Senior
- `zenodo` (2025-06-04): [From All in All: The Universe as a Type III₁ Factor](https://doi.org/10.5281/zenodo.15596101) — O'connor, Ruairi

The broad query was also repeated without the cache. Its complete output follows.

## Prior-art check

- Checked at (UTC): `2026-12-06T13:07:55Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['self-avoiding walk SLE(8/3)', 'honeycomb self-avoiding walk bridge partition function', 'critical self-avoiding walk strip exponent'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 3 | 0 |  |
| `github_issues` | `ok` | 3 | 1 |  |
| `github_repositories` | `ok` | 3 | 0 |  |
| `github_code` | `ok` | 3 | 0 |  |
| `palomar` | `ok` | 3 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 3 | 0 |  |
| `openalex` | `ok` | 3 | 1 |  |
| `hexagon` | `ok` | 3 | 0 |  |
| `zenodo` | `ok` | 3 | 0 |  |
| `isitsolved` | `ok` | 3 | 0 |  |
| `live_miners` | `ok` | 6 | 0 |  |

### Matched external items

- `github_issues` (2026-11-27): [pjdurden/unproven-results#99 [issue/open] [math] #99: Self-avoiding walk converges to SLE(8/3)](https://github.com/pjdurden/unproven-results/issues/99) — comments=0
- `openalex` (2021-12-20): [Empirical sampling of connected graph partitions for redistricting](https://doi.org/10.1103/physreve.104.064130) — Elle Najt, Daryl DeFord, Justin Solomon · Physical review. E

The final uncached search targeted the diameter estimate and its finite-strip input.

## Prior-art check

- Checked at (UTC): `2026-12-06T13:26:10Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['irreducible honeycomb bridge diameter small height', 'cylinder amplitudes logarithmic bridge length windows'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 2 | 0 |  |
| `github_issues` | `ok` | 2 | 1 |  |
| `github_repositories` | `ok` | 2 | 0 |  |
| `github_code` | `ok` | 2 | 0 |  |
| `palomar` | `ok` | 2 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 2 | 0 |  |
| `openalex` | `ok` | 2 | 0 |  |
| `hexagon` | `ok` | 2 | 0 |  |
| `zenodo` | `ok` | 2 | 1 |  |
| `isitsolved` | `ok` | 2 | 1 |  |
| `live_miners` | `ok` | 6 | 0 |  |

### Matched external items

- `github_issues` (2026-10-09): [mahrud/openai-math-comments#237 [PR/open] 237. The three-quarter exponent for honeycomb self-avoiding walk](https://github.com/mahrud/openai-math-comments/pull/237) — comments=0
- `zenodo` (2025-11-06): [ΘTHEORY: THE COMPLETE UNCENSORED SCIENTIFIC VALIDATION](https://doi.org/10.5281/zenodo.17539180) — Gori, Rosa
- `isitsolved`: [Cylinder amplitudes and logarithmic bridge length windows on the honeycomb lattice](https://isitsolved.com/claims/375) — [outclaim IIS-C-0375] Posted 2026-09-26. OpenAI (openai/math)
