# Primary-source comparison

The model starts with the ordinary rank-one Gaussian spiked covariance experiment. The restriction is invariance under independent coordinate-sign changes in each group of $b$ rows. In the equivalent randomized experiment the batches share the support exactly and redraw all the active coordinate signs. The question is how much information about that common support survives as $b$ varies.

- **Sparse testing and support mixtures.** Berthet and Rigollet bound sparse-eigenvalue tests and use an overlap of random supports in the proof of Theorem 5.1. Cai, Ma and Wu's Proposition 2 and Lemma 1 treat a quadratic exponential moment of a Rademacher walk stopped at the random intersection size. In the present second moment, the walk is independent across batches conditional on **one** intersection size. The placement of the batch power matters for the joint law. [Berthet and Rigollet](https://q-berthet.github.io/papers/BerRig12.pdf) · [Cai, Ma and Wu](https://faculty.wharton.upenn.edu/wp-content/uploads/2014/06/Optimal_Estimation_and_Rank_Detection_for_Sparse_Spiked_Covariance_Matrices.pdf)
- **Conditioning and the spectral edge.** Perry, Wein, Bandeira and Moitra derive the Wishart cross moment in Proposition 5.11 and develop conditioned second moments in Sections 5.5–5.6. Baik and Silverstein's Section 1.2 gives the largest sample eigenvalue at and above the population threshold for all fixed positive aspect ratios. We condition the latent batch radii, use their spherical directions in the lower bound, and apply the published eigenvalue limit on each candidate support in the upper bound. Neither the eigenvalue formula nor conditioning a second moment is a new ingredient. [Perry et al.](https://arxiv.org/pdf/1807.00891) · [Baik and Silverstein](https://jack.math.ncsu.edu/spike.pdf)
- **Diagonal recovery.** Amini and Wainwright's Proposition 1 analyzes the top sample variances for exact support recovery. Our diagonal upper bounds use the same coordinates. Counting exceedances suffices for detection even when there are too many null exceedances for reliable support identification. The lower bounds here range over every measurable function of all the batch sign orbits. [Amini and Wainwright](https://arxiv.org/pdf/0803.4026)
- **Variance contamination.** Arias-Castro and Huang study detection in a univariate Gaussian mixture where rare components change the variance. Large sample variances supply the diagonal test here, while the converse must also account for all the cross-coordinate information retained by each batch orbit. [Arias-Castro and Huang](https://arxiv.org/pdf/1807.10785)
- **Covariance thresholding and distributed eigenspaces.** Deshpande and Montanari use covariance thresholding and a fresh sample for coordinate refinement. Their full-data procedure pools signed covariances. Our refinement estimates a direction in *sample space* in each fresh batch and scores the omitted coordinate by a two-sided exceedance. Fan, Wang, Wang and Zhu average local projectors in *feature space*. Such projectors remove basis sign ambiguity, while a coordinate mask acts on them by conjugation and can change the average. [Deshpande and Montanari](https://arxiv.org/pdf/1311.5179) · [Fan et al.](https://arxiv.org/pdf/1702.06488)
- **Joint support with different loadings.** Liu, Fan, Fang, Zhang and Ma explicitly model a common support across data sets while allowing different loading values. Their group penalty (4) couples the support choices, and simulation Scenario 2 uses differing loadings on the common support. Thus shared support with varying directions already appears in integrative sparse PCA. Our question concerns information-theoretic sample thresholds for independent sign orbits of a flat Gaussian spike. [Liu et al., model and simulations](https://pmc.ncbi.nlm.nih.gov/articles/PMC5912177/)
- **Several data sets with a common sparse structure.** Banerjee and Honorio's meta sparse PCA estimates a sparse principal subspace by pooling tasks. Their Assumption 3.1 in the preprint identifies the target subspace by an eigengap, and (5)–(6) give the pooled estimator. In our sign-randomized model the pooled population covariance is $I+(\beta/k)\operatorname{diag}(\mathbf1_S)$. Its top eigenvalue has multiplicity $k$, and the gap below this whole subspace is only $\beta/k$. Local rank-one outliers can still be combined because their supports coincide. This gives a different sample tradeoff from pooling to estimate a common principal direction. [Banerjee and Honorio](https://arxiv.org/pdf/2208.08938)
- **Partial-support information bounds.** Scarlett and Cevher study partial recovery for several probabilistic observation models. Counting the support sets consistent with a given number of misses is an elementary information-theoretic argument. Its application here measures how much a fully informed encoder can add to batch sign orbits whose support information is already bounded by the Wishart converse. [Scarlett and Cevher](https://arxiv.org/pdf/1501.07440)
- **Memory and communication.** Dagan and Shamir bound sample/bit tradeoffs for finding correlations with limited memory or distributed communication. Here the online observer can remember every masked row, and the side-information corollary allows an encoder with access to the complete signed matrix. [Dagan and Shamir](https://proceedings.mlr.press/v75/dagan18a/dagan18a.pdf)
- **Computational models.** Berthet and Rigollet and subsequently Brennan and Bresler give planted-clique-based evidence for sparse PCA hardness. Ding, Kunisky, Wein and Bandeira analyze subexponential algorithms and low-degree evidence in the Wishart and Wigner models. Iakovidis and Pensia study algorithmic sparse eigenvalue search and certification. Each comparison uses a different constraint from invariance of the observed samples. An exhaustive and possibly superpolynomial scan is allowed here. [Berthet and Rigollet](https://q-berthet.github.io/papers/BerRig13.pdf) · [Brennan and Bresler](https://arxiv.org/pdf/1902.07380) · [Ding et al.](https://arxiv.org/pdf/1907.11635) · [Iakovidis and Pensia](https://arxiv.org/pdf/2609.09701)

The result established here combines matching detection and support-recovery sample orders on both fixed-ratio sides of the batch threshold, including exact support recovery above the respective sample orders, a converse at the threshold and in a one-sided window, the first-order signed message budget for partial support recovery, and a comparison of deterministic and predictably reset experiments. We did not locate these statements in the primary texts checked. An unconditional lower bound for unrestricted polynomial-time sparse PCA remains open.

## Uncached search records

Both records below are the unedited output of the repository prior-art checker with the cache disabled. The first covers sparse detection and coordinate signs. The second targets the closest shared-support and spiked-model comparisons.

~~~~text
## Prior-art check

- Checked at (UTC): `2026-12-06T14:21:07Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['sparse principal component detection', 'sparse PCA batchwise sign invariance', 'spiked covariance shared support independent loadings'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 3 | 0 |  |
| `github_issues` | `ok` | 3 | 0 |  |
| `github_repositories` | `ok` | 3 | 0 |  |
| `github_code` | `ok` | 3 | 5 |  |
| `palomar` | `ok` | 3 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 3 | 2 |  |
| `openalex` | `ok` | 3 | 5 |  |
| `hexagon` | `ok` | 3 | 0 |  |
| `zenodo` | `ok` | 3 | 5 |  |
| `isitsolved` | `ok` | 3 | 0 |  |
| `live_miners` | `ok` | 6 | 0 |  |

### Matched external items

- `github_code`: [yuchenlin/rebiber: rebiber/data/colt2013.bib.json](https://github.com/yuchenlin/rebiber/blob/b917e36ec94084a84025eb06781b5aac96d1cedd/rebiber/data/colt2013.bib.json) — total_matches=142
- `github_code`: [mreid/papersite: db/v30/Berthet13.bib](https://github.com/mreid/papersite/blob/1d21beabdd8f69de005f6f0cd43e84b5bb54c5c4/db/v30/Berthet13.bib) — total_matches=142
- `github_code`: [papercopilot/paperlists: colt/colt2013.json](https://github.com/papercopilot/paperlists/blob/96bef36bbba48603d09b64718e014ee2ec48112b/colt/colt2013.json) — total_matches=142
- `github_code`: [davidar/dblp.yaml: conf/colt.bib](https://github.com/davidar/dblp.yaml/blob/7f7366315ddf6b4ff6260196937a53d172d09e6d/conf/colt.bib) — total_matches=142
- `github_code`: [mlresearch/v30: _posts/2013-06-13-Berthet13.md](https://github.com/mlresearch/v30/blob/31e862c4086951e647f011b3e520ff28e5705e9d/_posts/2013-06-13-Berthet13.md) — total_matches=142
- `arxiv` (2015-12-30): [Sharp Computational-Statistical Phase Transitions via Oracle Computational Model](http://arxiv.org/abs/1512.08861v1) — Zhaoran Wang, Quanquan Gu, Han Liu
- `arxiv` (2013-04-03): [Computational Lower Bounds for Sparse PCA](http://arxiv.org/abs/1304.0828v2) — Quentin Berthet, Philippe Rigollet
- `openalex` (2013-06-13): [Complexity Theoretic Lower Bounds for Sparse Principal Component Detection](http://proceedings.mlr.press/v30/Berthet13.pdf) — Quentin Berthet, Philippe Rigollet · Conference on Learning Theory
- `openalex` (2013-04-03): [Computational Lower Bounds for Sparse PCA](https://doi.org/10.48550/arxiv.1304.0828) — Quentin Berthet, Philippe Rigollet · arXiv
- `openalex` (2015-12-30): [Sharp Computational-Statistical Phase Transitions via Oracle Computational Model](https://doi.org/10.48550/arxiv.1512.08861) — Zhaoran Wang, Quanquan Gu, Han Liu · arXiv
- `openalex` (2017-06-22): [Revised Note on Learning Algorithms for Quadratic Assignment with Graph Neural Networks](https://doi.org/10.48550/arxiv.1706.07450) — Alex Nowak-Vila, Soledad Villar, Afonso S. Bandeira · arXiv
- `openalex` (2015-06-26): [Computational Lower Bounds for Community Detection on Random Graphs](https://doi.org/10.48550/arxiv.1406.6625) — Bruce Hajek, Yihong Wu, Jiaming Xu · Conference on Learning Theory
- `zenodo` (2026-11-27): [Sparse QPD Estimates Amino Acid Pair Energies on a Trapped-Ion Quantum Processor](https://doi.org/10.5281/zenodo.24578379) — inquantio
- `zenodo` (2026-10-07): [Data-Driven and Intelligent Monitoring for Real-Time Quality Prediction and Control in Advanced Manufacturing Processes: use cases](https://doi.org/10.5281/zenodo.23110558) — Lauwers, Bert, Tjahjowidodo, Tegoeh
- `zenodo` (2026-09-22): [Hardware-Rooted Protected Execution-Finality Using Scoped Non-Bearer Capabilities and Fail-Closed Finality Sinks](https://doi.org/10.5281/zenodo.22888529) — Das, Sangam
- `zenodo` (2026-03-31): [PHYTOCHEMICAL CONTROL OF ELECTRONIC STRUCTURE IN GREEN SYNTHESIZED SEMICONDUCTOR NANOMATERIALS MECHANISTIC, COMPUTATIONAL, AND AI-GUIDED PATHWAYS TOWARD SUSTAINABLE OPTOELECTRONIC AND BIOMEDICAL APPLICATIONS](https://doi.org/10.5281/zenodo.21900442) — Sohail, Aamir
- `zenodo` (2026-05-01): [Data and Code to reproduce results in paper "Explaining Regime Dynamics: A Tree-based Interpretation Framework for R2-RD Models"](https://doi.org/10.5281/zenodo.17990140) — Liu, Yiting
~~~~

~~~~text
## Prior-art check

- Checked at (UTC): `2026-12-06T14:27:34Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['Meta Sparse Principal Component Analysis', 'sparse PCA batches independent sign masks common support spectral scan', 'Optimality and Sub-optimality of PCA I: Spiked Random Matrix Models'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 3 | 0 |  |
| `github_issues` | `ok` | 3 | 1 |  |
| `github_repositories` | `ok` | 3 | 0 |  |
| `github_code` | `ok` | 3 | 10 |  |
| `palomar` | `ok` | 3 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 3 | 2 |  |
| `openalex` | `ok` | 3 | 6 |  |
| `hexagon` | `ok` | 3 | 0 |  |
| `zenodo` | `ok` | 3 | 5 |  |
| `isitsolved` | `ok` | 3 | 0 |  |
| `live_miners` | `ok` | 6 | 0 |  |

### Matched external items

- `github_issues` (2024-10-23): [quarto-dev/quarto-cli#11167 [issue/open] Quarto render with --execute-params only updates executable code but not shortcode](https://github.com/quarto-dev/quarto-cli/issues/11167) — comments=19
- `github_code`: [mavenlin/ai_research_trends: _posts/2022-08-18-2022.08.18.markdown](https://github.com/mavenlin/ai_research_trends/blob/d91205f6e6ad26799480ab7f9cdedb2b75433449/_posts/2022-08-18-2022.08.18.markdown) — total_matches=6
- `github_code`: [mlresearch/v300: _posts/2026-08-30-banerjee26a.md](https://github.com/mlresearch/v300/blob/40c2a02788f9ed4dc71fb8b827580d163586a5e1/_posts/2026-08-30-banerjee26a.md) — total_matches=6
- `github_code`: [Lyken17/arXiv-stats: info/22-Aug/22/paper_info.json](https://github.com/Lyken17/arXiv-stats/blob/f35de41d98372319ca3a9e011c26184fa4f592ce/info/22-Aug/22/paper_info.json) — total_matches=6
- `github_code`: [morningD/lang.csconf: data/raw/affiliations/AISTATS_2026.json](https://github.com/morningD/lang.csconf/blob/4da40897fffde42ecb697ce50f8f19344799cdc5/data/raw/affiliations/AISTATS_2026.json) — total_matches=6
- `github_code`: [chang-xinhai/AI-Conference-Paper-Lists: data/raw/openreview_profiles/aistats/aistats2026.json](https://github.com/chang-xinhai/AI-Conference-Paper-Lists/blob/02b3239aacb526b4abedd12dda8a98a121b02ba6/data/raw/openreview_profiles/aistats/aistats2026.json) — total_matches=6
- `github_code`: [stringologytimes/StringologyTimes: docs/output/weekly_arxiv/2018070.md](https://github.com/stringologytimes/StringologyTimes/blob/30a1522e7d7d94a3588c23033d98413f9187efc7/docs/output/weekly_arxiv/2018070.md) — total_matches=18
- `github_code`: [lihebi/biber-dist: stat.ML/stat.ML-2018-07.bib](https://github.com/lihebi/biber-dist/blob/ea61cdb00a0c0c0858561ab54bdbd7bc8fa846e4/stat.ML/stat.ML-2018-07.bib) — total_matches=18
- `github_code`: [Ericjiang2/afdm-sp: ideas/cards/I-20261122-l09.md](https://github.com/Ericjiang2/afdm-sp/blob/8b1f67db314482c806be432ea995c49ed76463e1/ideas/cards/I-20261122-l09.md) — total_matches=18
- `github_code`: [knoel99/master-mva: courses/s2-random-matrices-ml/index.qmd](https://github.com/knoel99/master-mva/blob/9a6b234395358f342f1b8da4d64660fcd06b841d/courses/s2-random-matrices-ml/index.qmd) — total_matches=18
- `github_code`: [AMGrobelnik/ai-invention-b4cf09-the-join-bottleneck-ratio-a-phase-transi: research_iter2_jbr_theory/demo/research_demo.md](https://github.com/AMGrobelnik/ai-invention-b4cf09-the-join-bottleneck-ratio-a-phase-transi/blob/a8341fa31dad049c533e24c5dc6848e26c85d0b6/research_iter2_jbr_theory/demo/research_demo.md) — total_matches=18
- `arxiv` (2022-08-18): [Meta Sparse Principal Component Analysis](http://arxiv.org/abs/2208.08938v2) — Imon Banerjee, Jean Honorio
- `arxiv` (2018-07-02): [Optimality and Sub-optimality of PCA I: Spiked Random Matrix Models](http://arxiv.org/abs/1807.00891v2) — Amelia Perry, Alexander S. Wein, Afonso S. Bandeira
- `openalex` (2026-08-30): [Meta Sparse Principal Component Analysis](https://doi.org/10.48550/arxiv.2208.08938) — Banerjee, Imon, Jean Honorio · International Conference on Artificial Intelligence and Statistics
- `openalex` (2018-08-17): [Optimality and sub-optimality of PCA I: Spiked random matrix models](https://doi.org/10.1214/17-aos1625) — Amelia Perry, Alexander S. Wein, Afonso S. Bandeira · The Annals of Statistics
- `openalex` (2017-07-01): [Optimality and sub-optimality of PCA I: Spiked random matrix models](https://hdl.handle.net/1721.1/125398) — Amelia Perry, Alexander S. Wein, Afonso S. Bandeira · DSpace@MIT (Massachusetts Institute of Technology)
- `openalex` (2020-04-01): [Fundamental limits of detection in the spiked Wigner model](https://doi.org/10.1214/19-aos1826) — Ahmed El Alaoui, Florent Krząkała, Michael I. Jordan · The Annals of Statistics
- `openalex` (2019-08-02): [Phase transition in the spiked random tensor with Rademacher prior](https://doi.org/10.1214/18-aos1763) — Wei‐Kuo Chen · The Annals of Statistics
- `openalex` (2025-04-03): [When can we see micromotion? Experimental and theoretical analysis of the ChiSCAT scheme](https://doi.org/10.1364/ao.547639) — Andrii Trelin, Jette Abel, Christian Rimmbach · Applied Optics
- `zenodo` (2026-09-22): [Hardware-Rooted Protected Execution-Finality Using Scoped Non-Bearer Capabilities and Fail-Closed Finality Sinks](https://doi.org/10.5281/zenodo.22888529) — Das, Sangam
- `zenodo` (2026-09-18): [# The Format That Does Not Execute ## Why the Compressed Memory Manifold Is Metered as a Utility Rather Than Licensed as Software — THE NVIDIA/GOOGLE PARTNERSHIP the chips and the unauthorized google repository that open sourced a utility bill downstream](https://doi.org/10.5281/zenodo.22836098) — Green Recursive Utility Service LLC
- `zenodo` (2026-08-28): [Origin of the Punjabis: A Detailed Genetic Perspective](https://doi.org/10.5281/zenodo.22136825) — Hussain, Zahid
- `zenodo` (2026-03-31): [PHYTOCHEMICAL CONTROL OF ELECTRONIC STRUCTURE IN GREEN SYNTHESIZED SEMICONDUCTOR NANOMATERIALS MECHANISTIC, COMPUTATIONAL, AND AI-GUIDED PATHWAYS TOWARD SUSTAINABLE OPTOELECTRONIC AND BIOMEDICAL APPLICATIONS](https://doi.org/10.5281/zenodo.21900442) — Sohail, Aamir
- `zenodo` (2026-11-23): [Lenticulum.jl: learning relations on factor graphs](https://doi.org/10.5281/zenodo.24484223) — MathStruct
~~~~
