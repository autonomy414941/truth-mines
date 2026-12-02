## Prior-art check

- Checked at (UTC): `2026-12-02T18:34:38Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['Tverberg partitions with tolerance', 'tolerant Tverberg'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 2 | 0 |  |
| `github_issues` | `ok` | 2 | 0 |  |
| `github_repositories` | `ok` | 2 | 0 |  |
| `github_code` | `ok` | 2 | 5 |  |
| `palomar` | `ok` | 2 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 2 | 3 |  |
| `openalex` | `ok` | 2 | 9 |  |

### Matched external items

- `github_code`: [davidar/dblp.yaml: journals/ijcga.bib](https://github.com/davidar/dblp.yaml/blob/7f7366315ddf6b4ff6260196937a53d172d09e6d/journals/ijcga.bib) — total_matches=9
- `github_code`: [jd-coderepos/sota: dataset/train/1306.3452/1306.3452.tex](https://github.com/jd-coderepos/sota/blob/c50d9173b900c6a8130932d87064d92f38cd0aa5/dataset/train/1306.3452/1306.3452.tex) — total_matches=9
- `github_code`: [thoppe/RNN_science_titles: samples/cs.CG_real.txt](https://github.com/thoppe/RNN_science_titles/blob/5b9e6cbfab453f51bc947d98ccb367484183dd52/samples/cs.CG_real.txt) — total_matches=9
- `github_code`: [tmylla/CCF-Rec-Paper-DB: paper_db/7/DCG.json](https://github.com/tmylla/CCF-Rec-Paper-DB/blob/23ba278b5c99d64926141957a80fb602b6c6d9ca/paper_db/7/DCG.json) — total_matches=9
- `github_code`: [davidar/dblp.yaml: journals/ijcga.yaml](https://github.com/davidar/dblp.yaml/blob/7f7366315ddf6b4ff6260196937a53d172d09e6d/journals/ijcga.yaml) — total_matches=9
- `arxiv` (2020-02-22): [New Lower Bounds for Tverberg Partitions with Tolerance in the Plane](http://arxiv.org/abs/2002.09660v1) — Sergey Bereg, Mohammadreza Haghpanah
- `arxiv` (2016-06-05): [A note on the tolerated Tverberg theorem](http://arxiv.org/abs/1606.01559v2) — Natalia García-Colín, Miguel Raggi, Edgardo Roldán-Pensado
- `arxiv` (2013-06-14): [Algorithms for Tolerant Tverberg Partitions](http://arxiv.org/abs/1306.3452v3) — Wolfgang Mulzer, Yannik Stein
- `openalex` (2020-02-20): [New lower bounds for Tverberg partitions with tolerance in the plane](https://doi.org/10.1016/j.dam.2020.02.007) — Sergey Bereg, Mohammadreza Haghpanah · Discrete Applied Mathematics
- `openalex` (2017-12-19): [Robust Tverberg and Colourful Carathéodory Results via Random Choice](https://doi.org/10.1017/s0963548317000591) — Pablo Soberón · Combinatorics Probability Computing
- `openalex` (2026-09-21): [Discrepancy theory, Tverberg's theorem, and regression depth](https://doi.org/10.48550/arxiv.2609.24775) — Aleksey Lopez, Pablo Soberón · arXiv
- `openalex` (2020-12-04): [Constructing Order Type Graphs Using an Axiomatic Approach](https://doi.org/10.1007/978-3-030-64843-5_54) — Sergey Bereg, Mohammadreza Haghpanah · Lecture notes in computer science
- `openalex` (2020-01-01): [Stochastic Tverberg Theorems With Applications in Multiclass Logistic Regression, Separability, and Centerpoints of Data](https://doi.org/10.1137/19m1277102) — Jesús A. De Loera, Thomas Hogan · SIAM Journal on Mathematics of Data Science
- `openalex` (2017-02-23): [A Note on the Tolerant Tverberg Theorem](https://doi.org/10.1007/s00454-017-9875-x) — Natalia García‐Colín, Miguel Raggi, Edgardo Roldán-Pensado · Discrete & Computational Geometry
- `openalex` (2014-12-01): [ALGORITHMS FOR TOLERANT TVERBERG PARTITIONS](https://doi.org/10.1142/s0218195914600073) — Wolfgang Johann Heinrich Mulzer, Yannik Stein · International Journal of Computational Geometry & Applications
- `openalex` (2020-01-24): [Algorithms for Radon Partitions with Tolerance](https://doi.org/10.1007/978-3-030-39219-2_38) — Sergey Bereg, Mohammadreza Haghpanah · Lecture notes in computer science
- `openalex` (2021-10-07): [Algorithms for Radon partitions with tolerance](https://doi.org/10.1016/j.dam.2021.09.014) — Sergey Bereg, Mohammadreza Haghpanah · Discrete Applied Mathematics

## Manual literature notes

- **Soberón & Strausz (2012):** Pablo Soberón and Ricardo Strausz, *A generalisation of Tverberg's theorem*, *Discrete & Computational Geometry* 47(3) (2012), 455–460 (`DOI: 10.1007/s00454-011-9379-z`), proved the general tolerant Tverberg upper bound $N(d, k, t) \le (k - 1)(t + 1)(d + 1) + 1$. For small planar parameters this yields $N(2, 2, 2) \le 10$ and $N(2, 3, 1) \le 13$.
- **Mulzer & Stein (2014):** Wolfgang Mulzer and Yannik Stein, *Algorithms for tolerant Tverberg partitions*, *International Journal of Computational Geometry & Applications* 24(4) (2014), 261–273 (`arXiv:1306.3452`), determined the exact one-dimensional value $N(1, k, t) = k(t + 2) - 1$ for all $k \ge 2$ and $t \ge 1$.
- **Soberón (2015) and García-Colín, Raggi & Roldán-Pensado (2017):** Pablo Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*, *Combinatorica* 35(2) (2015), 235–252 (`arXiv:1204.1202`), and Natalia García-Colín, Miguel Raggi, and Edgardo Roldán-Pensado, *A note on the tolerant Tverberg theorem*, *Discrete & Computational Geometry* 58(3) (2017), 746–754 (`arXiv:1606.01559`): Soberón's lower bound $N(d, k, t) \ge k(t + \lfloor d/2 \rfloor + 1)$ (cited for standard point deletion in Mulzer–Stein 2014, García-Colín et al. 2017, and Bereg–Haghpanah 2020) and García-Colín et al.'s asymptotic upper bound $N(d, k, t) = kt + o(t)$ for fixed $d, k$ (later sharpened to $kt + \widetilde{O}(\sqrt{t})$ by Soberón, *Combinatorics, Probability and Computing* 27(3) (2018), 427–440, Theorem 1.4).
- **Asada, Chen, Frick, Huang, Polevy, Stoner, Tsang & Wellner (2018):** Megumi Asada, Ryan Chen, Florian Frick, Frederick Huang, Maxwell Polevy, David Stoner, Ling Hei Tsang, and Zoe Wellner, *On Reay's relaxed Tverberg conjecture and generalizations of Conway's thrackle conjecture*, *Electronic Journal of Combinatorics* 25(3) (2018), #P3.16, Theorem 2 (citing de Longueville's earlier dimension induction for ordinary Tverberg partitions immediately prior), used the hyperplane-lifting construction (placing a lower-dimensional witness on a hyperplane $H$ and adding $k - 1$ points strictly on one side of $H$) in the Reay partition setting. The same lifting argument gives $N(d + 1, k, t) \ge N(d, k, t) + k - 1$; applied to Mulzer–Stein's exact 1D value $N(1, k, t) = k(t + 2) - 1$, it yields $N(d, k, t) \ge k(t + d + 1) - d$ for all $d \ge 1, k \ge 2, t \ge 1$.
- **Bereg & Haghpanah (2020):** Sergey Bereg and Mohammadreza Haghpanah, *New lower bounds for Tverberg partitions with tolerance in the plane*, *Discrete Applied Mathematics* (2020), `arXiv:2002.09660` (`DOI: 10.1016/j.dam.2020.02.007`), proved the exact value $N(2, 2, 2) = 10$ (matching Soberón–Strausz's upper bound) and the planar lower bound $N(2, k, t) \ge k(t + 2) + \min(t, \lfloor k/2 \rfloor)$, which gives $N(2, 3, 1) \ge 10$, $N(2, 4, 1) \ge 13$, and $N(2, 3, 2) \ge 13$.
- **Bereg & Haghpanah (2022):** Sergey Bereg and Mohammadreza Haghpanah, *Algorithms for Radon partitions with tolerance*, *Discrete Applied Mathematics* (2022), `DOI: 10.1016/j.dam.2021.09.014` (extended from CALDAM 2020), gave algorithms and computational results for tolerant Radon ($k = 2$) partitions.
- **Lopez & Soberón (2026):** Aleksey Lopez and Pablo Soberón, *Discrepancy theory, Tverberg's theorem, and regression depth*, `arXiv:2609.24775v1` (September 2026), Theorem 10, proves $N(d, k, t) \ge kt + c_{d, k} t^{1/2 - 1/(2d)}$ for all $d, k \ge 2$ and all positive integers $t$, with an unexplicit constant $c_{d, k} > 0$ (which surpasses our explicit linear-in-$t$ lower bound for fixed $d, k$ once $t$ is sufficiently large).
- **Scope of our result:** Our universal lower bound $N(d, k, t) \ge k(t + d + 1) - (d - 2)$ for all $d \ge 2, k \ge 3, t \ge 1$ — with planar base $N(2, k, t) \ge k(t + 3)$ lifted inductively by $k - 1$ per dimension — strictly improves Soberón (2015), Bereg–Haghpanah (2020) in $\mathbb{R}^2$, and Mulzer–Stein + Asada-style hyperplane lifting (by a uniform $+2$ everywhere) for every $d \ge 2, k \ge 3, t \ge 1$. In particular it establishes $N(2, 3, 1) \ge 12$ (narrowing the gap against Soberón–Strausz's $13$ to $\{12, 13\}$), $N(3, 3, 1) \ge 14$, $N(2, 4, 1) \ge 16$, and $N(2, 3, 2) \ge 15$, directly advancing `frontier-map/curated.csv` entry `tolerant-radon-tverberg-small`. No prior publication, preprint, repository, or formalization in the surveyed venues establishes this universal lower bound or $N(2, 3, 1) \ge 12$ / $N(3, 3, 1) \ge 14$.
