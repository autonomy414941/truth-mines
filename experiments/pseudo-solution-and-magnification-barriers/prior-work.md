## Prior-art check

- Checked at (UTC): `2026-12-10T22:31:39Z`
- Overall status: `none_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['pseudo-solutions polynomial systems AC0 Frege'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 1 | 0 |  |
| `github_issues` | `ok` | 1 | 0 |  |
| `github_repositories` | `ok` | 1 | 0 |  |
| `github_code` | `ok` | 1 | 0 |  |
| `palomar` | `ok` | 1 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 1 | 0 |  |
| `openalex` | `ok` | 1 | 0 |  |
| `hexagon` | `ok` | 1 | 0 |  |
| `zenodo` | `ok` | 1 | 0 |  |
| `isitsolved` | `ok` | 1 | 0 |  |
| `live_miners` | `ok` | 21 | 0 |  |

## Manual literature notes

- **$\mathrm{AC}^0[p]$-Frege pseudo-solutions and rank-defect measure transfer (28 Sept 2026):** J. Krajíček (*Pseudo-solutions of polynomial systems and the lower bound problem for $\mathrm{AC}^0[p]$-Frege systems*, `arXiv:2609.35927`, §§5–6) computes the consistent-path design probability $p^{-\dim^\rho(P)}$ (Lemma 5.1) and uses $\dim^\rho(P) \le e'$ to derive Lemma 5.2's lower bound toward Theorem 6.1's Equation (3), while `https://github.com/TomzxCode/p-np` (Oct 2026) analyzed the $p = 2$ rank-defect gap $\Delta(T)$ and quadratic query bias leaving odd primes $p \ge 3$ open. `PseudoSolutionRankDefect.lean` proves both Lemma 5.2's lower bound and the rank-defect-capped upper bound together with the all-prime `repeatedQueryTree` obstruction across every finite field $\mathbb{F}_q$.
- **All-prime polar-rank equidistribution for degree-$\le 2$ queries:** `QuadraticBilinearDispersion.lean` proves a complex-free, division-free polar-rank $L^2$ and pointwise fiber variance bound $((q \cdot |\{u : Q(u) = c\}| - |V|)^2) \cdot q^r \le q(q - 1)|V|^2$ valid uniformly across $p = 2$, all odd primes $p \ge 3$, and all prime powers $q$.
- **Small-fan-in parity-feeding oracle locality barrier in hardness magnification:** L. Chen, C. Jin, and R. Williams (*Hardness Magnification for all Sparse NP Languages*, FOCS 2019 / ECCC TR19-118, Theorem 3.4) introduced the probabilistic small-fan-in parity-feeding oracle construction showing why lower-bound methods that cannot analyze small-fan-in oracle gates cannot bypass the quadratic parity-wire magnification threshold (`arXiv:2503.24061`, `arXiv:2611.37552`). `MagnificationLocalityBarrier.lean` gives an unconditional pure-kernel Lean 4 formalization of the derandomized $(n + 1)$-oracle fan-in-$k$ $\mathbb{F}_2$-linear projection circuit for every sparse language $L \subseteq \mathbb{F}_2^n$ with $2|L| \le 2^k$.
