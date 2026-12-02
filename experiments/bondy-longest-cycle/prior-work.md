## Prior-art check

- Checked at (UTC): `2026-12-02T17:47:24Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=["Bondy's conjecture longest cycle", 'longest cycle 4-connected Bondy', 'Ma Ning Zhao Bondy'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 3 | 2 |  |
| `github_issues` | `ok` | 3 | 2 |  |
| `github_repositories` | `ok` | 3 | 0 |  |
| `github_code` | `ok` | 3 | 0 |  |
| `palomar` | `ok` | 3 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 3 | 0 |  |
| `openalex` | `ok` | 3 | 0 |  |

### Matched external items

- `upstream_prs_issues` (2026-08-11): [google-deepmind/formal-conjectures#4879 [PR/closed] Arxiv/2606.03696: Bondy's conjecture on longest cycles](https://github.com/google-deepmind/formal-conjectures/pull/4879) — comments=1
- `upstream_prs_issues` (2026-08-10): [google-deepmind/formal-conjectures#4858 [issue/closed] Bondy's conjecture on longest cycles in highly connected graphs](https://github.com/google-deepmind/formal-conjectures/issues/4858) — comments=0
- `github_issues` (2026-11-28): [lefttosolve2/open-math-agents#18811 [PR/closed] WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/pull/18811) — comments=2
- `github_issues` (2026-11-29): [lefttosolve2/open-math-agents#50002 [PR/closed] Arxiv.2606.03696.bondy_conjecture.R1.H2](https://github.com/lefttosolve2/open-math-agents/pull/50002) — comments=0

## Manual literature notes

- **Bondy (1980):** J. A. Bondy, *Longest paths and cycles in graphs of high degree*, Research Report CORR 80-16, University of Waterloo, 1980. Formulated the conjecture (originally in a more general Ore-type form) that if $G$ is a $k$-connected graph on $n$ vertices with $\delta(G) \ge \frac{n + k(k-1)}{k+1}$, then for every longest cycle $C$ of $G$, every path in $G - V(C)$ has at most $k - 1$ vertices ($p(G - V(C)) \le k - 1$). The cases $k = 1$ (Dirac) and $k = 2$ (Nash-Williams) are classical, and $k = 3$ was settled earlier, while $k \ge 4$ remained open in general.
- **Jung (1990), Jung (2001), Fan (1990), and Nagayama (2003):**
  - H. A. Jung, *Long cycles in graphs with moderate connectivity*, in *Topics in Combinatorics and Graph Theory* (Physica-Verlag, 1990), and H. A. Jung, *Degree bounds for long paths and cycles in $k$-connected graphs*, *Lecture Notes in Comput. Sci.* 2122 (Springer, 2001), pp. 56–60, are separate publications studying circumference bounds of the form $|C| \ge k(\delta(G) - k + 2)$ when $p(G - V(C)) \ge k - 1$.
  - G. Fan, *Long cycles and the codiameter of a graph. I*, *J. Combin. Theory Ser. B* 49(2) (1990), 151–180, proved the average-degree path bound for $2$-connected graphs and established a stronger average-degree local circumference bound $|C| \ge k(r - k + 2)$ for $2 \le k \le 4$. In particular, for $k = 4$ this already gives the local lower bound $|C| \ge 4(\delta_G(H) - 2)$ (which, combined with Ma–Ning–Zhao Theorem 6.1 at width $5$, already implies the minimum-degree version of Bondy's conjecture for $k = 4$ across all finite orders $n$).
  - T. Nagayama, *On a conjecture of Fan concerning average degrees and long cycles*, *SUT J. Math.* 39(2) (2003), 225–250, reviewed Fan's $k \le 4$ theorem and disproved Fan's average-degree conjecture for every $k \ge 5$.
- **Vumar and Jung (2005):** E. Vumar and H. A. Jung, *Some degree bounds for the circumference of graphs*, *Discrete Math.* 299(1-3) (2005), 311–334. Quotes the circumference bounds $|C| \ge k(\delta(G) - k + 2)$ for $k \le 6$ as known background and studies exceptions when connectivity is reduced by one.
- **Ma, Ning, and Zhao (2026):** J. Ma, B. Ning, and Z. Zhao, *Longest cycles and Dirac-type results in highly connected graphs*, `arXiv:2606.03696v1` (*International Mathematics Research Notices*, Nov 2026). Introduced the local $k$-triple-system theorem (Theorem 2.2 for $k \ge 2$) and proved Bondy's minimum-degree conjecture for all $n \ge 5k^2 + 7k$ via a local Jung theorem (requiring $\delta_G(H) \ge 6k$), a DFS short-path theorem (Theorem 6.1), and an average-degree Bondy–Jackson path theorem with one exception vertex (Theorem 4.1).
- **Concurrent Lean formalization (Mazur, ProofAtlas):** A public ProofAtlas Lean package (`Bondy.bondy_longest_cycle`, commit `9e13b044d8821b587935fa3019d913699eadffa2`) addresses the global minimum-degree statement for all $k \ge 1$ (building against standard Lean axioms per its published evidence log). Our contribution here is an independent, completely self-contained Lean 4 formalization of both the local $4$-triple-system theorem and the global $4$-connected minimum-degree theorem at $k = 4$ for all finite orders $n$, proving Menger's theorem, Fan's average-degree theorem, Ma–Ning–Zhao Theorems 4.1 and 6.1, and the local circumference bound from scratch without external circumference theorems.
