## Prior-art check

- Checked at (UTC): `2026-12-03T09:04:28Z`
- Overall status: `hits_found` (zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['connective constant hypercubic lattice lower bound', 'self-avoiding walk connective constant four dimensions', 'self-avoiding walk connective constant high dimensions rigorous bounds', 'New lower bounds on the self-avoiding-walk connective constant'], declarations=[], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 4 | 0 |  |
| `github_issues` | `ok` | 4 | 0 |  |
| `github_repositories` | `ok` | 4 | 0 |  |
| `github_code` | `ok` | 4 | 5 |  |
| `palomar` | `ok` | 4 | 0 |  |
| `lefttosolve` | `ok` | 1 | 0 |  |
| `arxiv` | `ok` | 4 | 1 |  |
| `openalex` | `ok` | 4 | 5 |  |

### Matched external items

- `github_code`: [0thernes/unsolved-mathematics: problems/self-avoiding-walk/papers.md](https://github.com/0thernes/unsolved-mathematics/blob/9fc156ed80590e4819da588d4a2f9fc373f1d666/problems/self-avoiding-walk/papers.md) — total_matches=7
- `github_code`: [StevenHrovat/gravity: docs/paper/references.md](https://github.com/StevenHrovat/gravity/blob/d0593d019c1432ab53a4886efd8933de22c5451c/docs/paper/references.md) — total_matches=7
- `github_code`: [fedimser/rubiks-snake-lean: papers/sn_bounds/refs.bib](https://github.com/fedimser/rubiks-snake-lean/blob/f297ab7c9d6bc8c4d2dffcb19bf0e96e58844dc2/papers/sn_bounds/refs.bib) — total_matches=7
- `github_code`: [StevenHrovat/gravity: docs/paper/D5/references.md](https://github.com/StevenHrovat/gravity/blob/d0593d019c1432ab53a4886efd8933de22c5451c/docs/paper/D5/references.md) — total_matches=7
- `github_code`: [StevenHrovat/gravity: docs/paper/D6/references.md](https://github.com/StevenHrovat/gravity/blob/d0593d019c1432ab53a4886efd8933de22c5451c/docs/paper/D6/references.md) — total_matches=7
- `arxiv` (1993-02-11): [New Lower Bounds on the Self-Avoiding-Walk Connective Constant](http://arxiv.org/abs/hep-lat/9302003v1) — Takashi Hara, Gordon Slade, Alan D. Sokal
- `openalex` (1993-08-01): [New lower bounds on the self-avoiding-walk connective constant](https://doi.org/10.1007/bf01048021) — Takashi Hara, Gordon Slade, Alan D. Sokal · Journal of Statistical Physics
- `openalex` (1993-01-01): [New lower bounds for the Self-avoiding walk connectivity constant.](http://t2r2.star.titech.ac.jp/cgi-bin/publicationinfo.cgi?q_publication_content_number=CTT100417746) — Takashi Hara · Institutional Repositories DataBase (IRDB)
- `openalex` (1995-02-01): [Erratum: New lower bounds on the self-avoiding-walk connective constant](https://doi.org/10.1007/bf02183717) — Takashi Hara, Gordon Slade, Alan D. Sokal · Journal of Statistical Physics
- `openalex` (1995-02-01): [NEW LOWER BOUNDS ON THE SELF-AVOIDING-WALK CONNECTIVE CONSTANT (VOL 72, PG 479, 1993)](http://discovery.ucl.ac.uk/1323437/) — Takashi Hara, Gordon Slade, Alan D. Sokal · Journal of Statistical Physics
- `openalex` (1999-06-01): [Several constants arising in statistical mechanics](https://doi.org/10.1007/bf01608791) — Steven R. Finch · Annals of Combinatorics

### Manual checks (2026-12-03)

- Hara, Slade and Sokal (1993), Table 1, give the rigorous lower bounds 6.742945, 8.828529 and
  10.874038 for $d=4,5,6$. Finch, [Several constants arising in statistical mechanics](https://arxiv.org/abs/math/9810155)
  (1999), cites the HSS erratum (J. Stat. Phys. 78 (1995) 1187–1188) and still lists these
  three values as the best lower bounds. The erratum itself is behind a paywall and was not read.
- [Kim and Pinna (2025)](https://arxiv.org/abs/2509.04568) still quote the HSS lower bound for
  $d=3$.
- Hernandez (2026), "Irreducible bridges evaluated at a point" (Zenodo), gives lower bounds only
  for two-dimensional lattices. Hernandez (2026), "Exactly certified upper bounds ... from
  policy-iterated memory automata" (Zenodo), gives upper bounds for $d=3,4,5$.
- Zenodo, searched for "connective constant" (16 records, newest 2026-11-28), and the 15 newest
  arXiv abstracts that mention "connective constant" (to 2026-11-30) contain no new lower bound
  for $\mathbb Z^d$, $d\ge3$.
