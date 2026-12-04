# Literature notes for openly disjoint cycles in regular digraphs

These notes list what was read for `README.md` and what was not. Statements are quoted or
paraphrased only from sources that were opened; the place in the source follows each one.

## Read

### B. Chen, W. Wu and M. Chen, New results on openly disjoint cycles in regular digraphs, arXiv:2610.41372v1 (30 October 2026), HTML version

- Section 1: "All digraphs considered in this paper are simple, that is, they contain neither
  loops nor parallel arcs."
- Abstract and Section 1: Seymour asked in 2005 whether every `r`-regular digraph satisfies
  `c(D) = r`. Thomassen verified `c_2 = 2`. Mader obtained `c_3 = 3`, positive answers for
  vertex-transitive digraphs and for digraphs with strong vertex-connectivity at least `r − 2`,
  and `c_r ≤ r − 1` for every `r ≥ 8`.
- Theorem 1.3 and Corollary 1.4 quote Steiner: `⌈3r/22⌉ ≤ c_r ≤ 7 ⌈r/8⌉`, and the limit of
  `c_r / r` exists and lies between `3/22` and `7/8`.
- Problem 1.5, attributed to Steiner: determine the limit of `c_r / r`.
- The paper answers Seymour's question in the negative for `r ∈ {6, 7}` and asks whether
  `c(D) = r` holds for every `r`-regular digraph when `r ∈ {4, 5}`.
- Theorem 1.6: `⌈r/6⌉ ≤ c_r ≤ 5 ⌈r/6⌉`. Corollary 1.7: the limit lies between `1/6` and `5/6`.
- Its reference list gives Mader's two papers: Existence of openly disjoint circuits through a
  vertex, J. Graph Theory 63 (2010) 93-105, and Openly disjoint circuits through a vertex in
  regular digraphs, Discrete Math. 310 (2010) 2671-2674.

### R. Steiner, Openly disjoint cycles and directed tree-width of regular digraphs, arXiv:2604.13700v2 (26 April 2026), HTML version

- Problem 1 (Seymour 2005): does every `r`-regular digraph `D` satisfy `c(D) ≥ r`? The paper
  notes that `c(D) ≤ r` always holds.
- Theorem 3: every `r`-regular digraph `D` satisfies `c(D) ≥ ⌈3r/22⌉`.
- Theorem 4, attributed to Mader: for every `k ≥ 2` there is a `2k²`-regular digraph `D` with
  `c(D) ≤ 2k² − k + 1`.
- Proposition 1: `c_{rb} ≤ c_r · b` for all `r` and `b`. The proof blows up a digraph and uses a
  set of the form `S × [b]`.
- Corollary 5: `c_r ≤ 7 ⌈r/8⌉`. Its proof uses `c_8 ≤ 7` and the remark that `c_i ≤ c_j` for
  `i ≤ j` is easy to see and was observed by Mader.
- Corollary 18: the limit of `c_r / r` exists and lies between `3/22` and `7/8`. The proof shows
  that the limit equals the infimum of `c_r / r`.
- Problem 2: determine the limit of `c_r / r`.

### Public language-model attempts, repository `graph-theory-AI/Graph-Theory-LLM-Proofs`

Three recorded attempts on the two questions of arXiv:2604.13700, dated 31 August and
17 September 2026, were read through their verdict files. The attempt on the limit of `c_r / r`
reports that the value stays undetermined and restates `3/22 ≤ L ≤ 7/8`. The two attempts on
the directed tree-width question report lower bounds for that other quantity. None of them
states an upper bound for the limit of `c_r / r` below `7/8`.

### Other items in the search report

- `pantagram1031/dianoia`, `research-bank/R012`: notes on the Caccetta-Häggkvist conjecture that
  cite the abstract of arXiv:2604.13700 as related work. They contain no bound for `c_r`.
- `AustinBGibbons/ssnc`: a repository on Seymour's second neighbourhood conjecture, a different
  problem.
- The two Zenodo records in the report are about the Caccetta-Häggkvist conjecture and about
  independent arborescences. Only their titles were read.
- Y. O. Hamidoune, Extensions of the Moser-Scherck-Kemperman-Wehn theorem, arXiv:0902.1680. Only
  the title was read.

## Not read

- Mader's two papers. Everything said about them here and in `README.md` comes from the two
  arXiv papers above.
- Seymour's original formulation and Thomassen's papers.
- The proofs in arXiv:2610.41372 beyond the statements listed above. The digraphs `D(b, l)` were
  not compared with the degree 6 and degree 7 digraphs of that paper.

## Searches

`prior-work.md` holds the report of `tools/check_prior_art.py` for nine queries. Google Scholar,
MathSciNet and zbMATH were not searched.
