# Literature notes

What was read for this directory, with the sentences that matter. "Read" means read in this
work session in the form named. Statements marked "reported" come from a helper search and
were not read here.

## The conjecture

- arXiv:2607.07239v1 (Cao, Chen, Zheng, "On minimally 1-tough (K_1 ∪ P_4)-free graphs"), arXiv
  HTML, introduction: "In 2003, Kriesell [6] stated a conjecture that each minimally 1-tough
  graph has a vertex of degree 2."
- arXiv:2412.12659v1 (Cheng, Li, Liu, "Constructions of minimally t-tough regular graphs"),
  arXiv HTML, introduction: "Conjecture 1.3 (Kriesell [7]). Every minimally 1-tough graph has
  a vertex of degree 2." and "Conjecture 1.4 (Generalized Kriesell's conjecture, Katona and
  Varga [10]). Every minimally t-tough graph has a vertex of degree ⌈2t⌉, where t is a
  positive real number."
- arXiv:2505.08131v1 (Hasanvand, "On the existence of minimally tough graphs having large
  minimum degrees"), arXiv HTML, introduction: "Conjecture 1.2. ([6]) Every minimally 1-tough
  graph has a vertex of degree 2."

All three treat the conjecture as open. The latest of them is dated 2026-07-08.

## Regular graphs in the literature

- arXiv:2412.12659v1 gives 4-regular and 6-regular minimally t-tough graphs with `t > 1`,
  which are counterexamples to the generalized conjecture. Its text, as read, has no statement
  about minimally 1-tough regular graphs.
- Zheng and Sun, "Disproof of a conjecture on minimally t-tough graphs", Discrete Mathematics
  347 (2024) 113982: not read (the publisher page could not be opened). Reported: 4-regular
  minimally `(1 + 1/(2k-1))`-tough graphs for every integer `k >= 2`, so `t > 1`.

So the known regular examples have toughness above 1. Corollary 3 of the README says that
this cannot be pushed down to toughness 1 for 4-regular graphs.

## Minimum degree bounds

- arXiv:1604.02746 (Katona, Soltész, Varga, "Properties of minimally t-tough graphs"): the
  bound `n/3 + 1` on the minimum degree of minimally 1-tough graphs. It is proved in Lean in
  `TruthMines/KriesellMinimallyTough` in a sharper form.
- arXiv:2207.13025 (Hu, Ma, Yang, "The minimum degree of minimally t-tough graphs"), abstract
  page: "we show that a minimally 1-tough graph G with girth g ≥ 5 has minimum degree at most
  ⌊n/(g+1)⌋ + g − 1, and a minimally 1-tough graph with girth 4 has minimum degree at most
  (n+6)/4."

These bounds grow with `n` and do not exclude cubic or 4-regular graphs.

## Special graph classes

- arXiv:2607.07239v1 settles the conjecture for `(K_1 ∪ P_4)`-free graphs (abstract and
  introduction read).
- arXiv:2311.08634 (Ma, Hu, Yang), abstract page: Katona et al. "proved that the minimum
  degree of minimally 1/2-tough and 1-tough, claw-free graphs is 1 and 2, respectively."
- Reported, not read: results for chordal, split and `2K_2`-free graphs (arXiv:1802.00055 and
  later papers), and the paper of Ma, Hu and Yang in Discrete Mathematics 2023 on
  triangle-free graphs.

None of these classes contains all cubic graphs or all 4-regular graphs.

## Public computer work

- Repository `zhoeever/bitgraph-hunt` (created 2026-12-02; software DOI `10.5281/zenodo.24742551`,
  preprint DOI `10.5281/zenodo.24756482` dated 2026-12-03; README, `work/KRIESELL_v12.md`, and
  Zenodo preprint abstract read): a census without counterexample (all graphs up to 8 vertices,
  biconnected graphs of minimum degree at least 3 on 9 to 11 vertices, parts of 12 and 13,
  cubic graphs on 14 to 20 vertices); "theorem v10" (toughness 1 and edge connectivity equal
  to the maximum degree at least 3 imply that no edge is critical); "L1" (every edge of a
  minimal 2-edge cut is critical). Reported: its README says the results are "Verified, not
  proved" and that it "says nothing about cubic n ≥ 22".
- Repository `raidwaleed/kriesell-minimally-tough-lean` (README read): Lean proofs of the
  Katona–Soltész–Varga bound and of the failure of the generalized conjecture.
- `google-deepmind/formal-conjectures`, file `FormalConjectures/Mathoverflow/210811.lean`:
  states the conjecture as open.

## Not reached

Google Scholar, MathSciNet and zbMATH were not searched. MathOverflow question 210811 could
not be opened. The full texts of the papers marked "reported" were not read. The search for
a prior proof of the cubic or the 4-regular case is therefore limited to `prior-work.md`,
the sources above and the helper search.
