# Literature notes

These notes say what was read for this experiment, where it was read, and what was not
read. Statements in quotation marks are copied from the text that was read.

## Read in full text

**Haobo Ma, Thanh Vu, and Wenlin Zhang, "Well-Covered Powers: Cartesian Products and
Cayley Graphs", arXiv:2611.03956v1 (2 November 2026).** Read in the HTML version of
arXiv.

- Definition of powers (Section 2, item 7): for `d ≥ 1`, the `d`-th power `G^d` has
  the vertices of `G`, and `{u, v}` is an edge when `u ≠ v` and `d_G(u, v) ≤ d`.
- Introduction: a graph has the well-covered powers property when every power is
  well-covered. The paper writes "wcp".
- "Question 1.2. Suppose that G is connected and that G □ G has the well-covered
  powers property. Must G be complete?"
- "Lemma 3.1. Let G be a simple graph and I a maximal independent set of G. Let
  F = G □ G. Then F − N_F[I × I] = (G − I) □ (G − I)." Step 1 of the README uses this
  identity.
- "Theorem 3.2. Assume that G is a connected chordal graph. The following are
  equivalent: (1) G □ G has wcp; (2) G □ G is well-covered; (3) G is complete." The
  proof uses the theorem of Hartnell and Rall and an induction with Lemma 3.1.
- "Theorem 3.7. Let G be a connected Cayley graph of a finite abelian group. The
  following are equivalent: (1) G □ G has wcp; (2) G □ G is well-covered; (3) G is
  complete."
- "Proposition 5.2. Every rook graph K_m □ K_n has wcp, and α(K_m □ K_n) = min(m, n)."
  This gives the "if" parts of Corollaries 2 and 3 of the README.
- "Theorem 2.10. There exist graphs G and H such that G is not well-covered, yet their
  Cartesian product F = G □ H has wcp." The example is the three-sun graph times `K_2`.
- "Question 1.1" asks whether one of `G`, `H` has the property when `G □ H` has it.
  This experiment does not answer it.

**Bert L. Hartnell, Douglas F. Rall, and Kirsti Wash, "On well-covered Cartesian
products", arXiv:1703.08716 (Graphs and Combinatorics 34 (2018), 1259–1268).** Read in
the ar5iv HTML version of the arXiv text. The journal version was not compared.

- "Corollary 3.6. If G and H are nontrivial, connected graphs with girth at least 4
  such that G □ H is well-covered, then at least one of G or H is the graph K_2."
  For `G = H` this is Corollary 2 of the README for triangle-free graphs.
- "Theorem 3.1. Let G and H be nontrivial, connected graphs, both of which have girth
  at least 5. The Cartesian product G □ H is well-covered if and only if
  G □ H ≅ K_2 □ K_2 or G □ H ≅ C_5 □ K_2."
- Section 3 begins: "As the examples presented at the end of Section 2 show, the
  characterization of well-covered Cartesian products if at least one of the factors
  has a triangle is unlikely. So we focus on Cartesian products of connected factors
  that have girth larger than 3."

**Bert L. Hartnell and Douglas F. Rall, "On the Cartesian product of non well-covered
graphs", arXiv:1204.6681 (Electronic Journal of Combinatorics 20(2) (2013), P21).**
Read in the ar5iv HTML version of the arXiv text.

- "Theorem 2. If G and H are graphs whose Cartesian product is well-covered, then at
  least one of G or H is well-covered." This is the wording of the introduction.

## Read in abstract only

A helper agent copied these two abstracts from arXiv.

- Kirsti Kuenzel and Douglas F. Rall, "A characterization of well-dominated Cartesian
  products", arXiv:2306.04105. A graph is well-dominated when all its minimal
  dominating sets have the same size. The abstract says: "we show that G □ H is
  well-dominated if and only if G □ H = P_3 □ K_3 or G □ H = K_n □ K_n for some
  n ≥ 2", for connected products whose factors have order at least 2. A maximal
  independent set is a minimal dominating set, so a well-dominated graph is
  well-covered. The hypothesis of that theorem is therefore stronger than
  "well-covered", and the theorem does not give Theorem 1 of the README. For squares
  the two results agree: both leave only `K_n □ K_n`.
- Douglas F. Rall, "On well-dominated direct, Cartesian and strong product graphs",
  arXiv:2105.09797. The abstract is about well-dominated products only.

## Known only through another paper

- J. Topp and L. Volkmann, "On the well-coveredness of products of graphs", Ars
  Combinatoria 33 (1992), 199–215. Not read. The introduction of Hartnell, Rall, and
  Wash says: "Topp and Volkmann showed that the Cartesian product of any two complete
  graphs is well-covered and the Cartesian product of two cycles is well-covered if
  and only if at least one of the cycles is C_3."
- A. O. Fradkin (2009). Not read. The same introduction says that Fradkin "showed that
  the Cartesian product of any two triangle-free graphs, neither of which is
  well-covered, is also not well-covered."
- M. H. Pham and T. Vu, "On graphs whose powers are well-covered", arXiv:2610.09300v1
  (2026). Not read by the author of these notes. A helper search reported that it has
  no statement about Cartesian squares.

## Search for an existing answer

- `prior-work.md` is the report of `tools/check_prior_art.py` for this experiment.
- Hexagon (hexagonmath.org): the titles of the 2391 works listed by the site, with
  identifiers from 2609 to 2612, were searched for "well-covered". One title matched
  (2611.01250). It is not about Cartesian products or powers.
- GitHub: a search found a public issue tracker with entries on Conjecture 5.6 of Ma,
  Vu, and Zhang and on a formalization of their abelian Cayley case. No entry on the
  general Question 1.2 was found.
- Citations, through OpenAlex on 2026-12-04, by a helper agent: 8 works cite Hartnell,
  Rall, and Wash (2018), 9 works cite Hartnell and Rall (2013), and none yet cites Ma,
  Vu, and Zhang. The citing works from 2019 to 2026 are on well-dominated graphs and
  their products, well-covered direct products, well-hued graphs, graphs whose maximal
  bipartite subgraphs have one order, minimal dominating sets, and Cartesian products
  of paths and cycles, besides the paper of Ma, Vu, and Zhang. The helper read the
  abstracts of the three works on well-covered graphs and products (Ma, Vu, and
  Zhang; Kuenzel and Rall on direct products; the paper on products of paths and
  cycles). None of them settles the question. The abstracts of the two papers on
  well-dominated products are described above. The other works were judged by title.
  Works that cite neither paper are outside this check.
- An earlier listing through OpenCitations, which also covered Fradkin (2009), gave no
  further title on well-covered Cartesian squares.

No answer to Question 1.2 was found. This search cannot show that none exists.

## What is new here

The "if" direction of Theorem 1 is known for complete graphs (Topp and Volkmann; Ma,
Vu, and Zhang, Proposition 5.2), and the step to several components is immediate. The
"only if" direction was known for triangle-free connected graphs (Hartnell, Rall, and
Wash), for connected chordal graphs, and for connected Cayley graphs of abelian groups
(Ma, Vu, and Zhang). The "only if" direction for all finite graphs, and with it the
answer to Question 1.2, is the result of this experiment, as far as the search above
shows.
