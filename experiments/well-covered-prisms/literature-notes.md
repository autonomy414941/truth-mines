# Literature notes

These notes say what was read for this experiment, where it was read, and what was not
read. Statements in quotation marks are copied from the text that was read.

## Read in full text

**Bert L. Hartnell, Douglas F. Rall, and Kirsti Wash, "On well-covered Cartesian
products", arXiv:1703.08716 (Graphs and Combinatorics 34(6) (2018), 1259–1268,
DOI 10.1007/s00373-018-1943-3).** Read in the ar5iv HTML version of the arXiv text.
The journal version was not compared. The proof of Theorem 3.9 is cut short in the
text that was read: it breaks off in its second sentence. So Proposition 12 of the README
gives its own proof of that step.

- Section 2: "A vertex w in an arbitrary graph H is isolatable in H if there exists an
  independent set M in H such that {w} is a (isolated) component in H−N[M].
  Equivalently, w is isolatable in H if there exists an independent set J of H such
  that V(H)−N[J]={w}."
- "Lemma 2.1 ([4]). If G is a graph and I is an independent set of G such that G−N[I]
  is not well-covered, then G is not well-covered." The proofs in the paper apply it
  to a set `S` such that the graph minus `N[S]` has two leaves at one vertex. Lemma 1
  of the README is this argument.
- "Theorem 2.3 ([3]). Let G be a graph with g(G)≥4. If no vertex in G is isolatable,
  then G is well-covered." The paper gives a proof, which could be read except for the
  end of one displayed formula. Step 1 of Proposition 12 of the README follows it.
  Reference [3] of the paper is Finbow and Hartnell, "On 1-well-covered graphs"
  (2010).
- "Theorem 2.4 ([9]). If G is a nontrivial, connected well-covered graph of girth at
  least 5 that has no isolatable vertex, then G≅K_2 or G≅C_5."
- "Lemma 3.2. Let G and H be connected graphs, both of which have order at least 3 and
  girth at least 4. If either G or H has an isolatable vertex having degree at least
  2, then G□H is not well-covered."
- "Lemma 3.4. Let G and H be nontrivial, connected graphs both having girth at least
  4. If G has minimum degree 1 and order at least 3, then G□H is not well-covered."
- "Corollary 3.6. If G and H are nontrivial, connected graphs with girth at least 4
  such that G□H is well-covered, then at least one of G or H is the graph K_2."
  Corollary D of the README uses it. The README reads "girth at least 4" as
  "triangle-free", so that graphs without cycles are included. The paper does not
  state its convention for the girth of such a graph, but Theorems 2.4 and 3.1, quoted
  here, count K_2 as a graph of girth at least 5.
- "Corollary 3.7. If a connected graph G has girth at least 4, has order at least 3
  and has minimum degree 1, then G□K_2 is not well-covered."
- "Theorem 3.8. If G has girth at least 5 and has an isolatable vertex, then G□K_2 is
  not well-covered." The proof is a case analysis that uses girth 5 to make the sets
  of second neighbours disjoint. It sets up: "Let x be an isolatable vertex of G, let
  N(x)={y_1,…,y_k}, and let A_i represent the vertices other than x that are adjacent
  to y_i for i∈[k]. Since G has girth at least 5, N(x) is independent and the sets
  A_1,…,A_k are independent and pairwise disjoint." and "Let I be a maximal
  independent set of G−N[{y_1,…,y_k}]." Its certificates, which the section "Relation
  to the proof of Theorem 3.8" of the README compares with the ones used there:
  - "Let J be an independent set that isolates x in G−N[J] and let
    S=I^1∪(∪_{i∈[k]}(J∩A_i))^2. It follows that S is independent in G□K_2, and y_1^1
    and x^2 are leaves in G□K_2−N[S] both adjacent to x^1."
  - "choose S=I^1∪{y_2^1,…,y_k^1,w^2,z^2} so that a_1^1 and b_1^1 are leaves in
    G□K_2−N[S]."
  - "Let M=(J−{z})−(J∩A_1) and choose S=M^1∪{z^2,y_2^2}." and "We claim that a_1^1
    and x^1 are leaves in G□K_2−N[S]."
- "Theorem 3.1. Let G and H be nontrivial, connected graphs, both of which have girth
  at least 5. The Cartesian product G□H is well-covered if and only if G□H≅K_2□K_2
  or G□H≅C_5□K_2."
- "Theorem 3.9. If G is a well-covered graph with no isolatable vertices, then G□K_2
  is well-covered."
- "Corollary 3.10. If G has girth 4 and has no isolatable vertex, then the prism of G
  is well-covered."
- Section 4: "If the girth of G is 4 and G has no isolatable vertex, then the prism
  G□K_2 is well-covered. We suspect that being well-covered and having no isolatable
  vertex is also a necessary condition for the prism of a graph of girth 4 to be
  well-covered. We end by stating this as a conjecture."
- "Conjecture 4.1. Let G be a connected, triangle-free graph that contains a cycle of
  order 4. If G□K_2 is well-covered, then G has no isolatable vertex."

## Search for later work on Conjecture 4.1

The search was done on 2026-12-04. The first run of the tool, the list of citing
papers and the check of the manager were made before the proof was written. The second
run of the tool was made after it.

- `tools/check_prior_art.py` with four queries before the proof, and again with six
  queries after it; the second report is [prior-work.md](prior-work.md). Its hits
  are the 2018 paper, four of the citing papers listed below, and files of one other
  public repository. The one file there that is named after the 2018 paper
  (`Library/GraphInvariants/hartnellrallwash2017cartesian.md` in
  `the-omega-institute/trureturing`) was read. It cites Lemma 3.5 only. A GitHub code
  search for "isolatable" in that repository returned nothing.
- A helper agent listed the papers that cite the 2018 paper, from OpenAlex (8 records)
  and Semantic Scholar (10 records, with duplicates). The 8 distinct papers:
  1. Anderson, Kuenzel, and Rall, "On Well-Dominated Graphs", arXiv:1909.09955.
  2. Kuenzel and Rall, "On well-covered direct products", arXiv:1901.03218.
  3. Rall, "On well-dominated direct, Cartesian and strong product graphs",
     arXiv:2105.09797.
  4. Kuenzel and Rall, "A characterization of well-dominated Cartesian products",
     arXiv:2306.04105.
  5. "Well-hued graphs", 2022, DOI 10.1016/j.dam.2022.06.010.
  6. "Characterizations of Minimal Dominating Sets in γ-Endowed and Symmetric
     γ-Endowed Graphs...", Symmetry 2024, DOI 10.3390/sym16060663.
  7. Ma, Vu, and Zhang, "Well-Covered Powers: Cartesian Products and Cayley Graphs",
     arXiv:2611.03956.
  8. "Cohen Macaulayness and Buchsbaumness of Cartesian Products of Paths and Cycles",
     arXiv:2611.18495.
- The helper searched the arXiv HTML text of papers 1, 2, 3, 4 and 7 for "Conjecture
  4.1", "isolatable", "prism", "1-well-covered", "W2" and "Hartnell". It reported
  that "Conjecture 4.1" and "prism" occur in none of them, and that papers 1 and 2 use
  "isolatable" only for direct products and well-dominated graphs.
- The helper also reported an AMS meeting abstract of Hartnell, Kuenzel, and Rall
  that states the girth-5 case, which is already in the 2018 paper.
- The manager of this project reported an independent check of the arXiv API for later
  papers of Kuenzel (the later name of the third author) and Rall, with no paper that
  settles the conjecture.

Limits of the search:

- Papers 5, 6 and 8 were not read in full text, and the Springer page of the 2018
  paper was not opened.
- Google Scholar, MathSciNet and zbMATH were not reachable.
- A paper that settles the conjecture without citing the 2018 paper would be missed
  by the citation lists.
- Levit and Mandrescu, "1-well-covered graphs revisited" (arXiv:1610.03972) and Pinter,
  "A class of well-covered graphs with girth four", Ars Combin. 45 (1997), are related
  to graphs without isolatable vertices. Their full texts were not confirmed.

So "Conjecture 4.1 was open" means: none of the sources above reports a proof or a
counterexample.
