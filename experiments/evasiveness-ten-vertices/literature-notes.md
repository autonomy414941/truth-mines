# Literature notes for nonevasive graph complexes on ten vertices

These notes list what was read for `README.md` and what was not. Statements are quoted or
paraphrased only from sources that were opened; the place in the source follows each one.

## Read

### L. Marshall, Non-evasive monotone graph properties on ten vertices, draft of 7 November 2026, folder `results/karp10-partial` of the GitHub repository `LeeMarshall1113/ai-math-results` at commit `e4a7e4348e43dad198f2a60001823b03282c247b`

Read: `README.md`, the first two sections of `PARTIAL-THEOREM.md`, the whole of
`note/non_evasive_ten_vertices.tex`, `note/z5_patterns.json` and `note/z5_table.tex`. The
GitHub API gives 13 November 2026 as the date of the two commits that added the folder. At
first only the abstract, the introduction and the main theorem of the note were read; a
referee model then pointed to its section "What remains open", and the note was read to the
end.

- README, status line: "computer-assisted partial result; hand proofs conditional on the
  fixed-point theorems of Smith and Oliver (cited, not re-proved); one AI referee read the
  proofs and source but did not run the replay; not independently replayed by a third party;
  no human peer review. It does NOT settle the n = 10 case."
- README, "What is proved here": a non-evasive monotone graph property on ten vertices
  "is of type 5: **eight of the nine types are excluded** (types 1–4 and 6–9; the
  exclusions of 1, 3, 7, 9 re-derive Angel–Borja with replayable certificates, those of 2, 4,
  6, 8 are new)"; it "contains every disconnected graph and no graph with disconnected
  complement"; it "contains nine explicit graphs (C₁₀, the Petersen graph, K₅ × K₂ and six
  others) and none of their complements"; it "has a trace on 32 graph classes that is one
  of eight explicit patterns, and is never self-dual".
- Note, main theorem: the nine graphs are "$C_{10}$; $C_5$ with a pendant edge at each
  vertex; the Petersen graph; the pentagonal prism $C_5\,\square\,K_2$; $K_5$ with a pendant
  edge at each vertex; $C_5$ with a triangle on each edge; the square of $C_{10}$ (the
  circulant with differences $\pm1,\pm2$); $(K_5\cup C_5)$ plus a perfect matching between
  the two parts; $K_5\,\square\,K_2$". The 32 classes are the "isomorphism classes of
  connected graphs with connected complement that are unions of $Q$-orbits" for
  `Q = ⟨(0 1 2 3 4)(5 6 7 8 9)⟩`.
- `note/z5_patterns.json` lists the 32 classes with representatives and the eight patterns.
  Pattern 1 consists of the nine graphs. The patterns form the dual pairs (1, 8), (2, 7),
  (3, 6) and (4, 5).
- README, "Verification status": the searches for type 5 "were inconclusive: they found
  neither an exclusion nor a counterexample".
- Note, section "What remains open", under "Computer evidence (not certificates)": "Nothing
  in this subsection is replayed by the programs". The conditions tested there: "The
  equations (fix), (lk), (dl) for the $1{,}524$ conjugacy classes of subgroups of $S_{10}$
  with at most $16$ edge orbits, and for four more classes (of orders $3$, $5$, $9$ and
  $10$)"; "The relative-homology condition [...] computed exactly for the fixed, link and
  deletion complexes of the $p$-groups among these groups ($1{,}647$ complexes) and for two
  more $p$-groups ($34$ complexes)"; "Monotonicity on the $41{,}134$ isomorphism classes of
  graphs in $\mathrm{CC}$ that occur as unions of orbits of these groups."
- The same section, on the outcome: "With an SMT solver we found $0/1$ assignments to these
  classes that satisfy all of this together with pattern $1$, $2$ or $3$ [...]. By duality
  the same holds for patterns $8$, $7$ and $6$. For each of the patterns $1$ to $4$ (and so
  $5$ to $8$) we also found assignments for the system without the four extra classes and
  the two extra $p$-groups, which in addition satisfy two further families: the depth-2
  equations of one selector branch, and the Euler equations of eight further $2$-groups."
  And: "We re-checked each assignment with separate code." "They show only that the
  conditions above do not contradict each other." "Conditions from the second query of a
  decision tree were tested only in part, and conditions from later queries not at all."
  "As a sanity check (also solver output, not replayed), the same kind of system, with all
  subgroup classes, has no solution for $n=5,6,7$; for $n=6$ it needs the link equations."
- Note, proof of the main theorem, parts (c) and (d): "The program lists all $2{,}539$
  downward closed subsets of the $32$ classes." "Sixteen subsets pass." "Two further Oliver
  groups, of order $80$ and $160$ with three edge orbits each, give equations (fix) whose
  unions are all among the $32$ classes. Eight of the $16$ patterns satisfy both."
- Note, introduction, about Engström: "He shows that the indicator vector of the $22$
  vertex-transitive graphs on ten vertices must be one of six vectors (his Theorem~14)."
  The note does not say that a lemma of Engström is wrong. The words "erratum",
  "incorrect", "misprint", "mistake", "wrong" and "typo" do not occur in `README.md`,
  `PARTIAL-THEOREM.md`, `TYPE5-ATTEMPT-2.md` and the TeX file of the note. The word "error"
  occurs three times: once in the request for corrections and twice about the folder's own
  results.
- `karp10-partial-patterns.json` in this folder repeats the labels and representatives of
  the 32 classes and the eight patterns from `note/z5_patterns.json`. The repository states
  no licence (GitHub API, 5 December 2026).
- README, "AI disclosure": "The computations and the drafting were done by AI (Claude, from
  Anthropic) under Lee Marshall's direction."

### A. Engström, Transitive graphs in counterexamples to Karp's conjecture, arXiv:math/0512421v1 (17 December 2005), TeX source

- Theorem 1 (credited to Oliver): "If $\Gamma' \lhd \Gamma$, $\Gamma / \Gamma'$ is cyclic,
  $\Gamma'$ is of $p$ prime power order, and $\Delta$ is $\mathbb{Z}_p$--acyclic, then
  $\chi(\Delta^\Gamma)=1$."
- Theorem 2: "If $\Gamma '' \lhd \Gamma' \lhd \Gamma$, $\Gamma' / \Gamma''$ is cyclic,
  $\Gamma''$ is of $p$ prime power order, $\Gamma / \Gamma'$ is of $q$ prime power order,
  and $\Delta$ is $\mathbb{Z}_p$--acyclic, then
  $\chi(\Delta^\Gamma)\equiv 1\: \mathrm{mod}\: q$."
- The fixed complex: "The abstract simplicial complex $\Delta^\Gamma$ has the minimal
  nonempty $\Gamma$-invariant faces of $\Delta$ as vertex set, and a set of vertices of
  $\Delta^\Gamma$ is a face of $\Delta^\Gamma$ if their union is a face of $\Delta$."
- Lemma with the label `lemma:T4`: "For any simplicial complex in $\mathfrak{C}$,
  $2i_2+i_{13}-i_{24}-2i_{25}-2i_{123}-i_{135}+i_{245}+2i_{1235}=0$". Its proof takes
  "$\Gamma=\langle (1\: 3\: 5\: 7\: 9)(2\: 4\: 6\: 8\: 10), (1\: 2\: 9\: 8)(3\: 6\: 7\:
  4)(5\: 10)\rangle$" and says: "The vertex set of $\Delta^\Gamma$ is $\{G_{\{1,3\}},
  G_{\{2\}}, G_{\{4\}}, G_{\{5\}}\}$".
- Theorem with the label `lemma:six`: "For any simplicial complex in $\mathfrak{C}$, the
  indicators of the transitive graphs are as one of the following six columns." The columns
  are named A, A*, B, B*, C and C*. `transitive_graphs.py` holds the table.
- Its proof uses the lemma `lemma:T4` in Case 3: "Lemma \ref{lemma:T4} becomes
  $i_{13}-2i_{25}-2i_{123}+i_{245}=-1$."
- Section "Computational aspects": "The proofs in this paper are computer independent but to
  find the right lemmas [...] several algorithms were implemented in MAPLE. First a library
  of subgroups of $S_{10}$ satisfying the conditions of Theorem 1 and 2 was constructed.
  This library, of what is called non Oliver groups, was not complete." And: "One
  interesting continuation of this work is the removal of conditions on the indicators.
  That would give a huge equation system, but maybe sufficient conditions on the graph
  properties to do the remaining search for a counterexample by brute force."

### A. Angel and J. Borja, The evasiveness conjecture and graphs on 2p vertices, arXiv:1603.04412, TeX source

- Abstract: "The Evasiveness conjecture have been proved for properties of graphs on a
  prime-power number of vertices and the six vertices case. The ten vertices case is still
  unsolved."
- Near the end of the paper: "We have not found the appropriate Oliver groups to use in order to discard
  the 5 remaining possible types for $\PP$. If a nontrivial monotone and non-evasive graph
  property on 10 vertices $\PP$ exists, then it must contain the isomorphism classes in one
  of the order ideals $I_k$ for $k=2,4,5,6,8$."
- The source does not contain the name Engström.

### Agentic Group Evolution, arXiv:2612.00750 (2 December 2026), TeX source of the appendix

- Paragraph "Evasiveness": "The agents prove the known cases in which the number of vertices
  is a prime power or six, so the conjecture holds up to nine vertices. For ten vertices,
  the first open case, they prove that a counterexample property must hold on $K_{5,5}$ and
  fail on $2K_5$, which rules out four of the five types (2, 4, 6 and 8) left open by
  [Angel and Borja, Remark 5.2]. They find no argument that covers every vertex count that
  is not a prime power."
- The appendix and the bibliography do not contain the name Engström. The main text does not
  contain the word "evasive".

### A. Björner, J. Matoušek and G. M. Ziegler, Using Brouwer's fixed point theorem, arXiv:1409.7890v2, TeX source

- Theorem (Smith): "If $P$ is a $p$-group (that is, a finite group of order $|P|=p^t$ for a
  prime $p$ and some $t>0$), acting on a complex $\Delta$ that is $\Z_p$-acyclic, then the
  fixed point set $\Delta^P$ is $\Z_p$-acyclic as well. In particular, it is not empty."
- Theorem (Oliver's Theorem I): "If $G$ has a normal subgroup $P\triangleleft G$ that is a
  $p$-group, such that the quotient $G/P$ is cyclic, acting on a complex $\Delta$ that is
  $\Z_p$-acyclic, then the fixed point set $\Delta^G$ is $\Z_p$-acyclic as well."
- Theorem (Oliver's Theorem II): "$G$ has normal subgroups $P\triangleleft Q\triangleleft G$
  such that $P$ is a $p$-group, $G/Q$ is a $q$-group (for a prime $q$ that need not be
  distinct from $p$), and the quotient $Q/P$ is cyclic. [...] In this situation one always
  has $\chi(\Delta^G)\equiv 1 \bmod q$."
- Theorem with the label `t:collapsible`: "$\Delta$ is a cone $\Lra$ $\Delta$ is
  non-evasive $\Lra$ $\Delta$ is collapsible $\Lra$ $\Delta$ is contractible." And for
  the complex of a non-evasive monotone non-trivial graph property: "By Theorem [...]
  $\Delta$ is collapsible and hence $\Z_p$-acyclic, that is, all its reduced homology
  groups with $\Z_p$-coefficients vanish."
- The reference list gives R. Oliver, Fixed-point sets of group actions on finite acyclic
  complexes, Commentarii Math. Helvetici 50 (1975) 155-177. The theorem of Smith cites P. A.
  Smith, Transformations of finite period, Annals of Math. 39 (1938) 127-164. The list also
  has his paper Fixed point theorems for periodic transformations, American J. Math. 63
  (1941) 1-8, which the survey cites for the start of the theory.

### OpenAlex, works that cite Engström's paper (queried on 5 December 2026)

- The record of arXiv:math/0512421 lists one citing work: A. Ángel and J. Borja, The
  evasiveness conjecture and graphs on 2p vertices, J. Graph Theory, doi:10.1002/jgt.22419.

## Not read

- The papers of Kahn, Saks and Sturtevant, of Oliver and of Smith. What `README.md` says
  about them comes from the sources above.
- The published version of the paper of Ángel and Borja in the Journal of Graph Theory. Only
  the arXiv source was read.
- In the folder `karp10-partial`: the certificates, the replay programs, the PDF of the note
  and `TYPE5-ATTEMPT-2.md` beyond a search for the words listed above. The replay was not
  run. Its statements are quoted here as its authors make them. The solver assignments of
  its section "What remains open" were not seen; its note says that their data files are not
  part of its archive.
- The main text of arXiv:2612.00750 beyond a search for the word "evasive", and the code or
  proofs behind its appendix.
- C. A. Miller, Evasiveness of graph properties and topological fixed-point theorems,
  arXiv:1306.0110.

## Searches

`prior-work.md` holds the report of `tools/check_prior_art.py` for ten queries. Three of them
name Engström's paper or the transitive graphs. The folder `karp10-partial` appears there
under `github_code`. An earlier run with nine queries on 4 December 2026 did not show it.

A language model searched for an earlier report of the error in Engström's lemma and found
none. Project Euclid, Taylor and Francis, Google Scholar, MathSciNet, zbMATH and
MathOverflow were not reached or not searched. So the statement is only this: the material
listed above does not mention the error.
