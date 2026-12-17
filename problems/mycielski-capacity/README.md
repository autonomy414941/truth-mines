# Strict Mycielski increase for Shannon OR-capacity

Status: open

## Target

Resolve the nonattainment case of [Lavi and Sason, Section 8,
Question 2](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf#page=40).
Does C(M(G))>C(G) for every finite simple distinguishability graph?
[Csonka and Simonyi, Theorem 1](https://arxiv.org/abs/2312.09224)
prove this for C attained at a finite length. The fractional Haemers
formula is separate.

## Progress

**Lean** in [PR #713](https://github.com/tomato414941/truth-mines/pull/713),
theorems `TruthMines.CapacityLift.strict_of_local`, `join_gain` and
`Wheel.example_5_1`. All 13 modules passed the build, compiled proof
audit and static checks.

The Mycielskian of a complete join G of nonempty alphabets with
length-d codes of sizes v(a)^d has capacity strictly above the sum
of the v(a). In particular there is strict increase if this sum
equals C(G), without attainment for G. The wheel on a pentagon is a
fully checked nonattainment example, including its original capacity
1+√5 and ruling out every finite attaining length.

**Argument using published evaluations.** For Lavi and Sason
Theorem 5.6 expand their polynomial as a disjoint union of monomials
in confusability notation, hence a complete join in distinguishability
notation. Each Kneser factor has an optimal star and each
self-complementary factor has a two-symbol code at square root of
its order using a complementing isomorphism. Products give
two-symbol codes on the monomials. The paper proves capacity equals
the sum of rates, so this family exhibits strict increase.

## Mechanism

**Argument.** A projected code on one coordinate has no problem with
nonidentical confusable symbols. In that case the outside coordinates
already separate the two codewords. Thus a checksum on |V| copies
can give one clone in this column without reducing size. Doing this
independently in many columns can destroy the outside witnesses,
which is the difficulty in the unrestricted case.

**Lean.** Suppose a graph has separating labels (different labels
always distinguish), and approaches capacity using codes such that
in each fixed label pattern the positions can be partitioned into
bounded size blocks whose local projections are themselves cliques.
The partition may depend on the pattern. This includes products and
complete joins of arbitrary attained components when their capacities
give an exact sum. It also permits different types of components to be
used together in one local code.

Make b = |V| d q independent copies of such a code, with block bound
d and q labels. In each column and each q-row group, a checksum on the
labels selects a candidate whose symbol can be recovered from the
others in that group. From d candidates select one, assigning no local
block twice. This is Hall's theorem since each local block touches at
most d positions. There are |V| disjoint sets of rows making such a
choice. A checksum on the actual letters of those |V| candidates
selects a single clone per column. If two patterns differ, an outer
checksum preserves a label difference. If the patterns agree and
an edge in a local block is lost at a shared clone, the inner checksum
forces a difference in a second local block without shared clones.
Thus all columns have a clone and an all-apex column can be inserted
at any position of a longer group. This gives a uniform multiplicative
gain.

## Remaining question

For an arbitrary near-optimal code there need not be a known
bounded partition controlling changes inside each pattern. A
full solution would need such a structural property, a method
of assigning clones avoiding the circular loss of witnesses, or
a different way of obtaining a uniform gain. No failure of strict
increase is known here. Leaving this problem available and
moving to a different area.

## Memoryless column-cloning reduction beyond separating labels

- **Argument (exact reduction to covering $V^r$ by independent sets of $H_i(G)$).** Given any finite simple graph $G = (V, E)$ and $r \ge 1$, define graphs $H_1(G), \dots, H_r(G)$ on $V^r$ by declaring $u \sim_{H_i(G)} v$ whenever $u_i \sim_G v_i$ and for every $k \neq i$, either $u_k = v_k$ or $u_k \not\sim_G v_k$. If $V^r$ can be covered by sets $S_1, \dots, S_r$ such that each $S_i$ is an independent set of $H_i(G)$, choosing $f : V^r \to \{1, \dots, r\}$ with $u \in S_{f(u)}$ yields a memoryless column-wise cloning rule $m(a, j) = f(w(a_1, j), \dots, w(a_r, j))$ satisfying `Tagged` for **every** OR-code $w : I \to J \to V$ of **every** blocklength $|J|$ with zero codewords dropped and zero local-block assumptions: if $a \neq b$ in $I^r$ lost all distinguishing edges, then picking $D = \{i : a_i \neq b_i\} \neq \emptyset$ and any $i \in D$ together with a distinguishing column $j$ for $(a_i, b_i)$ would force $m(a, j) = m(b, j) = i$ and no uncloned edge $(k, j)$ ($k \neq i$), making the two column vectors adjacent in $H_i(G)$ inside $S_i$, a contradiction. By `lift_insert` and `Exceeds.lt`, existence of such a cover for $(G, r)$ immediately implies $C_{\mathrm{OR}}(M(G)) > C_{\mathrm{OR}}(G)$ unconditionally.
- **Argument and computation (existence without separating labels).** Such covers exist strictly beyond graphs with separating labels:
  - **Argument:** For $G = K_2 \sqcup K_1$ ($\{a, b\} \sqcup \{c\}$, where non-adjacency is non-transitive), $r = 2$ already admits an explicit partition $S_1 = \{(a,a),(b,b),(c,c),(c,a),(c,b)\}$, $S_2 = \{(a,b),(b,a),(a,c),(b,c)\}$ (in $S_1$, $(a,a)$ and $(b,b)$ have $a \sim_G b$ in coordinate $2$, hence are non-adjacent in $H_1$; similarly for $(a,b),(b,a)$ in $S_2$).
  - **Computation:** Exact SAT solving on $G = P_4$ ($4$ vertices, where $\overline{P_4} \cong P_4$ is connected so no nontrivial separating label map exists) proves that no cover exists for $r \in \{2, 3\}$, whereas **$r = 4$ ($|V^4| = 256$) is satisfiable** (with independent set sizes $[72, 63, 60, 61]$). For $G = C_5$ ($\overline{C_5} \cong C_5$ connected), exact SAT solving proves no cover exists for $r \in \{2, 3, 4\}$ (note $|S_i| \le \frac{\alpha(C_5)}{5} \cdot 5^r = \frac{2}{5} \cdot 5^r$); testing $r \ge 5$ on $C_5$ and determining whether every finite simple graph $G$ admits a finite $r(G)$ with $V^r = \bigcup_{i=1}^r S_i$ ($S_i$ independent in $H_i(G)$) is the immediate next step.
