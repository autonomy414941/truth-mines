# Triangle-free neighbourly codes and based simplices in R^4

Two $d$-simplices in $\mathbb R^d$ are neighbourly if they meet in a
$(d-1)$-dimensional set. Let $S_d$ be the largest number of pairwise
neighbourly $d$-simplices in $\mathbb R^d$. Grytczuk, Kisielewicz and
Przesławski ([arXiv:2611.35194][gkp]) prove $18\le S_4\le24$. Two of their
open problems are:

- (1) Determine $S_4$. Is the extremal 5-code unique, which would give
  $S_4\le23$?
- (2) What is the largest size $b_d$ of a based, pierced, neighbourly
  family? For $d=4$ they know $9\le b_4\le12$.

This experiment proves:

- Every based neighbourly family of 4-simplices in $\mathbb R^4$, pierced or
  not, has at most 9 members. With the paper's nine simplices, $b_4=9$.
  Codes alone give only 10; the last step uses the geometry of hyperplanes
  in $\mathbb R^4$.
- For every $k$, some neighbourly $k$-code without triangles has
  $\lfloor2^{k+1}/3\rfloor$ words. So an upper bound on $S_d$ that uses only
  the facts that the code of a family is a neighbourly code without triangles
  cannot go below $\lfloor2^{d+2}/3\rfloor$. For $S_4$ it cannot go below 21.

## From simplices to triangle-free codes

The paper's definitions (Section 2): a neighbourly $k$-code is a set of words
over $\{0,1,*\}$, each with exactly $k$ bits, with pairwise different
supports, such that every two words conflict (0 against 1) at exactly one
position. A triangle is a set of three words with equal bits on $k-2$ common
positions. Let $T_k$ be the largest size of a neighbourly $k$-code without
triangles.

The code of a neighbourly family of $d$-simplices is a neighbourly
$(d+1)$-code (Lemma 2.3), and it has no triangle (Lemma 5.6). So

$$S_d\le T_{d+1}.$$

In a based family every member lies on one side of a hyperplane $H$ and has a
facet in $H$, so every word carries the same bit at the position of $H$.
Deleting that position leaves a neighbourly $d$-code (Remark 4.6). It has no
triangle either, because a triangle in it, together with the common bit,
would be a triangle of the $(d+1)$-code. So a based family has at most $T_d$
members.

## Results

| $k$ | $T_k$ | Upper bound |
| ---: | :--- | :--- |
| 2 | 2 | any three words form a triangle |
| 3 | 5 | no code with 6 words: 1 cube solved |
| 4 | 10 | no code with 11 words: 8 cubes solved |
| 5 | between 21 and 24 | $T_5\le M_5=24$ (the paper's Corollary 6.9) |

So $b_4\le T_4=10$, and the geometric step below lowers this to $b_4\le9$.
The table also gives $S_3\le10$ and $b_3\le5$, which are weaker than the
known $S_3=8$ and the paper's $b_3\le4$.

## Codes with ⌊2^(k+1)/3⌋ words

[tree_code.py](tree_code.py) builds a code $C_k$. $C_1$ is one word of
weight 1, and $C_2=\{00*,\ 1{*}0\}$. For $k\ge3$, $C_k$ consists of two
parts:

- **Leaves.** Take a complete binary tree of depth $k-1$ with a distinct
  position at each internal node. Each of its $2^{k-1}$ leaves gives a word
  that records the bits of its path. A left child also gets bit 0 at a new
  position $\alpha$, and a right child gets bit 0 at a new position $\beta$.
- **Attached words.** For each word $w$ of $C_{k-2}$, placed on fresh
  positions, add the word with bit 1 at $\alpha$, bit 1 at $\beta$, and $w$.

Every word has $k$ bits. Two leaves conflict only where their paths split.
A leaf and an attached word conflict only at $\alpha$ or $\beta$, whichever
the leaf has. Two attached words conflict once, inside $C_{k-2}$. Siblings
differ in $\alpha$ against $\beta$, so all supports differ. No triangle
appears, for these reasons:

- Three distinct leaves share at most $k-3$ path bits. They reach $k-2$
  common bits only if they lie in a subtree with four leaves and all have
  $\alpha$, or all have $\beta$, but such a subtree has two leaves of each
  kind.
- A leaf and an attached word share no position where their bits agree.
- Three attached words share $\alpha$, $\beta$ and at most $k-5$ bits of
  $C_{k-2}$, which has no triangle. That is $k-3$ bits in all.

So $|C_k|=2^{k-1}+|C_{k-2}|$, which gives $|C_k|=\lfloor2^{k+1}/3\rfloor$:
1, 2, 5, 10, 21, 42, 85, 170 for $k=1,\dots,8$. For $k\le4$ this matches
$T_k$. For $k\ge5$ it beats $5\cdot2^{k-3}$, the size that repeated doubling
(Section 2.2) of the 5-word code reaches. A SAT search found a 21-word code
first, and its structure suggested the construction.

`python3 tree_code.py k | python3 check_code.py k -` checks that $C_k$ is
a neighbourly $k$-code and counts its triangles. For $k\le8$ there are none.

## Method for the upper bounds

The search shows that no triangle-free neighbourly $k$-code has $R=2T_{k-1}+1$
words, for $k=3$ and then $k=4$. The second step uses $T_3=5$ as a bound.
Every reduction below maps each code with $R$ words to a solution of the SAT
model, so an unsatisfiable model means that no such code exists.

1. **Private columns.** A column where only one bit occurs causes no
   conflict. Splitting it into one new column per word keeps conflicts and
   different supports, and it cannot create a triangle. After this step the
   shared columns are exactly the mixed ones. The model has $N$ shared columns
   and pads each word with private columns; it does not force a shared column
   to be mixed, which only relaxes it.
   Each word has at most $k$ shared bits. Only words with exactly $k$ shared
   bits need the constraint on different supports.
2. **Sides.** Take a mixed column and delete it from the words with bit 0
   there. These words keep their conflicts and their different supports, and
   a triangle among them, together with the deleted bit, would be a triangle
   of the $k$-code. So each side of a mixed column has at most $T_{k-1}$
   words.
3. **Cubes.** Fix a mixed column of the largest size $t=a+b$, with sides
   $a\ge b$. The cube $(a,b)$ puts it first, then the rows with bit 0 there,
   then the rows with bit 1, then the rest. Every other column has at most $t$
   bits and sides of at most $\min(T_{k-1},t-1)$ bits. The cubes with
   $1\le b\le a\le T_{k-1}$ cover every code.
4. **Counting.** The mixed columns cover each pair of words exactly once, a
   column with sides $a,b$ covers $ab$ pairs, and the column sizes add up to
   at most $kR$. [cube_bounds.py](cube_bounds.py) finds the largest number
   of mixed columns that can cover all pairs under the limits of a cube. The
   cube is excluded if no number works, or if the largest number is below
   $R-1$. By the Graham–Pollak theorem, $R-1$ is the least number of complete
   bipartite graphs that partition the edges of $K_R$, and the mixed columns
   form such a partition. The model also requires at least $R-1$ mixed
   columns.
5. **Symmetry.** In each column after the first, the first row with a bit
   has bit 0. Rows are in decreasing lexicographic order of their supports
   inside each of the three blocks, and columns after the first are in
   decreasing lexicographic order of their supports. Some matrix in each
   orbit satisfies both orders: the largest one, read row by row, under row
   permutations inside the blocks and permutations of the later columns.
6. **Triangles.** For each three rows, at most $k-3$ shared columns carry the
   same bit in all three.

[largest_column_cubes.py](largest_column_cubes.py) writes the model of one
cube as DIMACS CNF, or solves it and prints the shared columns of a code.

| Step | Cubes | Excluded by pairs | Excluded by Graham–Pollak | Solved, all unsatisfiable |
| :--- | ---: | ---: | ---: | ---: |
| $k=3$, $R=6$, sides $\le2$ | 3 | 2 | 0 | 1 |
| $k=4$, $R=11$, sides $\le5$ | 15 | 6 | 1 | 8 |

With $R=T_k$ instead, the same model finds codes in several cubes. For
$k=4$, $R=10$ it finds 10-word codes whose largest mixed column has 6, 7, 8,
9 or 10 bits, so the extremal codes are not unique.

## Based families have at most nine members

**Theorem.** Every based neighbourly family of 4-simplices in $\mathbb R^4$
has at most 9 members, whether or not it is pierced. So $b_4=9$.

The code of such a family, with the position of $H$ deleted, is a
triangle-free neighbourly 4-code, so the family has at most $T_4=10$ members.
Suppose that it has 10.

1. **Pure columns.** Take a hyperplane other than $H$ that carries facets of
   several members, all on the same side of it. Give each of these members
   its own hyperplane, a slight move of the shared one, and move each facet
   separately. The family stays based and neighbourly, because the conditions
   for that are strict inequalities on the hyperplanes and on points of
   overlap, and no contact uses this hyperplane. Its code then has a private
   column for each of these words instead of the pure shared one. So we can
   assume that every shared column is mixed.
2. **Classes.** [classify_largest.py](classify_largest.py) enumerates every
   solution of every cube of the model for $k=4$, $R=10$. It sorts them into
   66 classes up to word permutations, position permutations and bit swaps,
   by a nauty certificate of the graph of words and columns. The model allows
   pure shared columns, and some class representatives have them.
   [ten-word-codes.txt](ten-word-codes.txt) lists all 66 with each pure
   column split into private columns. After the split they fall into 48
   classes, so 48 classes of 10-word codes have only mixed shared columns. A
   code without pure columns is equivalent to its class representative, which
   has no pure columns either, so the code is equivalent to a code in the
   file.
3. **Oriented matroid.** Write each hyperplane as a vector in $\mathbb R^5$
   that acts on $(x,y,z,t,1)$, and add $H$ and the hyperplane at infinity.
   After a small perturbation, every 5 of these vectors are linearly
   independent, and the signs of their $5\times5$ determinants satisfy three
   kinds of conditions. These signs satisfy the three-term Grassmann–Plücker
   relations. Every vertex of every simplex is finite and lies on the inner
   side of the opposite facet. Two members that conflict at position $k$ have
   a point on hyperplane $k$ inside all their other facets, and its sign
   vector is orthogonal to every circuit among those hyperplanes.
   [based_family_chirotope.py](based_family_chirotope.py) writes these
   conditions as CNF. Its docstring states each condition exactly.
4. **Solving.** The formulas of all 66 codes are unsatisfiable. They have 9
   to 13 code hyperplanes and 189,689 to 3,608,769 clauses, and CaDiCaL
   refutes each one in seconds.

Since the argument never uses a piercing line, it bounds every based family.

**Corollary.** In any neighbourly family of 4-simplices in $\mathbb R^4$, at
most 9 members have a facet in one hyperplane and lie on the same side of it.
Those members form a based family. In code terms, every side of every mixed
column of the code of a family in $\mathbb R^4$ has at most 9 words, one fewer
than the bound $T_4=10$ that codes alone give.

A wrong sign convention could make a formula unsatisfiable even for a family
that exists. [paper_chirotope_check.py](paper_chirotope_check.py) tests the
encoding on the paper's nine simplices. It computes the determinant signs of
their hyperplanes in exact arithmetic. These signs violate none of the 964,873
clauses of the formula of the paper's code, and the formula is satisfiable.

## Two 21-word codes that no family realises

This section tests two triangle-free neighbourly 5-codes with 21 words: the
tree code $C_5$ and [sat-found-21-word-code.txt](sat-found-21-word-code.txt),
which a SAT search found before `tree_code.py` existed. They are not
equivalent. Two words of the SAT-found file list only four bits; each gets a
separate private position for its fifth facet. A family of 21 neighbourly
4-simplices in $\mathbb R^4$ would need a code like these.

**Theorem.** Neither $C_5$ nor the SAT-found code is the code of a
neighbourly family of 4-simplices in $\mathbb R^4$.

Other 21-word codes exist. For example, giving the two short words of the
SAT-found code one common private position, with the same bit, yields a third
code with a pure column. A pure column carries no contact, so a family with
such a code can be perturbed to give each of its words its own hyperplane
there, as in step 1 of the previous section. The theorem therefore also
excludes every code that becomes $C_5$ or the SAT-found code when its pure
columns are split.

[family_chirotope.py](family_chirotope.py) applies the test of the previous
section to families that are not based. It drops $H$ and keeps the vertex,
contact and Grassmann–Plücker conditions. It adds the Grassmann–Plücker
relations in rounds. It solves, adds the relations that the model violates,
and solves again, because all of them at once would be millions of clauses.
For both codes the second round is unsatisfiable, and CaDiCaL refutes the
clauses of that round again with an LRAT proof that `cake_lpr` verifies.

The obstruction is already in four words of $C_5$,
[four-word-obstruction-code.txt](four-word-obstruction-code.txt): the leaves
of one depth-2 subtree. All four have facets on two common hyperplanes, on the
same sides. The first and third leaf also share the hyperplane $\alpha$, and
the second and fourth share $\beta$. No four pairwise neighbourly
4-simplices have this code. Each of the four shared hyperplanes is needed for
this obstruction: replacing any one of them by private hyperplanes, one for
each of its words, makes the formula satisfiable. A satisfiable formula only
means that the sign conditions can be met; whether those four codes have
realisations is not checked. In $C_5$, $\alpha$ and $\beta$ cannot be split,
because the attached words lie on their other sides.

[paper_family_chirotope_check.py](paper_family_chirotope_check.py) tests this
encoding on the paper's 18 simplices of Remark 4.5. Their determinant signs,
computed in exact arithmetic, violate none of the 41,845 initial clauses of
their formula (the vertex and contact clauses and the unit clause that fixes
the global sign) and none of its 12,113,640 three-term relations.

## Rainbow transversals for k ≤ 4

Problem (3) of the paper asks whether $\tau(V)\le\Delta(V)$ for every
neighbourly code $V$. Here $\tau(V)$ is the least number of words that meet
every rainbow triple, and $\Delta(V)=2^k-|V|$ is the uncovered volume. The
inequality for one largest code in every weight would prove $M_k=3\cdot2^{k-2}$.

**Proposition.** $\tau(V)\le\Delta(V)$ for every neighbourly $k$-code with
$k\le4$.

All words but two meet every triple, so $\tau(V)\le\max(0,|V|-2)$; a code
with at most two words has no triple. This is at most $\Delta(V)$ when
$|V|\le2^{k-1}+1$. That leaves $|V|=3$ for $k=2$, $|V|=6$ for
$k=3$, and $|V|=10$, 11 and 12 for $k=4$. For each of these,
`classify_largest.py --triangles` lists every neighbourly code with that many
words up to equivalence, with the sides bounded by $M_{k-1}$. Then
[rainbow_transversals.py](rainbow_transversals.py) computes $\tau$ exactly.

| $k$ | $\lvert V\rvert$ | Classes | Largest $\tau-\Delta$ |
| ---: | ---: | ---: | ---: |
| 2 | 3 | 1 | 0 |
| 3 | 6 | 1 | 0 |
| 4 | 10 | 154 | $-1$ |
| 4 | 11 | 11 | $-1$ |
| 4 | 12 | 1 | 0 |

Among the sizes checked, equality holds only for the largest codes $T=G_2$,
$G_3$ and $G_4$.
For $k=5$ the same check needs every code with 18 to 24 words, which this
experiment does not list.

## Certificates

CaDiCaL writes an LRAT proof for each unsatisfiable cube, and the formally
verified CakeML proof checker `cake_lpr` (commit `033aad5`) verifies the proof
file before removing it; every script checks for the exact stdout line
`s VERIFIED UNSAT` (not merely exit status 0). No proof file is stored:
CaDiCaL is deterministic, so [certify.sh](certify.sh) regenerates and rechecks
every proof in a few seconds. The re-certification runs (2026-12-06) used
CaDiCaL 3.1.0 (commit `e4d9bd93`), `cake_lpr` (commit `033aad5`), and
python-sat, verifying all 78 unsatisfiable formulas (9 cubes in `certify.sh`,
66 based-family chirotope formulas in `certify_based.sh`, and 3 family
chirotope formulas in `certify_families.sh`). This replaces the initial
`drat-trim` `lrat-check` (commit `2e3b2dc0`) runs after `drat-trim` issue #42
showed that `lrat-check` can accept an unverified empty clause.

The LRAT check covers the solver step only. The claims also rest on the
reductions above and on the encoding in `largest_column_cubes.py`.

[certify_based.sh](certify_based.sh) does the same for the 66 formulas of
the bound on based families, in a few minutes, and
[certify_families.sh](certify_families.sh) for the three codes that no
family realises. The bound also rests on the
classification by `classify_largest.py`, which needs pynauty, and on the
encoding in `based_family_chirotope.py`.

## Limits

- $T_5$ is open between 21 and 24. If $T_5=21$, then $S_4\le21$.
- Whether $T_k=\lfloor2^{k+1}/3\rfloor$ for every $k$ is open. If it holds,
  $S_d\le\lfloor2^{d+2}/3\rfloor$, close to $\tfrac43\,2^d$, below the
  paper's asymptotic bound $\tfrac{35}{23}\,2^d$.
- The bound $b_4\le9$ uses the geometry only through the oriented-matroid
  conditions. The same test bounds $S_4$ only for codes that are listed.
  No list of the 21-word triangle-free 5-codes exists, so $S_4=21$ is not
  excluded, although both 21-word codes tested here fail.

## Reproduce

```sh
python3 tree_code.py 5 | python3 check_code.py 5 -
python3 cube_bounds.py 4 11 5
CADICAL=/path/to/cadical CAKE_LPR=/path/to/cake_lpr ./certify.sh
python3 classify_largest.py 4 10 5
python3 paper_chirotope_check.py
CADICAL=/path/to/cadical CAKE_LPR=/path/to/cake_lpr ./certify_based.sh
python3 paper_family_chirotope_check.py
CADICAL=/path/to/cadical CAKE_LPR=/path/to/cake_lpr ./certify_families.sh
python3 classify_largest.py 4 11 6 --triangles > k4-11.out
python3 rainbow_transversals.py 4 k4-11.out
```

`certify.sh`, `certify_based.sh` and `certify_families.sh` need python-sat,
CaDiCaL with LRAT output and `cake_lpr`. `classify_largest.py` also needs
pynauty, and the family scripts need numpy.

[gkp]: https://arxiv.org/abs/2611.35194
