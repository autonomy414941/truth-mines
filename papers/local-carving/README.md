# Local cut records and approximate state sums at polynomial alphabet size

2026-12-30 · [Cut resolution](cuts.md) · [Circuit comparison and proof](classification.md) · [Quantitative bounds and grouped formulas](expansion.md) · [Formal theorems](../../TruthMines/Results/LocalCarving/README.md) · [Exact tests](check.py)

The [earlier robust classification](../robust-carving/README.md) required $(\log n)^{3/2}=o(\log q)$. Here the alphabet can be as small as $n^\alpha$ for **any fixed $\alpha>0$**, in particular $q=n$. This is the range where paying separately for every permutation of the input blocks can already swamp the comparison.

We prove a finite graph theorem. A single bounded list of edge labels suffices to turn the recorded imbalance of each small set into genuine cuts of the same total order and no greater total boundary. A second version with a small error uses only logarithmic neighbourhood radius. These statements and an uncrossing theorem are proved in Lean. The arithmetic applications are paper proofs using [Zhu and Ren, v2](https://arxiv.org/abs/2612.29936v2) (ZR) and the tree and address expansions described in [the earlier proof](../robust-carving/comparison.md). The exact classification for ordinary graph state sums with independent vertex tables is due to *Paths, trees and grids separate Valiant's hierarchy*, Theorem 7.1, as in [Chapter II, Theorem II.6.1](https://hexagonmath.org/abs/2612.02958v3). The issue here is tolerance of output errors, projection and one-hot evaluation.

## 1. The classification

Take a sequence of hypergraphs on $n$ vertices, with $e$ hyperedges of orders between two and a fixed $L$. Parallel hyperedges are allowed. Initially assume every vertex has degree between one and a fixed $D$. For an integer $q\ge n^\alpha$ assign an independent letter from $[q]$ to each hyperedge. At vertex $v$, one block of input variables $X_{v,x_v}$ is indexed by assignments to its incident hyperedges. The valid words are precisely those induced by one global assignment of hyperedge letters. The corresponding polynomial has one monomial $\prod_v X_{v,x_v}$ per valid word.

Take any computation field. Allow binary arithmetic circuits or formulas with free affine inputs, or branching programs with affine edge labels, counting edges for programs. Require size polynomial in $n+q$. Consider each of the following tables separately, allowing the Zariski closure of the tables over the algebraic closure of the computation field.

1. The set-multilinear coefficients, with every other output coefficient unrestricted.
2. The sum of coefficients of $\prod_v X_{v,x_v}^{a_v}$ over positive exponents of total at most $n+h$, with $h=o(n)$. This includes the first model with $h=0$.
3. The values on inputs with exactly one one per block and actual output degree at most $n+h$, $h=o(n)$. The degree condition precedes passage to closure.

Count the number $M$ of valid words with nonzero entries and put $R=|\operatorname{supp}Y|/M$ for the final table. All nonzero weights count equally. A support approximation satisfies

$$
 M\ge q^{e-o(n)},\qquad R\le q^{o(n)}.                            \tag{1}
$$

**Theorem 1.** Such a polynomial-size approximation exists precisely under the following condition, separately for each model.

| Computation | Condition after deleting $o(n)$ hyperedges |
|---|---|
| Circuit | Bounded carving width |
| Branching program | Bounded cutwidth |
| Formula | Bounded order of every connected component |

A carving layout is a rooted binary tree with the vertices as distinct leaves. Its width is the largest number of hyperedges meeting both a descendant set and its complement. Cutwidth uses the prefixes of a linear order. Component order counts vertices.

The assertion still holds for **unbounded initial degrees**, using size polynomial in $n+q$, if bounded remaining degree is required in addition to the stated condition. For every fixed polynomial size exponent there is a fixed cap. If attaining the cap requires a positive fraction of $n$ deletions, there is a fixed positive tolerance for $h/n$, $\log_q(q^e/M)/n$ and $(\log_q R)/n$ below which such computations are impossible.

The upper bounds are the [usual exact dynamic programs](../robust-carving/README.md#2-easy-direction-and-the-meaning-of-deletion) with deleted hyperedges pinned to fixed letters. They retain $q^{e-o(n)}$ words and add no errors.

## 2. Quantitative consequence

**Theorem 2.** For bounded-degree graphs with edge boundary at least $\epsilon |U|$ on every set $U$ of at most $n/2$ vertices, $\epsilon>0$ fixed, one has
$$
 s\ \ge\ q^{\Omega((\min\{n,\log q\})^\delta)}
$$
for some $\delta>0$ depending only on the degree and expansion constants. The [proof](expansion.md) gives explicit exponents, allows $q=n$, needs expansion only on small sets, and tolerates both support errors and excess degree up to specified rates. It applies without restrictions on the depth or reuse of general circuits. A consequence is a family of **polynomial-size read-once formulas with polynomial block alphabets** whose grouped squares attain the same order of lower bound at polynomial alphabets. One can retain essentially just the equal-tag sectors at polynomial arithmetic size.

These statements concern formal arithmetic output or near-minimal arithmetic degree on a fixed promise. They imply no unrestricted Boolean separation. In particular no oracle, algebraic lifting of an oracle, or pseudorandomness assumption is used in the argument.
