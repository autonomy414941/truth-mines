# Sharp dual VC dimension and Radon number for maximum classes

[Chase, Chornomaz, Hanneke, Moran and Yehudayoff (COLT 2024)](https://proceedings.mlr.press/v247/chase24a.html)
prove upper bounds of $2d+1$ on the dual VC dimension and Radon number
of any extremal class of VC dimension $d$. Open Questions 2 and 3
([conference PDF](https://proceedings.mlr.press/v247/chase24a/chase24a.pdf),
pp. 6 and 8) ask separately whether **maximum** classes can attain these
bounds in every dimension.

[Solution.lean](Solution.lean) proves both maximum-class assertions
simultaneously. For every natural number $d$, put $m=2d+1$ and $n=2^m$.
The theorem `TruthMines.Results.MaximumDualVC.exists_sharp_maximum` gives a
binary class $C$ on $n$ coordinates satisfying

$$
|C|=\sum_{k=0}^{d}\binom nk,\qquad
\operatorname{vc}(C)=d,\qquad
\operatorname{vc}(C^*)=r(C)=2d+1.
$$

The first equality is the maximum property in Definition 3. The earlier
[extremal construction](../SharpDualVC/README.md) attains equality in
Pajor's bound, which permits missing shattered sets of size at most $d$.
Here **every** set of at most $d$ coordinates is shattered. We use the
same [definitions of the dual and coordinate hulls](../SharpDualVC/Statement.lean).
The proof uses no assumed upper bound from the paper.

## A maximum class from any ordered list of vectors

Identify a binary row with its set of positive columns. Attach a rational
vector $v_i$ to each column $i$. For a set $S$ of available columns,
define $E(S)$ by two passes.

1. Scan $S$ in order. Take a column exactly when its vector lies outside
   the span of the earlier available vectors.
2. Keep every column taken so far. If there are fewer than $d$, add the
   earliest remaining columns until there are $d$ or the set is exhausted.

[Choice.lean](Choice.lean) proves two properties. The selection size
$\max(\operatorname{rank}(S),\min(d,|S|))$ is monotone. Also, a column
selected in a larger set stays selected in every subset containing it.
Indeed, a first-pass rejection persists under enlargement. Thus the
second pass in the larger set has weakly fewer places to fill, with
weakly more rejected predecessors competing for them.

[Closure.lean](Closure.lean) adjoins to $S$ every column $i$ rejected
when offered in $S\cup\{i\}$. Denote the result by $\mathrm{cl}(S)$.
For $S\subseteq T\subseteq\mathrm{cl}(S)$ no new column can be selected,
so $E(T)\subseteq E(S)$, and monotonicity of size gives equality.
This implies idempotence. In fact, for any $i$,
$S\cup\{i\}\subseteq\mathrm{cl}(S)\cup\{i\}\subseteq
\mathrm{cl}(S\cup\{i\})$, so the decision on $i$ is unchanged by closure.

Keep all closed rows $R$ with $|E(R)|\le d$. We may then reverse any
fixed set of columns. [Maximum.lean](Maximum.lean) proves the count and
VC dimension. Closing every set of size at most $d$ gives distinct rows
because the selection recovers the original set. Conversely, a shattered
set $G$ is contained in a row before reversal, and it must select every
member. Otherwise, a rejected column would be forced by the others,
ruling out the labeling with just that column negative. Hence $|G|\le d$.
Pajor's inequality forces equality throughout the count.

## Achieving dual shattering

Index the columns by all subsets of the $m$ points $0,\ldots,m-1$.
For each subset take its smaller side $A_i$, reversing the output bit
if the complement was taken. Use the evaluation vector

$$
v_i(x)=\prod_{a\in A_i}(x-a),\qquad 0\le x<m.
$$

For each point $p$, its incidence row $R_p=\{i:p\in A_i\}$ is closed.
All its vectors vanish at $p$, whereas any outside column has a nonzero
entry there and must be selected on insertion. The vectors in $R_p$ lie
in the span of the $d$ evaluations of $(x-p)x^j$ for $0\le j<d$.
Thus $R_p$ meets the selection bound. After reversal every original
subset is read back on the $m$ incidence rows, so they are dually
shattered. See [Evaluation.lean](Evaluation.lean) and [Cuts.lean](Cuts.lean).

A column realizing a partition separates the two coordinate hulls.
Consequently these rows are also Radon independent in the convention of
Definitions 10–12, where the Radon number is the largest independent size.

## A direct Radon upper bound

We give a mod-two chain argument for this construction. Its two ingredients
are filling cycles inside a hull and counting ordered partitions of a
simplex.

### Filling within coordinate hulls

Undo the reversals. The hull of a nonempty family consists of the rows
between its intersection and union. The intersection is a row by
monotonicity of closure and selection size. A cube has top row $R$ and
free directions $D\subseteq E(R)$ outside that intersection. Every selected
column can be deleted while keeping a row, and the other selected columns
remain selected. This gives both facets in each free direction.

Use augmented chains with the empty cell in degree zero and a cube
in degree $|D|+1$. The boundary of a vertex is the empty cell. For
each top row $R$ above the bottom vertex, choose $x_R\in E(R)$ outside
the intersection. Such a column exists because $E(R)$ generates $R$
under closure. At the highest layer of top vertices, let $H$ add $x_R$
as a free direction if it is absent, sending other cells to zero.
Then $1+\partial H+H\partial$ cancels the highest layer and preserves
the hull. This reduces filling a cycle to the same problem one layer
lower, until just the bottom vertex remains.
See [Cubes.lean](Cubes.lean), [Hulls.lean](Hulls.lean) and
[Filling.lean](Filling.lean).

For a Radon-independent set $S$, [Radon.lean](Radon.lean) constructs a
chain $u(A)$ of degree $|A|$ in the hull of every nonempty $A\subseteq S$,
starting with $u(\varnothing)$ the empty cell. Fill the sum of the
already constructed facets, so that
$\partial u(A)=\sum_{a\in A}u(A\setminus\{a\})$.
Disjoint nonempty faces have disjoint hulls since they can be enlarged
to a partition. Their cell families therefore share only the empty cell.

### Counting ordered partitions

For a bilinear form $b$ write
$Db(x,y)=b(\partial x,y)+b(x,\partial y)$. Start with $b_0$ multiplying
the two empty-cell coefficients. Take $b_{k+1}$ to be the strictly upper
triangular part of $Db_k$ in any fixed order of the cells.
[Chains.lean](Chains.lean) proves on the two cell families above that

$$
b_{k+1}(x,y)+b_{k+1}(y,x)=Db_k(x,y).
$$

Indeed $Db_0$ is symmetric, and the identity at the previous step gives
symmetry at the next by $D^2=0$. The only shared diagonal cell is empty,
with zero boundary.

[Partitions.lean](Partitions.lean) sums $b(u(P),u(Q))$ over all ordered
partitions $P\sqcup Q=T$, allowing empty parts. Write the sum as $F_b(T)$.
For $t\notin T$ write $u'(P)=u(P\cup\{t\})$. Moving a missing vertex from
one side of the partition to the other pairs off the terms in which
the boundary deletes a vertex of $T$. Two identities follow.

* By the symmetry identity, $F_{b_{k+1}}(T\cup\{t\})$ is the sum of
  $Db_k(u'(P),u(Q))$ over partitions of $T$. Only the terms deleting
  $t$ survive, giving $F_{b_k}(T)$. Hence $F_{b_{|S|}}(S)=1$.
* For every $b$, the sum of $Db(u'(P),u'(Q))$ over partitions of $T$
  equals $F_b(T\cup\{t\})$, again by deleting $t$ on either side.
  If $|T|\ge 2d+1$, one of the two adjoined faces has more than $d+1$
  vertices, so its chain vanishes for dimension reasons. The sum is zero.

This rules out $|S|\ge 2d+2$ and proves the two equalities.
