# A partition bound for pair coverings

Write $C(v,k,t)$ for the minimum number of $k$-sets on $v$ points
needed to cover every $t$-set. [CoveringNumber.lean](CoveringNumber.lean)
takes the minimum over indexed families and proves attainment when
$t\le k\le v$. Repetitions are allowed throughout.

The bound below gives **18 exact pair covering numbers** and an exact
interval for every prime power. Applying the Schönheim recurrence to
the pair bounds gives **355 lower bounds** above the values in the
[La Jolla archive, version 1.2.1](https://doi.org/10.5281/zenodo.24119701),
including the 18 equalities.

## The bound

Suppose $b$ blocks of size $k$ cover each pair at least $\lambda$ times,
with $2\le k\le v$ and $\lambda\ge 1$. Put

$$
r=\left\lceil\frac{\lambda(v-1)}{k-1}\right\rceil,\quad
n=r-\lambda,\quad d=r(k-1)-\lambda(v-1),\quad D=d+k-1.
$$

For any integer $p\ge 2$ with $d<n$, $dD<n(n+1)$ and $D<p(n+1)$,
[`partition_bound`](Bound.lean) gives

$$
\big(p+(p-1)k\big)b\ \ge\ \big(p+(p-1)r\big)v.
$$

For example, at $(v,k,\lambda)=(29,7,1)$ we have $r=5$, $n=4$,
$d=2$, $D=8$. Taking $p=2$ gives $9b\ge203$, so $b\ge23$.

### Why the partition helps

Let $L$ and $H$ consist of the points in exactly $r$ and $r+1$ blocks
respectively. The excess $E(x,y)$ counts blocks through distinct $x,y$
beyond the first $\lambda$, with zero diagonal. Its [row sums](Incidence.lean)
on $L,H$ are $d,D$.

1. Partition **only** $H$ into $p$ classes, minimizing total within-class
   excess. By moving one vertex at a time, each vertex has at most $1/p$
   of its excess towards $H$ in its own class. A [largest class](Partition.lean)
   $T$ has $p|T|\ge |H|$.
2. Keep every point in $L$ together with $T$. Choose weights $a,c$ on
   $L,T$ with $a\le c\le pa$, $dc<na$ and $Da<(n+1)c$. The hypotheses
   ensure these exist. For a point of $L$, the weighted off-diagonal row
   sum is at most $dc$. For a point of $T$, the contribution from $T$ is
   at most $a$ times its entire excess towards $H$. Including $L$ thus
   gives a row sum at most $Da$.
3. The incidence Gram matrix on these points, less $\lambda J$ where
   $J$ is the all-ones matrix, is strictly diagonally dominant after
   weighting. A [rational sum-of-squares argument](Gram.lean) gives
   $b\ge |L|+|T|$. Points outside $L\cup H$ each occur at least $r+2$ times.
   Summing the replication counts gives
   $(p+(p-1)r)v\le p|L|+|H|+(p-1)bk$, which proves the bound.

The rank criterion and the last counting step follow the approach of
[Daniel Horsley, *Generalising Fisher's inequality to coverings and packings*](https://arxiv.org/abs/1409.0485v3),
Lemmas 6 and 9. The partition and the two weights give coefficients
$(\alpha,\beta)=(1,1/p)$ in his notation. Theorem 1 uses $(1,0)$ and
Theorem 14(a) uses $(1-d^2/(2n(n+1)),(n+2)/(2(d+k)))$.
The improvement depends on the parameters.

## Two infinite families

* [`affine_exact`](Affine.lean) proves that for every prime power $q$,
  every $s\ge q+1$, and $sq^2-q+1\le v\le sq^2$,
  **$C(v,sq,2)=q^2+q$**. At the bottom endpoint $r=q$, $d=0$ and $p=s$.
  The lower bound excludes $q^2+q-1$ blocks even when $s=q+1$.
  The upper bound replaces each point of the affine plane over the field of
  order $q$ by $s$ copies, restricts to $v$ points and fills out the blocks.
  Horsley's Theorem 17 reaches this bottom endpoint for $s\ge 2q+1$ and
  also treats smaller $v$ for some $s$. At $s=q+1$, `affine_endpoint_gap`
  proves that even the rounded Theorem 14(a) expression
  $\lceil(2q+1)v/(2q^2+q+1)\rceil$ falls short at that endpoint.
* [`double_replication` and `double_replication_gap`](Numerical.lean)
  take $m\ge 2$, $r=6m$, $k=2r$ and $v=r(k-1)+1$.
  The two-class bound gives $C(v,k,2)\ge r^2+3m$.
  Theorem 14(a) gives $\lceil 3(r+1)v/(6r+2)\rceil\le r^2+m$.
  Thus the gain is at least $2m$ blocks. For both comparisons $d=0$,
  so Theorem 14(b) does not apply and 14(c) gives $\beta=0$.

## Exact values and sources

[Exact.lean](Exact.lean) proves each equality separately. The lower
bounds come from the partition theorem. The upper bounds are known
constructions. [Witness.lean](Witness.lean) decodes each point's row of
the incidence matrix from an integer. Bit $j$ indicates membership in
block $j$, numbering blocks from zero in source order. The kernel checks
that the rows fit in $b$ bits, every two rows have a common bit, and
each column has exactly $k$ points.

| $v$ | $k$ | Archived lower bound | $C(v,k,2)$ | Upper construction |
|---:|---:|---:|---:|:---|
| 29 | 7 | 22 | **23** | Rade Belic and Jan de Heer |
| 34 | 7 | 30 | **31** | Colin Barker |
| 35 | 7 | 31 | **32** | Michael Dambmann |
| 40 | 9 | 25 | **26** | A. West |
| 41 | 9 | 26 | **27** | Meliwat |
| 47 | 9 | 34 | **35** | Jan de Heer and Steve Muir |
| 36 | 10 | 17 | **18** | LJCR |
| 41 | 11 | 18 | **19** | Jan de Heer and Steve Muir |
| 45 | 12 | 18 | **19** | LJCR |
| 65 | 14 | 27 | **28** | Meliwat |
| 70 | 15 | 27 | **28** | Franco Atzeni |
| 86 | 18 | 28 | **29** | Flavio Perona |
| 90 | 19 | 28 | **29** | Jan de Heer and Steve Muir |
| 77 | 20 | 19 | **20** | Colin Barker |
| 85 | 22 | 19 | **20** | LJCR |
| 89 | 23 | 19 | **20** | LJCR |
| 93 | 24 | 19 | **20** | LJCR |
| 97 | 25 | 19 | **20** | LJCR |

The archived bounds and 16 of the constructions are from Daniel M. Gordon,
[La Jolla Coverings Repository (LJCR), v1.2.1](https://zenodo.org/records/24119701),
10 November 2026, © 2024 Daniel M. Gordon,
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The block lists from `covers.json` have been transposed into the row
encoding above. The other two constructions are from
[Meliwat's covering-hunt](https://github.com/Meliwat/covering-hunt/tree/cf8b966b02aa6931125dcd30d763e772f40bca41/records),
files `C41_9_2_b27.txt` and `C65_14_2_b28.txt`, encoded the same way.

## Checking the table

In [Table.lean](Table.lean), entry $i$ of row $(v,k,\mathrm{xs})$ is
a lower bound on $C(v+i,k+i,2+i)$, starting at $i=0$. Each step takes the
ceiling separately. For instance, the row starting at $C(29,7,2)=23$
gives $C(30,8,3)\ge87$ through $C(35,13,8)\ge21970$.
Theorems `table_lower` and `table_size` verify the bounds and the size of
the table. The numbers of improvements at strengths 2 through 8 are
75, 74, 72, 68, 42, 17 and 7 respectively.

Run from the repository root to build and audit all the proofs.

```sh
lake build TruthMines.PairCoveringBounds.Affine TruthMines.PairCoveringBounds.Exact TruthMines.PairCoveringBounds.Table
python3 -B tools/verify_lean.py --compiled TruthMines/PairCoveringBounds/*.lean
```

The archive comparison is external to Lean. It measures changes from that
fixed snapshot and makes no claim of historical priority for every entry.
To reproduce it, put the archive's `coverdata.json`
(MD5 `b2c626b07f216aac830d344eff5ad523`) alongside `Table.lean`
and run the following Python in that directory.

```python
import ast, collections, json, pathlib, re

base = json.loads(pathlib.Path("coverdata.json").read_text())
rows = re.findall(r"\(\d+, \d+, \[[\d, ]+\]\)", pathlib.Path("Table.lean").read_text())
counts = collections.Counter()
seen = set()
for row in rows:
    v, k, xs = ast.literal_eval(row)
    for i, x in enumerate(xs):
        cell = f"C({v+i},{k+i},{2+i})"
        if cell in seen or not base[cell]["low_bd"] < x <= base[cell]["size"]:
            raise ValueError(cell)
        counts[2+i] += 1
        seen.add(cell)
print(len(seen), sorted(counts.items()))
```
