# An explicit near-perfect range for the Erdős matching conjecture

Let $m_k(n,s)$ be the greatest possible number of edges in a $k$-uniform hypergraph on $n$ vertices with no $s+1$ disjoint edges. Write
$$
m=k(s+1)-1,\qquad b=n-m,\qquad u=s-k+1.
$$

**Theorem.** If $k\ge5$, $s\ge k$, $b\ge1$, and
$$
 k\big(\exp(b/u)-1\big)\exp(k^2/u)\le1,
$$
then $m_k(n,s)=\binom{m}{k}$. In particular this equality holds whenever
$$
 s\ge 2k^2+k-1,\qquad 1\le b\le\left\lfloor\frac{s-k+1}{2k}\right\rfloor .
$$

**Five-uniform corollary.** For every $s\ge138$ and every integer $n$ with
$$
 5(s+1)\le n\le 5(s+1)+\left\lfloor\frac{s+1}{6}\right\rfloor ,
 \qquad m_5(n,s)=\binom{5s+4}{5}.
$$
For example, $s=138$ permits all $695\le n\le718$.

Kolupaev and Kupavskii proved the clique formula for $s>101k^3$ and excess $0\le n-k(s+1)<(s+1)/(100k)$. The theorem gives a quadratic starting threshold and multiplies the slope of the allowed excess by 50. At $k=5$ the corollary changes that slope from $1/500$ to $1/6$. Chi, Sun and Wang state the full conjecture for each fixed $k$ once $s$ exceeds an unspecified $s_{\rm EMC}(k)$. The contribution here is a uniform, explicit finite range on the clique side. [Kolupaev–Kupavskii, Theorem 1.2](https://arxiv.org/abs/2206.01526v2) · [Chi–Sun–Wang, Theorem 1.4](https://arxiv.org/html/2610.16203v1)

## The weighted board

We give the setup of Frankl and Kolupaev–Kupavskii to specify exactly which edges the completion may use. Take an extremal family $\mathcal F$ and apply the usual vertex shifts. Such a shift preserves cardinality and cannot increase matching number. Indeed, a new edge in a matching uses the smaller vertex $i$ in place of $j$. Undo the shift on this edge. If a second edge uses $j$, its version with $i$ was already in the old family (otherwise the second edge would have shifted), so exchange $i,j$ on that edge too. Iteration gives an extremal family closed under replacements by smaller unused vertices. Its matching number is $s$, since adding one edge increases the matching number by at most one and the complete family has a matching of size $s+1$. [Frankl, Sections 2–3](https://www.renyi.hu/~pfrankl/2016-4.pdf)

Let $\mathcal T=\{E\cap[m]:E\in\mathcal F\}$. Disjoint traces of $s+1$ edges would extend to disjoint edges as follows. Their unfilled slots number $k(s+1)$ minus the total size of the traces. Exactly one fewer core vertices remain available. Fill the slots with those vertices and the vertex $m+1$. Each resulting edge precedes an original edge realizing its trace, by shiftedness. This contradicts the matching bound. An empty trace, if present, also gives a contradiction: shift its entirely external realizing edge onto a $k$-set disjoint from a core matching of size $s$ using $m+1$ and the $k-1$ uncovered core vertices. Such a core matching exists by replacing the exterior vertices of any $s$-matching with unused core vertices. More generally, if $T\in\mathcal T$, every core superset of $T$ of size at most $k$ is a trace, by shifting exterior vertices into the prescribed positions.

Choose the lexicographically first $(k-1)$-subset $G_0$ of $[m]$ absent from $\mathcal T$. The $k-1$ vertices left by any core $s$-matching supply an absent set. The edge $G_0\cup\{m+1\}$ is absent, so adding it creates an $(s+1)$-matching by extremality. Compress the other $s$ edges into $[m]\setminus G_0$. This partitions that set into edges $G_1,\ldots,G_s$. Each $G_0\cup\{\min G_i\}$ belongs to $\mathcal F$. If $\min G_i>\max G_0$, this follows by shifting $G_i$. Otherwise replacing $\max G_0$ by $\min G_i$ gives a lexicographically earlier $(k-1)$-set, hence a trace. Enlarge it by $\max G_0$. Every trace meets a block $G_i$ with $i>0$, since a trace contained in $G_0$ would be disjoint from all $s$ matching edges.

Choose any $k$ of the $s$ blocks and relabel them $B_1,\ldots,B_k$. Their union with $G_0$ is the board. Write $d=|T|$ and let $c$ count the blocks $B_i$ met by a set $T$ on it. Assign weight
$$
 w_{c,d}=\binom b{k-d}\big/\binom{s-c}{k-c}.
$$
A core set of width $c$ occurs on exactly $\binom{s-c}{k-c}$ boards, and at most $\binom b{k-d}$ edges have exactly this trace. Consequently the sum of the weights of all present traces over all boards bounds $|\mathcal F|$ from above. The same sum for the clique $\binom{[m]}k$ equals its size. We will show board by board that the total weight of present traces of size $d<k$ is at most the weight of missing $k$-sets. The clique is attainable since its support has only $m$ vertices.

## Completing a short trace

Call a $k$-set of type $F$ a transversal with one vertex in each block. Type $J$ uses one vertex of $G_0$ and one in each of $k-1$ blocks. Type $D$ has one doubled block, one skipped block and one point in every other block. Set $K=k^k$. The three disjoint types have populations $K,(k-1)K,(k-1)^2K/2$ and weights $1,1/u,1/u$, respectively. For example, type $D$ has $k(k-1)\binom k2 k^{k-2}$ choices. Write $f,g,\ell$ for the fractions missing within the three respective populations.

Fix an orbit of short sets under block permutations, permutations in each block, and permutations of $G_0$. Write $z=|T\cap G_0|$ and $h=d-c$. Sample $T$ uniformly in the entire orbit, including absent sets. Choose $k-1-d$ previously unoccupied blocks uniformly without replacement and add one uniform vertex of each to obtain $T'$ of size $k-1$. A present $T$ forces $T'$ to be present. The following bounds on the fraction $\alpha$ present in the orbit use only that implication.

**If $z>0$**, start $k$ rows with one slot in each block. The $k-1-z$ block vertices of $T'$ are assigned injectively to rows uniformly. For each assignment remove the slot of the corresponding block in that row. Replace the removed slots with the $k-1-z$ surviving vertices of $G_0$ in a uniformly random order. Fill each column's surviving slots by a uniform bijection with the surviving vertices of that block. This partitions the board outside $T'$ into $z+1$ rows of type $F$ and $k-1-z$ rows of type $J$. If $T$ is present, at least one row must be missing, since the $s-k$ unused matching edges complete any board matching of $k+1$ traces to a forbidden matching of $s+1$. The random construction is invariant under the board permutations defining each type. Each row conditional on its type therefore has a uniform marginal within that type. Taking expectations gives
$$
 \alpha\le (z+1)f+(k-1-z)g. \tag{1}
$$

**If $z=0$**, the augmentation preserves the difference between size and width, so $T'$ misses $h+1$ blocks. Choose one of them uniformly as the reserved block, take its actual minimum $v$, and use the guaranteed edge $G_0\cup\{v\}$. Put one slot per block in each of $k-1$ remaining rows. A block containing $t>0$ vertices of $T'$ must lose $t-1$ slots. Each of the $h$ unoccupied blocks other than the reserved one needs an extra slot. Pair the $h$ removals bijectively with these $h$ additions and assign the pairs to distinct rows. In each assigned row replace the slot to be removed by a second slot in the block to be doubled. Choose these pairings and assignments uniformly, labelling repeated removal slots exchangeably. Fill each column's slots with a uniform random bijection of its available vertices. This partitions the remainder into $k-1-h$ rows of type $F$ and $h$ of type $D$. No row has two changes, and the reserved column contributes exactly one vertex to every row.

To bound each row marginal, first substitute a uniform vertex for $v$ in the reserved column. This auxiliary experiment is invariant under all board permutations, so a row conditional on its type has a uniform law on that type. Return to the actual minimum and condition on $T'$, the reserved column, the slot pattern and the other columns' assignments. The reserved entry of any one row now has mass $1/(k-1)$ at each nonminimum and zero at the minimum. In the auxiliary law it has mass $1/k$ at each vertex. All the conditioning data have the same distribution in both experiments. Thus every missing-row probability is at most $k/(k-1)$ times its auxiliary counterpart. The matching contradiction uses the actual minimum. Linearity of expectation gives
$$
 \alpha\le \frac{k}{k-1}\big((k-1-h)f+h\ell\big). \tag{2}
$$
Neither calculation conditions the sampling on $T$ being present.

## Summing the charges

Put $j=k-d\ge1$, $q=b/u$ and $a=k^2/u$. From the falling factorials in $w_{c,d}$,
$$
 w_{c,d}\le \frac{q^j(k-c)!}{j!\,u^h}.
$$
For fixed $j,h$, mark one point in each of the $c$ occupied blocks. There are $\binom kc k^c$ ways to do so, and at most $(c+1)(k-1)\le k^2$ locations for the remaining $h$ points, including $G_0$. Marking may overcount. Since $\binom kc(k-c)!\le k^{k-c}$, the total weight of candidate short sets with these parameters is at most
$$
 K\,\frac{q^j}{j!}\frac{a^h}{h!}. \tag{3}
$$
For $z>0$ also mark one point of $G_0$ in at most $k-1$ ways. The corresponding restricted total weight is at most
$$
 \frac{(k-1)K}{u}\,\frac{q^j}{j!}\frac{a^{h-1}}{(h-1)!},\qquad h\ge1. \tag{4}
$$

Write $E=(e^q-1)e^a$. The coefficient of $f$ in either (1) or (2) is at most $k$. Sum (3) over $j\ge1,h\ge0$ to bound the total $f$-coefficient by $kEK$. The $g$-coefficient occurs only for $z>0$ and is at most $k$, so (4) bounds its total by $kE(k-1)K/u$. The $\ell$-coefficient is at most $kh/(k-1)$. Since $\sum_{h\ge0}h a^h/h!=ae^a$, its total divided by the type $D$ weight $(k-1)^2K/(2u)$ is at most $2k^3E/(k-1)^3$. This is at most $kE$ for $k\ge5$, since $(k-1)^3/k^2\ge(4/5)^2(k-1)>2$. When $kE\le1$ each coefficient is covered by its own type's missing weight. Summing over boards proves the theorem.

If $u\ge2k^2$ and $q\le1/(2k)$, the exponential series gives $k(e^q-1)\le kq/(1-q)\le5/9$. Bounding the series for $e^{1/2}$ from its quadratic term by a geometric series of ratio $1/6$ gives $e^{1/2}\le 1+1/2+(1/8)/(1-1/6)=33/20$. The product is at most $11/12<1$.

## Exact five-uniform calculation

For $k=5$, enumerate nondecreasing occupancies $0\le t_1\le\cdots\le t_5$ of the blocks and $0\le z\le4$ with $1\le c=\#\{i:t_i>0\}$ and $d=z+\sum t_i<5$. If $m_v$ entries equal $v$, the orbit has size
$$
 N=\binom4z\frac{5!}{\prod_v m_v!}\prod_{i=1}^5\binom5{t_i}.
$$
Multiply $Nw_{c,d}$ by the three coefficients of (1) or (2). Sum over the 21 orbits and divide coordinatewise by the total type weights $3125,12500/u,25000/u$. Call the results the three normalized loads. Upper bounds of one on all three imply the clique formula. For fixed $s$, every term increases weakly with $b$, so use $b=1+\lfloor(s+1)/6\rfloor$.

For $138\le s\le503$ the exact coordinatewise maxima all occur at $s=143$. For $u=s-4\ge500$, one has $q\le(u+11)/(6u)\le511/3000$. Use the upper bound for $w_{c,d}$ from (3)'s derivation with $q=511/3000$. After normalization each term has a nonnegative power of $1/u$, since a nonzero $J$ or $D$ coefficient requires $h\ge1$. Evaluation at $u=500$ thus covers the entire tail.

| Load | Maximum for $138\le s\le503$ | Upper bound for $s\ge504$ |
|---|---:|---:|
| $F$ | $323349843/324690100$ | $9318693927777857/10125000000000000$ |
| $J$ | $268777/583975$ | $121688084161/281250000000$ |
| $D$ | $104701/747488$ | $357922203751/2700000000000$ |

All six entries are below one. At $s=137$, $b=24$, the exact $F$ load is $852742624/852114375>1$. This negative control locates a limitation of this particular certificate. The clique construction attains the bound throughout the certified range.

A second integer certificate treats all $s\ge138$ at once. For each of the six residue classes write $s=s_*+6x$ with $138\le s_*\le143$, so $b=1+\lfloor(s_*+1)/6\rfloor+x$. Let $(s)_i$ denote a falling factorial. Multiplying each normalized slack $1-L$ by $100000(s)_5$ clears denominators. The identity
$$
 (s)_5/\binom{s-c}{5-c}=(5-c)!(s)_c
$$
makes the scaled slack a polynomial of degree at most five in $x$. An $F$ term has degree at most $j+c=5-h$. The extra factor $u$ in the other two types raises the degree by at most one and requires $h\ge1$. For each of the 18 polynomials, the integer verifier enumerates labelled subsets directly and evaluates at $x=0,\ldots,5$. Every forward difference $\Delta^i P(0)$ for $0\le i\le5$ is positive, with minimum $10{,}192{,}320{,}000$ over all 108. Newton's identity $P(x)=\sum_{i=0}^5\Delta^iP(0)\binom xi$ proves positivity for every nonnegative integer $x$.

Run `python3 verify.py`, `python3 integer_certificate.py` and `python3 independent_verify.py` with the Python standard library. See [audit and prior work](AUDIT.md) for the verification scope.
