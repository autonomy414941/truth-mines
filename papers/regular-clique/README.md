# Clique on one regular degree class needs superlinear Boolean circuits

30 December 2026

## Statement

Write $N=\binom m2$. The input is the labeled simple graph on $m$ vertices, one bit per unordered pair. An exact nonuniform circuit may use any binary Boolean gates, unrestricted reuse and arbitrary depth. We ask if there is a clique of size at least $k$.

**Theorem.** There are constants $0<\rho<1$ and $\sigma>0$ with the following property. Fix $0<\epsilon<1/8$. For every sufficiently large $m$ and **every** pair of integers $d,k$ with

$$
  md\text{ even},\qquad \epsilon m\le d\le(1-\epsilon)m,\qquad
  (\log_2 m)^{1-\rho}\le k\le \min(d,m/2)-\epsilon m ,
$$

even circuits required to be correct only on $d$-regular inputs have size
$\Omega_\epsilon(N(\log N)^\sigma)$. The layout and $k,d$ may be known to the circuit designer.

In fact one may fix all adjacencies except a single rectangular array of disjoint two-by-two switches. Its row and column labels each come in pairs. Each cell independently chooses one of the two perfect matchings between a row pair and a column pair. There are $\Theta_\epsilon(m^2)$ cells. The fixed part of the graph and all label pairs are known in advance. The same lower bound holds with just one bit per cell as input.

The theorem uses the published simultaneous-list lower bound described in Section 1. The graph construction, degree completion and circuit reduction are unconditional finite statements. The sublogarithmic endpoint uses the stronger batch range of the published formal theorem. Section 6 derives the logarithmic regime from the printed batch range. No separation of complexity classes or full $N\log N$ lower bound follows.

### Consequences and scope

* Every stated promise is within the **one edge layer** of weight $md/2$. Any extension from that layer inherits the bound, including the monotone extension that outputs zero below it and one above it. The graph promise also gives the bound for independent set on the complementary degree $m-1-d$.
* The graph outside the varying rectangle may be frozen, so input entropy is concentrated in a highly structured part of the adjacency matrix. The proof permits the circuit to use negative information, equality of the degrees, and arbitrary sharing.
* The upper range has a natural boundary. A $d$-regular graph has clique number at most $d+1$. If $d<m-1$, its complement is regular of positive degree. Counting complement edges between an independent set and its complement bounds the size of the independent set by $m/2$. We leave an additive linear margin at these boundaries. We make no assertion for fixed $k$.
* The method transfers an existing explicit lower bound by a signed projection. It uses no large constructive property of random truth tables, relativizing class separation or algebraic oracle argument. It gives no general escape from the natural-proofs, relativization or algebrization barriers.

## 1. External input and normalization

Write $p=2^w$ and $h=2w$. The predicate $D_{w,t}$ is one iff **each** of $t$ named lists has no repeated record within that list. Each list contains $p$ records of $h$ bits, with independent bits throughout. Set $L=tph$.

We use the following consequence of the finite-field tensor-network theorem, over the two-element field. For some $\eta>0$, for all sufficiently large $w$, every $1\le t\le 2^{w^{1+\eta}}$ and every $s$-gate circuit computing $D_{w,t}$,

$$
 Lw^\eta\ \le\ 32(s+1). \tag{1}
$$

Here and below the predicate has one Boolean output. All lists can share gates. This quantifier on $t$ is important.

* [The matrix multiplication exponent is nine fourths, 24 November 2026](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf), Theorem 2.2, prints the range $t\le 2^w$. Its accompanying [formal theorem manyList_full](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L20-L24) gives the stronger range above and a lower bound $Lw^\eta$ for network size, measured in vertices plus external bits.
* [D. Weis, 25 November 2026](https://github.com/danielweis/list-distinctness-circuits/blob/main/paper.pdf), Lemma 3.1, Corollary 4.1 and Section 5, explains both the circuit conversion and this distinction between the ranges. The author reports a replay of the external developments. We inspected the published statements and did not independently rebuild those developments.

For clarity, (1) requires only an elementary upper bound on network size given a circuit. Delete unused gates. Every input is essential. To witness this for a particular bit, put a pair of records differing only there in one list and use distinct other records avoiding that pair. Flipping the chosen bit creates a duplicate. Use distinct records in all other lists. Thus the circuit has $L\le s+1$ by connectedness of the used graph. Give every gate its truth-table tensor with two inputs and one output. Supply all consumers of each signal by a tree of equality constraints and pin the circuit output to one. Even two uses by the same gate have different pins. At most $2s+1$ copy vertices suffice, since there are $2s+1$ consumer pins counting the output. Wires may also pass directly to a single consumer. To obtain the exact [network signature](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Network.lean#L59-L94), take the parallel product of these tables. Permute the input pins to put the external bits in list order first and the internal pins in the order of the corresponding output pins. Trace over the internal pins. This counts every table once and the port permutation and trace cost no vertices. Constants, if used, can be absorbed into a gate truth table on arbitrary repeated inputs. The list predicate is nonconstant. With the external bits fixed the internal evaluation before the pin is unique. The contraction equals the required indicator over the field. The vertex count plus the external bit count is at most $s+(2s+1)+1+L\le 4s+3$, well inside (1). Equivalently the same bound follows from the trivalent gate-and-copy construction in Weis. The argument uses no assumption on the value of the matrix multiplication exponent.

## 2. Put a batch into one clique test

Factor $t=ab$ and index the lists by $(i,j)\in[a]\times[b]$. Write $x_{ijue}$ for bit $e\in[h]$ of record $u\in[p]$ in that list. Use two independent sets of rows $(s,i,u)$ for $s=0,1$ and $h$ independent sets of choices $(e,j,z)$ for $z\in\{0,1\}$. There are $2ap+2bh$ vertices. Put in exactly these edges.

* Rows on different sides are adjacent if their $i$ indices agree and their $u$ indices differ.
* Choices from different positions are adjacent if their $j$ indices agree.
* A row and a choice are adjacent if $x_{ijue}=z$.

A clique of size $h+2$ has to occupy all $h+2$ sets. Thus it uses two different records of the same list and reads the same value from both records at every position. Conversely any collision supplies the two rows and one common choice per position. This proves the equivalence for all positive $a,b,p,h$. In fact the number of such cliques is twice the number of unordered colliding pairs within lists, adding over lists.

Each cell of the row-by-choice rectangle is one literal and each bit appears in four cells. Keeping the list name **split across the two sides** is what permits both dimensions to be linear in the vertex count when a list has subpolynomial size. A single list of this small size, even with optimal padding, would occupy a vanishing fraction of the input bits.

## 3. A degree-preserving construction for arbitrary graphs

Let $G$ be any graph on $n$ labels. First plant a disjoint edge on two fresh labels, putting $M=n+2$. Use four copies $A,B,C,D$ of the $M$ labels. Begin with all edges between $A\cup D$ and $B\cup C$. Fix one total order on the labels. For each edge $ij$ of the augmented graph with $i<j$ replace

$$
   A_i C_j,\quad B_i A_j \qquad\text{by}\qquad
   A_i A_j,\quad B_i C_j.
$$

Every pair of positions involved in these switches is disjoint from the positions of every other switch. Vertices may be shared. Each change preserves all degrees. Hence the result is $2M$-regular on $4M$ vertices and every output bit is a constant, a bit of $G$, or its complement.

**Lemma.** For $q\ge3$ the switched graph contains a $(q+2)$-clique iff $G$ contains a $q$-clique.

A clique using $D$ has at most three vertices. The layers $B,C$ are independent. Thus a $(q+2)$-clique must use at least $q$ vertices in $A$. Within $A$ the graph is precisely the disjoint union of $G$ with the planted edge. In the other direction, the two endpoints in $B,C$ of the edge copied from the planted edge are adjacent to each other and to all original vertices in $A$. Use them to extend any original clique.

A simpler two-copy construction fails. Put two copies of a graph on four vertices inside separate layers, using the complement of its adjacency matrix including the diagonal as cross edges. Take just the disjoint edges $01$ and $23$ as input. The result is 4-regular and has a four-clique using $01$ from one side and $23$ from the other, although the original is triangle-free.

For the rectangle in Section 2, order all rows before all choices. The two labels $A_i,B_i$ on the row side and $A_j,C_j$ on the choice side now support exactly one two-by-two switch for each position. **Let those switches vary independently.** The family remains regular and its exterior stays fixed. Substituting the four prescribed literals per list bit recovers our hard instances. Changing a single list bit changes exactly sixteen unordered edge bits. More generally graph Hamming distance on the projected family is exactly sixteen times list Hamming distance.

## 4. Arbitrary interior degrees and orders

Here we give a finite sufficient condition as well as its asymptotic range. Let $B$ denote a core of size $b_0$ that is $b_0/2$-regular, as in Section 3. Write $\ell$ for the desired increase in clique size. Add a clique $C$ of $\ell$ vertices completely joined to $B$. Add $x=m-u$ further vertices $X$, where $u=\ell+b_0$. Each vertex of $C$ still needs $r=d-u+1$ neighbors in $X$, and each vertex of $B$ needs $s=d-\ell-b_0/2$. Suppose $0\le r,s\le x$.

Cycle through $X$ in a fixed order, first assigning $r$ consecutive slots to each vertex of $C$, then $s$ slots to each vertex of $B$, never resetting the cursor. All degrees into $C\cup B$ from $X$ differ by at most one. **Every** vertex of $X$ misses at least

$$
  L_0=\left\lfloor \frac{\ell(x-r)}{x}\right\rfloor
     =\left\lfloor \frac{\ell(m-d-1)}{x}\right\rfloor
$$

vertices of $C$. We must insert $E=(xd-\ell r-b_0s)/2$ edges inside $X$. This is an integer by the parity of $md$ and regularity of the core. The residual degree requirements differ by at most one.

### Almost regular with a bounded clique number

Assume $x\ge7$ and $E\ge0$. Label $X$ temporarily by residues modulo $x$. For every $1\le j<x/2$ the edges of cyclic offset $j$ are a 2-regular graph with $x$ edges. Reserve one Hamilton cycle of long offset. Use $(x-1)/2$ for odd $x$, $x/2-1$ for $4\mid x$, and $x/2-2$ for $x\equiv2\bmod4$. Each offset is coprime to $x$, since any common divisor divides respectively $1,2,4$ and in the even cases the offset is odd.

Write $E=tx+z$ with $0\le z<x$. Use the $t$ largest available offsets other than the reserved one, assuming there are that many. If $2z\le x$, add a matching of size $z$ from the reserved cycle. Otherwise add the cycle with a matching of size $x-z$ removed. The final degrees differ by at most one. Their sum is $2E$, so their multiset agrees with the residual requirements. Relabel accordingly, independently of the internal edges of the core.

Let $g$ be the smallest of the reserved and used offsets. Distinct clique vertices in $X$ are separated by circular distance at least $g$, so at most $\lfloor x/g\rfloor$ can occur in one clique. Whenever

$$
      L_0\ \ge\ \lfloor x/g\rfloor , \tag{2}
$$

the largest clique size grows by exactly $\ell$. Indeed, using any vertex of $X$ loses at least $L_0$ vertices of $C$, which offsets all possible gains in $X$. The lower bound uses $C$ together with a largest clique in $B$. The entire completion outside the core is fixed.

### Checking the slack

Take $b_0\le\epsilon m/4$, $\ell\le\min(d,m/2)-\epsilon m$ and $\ell\to\infty$ uniformly in the parameters of the theorem. Then $x\ge m/2$, $m-2u\ge 3\epsilon m/2$, and $0\le r,s\le x$ for large $m$. The average required degree $R=2E/x$ satisfies

$$
 \begin{aligned}
 xR&=(m-2u)d+u^2-\ell-b_0^2/2,\\
 x(x-R)&=(m-d)(m-2u)+\ell+b_0^2/2.
 \end{aligned}
$$

Both quantities are at least $\epsilon^2m^2$ for large $m$. Thus $\epsilon^2 x\le R\le (1-\epsilon^2)x$. There are enough offsets, and $g\ge x/2-t-3\ge\epsilon^2 x/2-3$. The right side of (2) stays bounded in terms of $\epsilon$, while $L_0\ge\ell(\epsilon-1/m)-1$ grows. No conditions on the residues of $m$ or $d$ remain beyond the required parity.

## 5. Parameter choice and gate count

Pick $\alpha=1/(1+\eta)$ and choose any $\theta\in(\alpha,1)$. Take

$$
 \rho=1-\theta,\qquad \sigma=\alpha\eta,\qquad
 w=\lceil(2\log_2 m)^\alpha\rceil,\qquad M=\lfloor\epsilon m/16\rfloor.
$$

In particular, $w=o((\log m)^\theta)$, $2^w=m^{o(1)}$ and $2^{w^{1+\eta}}\ge m^2$. Set $a=\lfloor M/(8p)\rfloor$ and $b=\lfloor M/(8h)\rfloor$. For sufficiently large $m$ these are positive, $ab\le m^2$, and

$$
   M/16\le ap,bh\le M/8,\qquad
   L=abph\ge M^2/256 .
$$

Pad the rectangle with isolated vertices to order $M-2$. With the planted edge, Section 3 yields a $2M$-regular core on $b_0=4M$ vertices whose threshold is $k_0=h+4$. Use $\ell=k-k_0$ in Section 4. It grows uniformly to infinity, and all the slack requirements hold. The resulting graph contains a $k$-clique iff $D_{w,ab}=0$.

Given any $s$-gate detector valid on the stated promise, substitute the signed projection. At each wire remember a unary map of an available bit. Compose the two maps into the truth table of the next binary gate. A final gate can apply the output map and negate the answer, even if the output was an input wire. The resulting circuit for $D_{w,ab}$ has $s+1$ gates. The same reasoning works when the detector sees only the switch bits. Inequality (1) gives

$$
    M^2 w^\eta \le 8192(s+2).
$$

This proves the theorem. All constants are uniform in $k,d$ in the stated ranges. The parity condition is essential for the promise to be nonempty.

### Direct finite half-degree version

For $m=4M$, a simpler construction dispenses with the completion. Before Section 3 join the rectangle to a clique on $k-(h+4)$ vertices, then add isolated labels. It suffices that

$$
 h+4\le k,\qquad
 2ap+2bh+k-(h+4)+2\le M .
$$

This is the exact signed projection checked in the formal package. The estimate there uses the looser constant $32768$ in place of $8192$. It suffices to have $16\cdot 2^w\le M$, $M^2\le 2^{w^{1+\eta}}$ and $2w+4\le k\le M/2$.

## 6. A check using only the printed batch range

One can avoid the stronger formal batch range at logarithmic $k$. With $M=\lfloor c m\rfloor$ for sufficiently small fixed $c>0$, take $w=\lfloor\log_2(M/16)\rfloor$ and keep the choices of $a,b$ in Section 5. Then $M/32<p\le M/16$, $a<4$, $b\le M/(16w)$ and $ab\le p$ for large $m$. Hence the printed bound applies. For $k\ge 2\log_2 m-O(1)$ the number of extra vertices $\ell=k-2w-4$ can be made larger than any fixed constant needed for (2) by decreasing $c$. This includes $k=\lceil\log_2(N+1)\rceil$.

For $k\ge c_1\log_2 m$ with any fixed $c_1>0$, group a constant $q>4/c_1$ consecutive bits into a symbol, padding the last one by zeroes. There are $h'=\lceil 2w/q\rceil$ choice classes of $2^qb$ vertices each. Use $b=\lfloor M/(8\cdot 2^q h')\rfloor$ and the same row count. The graph fits, $ab\le p$ and $L=\Theta_{c,c_1}(m^2)$. Each row-choice test is an equality to a fixed symbol, so preparing all switch inputs takes $O_{c_1}(m^2)$ binary gates. This additive cost is absorbed by the superlinear lower bound. The stronger signed projection of Section 5 already covers this range when one uses the formal batch theorem.

## 7. Relation to prior work and verification

The starting comparison is [J. Ren, *Superlinear circuit lower bounds for graph three-colorability*, 27 December 2026](https://arxiv.org/abs/2612.43459v1), Theorem 1 and Corollary 4. Ren arranges records in a rectangular array and uses degree-preserving two-by-two interchanges to fix a labeled degree sequence. The question there about **regular three-colorability** remains distinct. Here we encode a rectangle of **independent lists**, reduce collision directly to a specified clique size, and force all degrees to be equal. The low clique threshold uses the large allowed batch. We do not assume priority over independent work.

The finite projection at degree $m/2$, gate transfer and arithmetic implication from (1) are checked in [RegularClique](../../TruthMines/Results/RegularClique/README.md). Sections 1, 4 and the asymptotic parameter choices here are written arguments. The published external list bound is not included in the local proof dependency graph. The finite [checks](check.py) cover all 8,708 tables of five indicated shapes, all 1,100 labeled graphs through five vertices for the degree and core tests, full enumeration of the smallest lifts, and 96 paired degree completions. At $(m,d,b_0,\ell)=(171,128,20,25)$ the finite sufficient test (2) reads $8\ge9$ and fails. This cautions against dropping the slack condition at small sizes. It does not furnish a counterexample to the asymptotic theorem.
