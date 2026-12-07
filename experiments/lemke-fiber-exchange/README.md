# A fiber-exchange bound for the Lemke square

**Theorem.** Let $L_1$ be the original eight-vertex Lemke graph. Every placement of **71 pebbles** on $L_1\square L_1$ can reach any specified vertex. Consequently
$$
                    64\leq\pi(L_1\square L_1)\leq 71 .
$$
The upper bound applies to all 64 roots and all support sizes. For the lower bound, put one pebble at every vertex except the root. No move is possible. Graham's conjecture predicts equality at 64.

The previous all-root upper bound was 78. Uyar's supplementary certificates give 64 at 27 labelled roots and at most 76 at every root except $(2,2)$ in the paper's one-based numbering. The new certificate halves the gap from 14 pebbles to seven. In the one-based root orbits $(1,2),(1,5),(2,2),(2,5),(5,5)$, the previous certified upper bounds were respectively 73, 72, 78, 76 and 74. Each of the five is now at most 71. [Uyar's manuscript and certificates](https://doi.org/10.5281/zenodo.24765088)

## Reusable core & next barrier

A row can both supply its assigned demand and export surplus pebbles through one chosen vertex. Record a **signed** upper bound on the number it must import. Different donor rows can then pay for the same winning delivery pattern through a common hub. Formula (1) below turns each such settlement into an integer inequality for every losing placement. Applying the inequalities in both coordinate directions retains information lost by bounding the rows separately.

The proof forgets where some pebbles sit within a row and tests one hub at a time. A feasible solution of these relaxed inequalities need not be an actual losing placement. To prove the predicted value 64, one must also exclude losing configurations of size 64. Recording how much a row can export after each *particular* delivery would keep information discarded by the scalar bound $B(m,t)$.

## Rooted budgets

A move deletes two pebbles at a vertex and places one on a neighbor. A placement *wins* at $r$ if some sequence brings a pebble to $r$. We use zero-based factor labels. The edges are
$$
01,\ 12,\ 23,\ 34,\ 45,\ 56,\ 60,\ 25,\ 27,\ 36,\ 46,\ 47,\ 67 .
$$
These are the edges of $L_1$ in the published numbering shifted down by one. Transpositions of the twins $3,5,7$ in either factor, together with coordinate interchange, cover all 64 roots using the 21 unordered pairs from $\{0,1,2,3,4,6\}$. [Published graph definition](https://github.com/aliuyar1234/verified-combinatorics/tree/53f9cc7a50b6ce0a482190250e4e9317190caa9e/34-graham-pebbling)

Write $D_{ij}=2^{\operatorname{dist}(i,j)}$. A packet of $D_{ij}$ pebbles at $i$ suffices for one delivery to $j$ along a shortest path. At each factor target $a$, the verifier enumerates the losing downset from zero by adding one pebble at a time. It decides each candidate by examining all legal moves, each of which decreases mass. Every loser is reached because losing is downward closed. This gives the maximal losers $U_a$, the componentwise minimal winners $W_a$, and maximum losing mass 7. In particular, any eight pebbles in one row can deliver one pebble to any specified port.

Fix a square root $(a,c)$ and suppose $x$ loses there. In row $i$, let its *native yield* be the greatest number deliverable to $(i,c)$ using only that row. The eight yields together must lose at $a$ in column $c$. Thus they are dominated by some $u\in U_a$. Column yields are likewise dominated by some $v\in U_c$. The two assertions concern separate hypothetical sets of moves. Their inequalities both constrain the original placement. The stabilizers of $a,c$ sort the twin coordinates of the two budgets independently. At a diagonal root we may also impose $u\leq_{\rm lex}v$. This gives 2,145 pairs over the 21 roots. A candidate losing placement satisfies
$$
 x_{ij}<\min\{(u_i+1)D_{jc},(v_j+1)D_{ia}, D_{ia}D_{jc}\}.
$$
It suffices to rule out mass exactly $N=71$, since one may discard excess pebbles.

## Exchanging through a hub

In each row use the same port $p$, chosen as the first vertex farthest from $c$. Write $e_i=x_{ip}$ and $m_i=\sum_{j\ne p}x_{ij}$. For demand $t$, let $B(m_i,t)$ be a constructive upper bound on the additional port stock needed *before* counting $e_i$. A negative bound means the row can deliver the demand and leave that many pebbles in surplus at the port. The construction below makes this interpretation valid also when $B\leq e_i$.

Choose any $b\in W_a$ and hub row $h$. Put $g_i=B(m_i,b_i)-e_i$, $d_i=D_{hi}$, and
$$
 F_d(g)=
 \begin{cases}
 dg & g\geq0,\\
 -\lfloor(-g)/d\rfloor & g<0 .
 \end{cases}
$$
Then every losing placement satisfies
$$
                         \sum_i F_{d_i}(g_i)\ \geq\ 1. \tag{1}
$$
Indeed, a row with $g_i\leq0$ can reserve its demand and send $\lfloor(-g_i)/d_i\rfloor$ pebbles to the hub in column $p$. Collect these first. A row with $g_i>0$ can then be supplied with $g_i$ port pebbles at a cost of $d_i g_i$ at the hub. A sum at most zero pays every bill. Each shortest-path transfer uses a disjoint packet even when it passes through another row's port. The completed row demands form $b$ in column $c$, so the target is reached. The argument also holds with rows and columns exchanged.

### Computing the port bounds

For a fixed target and port, split the seven off-port piles into pure packets of size $D_{jc}$ and residues $0\leq y_j<D_{jc}$. Each packet makes one delivery. In a residue with $e$ available at the port the verifier computes the states that pack $t$ disjoint members of $W_c$. For $t=0$ all states qualify. For each $w\in W_c$ with $w_p\leq e$, shift the qualifying states for $(t-1,e-w_p)$ by $w$ off-port and take their union, clipping each shifted coordinate to its own residue range. A mixed-radix bit mask implements this finite recurrence. Disjoint witnesses can be played sequentially with their own stocks.

Let $G(t,e)$ bound the greatest off-port mass that can still fail this packet test. Start with the largest mass of a failing residue, or $-1$ for the empty set. For $1\leq s<t$, a stock containing $s$ extracted packets contributes at most $s\max_{j\ne p}D_{jc}+G(t-s,e)$ when the remaining failure set is nonempty. Take the maximum of these candidates. With $t$ packets success is immediate. For $e\ge tD_{pc}$ no failure is possible. Thus $K(m,t)=\min\{e:G(t,e)<m\}$ always suffices. Set $K(m,0)=0$.

Choose any $s\leq\lfloor m/8\rfloor$, split off $s$ disjoint groups of eight off-port pebbles, and make $s$ pebbles at the port. This yields the signed bound
$$
                    B(m,t)=\min_s \bigl(K(m-8s,t)-s\bigr).
$$
Playing the $s$ groups first gives $e+s$ port pebbles. When $e+s\ge K(m-8s,t)$, the row keeps the difference for export after reserving the necessary port stock. Every row of native budget $q$ must satisfy $B(m,q+1)>e$, for **each** choice of port. The certificate evaluates (1) at its chosen exchange port and uses these necessary stock conditions at other ports as well.

### Prices on native deliveries

For nonnegative integer prices $P_j$, split all eight piles into pure packets and residues, here including the port. If the residue packs exactly $k$ disjoint winners, at most $q-k$ pure packets can appear at native budget $q$. The residue is bounded componentwise by a maximal residue $y$ failing to pack $k+1$ winners. Consequently
$$
 P\cdot x_{\rm row}\ \leq\
 \max_{0\le k\le q}
 \left[(q-k)\max_j D_{jc}P_j+
        \max_{y\ {\rm failing}\ k+1} P\cdot y\right].
$$
One may stop after the first level at which all residues fail. The maxima over residues use the same finite packing recurrence as the port computation. To find a price at a fractional candidate, take the convex hull of the vectors $y+(q-k)D_{jc}e_j$ in this maximum, and its componentwise downward closure. A separating nonnegative normal gives a candidate price. The verifier evaluates the support bound again for the resulting integer vector. This permits arbitrary relative prices on the eight sites.

## Weights with a rooted core

A certificate weight $w$ has $w_r=0$. The root and all vertices of peak weight $M>0$ induce a core $H$. Every positive nonpeak vertex has a neighbor of at least twice its weight. Process these vertices in increasing weight, pushing pairs to their higher neighbor until at most one pebble remains at each. Moves preserve or increase the weighted stock. If $H$ can reach its root from every placement of $|H|$ pebbles, a losing configuration ends with at most $|H|-1$ in the core. Therefore $w\cdot x\leq\sum_z w_z$.

For cores of at most eight vertices the verifier checks the rooted property by full losing-downset exploration. The other cores are prisms $K_2\square H_0$ with $|H_0|=n\leq8$. It first checks the same rooted property on $H_0$. Write $y$ for the far layer in a placement of $2n$ pebbles. If $y$ delivers two to the opposite copy of the root, a transverse move finishes. If $|y|+\#\{j:y_j\text{ odd}\}\leq2n$, sending $\lfloor y_j/2\rfloor$ across at each site leaves at least $n$ in the root layer. For the remaining case a far layer unable to deliver two contains at most one pure packet. The verifier enumerates every such candidate by residues and a possible single packet, pairs it with every losing root-layer stock of complementary mass, and checks the full prism by legal-move recursion. This supplies an independent proof for each weight used.

## Reading the integer certificate

Each root record stores its validated weight bank and one binary tree for every canonical pair $(u,v)$, in sorted order. A cut partitions the integer interval of a cell or a row/column total at $k,k+1$. An empty-domain leaf checks that the relevant port stocks cannot occur. Every other leaf contains a positive scale $S$, positive integer multipliers on weight and exchange inequalities, and prices attached to the 16 lines. The port prices $\alpha m+\beta e$ may be signed.

For each line and port, maximize the specified price plus its assigned terms $kF_d(g)$ over the finite stock domain. Include any native price bound. Summing these bounds and using (1) subtracts at least one copy of each exchange multiplier $k$, for any losing placement. Adding the weight bounds now gives $w\cdot x\leq A$ for the resulting vector of coefficients $w$. For the box $\ell\leq x\leq H$, the final check is
$$
 \left\lfloor\frac{A+\sum_z(S-w_z)
       \begin{cases} H_z & w_z<S,\\ \ell_z & w_z\geq S\end{cases}}{S}\right\rfloor<N .
$$
The numerator bounds $S\sum_z x_z$. This contradiction at every leaf proves the theorem.

Some core weight vectors were selected from Uyar's public certificate bank and some are shortest-path weights. Every selected vector, its fringe and its rooted core are checked from the graph. Numerical optimization only proposed the integer multipliers. The proof executes entirely with integer operations. [Upstream certificates at the inspected revision](https://github.com/aliuyar1234/verified-combinatorics/tree/53f9cc7a50b6ce0a482190250e4e9317190caa9e/34-graham-pebbling/search/certificates)

## Replay

From the repository root run

~~~sh
python3 -E -B -O experiments/lemke-fiber-exchange/verify_exchange.py
~~~

The verifier reads the included compressed JSON, recomputes the factor tables, checks every core, and visits all 7,643 leaves across 2,145 budget pairs and 21 root representatives. Negative controls exercise a false port quote, a missing budget case, an invalid fringe, and erased dual coefficients. Two additional checks replay the two-delivery port bound against legal moves and compare zero-yield prices with the independently enumerated maximal losers. Inputs and arithmetic use the Python standard library. The primary-source comparison and both dated searches are in [prior-work.md](prior-work.md).
