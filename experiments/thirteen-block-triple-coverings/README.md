# Triple coverings and the strict bound of $21/11$

The [strict fractional bound and replay instructions](support-links.md)
give **$11v<21k$** for any triple covering with at most thirteen blocks,
and hence $C(2k-c,k,3)=14$ for $c\ge2$ and $k\ge11c$. At offset three
this adds the four block sizes $33,34,35,36$, starting with **$C(63,33,3)=14$**.

The maximum fractional density now lies in $[17/9,21/11)$.

## Earlier bounds

The [support price certificates](support-prices.md) improve the fractional
upper bound to **$23/12$** and give $C(2k-c,k,3)=14$ for $c\ge2$ and $k>12c$.
Run `python3 -E -B -O verify_support_prices.py` from this directory.
The [intersection count proof](../../TruthMines/ThirteenBlockTripleCoverings/README.md)
gives $25/13$ entirely in Lean.

## Earlier bound of $52/27$

Let \(C(v,k,3)\) be the least number of \(k\)-subsets of a \(v\)-set that cover every triple, where \(v\ge k\ge3\). **Every covering with at most thirteen blocks satisfies \(27v<52k\).** Consequently
\[
 C(2k-c,k,3)=14\qquad(c\ge2,\quad 2k\ge27c).
\]
At offset three the sufficient condition falls from \(k\ge59\) to \(k\ge41\), giving **\(C(79,41,3)=14\)** at the new endpoint. For arbitrary offsets \(c\ge3\), Gardiner’s published uniform sufficient condition was \(k\ge25c\). The upper bound uses the affine-plane construction in his proof. [Gardiner, Theorem 1 and §8](https://github.com/renidrag/covering/blob/26628d5f9a21b4262aa6b540163e37c87041d97f/coverings/2k-minus-c-k-3/proof.md) · [Prior results and scope](sources.md)

## Reusable core & next barrier

Encode each point by the subset of the thirteen block labels containing it. The bound holds for arbitrary nonnegative weights on any family of such subsets in which every selection of one, two or three members has a common label. With each label allowed total weight one, the maximum possible total weight lies in \([17/9,52/27)\). There are finitely many support families, and each has a compact feasible polytope, so a maximum exists. The lower endpoint comes from a thirteen-block design on seventeen points. [Rodriguez Martin’s construction in the Gordon archive](https://doi.org/10.5281/zenodo.19735294)

The reduction at \(52/27\) forces exactly seven types of degree six and six of degree seven. The seven smaller supports meet pairwise in three labels, apart from at most one exceptional pair. Counting how often a degree-seven support must *omit* each label eliminates every such profile. The remaining interval after the newer certificates is $[17/9,23/12]$. Lowering the trial ratio weakens the deficit estimate that limits the number of exceptional pairs.

## Fractional obstruction

Write \([13]\) for the available labels, allowing unused labels. The supports in an ordinary covering have the common-label property above because any set of at most three points extends to a triple. Their multiplicities divided by \(k\) give a feasible weighting with total \(v/k\).

Suppose some support family has a feasible weighting of total at least \(52/27\) with unit label capacities. Scale the capacities to \(K=27/2\) and maximize total weight on that family. Each support is nonempty, so the feasible polytope is bounded. At a maximizing vertex at most thirteen weights are positive. Indeed, more positive columns admit a nonzero kernel vector on all thirteen load equations, giving feasible perturbations in both directions. Scale the maximizing weights down to total exactly \(V=26\) and discard zero weights. The common-label property survives. Gardiner describes this support compression. The estimates below exploit the normalization \(2K-V=1\). [Gardiner, fractional support polytope](https://github.com/renidrag/covering/blob/26628d5f9a21b4262aa6b540163e37c87041d97f/coverings/2k-minus-c-k-3/sources.md)

**Degree floor.** Fix a type of weight \(w\). Its \(d\) incident blocks, after removing that type, cover all pairs of remaining types. Each has capacity \(K-w\). If \(d\le5\), some remaining type belongs to at most two of these blocks, since \(3(V-w)>5(K-w)\). The blocks through this second type and the fixed type cover the full mass. Since \(K<V\), covering the full mass takes both blocks. Call them \(A,B\). The two exclusive parts of their union each have mass at least \(V-K\). Every pair across these parts must share one of the at most three other blocks through the fixed type. Each such block covers cross-pair mass at most \((K-w)^2/4\) by the arithmetic-geometric mean inequality. This contradicts \(4(V-K)^2>3K^2\). Thus every type has degree at least six.

If the weights of two distinct types sum to more than one, any two blocks through them have union weight strictly below \(2K-1=V\). Their common blocks must cover all the mass, so they share at least three. Call types of weight \(>1\) heavy. A heavy type of weight \(w\) and degree \(d\) therefore satisfies \(dK\ge dw+3(V-w)\). This forces \(d\ge7\), and for \(d=7\) gives \(4w\le K+3\).

**Five-heavy bound.** Consider two degree-seven heavy types of weights \(a,b\). If they share at least four blocks, the preceding count strengthens to \(4a+b,4b+a\le K+3\). If they share exactly three, the three blocks cover all \(V\) and count the two types three times, giving \(2(a+b)\le3K-V=K+1\). Thus every pair has total at most \(A=(K+1)/2=29/4\). A pair sharing at least four has total at most \(F=2(K+3)/5=33/5\).

Any five degree-seven heavy types have total
\[
 B\le 3A/2+F=699/40 .
\]
Otherwise every pair has weight \(>F\), since the other three have total at most \(3A/2\). All ten pairs then share exactly three blocks. If the largest weight is \(u\), the other four are at most \(A-u\) each, so \(B-u\ge4(B-A)/3>K\). Here \(3A/2+F>A+3K/4\). No block can contain four of the five. The ten triples consequently require ten different blocks. For each pair the three choices of third type already use its three common blocks. Every remaining block thus contains at most one of the five types. Their total number of incidences is at most \(30+3=33\), contradicting \(5\cdot7=35\).

**The only remaining weight pattern.** Let \(h,H\) be the count and total weight of heavy types. At most \(13-h\) light types of weight at most one give \(H\ge13+h\). The minimum degree charges \(6V+H\) against capacity \(13K\). The remaining allowance is
\[
 E=13K-6V-H=K+6-H\le 13/2-h .
\]
Thus \(h\le6\). A heavy type with degree at least eight costs its full weight from \(E\). For \(h\le4\) one gets \(H\le h\max\{(K+3)/4,13/2-h\}<13+h\). For \(h=5\), \(E\le3/2\). At most one heavy type can have degree above seven. With one such type \(H\le3/2+2A<18\). With none, the five-heavy bound gives \(H<18\). This leaves \(h=6\), when \(E\le1/2\) forces every heavy type to have degree seven. Each has weight at least \(19-699/40=61/40>3/2\).

The light mass is at least \(V-(K+6)=13/2\), so exactly seven light types occur. Write \(D=\sum_i(1-w_i)\) over these types. Then \(H=19+D\), \(E=1/2-D\), and \(0\le D\le1/2\). Each light type has weight at least \(1-D>E\), hence degree exactly six. Any two light weights sum to at least \(2-D>1\), so every pair involving a light type shares at least three labels. Write \(\mu_{ij}\) for the number of labels shared by types \(i,j\). Summing excess intersections at light type \(i\) yields
\[
 \sum_{j\ne i}(\mu_{ij}-3)w_j\le6K-6w_i-3(V-w_i)=3(1-w_i).
\]
The right hand side is at most \(3/2\), less than the weight of each heavy type. A light and a heavy type therefore meet in exactly three labels. If two lights meet in at least four, the deficits \(\delta_i=1-w_i,\delta_j=1-w_j\) obey \(3\delta_i+\delta_j\ge1\) and \(\delta_i+3\delta_j\ge1\). Their sum is at least \(1/2\), exhausting \(D\). Both deficits must equal \(1/4\), the intersection has size four, and every other pair of lights has intersection three.

**Column exclusion.** At a label lying in \(a\) light supports the light mass is at least \(a-D\). Heavy types omitting this label must have total weight at least \(H-K+a-D=11/2+a\). One heavy weighs at most \(33/8\), two at most \(A\), and three at most \(3A/2\). Hence the label must occur in at least
\[
 2+\mathbf1_{a\ge2}+\mathbf1_{a\ge6}
\]
of the six heavy complements. Each complement has six labels, so these demands sum to at most 36. Moreover at each label there must be at least the demanded number of distinct candidate complements. To find them the verifier enumerates degree-seven supports meeting every light in three labels and meeting every light-pair intersection, then complements them.

Enumerate both intersection cases as follows. Label the first six-set \(\{0,\ldots,5\}\). For overlap \(j=3\) or \(4\), take the second six-set to contain the first \(j\) labels of the first set and the first \(6-j\) labels outside it. In the exceptional case choose that exceptional pair first. Each of the five future rows has intersection three with every earlier row and meets every earlier pair intersection.

At each extension, partition the thirteen coordinates by their membership in the preceding ordered rows. Permuting within any class fixes all those rows. Therefore it suffices to take a prefix of each class when adding a row. The six candidate heavy complements and the unchosen light rows all have size six and intersection three with every chosen row. They are distinct because each heavy complement intersects every light row in three labels, and each light row has six labels. Prune only when fewer than the required number of candidates remain. At depth seven discard a complement if its degree-seven support misses an earlier pair intersection, and apply the preceding column demands.

The enumeration reaches 26,880 ordinary leaves and 60 exceptional leaves. All fail. Omitting the column demands leaves all 26,880 ordinary leaves with at least six candidate complements. These counts are branches of the enumerator and may include isomorphic profiles. This rules out the assumed total weight and proves the strict inequality.

## Fourteen-block attainment

Write \(k=4a+j\), \(0\le j<4\). Take the fourteen affine planes of \(\mathbb F_2^3\) and replace each point by a fibre initially of size \(a\). For \(j=0\) subtract one at each of two points. For \(j=1\) retain the initial sizes. For \(j=2\) add one at each of two points. For \(j=3\) add one at each of \(0,e_1,e_2,e_3\). The total is \(2k-2\) in all four cases. Every plane has load at most \(k\), since the four affinely independent points in the last case cannot lie in one plane. Every set of at most three base points lies in an affine plane. Restrict to \(2k-c\) points and pad each lifted plane to size \(k\). The hypotheses ensure \(a\ge1\) and \(2k-c\ge k\). The lower bound now gives equality because \(27(2k-c)\ge52k\) is exactly \(2k\ge27c\). [Gardiner, Proposition 11](https://github.com/renidrag/covering/blob/26628d5f9a21b4262aa6b540163e37c87041d97f/coverings/2k-minus-c-k-3/proof.md#8-attainment-a-known-witness-and-weighted-affine-planes)

## Replay

Run the verifier from this directory using Python 3.10 or later.

~~~sh
python3 -E -B -O verify_density.py
~~~

The standard-library verifier generates every candidate from thirteen-bit subsets and uses exact rational arithmetic for the weight comparisons. It checks the signed fibre sizes for all four residues of \(k\), verifies the seventeen-point example, and constructs fourteen blocks of size 41 on 79 points and checks all 79,079 triples. Negative controls suppress the column demands, delete an affine plane, and move the four extra fibres into one plane.
