# Uniqueness of cyclic arrangements maximizing the number of complete cells

Let $C_d(n)$ be the number of full-dimensional cells having a facet on every pseudohyperplane in the cyclic arrangement of $n$ pseudohyperplanes in real projective $d$-space. For $2\le d\le4$ and every $n\ge d+1$, the cyclic arrangement is the **unique maximizer up to combinatorial isomorphism**, among all essential arrangements of $n$ distinct pseudohyperplanes. This proves Conjecture 4.4 of Hernández-Ortiz, Knauer, Montejano and Scheucher in these dimensions. Their finite classifications are inputs to the proof. The new step is propagation of the equality case to arbitrarily many elements. [Conjecture and finite classifications, §§3–4](https://arxiv.org/pdf/2303.14212)

## Reusable core & next barrier

Equality in the deletion–contraction bound forces equality in *every* deletion. Each cyclic deletion has an intrinsic circular order. Their common restrictions determine a single order on the ground set, in which all basis signs come from one alternating chirotope up to reorientation. A separate short-circuit argument makes the equality classification strict for nonsimple arrangements.

In dimension five the lower-dimensional numerical bound needed for propagation is known. A proof that the cyclic arrangement uniquely attains the maximum **176** for simple arrangements of eleven pseudohyperplanes would therefore prove uniqueness and the numerical bound for every $n\ge11$. The eleven-element assertion remains open. For the stronger conjecture including $6\le n<11$, the finite cases below eleven also enter the reduction.

## Signed cells and the counting inequality

Use the rank $r=d+1$ oriented matroid $M$ of an arrangement. In the topological representation, a labeling and a choice of positive sides on the double cover determine the signed covectors of the cells. Relabeling or exchanging sides gives a permutation or reorientation. Conversely an arrangement isomorphism lifts to the spherical double cover ($d\ge2$), transports the pseudohyperplanes and these choices, and identifies the resulting covectors. Thus the projective type is encoded by the oriented matroid up to relabeling and reorientation. Simple arrangements correspond to uniform oriented matroids. Write $a(M)$ for the number of full sign vectors $T$ that are topes and for which every single-coordinate flip is also a tope. To see the facet criterion even in a nonsimple arrangement, a facet supported on $e$ has the signs of $T$ with just coordinate $e$ zero: distinct pseudohyperplanes give no parallel elements or loops. Composing this facet covector with $-T$ produces the tope obtained by flipping $e$. Conversely, elimination between a tope and its $e$-flip produces the covector with just that zero; its zero set has rank one, so it is a facet. Antipodal topes project to the same cell, giving exactly two lifts. Let $A_{r,n}$ be the alternating oriented matroid, with positive chirotope on all increasing $r$-tuples in its defining order. Its projective arrangement is cyclic. Roudneff’s cyclic count in the stable range has the following form. [Hernández-Ortiz et al., §1](https://arxiv.org/pdf/2303.14212)

$$
a(A_{d+1,n})=2C_d(n),\qquad
C_d(n)=\sum_{j=0}^{d-2}\binom{n-1}{j}\quad(n\ge2d+1).
$$

For uniform $M$ in the range $n\ge r+2$, and any element $e$, the standard deletion–contraction inequality is

$$
a(M)\le a(M\setminus e)+a(M/e).
\tag{1}
$$

Indeed, forgetting $e$ maps complete topes into complete topes of the deletion, as restriction preserves full covectors and commutes with flips outside $e$. Each image has one or two lifts. For a double image $t$, the two lifts differ only at $e$, so covector elimination gives $(t,0)$, with zero at $e$. For each $j\ne e$, flipping $j$ in both lifts again gives two topes differing only at $e$, hence gives $(t^{j},0)$ by elimination. Thus $t$ is a complete tope of the contraction. Counting the image and then the double images proves (1). This is the $k=1$ instance of the deletion–contraction bound for neighborly reorientations. [Hernández-Ortiz, Knauer and Montejano, §3.3](https://arxiv.org/pdf/2306.00414)

## Recognizing an alternating reorientation class from deletions

**Lemma.** Suppose $M$ is uniform of rank $r\ge3$ on $n\ge r+4$ elements. If each one-element deletion is alternating up to its own permutation and reorientation, then $M$ is alternating up to permutation and reorientation.

*Proof.* On a labeled alternating configuration of $m\ge r+2$ elements, its order around a circle, up to reversal, is intrinsic. Call a pair $i,j$ inseparable when $X_i X_j$ has a fixed sign over all signed circuits containing both. Membership in this graph survives any reorientation. In defining order the signs on every circuit of size $r+1$ alternate. For consecutive elements, including the last and the first, their sign product is constant. For a nonconsecutive pair, choose $u,v$ on opposite open arcs between $i,j$, and choose another $r-2$ elements outside $\{i,j,u,v\}$. The two circuits consisting of $i,j$, those $r-2$ elements and either $u$ or $v$ give opposite products. Thus the graph is the circle itself. This is the alternating case of the inseparability characterization in Cordovil–Duchet. [Proposition 5.10](https://www.math.tecnico.ulisboa.pt/~rcordov/eujc0317.pdf#page=13)

Choose a witnessing order on each deletion. The circle it induces on a further restriction is the order with that additional element removed, since restrictions of alternating chirotopes remain alternating. Consequently the circles from two deletions agree up to reversal on their overlap: that restriction has $n-2\ge r+2$ elements and its circle is intrinsic. Orient one deletion's circle, then orient every other circle to agree with it on their overlap. Any two oriented circles now agree on their entire common restriction. Indeed they agree on a triple in the intersection with the first deletion ($n-3\ge3$), which decides between the two orientations. Orient every triple on the ground set using a deletion containing it. These choices define a global circle: fix a label $a$, and put $x<y$ if the cyclic triple $(a,x,y)$ is positive. This is a strict linear order off $a$ since transitivity can be checked on a deletion containing $a,x,y,z$. Placing $a$ first gives all the chosen triples by the same four-label check.

Cut this global circle to get a linear order and let $A$ be the labeled alternating matroid in that order. A cyclic shift of an alternating defining order preserves the reorientation class: moving the first element to the end multiplies each basis sign containing it by $(-1)^{r-1}$. Reversal multiplies all basis signs by the common factor $(-1)^{r(r-1)/2}$. Hence $A\setminus e$ and $M\setminus e$ are in the same **labeled** reorientation class for every $e$.

For completeness, the sign reconstruction at this last step can be seen directly. On each increasing basis $B$, write $q(B)=\chi_M(B)/\chi_A(B)$. On bases avoiding a fixed $e$, this is some common sign times a product of element signs. Fix $i,j$. For any $(r-1)$-set $S$ avoiding both, $q(S+i)q(S+j)$ is independent of $S$: consecutive choices related by a single exchange, together with $i,j$, occupy at most $r+2<n$ labels, so one deletion's product formula gives the same value. Any two such sets are connected by exchanges. Denote the value by $b_{ij}$. For three distinct labels choose a common $S$ avoiding all three. Cancellation gives $b_{ij}b_{jk}=b_{ik}$. Thus $b_{ij}=t_it_j$ for element signs $t_i$ (fix one reference label). The sign $q(B)\prod_{i\in B}t_i$ is constant along single basis exchanges, hence constant. This yields the required global reorientation. More generally, reconstruction from labeled deletion reorientation classes is due to Roudneff. Here the circle argument supplies the compatible labelings that allow reconstruction to apply. [Roudneff (1988)](https://doi.org/10.1016/S0195-6698(88)80001-5) $\square$

## Strict loss under a proper specialization

**Lemma.** If $r\ge3$ and a nonuniform rank-$r$ oriented matroid $M$ on the same ground set is a weak-map image of $A_{r,n}$, it has strictly fewer complete topes.

*Proof.* Use the orientation and labeling of the alternating source. Under a weak map every target covector extends in sign order to a source covector. A full target sign vector must therefore already be a source tope. Completeness in the target implies completeness in the source. Since $M$ is nonuniform it has a signed circuit $X$ on a support $D$ of size at most $r$. A sign vector agreeing with $X$ on $D$ cannot be a target tope, by circuit orthogonality.

Every word of length at most $r$ can be brought within $r-3$ linear sign changes by flipping at most one sign. If it has $r-1$ changes, it alternates on exactly $r$ entries and an interior flip removes two changes. If it has $r-2$ changes, its $r-1$ runs include a singleton because $2(r-1)>r$. Flipping this singleton removes at least one change. In all other cases the word already satisfies the bound.

Apply this to $X$ on $D$ and extend the resulting word to all labels by filling each gap with a neighboring sign so as to preserve the number of changes. Every word with at most $r-1$ changes is a tope of $A_{r,n}$: a polynomial of degree at most $r-1$ with a simple real zero in each changing gap realizes the signs on the moment curve. A word with at most $r-3$ changes and each of its single flips are therefore topes. We have constructed a complete alternating tope that, either itself or after one flip, agrees with $X$ on $D$. It loses completeness in $M$. Its opposite does as well. $\square$

Every rank-$r$ oriented matroid admits a rank-preserving uniform perturbation on the same labels, with a weak map from the perturbation to the original matroid. A numerical bound for uniform matroids therefore applies to all arrangements. If a target ties that bound, each uniform perturbation also attains it. When the uniform maximizer is alternating, permute and reorient both source and target together to put the source in alternating order; this preserves the weak map and both counts. Strict loss then rules out a nonuniform tie. [Karp, §2 and Proposition 3.12](https://arxiv.org/pdf/1503.05622)

## Propagating the equality case

**Finite reduction.** Fix $d\ge3$. Assume the numerical upper bound for all uniform rank-$d$ oriented matroids in the stable range of dimension $d-1$, including nonrealizable ones. If all simple arrangements at $n=2d+1$ in dimension $d$ have at most $C_d(n)$ complete cells, with equality only for the cyclic arrangement, then the same holds for every essential arrangement of $n$ distinct pseudohyperplanes at every $n\ge2d+1$.

*Proof.* Induct on $n$ for uniform matroids, starting with the stated finite input. For $n\ge2d+2$, the stable formula and Pascal's identity give
$$ C_d(n-1)+C_{d-1}(n-1)=C_d(n). $$
The two terms bound half of the respective terms on the right of (1). This proves the bound, and equality forces every deletion to reach $2C_d(n-1)$ signed complete topes, since (1) applies to every choice of $e$. Each deletion is then alternating up to isomorphism and reorientation by the induction hypothesis. Here $n\ge2d+2\ge (d+1)+4$, so recognition applies. Uniform perturbation and strict loss give the statement for all arrangements. $\square$

**Finite inputs and application.** For each fixed $r,n$ with $r\le n\le r+2$, the uniform oriented matroids form one type up to relabeling and reorientation. Their duals have rank zero, one or two, and in rank two the projective points are ordered around a circle. See Remark 3.3 of Hernández-Ortiz et al. The other uniform base cases used below are as follows.

| Dimension | Elements | Uniform types | Types attaining the cyclic count | Source |
|---|---:|---:|---:|---|
| 2 | 6 | 4 | 1 | Finschi catalog, recounted by the verifier |
| 3 | 7 | 11 | 1 | Classification reported immediately before Conjecture 4.4, also recounted here |
| 4 | 8 | 135 | 1 | Theorem 4.1, also recounted here |
| 4 | 9 | 9,276,595 | 1 | Theorem 4.2, taken as a published input |

Each catalog or theorem is for uniform oriented matroids, including nonrealizable types whenever present. The two rank-five theorems explicitly identify the unique maximizing class as alternating. The planar base uses the four-type catalog at six pseudolines. [Primary classifications](https://arxiv.org/pdf/2303.14212) · [Catalogs](sources.md)

Start in dimension two. At $n\ge7$ the contraction of a uniform rank-three matroid by a label is a rank-two arrangement on $n-1$ distinct projective points, whose chambers have only two endpoints. Hence $a(M/e)=0$ and (1) bounds $a(M)$ by the count for every deletion. The base at six has maximum two signed topes. The cyclic count stays two, so equality forces all deletions to be alternating by induction. Recognition applies since $n\ge7=r+4$. Together with strict loss for every $n\ge3$, this proves the planar assertion for all pseudoline arrangements in scope.

Now apply the finite reduction in dimensions three and four in turn. Its lower-dimensional numerical hypothesis follows at each step from the preceding dimension. The table supplies equality at seven and nine respectively; the small-corank observation and the row at eight cover the remaining uniform base cases. Strict loss applies in these finite ranges too. This gives the full classification.

In particular, for every fixed $D\ge3$, Conjecture 4.4 in dimensions $2\le d\le D$ reduces jointly to its uniform cases $d+1\le n\le2d+1$ in dimensions $3\le d\le D$, using the now established planar case. This answers the finite-reduction question following Conjecture 4.4 in this dimension-inductive form. The argument uses no realizability assumption.

## Verification

Run `python3 -E -B -O verify.py` in this directory. The finite checks exercise the sign and counting arguments on independently specified oriented matroids. The optional `--catalog` argument also downloads and recounts the uniform catalogs at ranks three, four and five on six, seven and eight elements respectively. The published finite base classifications and the all-$n$ proof above provide the theorem. [Sources](sources.md) · [Verification record](audit.md)
