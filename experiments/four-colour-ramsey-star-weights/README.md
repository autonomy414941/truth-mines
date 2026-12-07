# Four-colour Ramsey bounds from edge squares and three-edge stars

**Theorem.** Every four-colouring of the edges of \(K_{429}\) contains a triangle in one of the first two colours or a \(K_4\) in one of the last two. Thus \(R(3,3,4,4)\le429\). The sole non-elementary input to this certificate is the published \(R(3,3,4)\le30\). Two further bounds follow by the ordinary neighbourhood recurrence using Dauth's separate computer-assisted \(R(4,4,4)\le198\).

| Classical Ramsey number | Earlier public claim (Dec 1) | Archived table (Dec 5) | Here |
|---|---:|---:|---:|
| \(R(3,3,4,4)\) | 432 | 433 | **429** |
| \(R(3,4,4,4)\) | 1485 | 1495 | **1483** |
| \(R(4,4,4,4)\) | 5938 | 5978 | **5930** |

Both comparison columns give upper bounds. The four-colourings in the theorem are unrestricted. The precise values of all three numbers remain open. [Earlier release announcement](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting/issues/1) · [Archived table](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/blob/71ba53453410492a91d96c4c8d28dfe9f5de34cf/README.md)

## Reusable core & next barrier

On four sampled vertices, compare the expectation of a weighted three-edge star computed from the colour degrees with its expectation computed from the induced colouring. Bounds on common neighbourhoods and squares of edge-rooted counts relate the two. The supplied integer weights force opposite signs. The first unresolved order for this certificate is 428. Reusing the weights there gives a nonpositive orbit sum, which the verifier checks as a negative control.

## Sampling and local Ramsey bounds

Suppose an avoiding colouring exists at \(n=429\). Number the colours \(0,1,2,3\) and put \(t=(3,3,4,4)\). Independently sample an ordered tuple of distinct vertices \(v_0,v_1,v_2,v_3\) uniformly and relabel the colours uniformly within each equal-size pair. Write \(c_{ij}\) for the resulting edge colours. Every member of an orbit under \(S_4\) on vertices and \(S_2\times S_2\) on colours has the same probability. This sampling works for each fixed global colouring.

Let \(B(u)\) denote the upper bound used for a smaller Ramsey tuple. If an entry is 1, set \(B=1\). Delete entries equal to 2, since that colour cannot occur on an edge of an avoiding colouring. With no entries left use 2, and with one use that entry. For all other tuples use
\[
 B(u)=2-r+\sum_{i=1}^r B(u-e_i),
\]
with two exceptions, \(B(3,4)=9\) and \(B(3,3,4)=30\), up to reordering. The recurrence follows because the colour-\(i\) degree is at most \(B(u-e_i)-1\). For \((3,4)\), the degree caps are 3 and 5. Avoidance on nine vertices forces all nine vertices to have degree 3 in the first colour, contradicting the even degree sum. The input 30 is due to Codish, Frank, Itzhakov and Miller. [Primary paper](https://www.dcs.gla.ac.uk/~alice/papers/ramseyConstraints2016.pdf)

In particular \(B(3,4,4)=77\) and \(B(3,3,3,4)=154\). At every vertex the four labelled degrees \(d_i\) sum to 428 with upper bounds \(D=(76,76,153,153)\). Their deficits from \(D\) sum to 30, giving \(\binom{33}{3}=5456\) profiles to check.

## Three integer contributions on a labelled four-set

Each entry in **caps** is \((w,\rho,k)\), with \(w\ge0\). Use it when \((c_{01},c_{02},c_{12})=\rho\), and give it value zero otherwise. The three entries of \(k\) prescribe the colour of the edge to each root \(v_i\), with \(-1\) leaving that edge free. Let \(S\) be the intersection of the prescribed open colour neighbourhoods. For colour \(j\), let \(h_j\) be the largest \(j\)-clique among roots prescribed colour \(j\), taking zero for an empty group. A \(j\)-clique of size \(t_j-h_j\) in \(S\) would complete the forbidden clique. The prescribed roots are outside \(S\) because their neighbourhoods are open. Hence \(S\) has size at most \(B(t-h)-1\). Subtract the number of the three roots that lie in \(S\) to obtain the outside cap \(q\), determined by \(\rho,k\). Use the contribution
\[
 w\big((n-3)\mathbf1[v_3\in S]-q\big).
\]
Its conditional expectation given the first three vertices and the relabelling is nonpositive.

Each entry in **squares** is \((w,a,h)\), where \(w\ge0\) and \(h\) is an integer vector indexed by ordered colour pairs in the order \(4i+j\). When \(c_{01}=a\), put \(u_x=h(c_{0x},c_{1x})\) for each vertex outside the two roots. Use the contribution
\[
 -w\,u_{v_2}\big(u_{v_2}+(n-3)u_{v_3}\big),
\]
and zero on other root colours. In this formula the subscripts \(0x,1x\) refer to the edges from \(v_0,v_1\) to \(x\). There are \(M=n-2\) outside vertices. Averaging over distinct \(v_2,v_3\) supplies each diagonal term \(u_x^2\) and each ordered cross term \(u_xu_y\) with coefficient \(1/M\) inside the negative multiple. The conditional expectation is \(-w(\sum_x u_x)^2/M\le0\).

Each entry in **stars** gives a signed weight \(W(e)\) for the multiplicities \(e\) of the colours on the three edges from \(v_0\). Sort the first pair and the last pair of counts separately to look up the weight. For degree profile \(d\), the sum over unordered triples of neighbours is
\[
 J(d)=\sum_{e_0+\cdots+e_3=3} W(e)\prod_i\binom{d_i}{e_i}.
\]
All labelled count vectors occur once in this sum, including those sharing a sorted lookup key. Dividing by \(\binom{n-1}{3}\) gives the conditional expected star weight. The certificate satisfies \(\min_d(-J(d))=19{,}093{,}316{,}627{,}606{,}128\).

## The contradiction and its propagation

Let \(F\) be the sum of all three contributions. The preceding inequalities give \(\mathbb E F\le0\). Of the \(4^6\) labelled colourings, 3,624 avoid the forbidden cliques on four vertices. They fall into 72 orbits. Summing \(F\) over the **distinct** labelled patterns of each orbit gives a minimum of \(8{,}822{,}081{,}759>0\). Thus every orbit average is positive. Sampling from the supposed colouring would give \(\mathbb E F>0\), proving the theorem.

Using Dauth's \(R(4,4,4)\le198\), the four-colour recurrence gives \(R(3,4,4,4)\le198+3\cdot429-2=1483\). Applying it once more gives \(R(4,4,4,4)\le4\cdot1483-2=5930\). For the input 198, we replayed the public rational certificate in Dauth's preprint using its checker with assertions enabled. All 133 five-vertex orbits and 528 degree profiles passed. [Theorem and certificate construction](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting/blob/5770baac746878a3a63b9720fdda97726fe02851/paper/neighbourhood_counting.tex) · [Five-vertex certificate and checker](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting/tree/5770baac746878a3a63b9720fdda97726fe02851/ancillary/flag5_r444)

## Replay and prior work

Run the following in this directory. The checker reads `weights.json`, reconstructs the caps from the smaller Ramsey bounds, and enumerates the labelled colourings and degree profiles using standard-library integer arithmetic. It rejects the same certificate at order 428, a negative cap multiplier, removal of the squares, removal of the stars, and a star term with positive conditional expectation.

```sh
python3 -E -B -O verify_weights.py
```

The search used linear programming with separating edge-square inequalities to select the weights. The verifier is written directly from the counting identities above. Its inputs are 36 cap rows, 24 edge squares and eight star weights.

Radziszowski's DS1.18, §6.1(h), gives upper bounds 450, 1576 and 6301. The Ramsey Graph Repository also lists 174 as the lower bound for the first cell. Dauth develops the finite star, cap and square method in the section on flag certificates and obtains 442, 1521 and 6082 by recurrence. This experiment supplies the four-vertex certificate for 429. [DS1.18](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf) · [Ramsey Graph Repository](https://ramseygraphs.org/mcell/3-3-4-4) · [Dauth's manuscript](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting/blob/5770baac746878a3a63b9720fdda97726fe02851/paper/neighbourhood_counting.tex)

We checked both Mouhib's earlier Track B certificate and the later Zenodo release. The earlier, stronger public claims are the comparison used here. The uncached opening and cell-specific final searches are recorded alongside the certificate. [Earlier Track B certificate](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/blob/4e6c0966743d6a4155c5878f014a38eed625a6f4/certificates/ramsey/CERT_RAMSEY_TRACK_B.json) · [Zenodo v1.3.0](https://doi.org/10.5281/zenodo.24862351)
