# Multipartite quadrilateral Ramsey numbers

How many parts force a monochromatic four-cycle when the edges between parts are colored with three colors? With two vertices per part the exact threshold is **seven parts**. With three vertices per part it is **six parts**. In the notation of Monte Carmelo and Sanches, these give $M_2(C_4;3)=7$ and $M_3(C_4;3)=6$. Their Example 17 gives the intervals $[6,8]$ and $[4,6]$, respectively. [Monte Carmelo and Sanches (2016)](https://doi.org/10.1016/j.disc.2016.05.005)

| Vertices per part | Coloring avoiding a monochromatic $C_4$ | Why the next part count forces one |
| --- | --- | --- |
| 2 | 6 parts, 12 vertices | Seven parts have 84 edges. A $C_4$-free graph on 14 vertices has at most 27 edges, so three colors cover at most 81. |
| 3 | 5 parts, 15 vertices | Six parts have 135 edges. Some color has at least 45 edges and average degree at least 5. By convexity its 18 vertices center at least $18\binom{5}{2}=180$ two-edge paths. Only $\binom{18}{2}=153$ endpoint pairs are available, so two paths form a four-cycle. |

The two colorings are given explicitly. Restriction to fewer parts and inclusion in larger graphs give both directions for every part count in `ramseyC4PartThresholds_3Colors_proved`. [Witnesses](WitnessConstructions.lean) · [Statements](Statement.lean) · [Solutions](Solution.lean)

## Results with a fixed number of parts

Write $r_p(C_4,k)$ for the least positive part size at which every $k$-edge-coloring of the complete balanced $p$-partite graph contains a monochromatic four-cycle. The package gives the following 3-color results. [Proofs](MultipartiteBounds.lean)

| Parts $p$ | 2 | 3 | 4 | 5 | 6 | 7–10 | 11 or more |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $r_p(C_4,3)$ | 11 | 7 | 4 or 5 | 4 | 3 | 2 | 1 |

For four parts, Day, Goddard, Henning and Swart prove the upper bound 5 in Theorem 7 and suggest it is the exact value. Restricting the five-part witness to four parts gives the lower bound 4. [Day et al.](https://people.computing.clemson.edu/~goddard/papers/multipartiteRamsey.pdf)

The package also proves $r_8(C_4,4)=r_9(C_4,4)=3$. For five and six parts with four colors, it gives the intervals $[5,6]$ and $[4,5]$. Table 1 of Dybizbański and Rowshan lists upper bounds of 7 and 6 for those two cases. For 5 colors and 12 parts, $r_{12}(C_4,5)=3$ already follows from Example 17 of Monte Carmelo and Sanches. [Dybizbański and Rowshan (2026), Table 1](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p258.pdf) · [Monte Carmelo and Sanches (2016)](https://doi.org/10.1016/j.disc.2016.05.005)

## Counting paths through high-degree neighbours

Let $H$ consist of the $h$ vertices of degree greater than $q$. Write $d_v$ for a vertex's degree and $x_v$ for its number of neighbours in $H$. In a quadrilateral-free graph, an ordered pair of distinct endpoints determines at most one two-edge path. Counting paths from $H$ to $H$ and from $H$ to all vertices gives

$$
\sum_v x_v(x_v-1)\le h(h-1),\qquad
\sum_v x_v(d_v-1)\le h(n-1),\qquad
\sum_v x_v=\sum_{v\in H}d_v.
$$

The last identity counts incidences at $H$. [HighDegreePaths.lean](HighDegreePaths.lean) proves all three facts.

### A smaller linear term near squares

For **at least one percent** of the integers $1\le n\le N$ for every $N\ge 400000^2$, the extremal number satisfies

$$
\operatorname{ex}(n,C_4)<\tfrac12 n^{3/2}+0.093n.
$$

This gives $\varepsilon=0.157$ in the positive-density bound $\tfrac12 n^{3/2}+(\tfrac14-\varepsilon)n$. [Ma and Yang, Theorem 1.2 and Section 6](https://arxiv.org/pdf/2107.11601) give any $0<\varepsilon<0.075$ and discuss the possibility of reaching every $\varepsilon<1/4$.

[QuadrilateralSecondOrder.lean](QuadrilateralSecondOrder.lean) proves the bound for every $q^2-q/10\le n\le q^2-q/20$ with integer $q\ge 200000$. On the larger interval $q^2-q/8\le n\le q^2$ it proves the linear term $3n/32$. Neither result needs a prime power.

The key estimate in `SecondOrder.degree_constraint` uses $E=\sum_v d_v-qn$. For $q\ge4$ and $n\le q^2$ it gives

$$
(56qh+49q^3)E+(81q+16(q^2-n))h^2
\le (65q^3-105q^2(q^2-n)+11025q^2/64)h.
$$

To obtain it, weight the first two path counts by $16q^2$ and $105q^2$. For $d_v\le q$ the local inequality follows from the square of $4(qx_v-h)-7q(q-d_v)$ and $x_v\le d_v$. For $d_v>q$ it uses the square of $32(qx_v-h)+105q$ and $d_v\ge q+1$. After substituting $n=q^2-wq$, the test for an excess of $(c-w/2)q^2$ is affine in $w$. Checking the two endpoints by completing the square in $h$ covers the whole interval. The final theorem `secondOrder_positive_density` in [Solution.lean](Solution.lean) counts distinct orders by an explicit injection.

### Finite bounds and Ramsey consequences

[QuadrilateralEdgeBounds.lean](QuadrilateralEdgeBounds.lean) checks small lists of integer weights. For each possible value of $h$, at least one choice of weights rules out the first forbidden even degree sum. The local inequalities are checked for every $0\le x\le d\le q$ and for the entire row $d=q+1$, $0\le x\le n$. Monotonicity then covers every higher degree. Lean checks the lists by kernel reduction.

| Order $n$ | 45 | 46 | 47 | 48 | 49 | 50 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Published lower bound | 154 | 157 | 163 | 168 | 174 | 181 |
| Comparison upper bound | 158 | 165 | 171 | 176 | 182 | 187 |
| Upper bound proved here | **157** | **161** | **166** | **171** | **176** | **182** |

The comparisons are McKay's lower and Alekseyev's upper bounds in [OEIS A006855](https://oeis.org/A006855) through 49 vertices, and the [EventCompute witness and Reiman upper bound](https://eventcompute.com/en/challenges/c4-free-50/) at 50. Only the upper bounds in the last row are proved here.

| Parts | Colors | Part size | Upper bound per color | Edges in the host | Maximum covered without a four-cycle |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 5 | 12 | 171 | 864 | 855 |
| 6 | 9 | 21 | 734 | 6615 | 6606 |
| 5 | 10 | 33 | 1088 | 10890 | 10880 |

The first row proves the bound $r_4(C_4,5)\le12$ listed in [Dybizbański and Rowshan, Table 1](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p258.pdf). The strict test in their Theorem 2.2 reaches equality there. The other rows give $r_6(C_4,9)\le21$ and $r_5(C_4,10)\le33$, improving the table's 24 and 34. This package previously gave 22 for the former.

## General bounds and proofs

- [Foundations](Foundations.lean) defines colorings, four-cycles, monotonicity in each parameter, and the finite witness checker. [WitnessConstructions](WitnessConstructions.lean) verifies 14 explicit colorings by kernel reduction.
- [ParityCodegreeEngine](ParityCodegreeEngine.lean) proves that in a $C_4$-free graph on $N$ vertices the sum of $d(v)(d(v)-1)+(d(v)\bmod 2)$ over all vertices is at most $N(N-1)$. It also proves $r_p(C_4,k)\le\lfloor k^2/(p-1)\rfloor+k+1$ for $p\ge2$ and $k\ge1$. Earlier density bounds for the same parameter use the notation $m_p(C_4;k)$. [Perondi and Monte Carmelo, Proposition 7](https://doi.org/10.21711/231766362020/rmc4610)
- [QuadrilateralTuranLadder](QuadrilateralTuranLadder.lean) proves upper bounds on the edge counts of $C_4$-free graphs through 14 vertices. The 14-vertex bound gives the seven-part result above.
- [FiniteFieldPolarity](FiniteFieldPolarity.lean) constructs an explicit coloring over each finite field. For a prime power $q\ge3$, the package proves $r_p(C_4,q)=2$ throughout $(q^2+q)/2+2\le p\le q^2+1$. This interval also follows by combining the published bound for $M_2(C_4;q)$ with the classical lower bound $R_q(C_4)\ge q^2+2$. [Monte Carmelo and Sanches, Theorem 15](https://doi.org/10.1016/j.disc.2016.05.005) · [Lazebnik and Mubayi](https://www.sciencedirect.com/science/article/pii/S0196885801907948)
- [MultipartiteBounds](MultipartiteBounds.lean) combines the upper bounds and witnesses for 2 through 10 colors. [Statement](Statement.lean) declares all `Claim.*` propositions and [Solution](Solution.lean) proves them.
