# Multipartite quadrilateral Ramsey numbers

How many parts force a monochromatic four-cycle when the edges between parts are colored with three colors? With two vertices per part the exact threshold is **seven parts**. With three vertices per part it is **six parts**. In the notation of Monte Carmelo and Sanches, these give $M_2(C_4;3)=7$ and $M_3(C_4;3)=6$. Their Example 17 gives the intervals $[6,8]$ and $[4,6]$, respectively. [Monte Carmelo and Sanches (2016)](https://doi.org/10.1016/j.disc.2016.05.005)

| Vertices per part | Coloring avoiding a monochromatic $C_4$ | Why the next part count forces one |
| --- | --- | --- |
| 2 | Six parts, 12 vertices | Seven parts have 84 edges. A $C_4$-free graph on 14 vertices has at most 27 edges, so three colors cover at most 81. |
| 3 | Five parts, 15 vertices | Six parts have 135 edges. Some color has at least 45 edges and average degree at least 5. By convexity its 18 vertices center at least $18\binom{5}{2}=180$ two-edge paths. Only $\binom{18}{2}=153$ endpoint pairs are available, so two paths form a four-cycle. |

The two colorings are given explicitly. Restriction to fewer parts and inclusion in larger graphs give both directions for every part count in `threeColorQuadrilateralPartThresholds_proved`. [Witnesses](WitnessConstructions.lean) · [Threshold theorem](Questions.lean)

## Odd-regular boundary elimination and even-color two-per-part thresholds

For an even color count $k=2r$, Theorem 15 of Monte Carmelo and Sanches gives the two-per-part threshold bound $M_2(C_4;2r)\le 2r^2+r+2$, because at $p=2r^2+r+1$ parts (`N = 4r^2 + 2r + 2` vertices) every vertex of $K_2^p$ has degree $2r(2r+1)$ and the parity-codegree inequality allows equality if each color class is $(2r+1)$-regular. [OddRegularBoundaryAndCutBounds](OddRegularBoundaryAndCutBounds.lean) proves equality rigidity for the parity-codegree bound: any $C_4$-free graph on $N=4r^2+2r+2$ vertices with at least $(2r+1)(2r^2+r+1)$ edges must be $(2r+1)$-regular with a unique triangle-free incident edge $(u,\pi(u))$ at every vertex, forcing both $3\mid r$ (by cyclic period-$3$ triangle counting) and $4\mid r\land\operatorname{IsSquare}(2r+1)$ (by spectral trace elimination on $A_\perp = A - \frac{2r+1}{N}J$, which satisfies $A_\perp(A_\perp^2-(2r-1)I)(A_\perp^2-(2r+1)I)=0$ via $A^2 = J + 2r I - P$).

Whenever $12\nmid r$ or $2r+1$ is not a square (covering all $1\le r\le 11$, all $13\le r\le 59$, and every power of two $r=2^{m-1}$):

- $\mathrm{ex}(4r^2+2r+2, C_4) \le (2r+1)(2r^2+r+1) - 1$, strictly improving $M_2(C_4;2r)\le 2r^2+r+1$ (`r_p(C_4,2r)\le 2` for all $p\ge 2r^2+r+1$). [Monte Carmelo and Sanches, Theorem 15](https://doi.org/10.1016/j.disc.2016.05.005)
- For every even prime power $q=2^m$ ($m\ge 2$), $r_p(C_4,2^m)=2$ throughout the strictly wider interval $(4^m+2^m)/2+1\le p\le 4^m+1$, determining $r_{11}(C_4,4)=2$ (narrowing $M_2(C_4;4)$ to $\{10,11\}$), $r_{37}(C_4,8)=2$, $r_{137}(C_4,16)=2$, and infinitely many new exact values.
- Combining with prime-power polarity lower bounds via color monotonicity ($R_6(C_4)\ge R_5(C_4)\ge 27$ and $R_{10}(C_4)\ge R_9(C_4)\ge 82$) yields the composite-color exact blocks $r_p(C_4,6)=2$ for $22\le p\le 26$ (via the $r=3$, $N=44$ spectral elimination) and $r_p(C_4,10)=2$ for $56\le p\le 82$.

## Results with a fixed number of parts

Write $r_p(C_4,k)$ for the least positive part size at which every $k$-edge-coloring of the complete balanced $p$-partite graph contains a monochromatic four-cycle. The package gives the following three-color results. [Proofs](MultipartiteBounds.lean)

| Parts $p$ | 2 | 3 | 4 | 5 | 6 | 7–10 | 11 or more |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $r_p(C_4,3)$ | 11 | 7 | 4 or 5 | 4 | 3 | 2 | 1 |

For four parts, Day, Goddard, Henning and Swart prove the upper bound 5 in Theorem 7 and suggest it is the exact value. Restricting the five-part witness to four parts gives the lower bound 4. [Day et al.](https://people.computing.clemson.edu/~goddard/papers/multipartiteRamsey.pdf)

The package also proves $r_8(C_4,4)=r_9(C_4,4)=3$ and $r_p(C_4,4)=2$ for $11\le p\le 17$. For five and six parts with four colors, it gives the intervals $[5,6]$ and $[4,5]$, improving the upper bounds 7 and 6 in Table 1 of Dybizbański and Rowshan. Bounding each part cut $E(V\setminus V_q, V_q)$ individually before summing across parts (`upper_of_partCutZarankiewicz`) further sharpens Theorem 2.2 of Dybizbański and Rowshan, giving $r_4(C_4,6)\le 17$, $r_4(C_4,13)\le 68$, $r_5(C_4,13)\le 54$, and the infinite four-partite family $r_4(C_4,3q)\le 3q^2+3q-1$ ($q\ge 2$). For five colors and twelve parts, $r_{12}(C_4,5)=3$ already follows from Example 17 of Monte Carmelo and Sanches. [Dybizbański and Rowshan (2026), Table 1](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p258.pdf) · [Monte Carmelo and Sanches (2016)](https://doi.org/10.1016/j.disc.2016.05.005)

## General bounds and proofs

- [Foundations](Foundations.lean) defines colorings, four-cycles, monotonicity in each parameter, and the finite witness checker. [WitnessConstructions](WitnessConstructions.lean) verifies 14 explicit colorings by kernel reduction.
- [ParityCodegreeEngine](ParityCodegreeEngine.lean) proves that in a $C_4$-free graph on $N$ vertices the sum of $d(v)(d(v)-1)+(d(v)\bmod 2)$ over all vertices is at most $N(N-1)$. It also proves $r_p(C_4,k)\le\lfloor k^2/(p-1)\rfloor+k+1$ for $p\ge2$ and $k\ge1$. Earlier density bounds for the same parameter use the notation $m_p(C_4;k)$. [Perondi and Monte Carmelo, Proposition 7](https://doi.org/10.21711/231766362020/rmc4610)
- [QuadrilateralTuranLadder](QuadrilateralTuranLadder.lean) proves upper bounds on the edge counts of $C_4$-free graphs through 14 vertices. The 14-vertex bound gives the seven-part result above.
- [FiniteFieldPolarity](FiniteFieldPolarity.lean) constructs an explicit coloring over each finite field, establishing $r_p(C_4,q)=2$ throughout $(q^2+q)/2+2\le p\le q^2+1$ for every prime power $q\ge3$. [Monte Carmelo and Sanches, Theorem 15](https://doi.org/10.1016/j.disc.2016.05.005) · [Lazebnik and Mubayi](https://www.sciencedirect.com/science/article/pii/S0196885801907948)
- [OddRegularBoundaryAndCutBounds](OddRegularBoundaryAndCutBounds.lean) proves parity-codegree equality rigidity, the odd-regular boundary Turán elimination theorem (combinatorial mod-$3$ and spectral involution trace obstructions), the extended even-prime-power and composite exact families, the even-color collapse $R_{2r}(C_4)\le 4r^2+2r$, and the part-cut Zarankiewicz upper-bound engine.
- [MultipartiteBounds](MultipartiteBounds.lean) combines the upper bounds and witnesses for two through thirteen colors. [Questions](Questions.lean) registers the proved thresholds and the remaining questions with `#frontier`.
