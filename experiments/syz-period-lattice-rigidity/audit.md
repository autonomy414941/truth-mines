# Sources and verification

## Primary-source comparison

| Source checked | Relevant input and boundary |
| --- | --- |
| Haase and Zharkov, *Integral affine structures on spheres and torus fibrations of Calabi–Yau toric hypersurfaces I* | Lemma 2.2 identifies the regular base up to homotopy with the incidence graph. Section 2.3 specifies the quotient chart maps. Lemma 2.4 computes the transvection of a primary loop. Theorem 2.5 and its following remark concern a local star, giving elementary matrices in a rectangular block in the unimodular case. Our smooth-corner criterion assembles loops in different stars in the same lattice to generate the full group. [Original paper, §§2.1–2.4](https://arxiv.org/pdf/math/0205321) |
| Gross, *Topological Mirror Symmetry* | Section 1 treats the semistable local monodromy, §2 constructs compactifications, and §4 builds the quintic. Equation (4.1) is a fivefold shear around a group of branches. The individual edge matrices in the text following Figure 4.3 are primitive. These two choices of loops answer different questions. [Original paper](https://arxiv.org/pdf/math/9909015) |
| Castaño-Bernard and Matessi, *Lagrangian 3-torus fibrations* | Examples 2.7–2.10 and Theorem 2.11 describe the vertex models and the topological compactification. The symplectic theorem 8.2 uses a localized thickening at straight negative vertices. We use the integral triples on the regular base. [Original paper](https://arxiv.org/pdf/math/0611139) |
| Matessi, *On real Calabi–Yau threefolds twisted by a section* | Sections 2.3–2.4 specify the two vertex types, the quintic simplex, the honeycomb in each two-face and the projection charts at its lattice points. Section 2.6 identifies the dual period system. The quotient charts give the based loops used here. [Author's text and Figure 4](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.12845) |
| Argüz and Prince, *Real Lagrangians in Calabi–Yau Threefolds* | Lemma 3.2, Remark 4.8 and Example A.1 analyze the real locus, its zero section, two-torsion permutations and quintic edge matrices. The seven nonzero sheets and the edge action are prior geometry. Here seven is proved minimal for transporting any nonscalar finite-index lattice, and the result covers every elementary divisor type. [Original paper](https://arxiv.org/pdf/1908.06685) |
| Schein and Voll, *Normal zeta functions of the Heisenberg groups over number rings I* | The subgroup enumeration formula recalled on p. 15 is classical. A Smith-type count in a fixed full lattice is an instance of this arithmetic. In the present result that count is the optimal connected base-cover degree because of the geometric holonomy computation. [Original paper](https://arxiv.org/pdf/1401.0173) |

The trivalent calculation keeps the real local system and the marked triples fixed and varies the embedded lattice. The contributions proposed here are the real circle classification with its finite arithmetic test, the sharp two-edge rigidity criterion and the realization of prescribed prime residue subsets. The examples realizing those subsets are local systems on explicit graph complements. Searches of the above literature and the two venue records did not identify the combined statements. Literature searches cannot establish priority.

## Recent SYZ scope

* Engel and Mauri, v2, Theorems 1.1–1.2, state semiampleness for nef line bundles on a compact irreducible hyperkähler manifold and the resulting holomorphic Lagrangian fibration for a nontrivial isotropic bundle. Their hyperkähler results are independent of the marked rank-three reconstruction. [Full text](https://arxiv.org/html/2610.12277v2)
* Truong Dinh Dat, v1, outlines the analytic hypotheses in §§8.2–8.3 and 10.2–10.3, and discusses compactification in §12.6. The framework concerns degenerating metrics and deformation of candidate tori under additional assumptions. [Full text](https://arxiv.org/html/2611.37559v1)
* Bejleri's paper is an exposition from the homological mirror symmetry viewpoint. Sections 2 and 5 explain the role of dual tori and the difficulty introduced by singular fibers and instantons. [Full text](https://arxiv.org/pdf/1710.05894)
* The broad opening search also found a live LeftToSolve repository pull request on SYZ. Its changed Lean file presents a formulation of the conjecture. The marked period-lattice and cover-degree problems here have different statements. [Changed file](https://github.com/lefttosolve2/open-math-agents/pull/192617/files)

## Independent derivations

Two isolated Claude Opus 5.5 sessions received problem data without a draft, proposed formulas, repository access or tools. One started from the two Gross vertex triples and classified embedded finite-index sublattices. It obtained the cube index, the single integral shear residue at a mixed edge, the wedge and primitivity conditions, a nonadditive residue example, and rigidity at two mixed edges. The manuscript proves the real extension and the arbitrary-subset construction.

The other session started from the simplex inequalities and projection charts, and independently recovered the full quintic holonomy and the minimum seven. By counting epimorphisms modulo automorphisms of the quotient, it obtained the same rank-three prime factors as (1). With exponents normalized to $(0,b,c)$ the two-block answer is $p^{2c-2}(p^2+p+1)$ for $c>0$. The three-block answer is $p^{2c-3}(p+1)(p^2+p+1)$. Only the common conclusions checked against the proofs enter the manuscript.

## Manuscript review

A fresh Claude Opus 5.5 session reviewed the complete manuscript without tools or either blind derivation. Its verdict was **ACCEPT** on the exact README with SHA-256 `40713b4d25e5f42f88de1845b6d3ac7a80b4d49b5818dc7a5c5c1b5e263909d4`. It recomputed the common-base chart products, the coarse congruence obstruction, the flag and lift factors, both vertex tests and the prime-subset realization. It also checked the scope of the compactification and metric claims. The primary-source comparisons above were conducted separately. Earlier review prompted explicit wording on the orientation, the coarse triangulations and the meaning of the seven-sheet minimum.

For the duality used in the smooth-corner theorem, the chart at $v$ changes from $\ker v$ to its dual $L^*/\mathbb Z v$ when the polytope and polar are interchanged. At $w$ the dual of $L/\mathbb Z w$ is the annihilator of $w$. On an incidence $v(w)=1$ these identifications pair the two transition maps perfectly, giving the inverse-transpose parallel transport.

## Exact replay

Both programs use the Python standard library. Run each without arguments under Python's optimized interpreter.

~~~sh
python3 -E -B -O experiments/syz-period-lattice-rigidity/verify_holonomy_degrees.py
python3 -E -B -O experiments/syz-period-lattice-rigidity/verify_mixed_vertices.py
~~~

The first composes the actual quotient-chart lifts on basis vectors and enumerates column Hermite forms in rank three. It identifies each Smith type from determinantal divisors, independently of the flag count. A coarse loop, a higher prime power and a full flag exercise distinct failure modes. The run checks 140 loops in ranks two through six and 46,336 lattices in 67 Smith types.

The second recognizes vertex types from the two conjugated rank-one differences, testing saturation from the minors of their independent rows or columns. It compares every accepted Hermite form to the predicted embedded lattice at indices 1–28 and 64. It checks 25,971 lattices and all 86 zero-containing subsets across primes 2, 3, 5 and 7. Negative controls include three individually primitive meridians with a nonsaturated triple, a second mixed edge, a quadratic holonomy obstruction, and both dual versions of a primitive-vector failure. The infinite classifications follow from the proofs.
