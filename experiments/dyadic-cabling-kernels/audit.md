# Sources, comparison and verification

## Closest prior results

- Cha develops reciprocal primary classes, their behavior under a change of variable, and compatible towers of reciprocal roots. Proposition 3.6, Lemmas 3.8 and 3.14–3.15 are directly relevant. Example 3.17 and the proof of Theorem 4.14 give the winding-two phenomenon. The latter proof explicitly factors the substituted quadratic into two nonreciprocal factors, and distinguishes infinitely many independent classes. Theorem 4.16 also supplies actual rationally slice classical knots. The additional assertion here is an infinite split summand in **each successive finite-stage quotient**, witnessed by polynomials whose first disappearance occurs at a prescribed power of two. [Cha, *The structure of the rational concordance group of knots*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/charat.pdf)
- Bullock and Davis study strong irreducibility under power substitutions. Their Remark 4.6 exhibits the paired quadratic factors at winding two for the square-parameter twist knots. Lee's Theorem 4.5 classifies algebraic rational sliceness within the twist knots. Its proof shows the algebraically admissible parameters already pass at winding one or two. Here the companions have higher Alexander degree and prescribed finite thresholds extending to every power of two. [Bullock–Davis, *Strong coprimality and strong irreducibility of Alexander polynomials*](https://arxiv.org/pdf/1105.2590) · [Lee, *Rational concordance of double twist knots*](https://arxiv.org/pdf/2504.07636)
- Kang and Park give an upper bound $c/\gcd(c,w)$ on smooth rational slicing complexity for a winding-$w$ pattern taking the unknot to a slice knot, provided the companion already has a rational slice disk of complexity $c$. Our divisibility obstruction applies to every putative disk. If a companion here realizes smooth complexity $N$, the two bounds give exact smooth complexity $N/\gcd(N,w)$ for all its cables. [Kang–Park, *Torsion in the knot concordance group and cabling*, Lemma 6.2](https://arxiv.org/pdf/2207.11870)
- Lisca proves slice–ribbon for two-bridge knots, Greene and Jabuka for odd three-strand pretzels, and Lecuona gives parameter restrictions for pretzels with one even entry outside an exceptional set. These geometric classifications concern the specified knot diagrams. Our conclusion concerns all cable windings for any companion realizing one of the constructed Alexander polynomials. [Lisca](https://arxiv.org/pdf/math/0701610) · [Greene–Jabuka, Corollary 1.2](https://arxiv.org/pdf/0706.3398) · [Lecuona, Theorem 1.1](https://arxiv.org/pdf/1309.0550)
- Saurabh's 2026 preprint, Corollaries 1.2–1.4, reports a Fox–Milnor obstruction for the exceptional pretzel family and derives a three-strand pretzel classification. Our family is specified by its polynomial and by cabling. Its arborescent realization uses a separate published theorem. The pretzel preprint supplies context only. [Saurabh, *Exceptional pretzel knots are not algebraically slice*](https://arxiv.org/pdf/2609.34522v2)

## Topological inputs

| Input | What enters the proof |
| --- | --- |
| [Fox–Milnor, Theorem 2](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7307/ojm03_02_08.pdf) | The reciprocal norm condition for slice knots. The proof here uses multiplicities of self-reciprocal primes. |
| [Cha–Livingston–Ruberman, Theorem 6 and the preceding definition](https://arxiv.org/pdf/math/0612419) | Cabling on algebraic concordance is substitution on the module and form. Odd substitutions are injective. |
| [Cha, *Primary decomposition in the smooth concordance group of topologically slice knots*, Appendix A](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/primary-decomposition-in-the-smooth-concordance-group-of-topologically-slice-knots/40A51C7A671E95D54747C7B986E929BD) | Rational Blanchfield Witt classes detect the integral algebraic concordance group of knots. Our splitting uses explicit parity characters and actual knots for the section. |
| [Cochran–Franklin–Hedden–Horn, Propositions 4.5–4.6 and their proof](https://arxiv.org/pdf/1102.5730) | The substitution exponent in the norm condition can be taken to be the meridional complexity of the given rational concordance. This gives divisibility for each putative disk individually. |
| [Stoimenow, *Realizing Alexander polynomials by hyperbolic links*, Theorem 3.1](https://stoimenov.net/stoimeno/homepage/papers/aparb.pdf) | For the normalized symmetric Laurent polynomial, the theorem gives an arborescent knot of the stated genus and unknotting number at most one. Its hyperbolicity exceptions are the unknot and trefoil polynomials. |

The general proof uses the published topological inputs above. The new arithmetic step controls the unique inverse embedding and all the root orbits over a prescribed dyadic tower simultaneously. The two uncached venue searches linked in the manuscript document the scope of the searches. The comparison with Cha and the twist-knot calculations rests on the primary texts.

## A threshold-four example

Choose $N=4,\ F=\mathbb Q(i),\ p=5,\ A=i-2,\ b=5$. Then $\Delta$ has degree 16. Each factor below has degree 16. The table gives $([t]q,[t^{15}]q)$ for each integer orbit polynomial $q$, in the order $\xi=1,\zeta_m,\ldots,\zeta_m^{m-1}$, with $\zeta_4=i$. The endpoint coefficients of each factor agree. Reciprocal pairings are proved in the manuscript and checked coefficient by coefficient in the verifier.

| Winding | Coefficient pairs | Action of inversion on the factors |
| --- | --- | --- |
| 1 | $(-16250,-16250)$ | Fixes the single factor |
| 2 | $(-150,-150),(150,150)$ | Fixes both factors |
| 4 | $(20,-20),(-10,10),(-20,20),(10,-10)$ | Exchanges the first with the third and the second with the fourth |

The genus-eight hyperbolic arborescent companion of unknotting number one supplied by realization has nonslice cables at windings $1,2,3,5,6,\ldots$ outside $4\mathbb Z$. All multiples of four pass the algebraic test.

## Exact finite checks

Run the following in this directory.

```sh
python3 -E -B -O verify_cabling_orbits.py
```

For $N=2,4,8$ and $j=1,2$ the verifier multiplies in $\mathbb Z[T,Y]/(Y^{\varphi(M)}+1)$. It first forms the rational norm of the seed and repeatedly squares its roots to compute $\Delta$. It separately squares the roots over the cyclotomic field, rotates each lift, and takes the individual rational norms. It verifies exact equality of their product with every predicted $\Delta(t^m)$, exact reciprocal partners, separation, normalization and the Eisenstein reduction. For each sample, a third computation evaluates the resultant as the determinant of multiplication modulo $T^N-S$, at $D+1$ distinct integers $S$. Fraction-free elimination and the degree bound certify every coefficient of the computed resultant. The sample scalars $A$ are unit multiples locally of $Y-2$, whose absolute norm is $2^{\varphi(M)}+1$.

Three negative controls alter the central coefficient, remove the separating odd-degree terms, and assign a false reciprocal partner. A fourth identity gives a concrete counterexample to odd-degree descent with an even extension. All computations use Python integers. The proof of irreducibility, the infinite family and the conclusions about concordance are in the manuscript.


## Manuscript review record

One Gemini adversarial review was attempted on the full mathematical manuscript. The headless interface denied a requested command and returned no report or verdict. There is no external acceptance to record. The finite checks above concern the polynomial identities. The general field construction, Witt-group argument and geometric implications are paper proofs.
