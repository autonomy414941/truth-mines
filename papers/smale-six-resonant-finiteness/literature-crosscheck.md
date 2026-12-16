# Smale 6: closest literature and live overlap

Checked 16 Dec 2026 JST. On Truth Mines main at
d36b0cdc4accda89a68e475aca37d729a72e8c80 (2026-12-16 00:12:17 UTC),
code searches for Smale, central configurations, CentralConfigurations,
and 2612.21783 had no hits; 17 open pull requests had no Smale/central
configuration title overlap. The worker reference open-problems.md was
unexpired (sunset 2026-12-16 09:48 UTC) and calibrated the original
all-positive-mass problem at 51, not the partial result here.

## Closest statements

- **Liu–Liu (14 Dec 2026), [arXiv:2612.21783v1](https://arxiv.org/html/2612.21783v1).**
  Theorem 1(1) claims arbitrary-N generic finiteness of the normalized
  signed complex fibre. Theorem 1(2) gives a relative open on every
  hyperplane through zero with a positive point. Corollaries 5–6 give
  a polynomial nonzero after fixing any two masses, and the last
  paragraph of §3.6 says all but finitely many third masses for each
  fixed pair, not every triple, without identifying special triples.
  Proposition 3 uses N−2 independent free mass valuation directions
  after two zero-valued masses. The proposed certificate handles a
  fixed rank-one valuation vector and three zero-valued labels,
  including concrete fibres. Liu–Liu §3.4's modified Roberts example
  is an actual signed five-body curve at positive masses but with
  negative signed distances, not a physical family. No published
  correction to arXiv v1 or proof of the full conjecture was located.
  A separately indexed aiXiv record did not render, so I did not use
  it as independent confirmation or evidence of a correction.
- **Tomar (12 Nov 2026), [Hexagon 2611.00377v1](https://hexagonmath.org/pdf/2611.00377v1).**
  Theorem 1.1 p.2 proves six-body physical finiteness on a principal
  nonvanishing locus of an integer polynomial. It explicitly does
  not apply whenever three masses agree or one mass is the sum of
  two others. See Remark 6.14 p.19 and Remark 7.14 p.28. Thus the
  result does not cover any positive (1,1,1,x,y,z) or (1,1,2,x,y,z)
  through that criterion. The corrected proof covers specified
  rational fibres on both loci, and the distinct generic-three
  addendum covers a relative open on those fixed triples. No
  novelty claim is made about fibres already certified elsewhere
  under different sufficient conditions.
- **Chen–Tong (16 Oct 2026), [arXiv:2610.23329v1](https://arxiv.org/html/2610.23329v1).**
  Theorem 1.1, Corollary 1.2 and equation (4) confine a
  positive-point curve's first limit to a union \(E_{40}\) of
  necessary mass conditions for 40 obligations, not 40 proven
  distinct components. It uses Chang–Chen's classification and
  its own certificates. Proposition 5.16, §5.22 treats #93 through
  a necessary lower-triangle condition. The exceptional-mass
  completion is explicitly deferred to Part II in the primary
  preprint; no later Part II was located. \(E_{40}\) need not equal
  Tomar's exceptional locus, and membership of every arithmetic
  witness in \(E_{40}\) is not asserted or used.
- **Chang–Chen**, [Part I](https://doi.org/10.1016/j.jsc.2023.102277),
  [Part II](https://epubs.siam.org/doi/10.1137/24M1716070),
  [author supplement](https://www.math.nthu.edu.tw/~kchen/SSCC.html).
  The 117 zw-diagram cover loses 31 by Algorithm II, one more
  at all positive masses in Part II, and 61 on complements of
  reported mass relations; 24 residual diagrams remained.
  Part II's published abstract describes codimension one;
  the earlier combined wording and supplement say two. Use
  the explicit necessary relations / properness rather than
  importing a codimension-two assertion. Aquino–Michaels discusses
  this discrepancy in the reproducibility audit (linked below).
- **Aquino–Michaels, [paper at commit 07f6c99](https://github.com/no-way-labs/smale6-residual/blob/07f6c99/paper/main.tex)**,
  and [current checkpoint](https://github.com/no-way-labs/smale6-residual).
  Exact methods generically confine #52, #63, #65, #67, and
  exclude fully edged #6 on components through positive real
  configurations by constant positive physical inertia. They do
  not exclude #6 from arbitrary signed components. The current
  README retains 11 independent residual targets and explicitly
  leaves the #69/#73 main chart open. Fixed-mass checks and
  finite-characteristic screens are not promoted there to generic
  characteristic-zero proofs. These are not claims covering all
  configurations at the fixed ratios above.
- **Moczurad–Zgliczyński**, [Theorem 1, p.3 of arXiv:1812.07279](https://arxiv.org/pdf/1812.07279),
  [published paper](https://doi.org/10.1007/s10569-019-9920-6),
  computer-assisted exact census for n=5,6,7 when all masses
  are equal. Quotienting by reflections and permutations adds
  only finite identifications, so this gives the labelled planar
  finiteness conclusion for all-six-equal as well. It does not
  classify arbitrary signed solutions or the three-equal slice.
  Their [heavy/light paper](https://arxiv.org/pdf/2109.09110)
  gives general perturbation equations and computational
  applications with N=2 heavy and k=3,4 light bodies, not the
  N=3 heavy signed escape reduction considered here.
- **Jensen–Leykin, [arXiv:2301.02305](https://arxiv.org/abs/2301.02305).**
  The exact tropical generic result is completed through five
  bodies; §4.3 reports unpointed recession cases for the six-body
  experiment, which means the certificate was inconclusive, not
  evidence of an infinite physical fibre.
- **Santibáñez-Leal, [tropical-replication manuscript, version 0.13](https://github.com/fsantibanezleal/CAOS_RESEARCH/blob/96511619090f6f7cebb4fea9c44d4b188889866f/manuscripts/central-configurations/tropical-replication/main.tex).**
  The abstract, §stratum and six-body discussion study a two-pair
  reflection-symmetric shape stratum (two axis bodies plus two
  mirror pairs), give partial fibre-dimension controls, and
  explicitly give no finiteness theorem for that stratum.
  This neither duplicates our arithmetic conditions on masses nor
  gives an all-configuration result. Dias–Pan's published
  symmetric-cross generic theorem (J. Dynam. Diff. Eq. 32 (2020),
  DOI 10.1007/s10884-019-09765-y) also has configuration symmetry,
  whereas our two corrected mass families impose none.
- **Five bodies** are not the target: Tomar's
  [full Lean theorem](https://hexagonmath.org/2611.00394v1),
  Chen–Tong's [arXiv:2610.16107](https://arxiv.org/abs/2610.16107)
  and Liu–Liu's [arXiv:2610.28168](https://arxiv.org/abs/2610.28168)
  address all positive five-body masses in the physical problem.
  The older Albouy–Kaloshin codimension-two exception and
  Moczurad–Zgliczyński numerical/interval exceptional examples
  are not six-body fixed-mass finiteness.

## Boundaries

These checks support a local claim against named primary sources,
not a claim of first publication. In particular, an arithmetic
family can meet the open locus of Chen–Tong even though Tomar's
polynomial vanishes everywhere on its underlying mass locus.
The recent Liu–Liu preprint is used for the provenance of the
depth-graph setup, which the note rederives; its Proposition 3
is not used as a black-box hypothesis for the new fibres.


## OpenAlex-focused follow-up for the quarter family

The 16 Dec authenticated OpenAlex keyword lookup “six-body central
configurations exceptional masses” and citation lookup for
Chang--Chen Part II (DOI 10.1137/24M1716070) found additional
candidates. Scope conclusions below are based on the cited primary
sources rather than OpenAlex's indexing:

- [Zhu--Yu, Annali SNS, Theorems 1.1--1.2 and §2](https://journals.sns.it/index.php/annaliscienze/article/download/7364/2935)
  covers all real nonzero **four-body masses** for physical
  finiteness and excludes signed complex continua with
  positive masses. It is not a bound on limiting values
  of the complex signed energy as two or three masses tend to zero
  out of the positive orthant, and does not cover a four-label
  partial system with the tail's second force row missing.
- [Dias, arXiv:2601.07962v1, §5](https://arxiv.org/html/2601.07962v1)
  gives generic finiteness on the Dziobek stratum (rank one,
  dimension \(n-2\)) and a uniform bound on the number of generic
  solutions, not an a priori bound on positions or energies.
  The rank-one equation used in the quarter proof is classical.
- [Dias, arXiv:2608.07771v1, Proposition 7.2, §8.1 and Appendix A](https://arxiv.org/html/2608.07771v1)
  generalizes Dziobek--Williams equations and expands them
  for planar \(n=6\); it explicitly leaves even the existence
  of a vertically degenerate planar six-body configuration
  open in its discussion following the generic-stratum computations.
  These coordinate equations alone do not settle finiteness on
  the quarter-mass slice.
- OpenAlex lists a five-equal-masses six-body item under
  [Zenodo DOI 10.5281/zenodo.25166169](https://doi.org/10.5281/zenodo.25166169).
  The repository record/PDF did not open in the public source
  lookup, so no result from this candidate is used or claimed.
  Regardless of its advertised scope, the quarter family here has
  exactly one equal pair when the lights lie in the stated
  separated orders and small real boxes.

- [Tomar, §7.3, Proposition 7.11 and §8](https://hexagonmath.org/pdf/2611.00377v1#page=27):
  **the published polynomial \(F\) vanishes on the entire quarter
  slice**, not merely on some of its fibres. For
  \(\mu=(1,1,1/4,d)\) with arbitrary fourth mass \(d\), take
  \(s=4,t=-4\), \(\xi=(1,-1,0,0)\), \(P_{12}=1\),
  \(P_{13}=P_{23}=-2\), \(P_{14}=P_{24}=P_{34}=0\), and drift \(c=0\).
  The four z rows in the projective system vanish by the static
  quarter-mass triple. In the three drift rows the first two sums
  are \(\xi_k\) times the cleared static identities
  \(\sum_{\ell\le3,\ell\ne k}\mu_\ell P_{k\ell}/
      (\xi_k-\xi_\ell)=0\), while the third row has
  \(\xi_3=\xi_4=0\) and \(P_{34}=0\). The core triangle has
  \((a_{12},a_{23},a_{31})=(2,-4,-4)\), giving
  \(16-8-8=0\), and the three triangles through label four
  have at least two zero edges. These are all eleven equations,
  checked by verify-quarter-prior-art.py. The witness is a point
  of \(Z(\mu)\), not a solution of the open core \(C_4\), because
  three \(P\)'s vanish. By definition it lies in \(B_C\), so every
  allowable \(h_C\) vanishes on it. Section 8 uses \(h_C\) in the
  orbit product defining \(F\), giving \(F(1,1,1/4,m_4,m_5,m_6)=0\).
  This demonstrates noncoverage by the stated sufficient condition,
  not a claim of infinite configurations or a flaw in Tomar's result.
- [Chen--Tong Part I, equation (44) and Table 2](https://arxiv.org/html/2610.23329v1)
  retain No. 7 under Chang--Chen Part II §6.3. The [authors' combined
  preprint §11.1 and Table 2](https://arxiv.org/pdf/2303.02853#page=57)
  reports \(\mu_5(m_4,m_5,m_6)=0\) for No. 7. Its \(\mu_3\)
  factor has one signed square-root expression
  \(\mu_1(1/4,1,1)=1/2-1+1/2=0\).
  On positive masses this factor is equivalent to
  \((ab+ac+bc)^2-4abc(a+b+c)=0\), which an exact check
  also evaluates at the quarter triple. The standard coarse
  \(E_{40}\) formed using this reported relation therefore contains
  the whole quarter slice after orbit completion. The Part I
  construction allows choices of polynomials; no claim is made
  about any arbitrarily strengthened necessary-polynomial system.
  The publisher exposes the Part II abstract and author supplement;
  the factor was read directly in the authors' combined version.
- Liu--Liu's hyperplane-generic theorem and two-fixed corollaries
  give no assertion for each point of this codimension-two slice:
  a relative open in a containing hyperplane can miss the entire
  slice. The quarter result uses its actual place arithmetic, not
  either generic theorem. Neither this comparison nor the OpenAlex
  search establishes a novelty or publication priority claim.
