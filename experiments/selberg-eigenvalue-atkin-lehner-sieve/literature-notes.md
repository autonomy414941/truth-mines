# Literature notes

Each entry says how far the source was read in this work. Statements in this directory
that come from a source are limited to what is listed here.

## Sources read

**[BLS]** A. R. Booker, M. Lee, A. Strömbergsson, *Twist-minimal trace formulas and the
Selberg eigenvalue conjecture*, J. London Math. Soc. (2) 102 (2020), 1067-1134,
arXiv:1803.06016v2. Read in the arXiv source: the abstract, the introduction with
Theorem 1.1 and the remarks after it, the definition of trace class, and the subsection
"Selberg trace formula in general form from [BS07]".

* Theorem 1.1: "The Selberg eigenvalue conjecture is true for Gamma_1(N) for N <= 880,
  and for Gamma(N) for N <= 226."
* A consequence that is not stated there and is inferred here: a conjugate of `Gamma(K)`
  lies in `Gamma_0(M)` when `M | K^2`, so the second part also covers `Gamma_0(M)` for
  these `M` with `K <= 226`, for example `M = 900`. A squarefree `M` of this kind divides
  `K` and is at most 226.
* Remark after the theorems: the bound was raised from 854 to 880 with a longer list of
  class numbers of the fields Q(sqrt(t^2 ± 4)); "our method suffers from an exponential
  barrier to increasing the conductor".
* The general trace formula for a discrete subgroup of PGL_2(R) with a character, which
  is Theorem 2.1 of `proof.md`.

**[BS07]** A. R. Booker, A. Strömbergsson, *Numerical computations with the trace
formula and the Selberg eigenvalue conjecture*, J. reine angew. Math. 607 (2007),
113-161. Read in a preprint text (a rough text extraction of the PDF, in which some
symbols are lost): Theorem 1 ("Selberg's conjecture is true for Gamma_1(N) for all
squarefree N < 857"), section 2.3 (newforms and the decomposition (1.1) of `proof.md`),
the statement of the sieved formula for squarefree level, the passage on the class
number computation in section 4 (computational remarks), the end of section 5 (Remark 5.4,
Proposition 5.5, Theorem 5) and section 6 (complexity and extensions). The general
Theorem 2 was read in the restatement of [BLS], not in [BS07] itself. [BS07] uses the
Atkin-Lehner involutions to divide multiplicities; it does not give a trace formula for
a single class of signs.

* Class numbers: "We computed h(d) for all d = t^2 [±] 4 < e^36, using approximately two
  weeks of time on a network of 80 Linux PCs." (The sign is lost in the text extraction;
  it is read as ± because the same lost symbol stands in `det g = ± 1` and `{± I}`.)
  Figure 4.1 is computed with `X = 36`, where `[-X, X]` contains the support of the
  Fourier transform of the test function.
* Remark 5.4: without separating the even and the odd forms the method would give the
  result only for `N < 647`.
* Proposition 5.5: the Selberg conjecture is true for `Gamma_0(N)` with a character `chi`,
  `N` squarefree `< 3000`, when the order of the local component `chi_p` is 2, 3, 4 or 5
  for every `p | N`, except possibly for two pairs of type A5 in Table 5.3 and for the
  fourteen cases of Table 5.2. For `N > 1` the trivial character does not satisfy the
  condition, so the proposition says nothing about `Gamma_0(N)` with trivial character.
  This passage was missed in the first reading and was pointed out by a reviewer.

**[SH]** A. Seymour-Howell, *Rigorous computation of Maass cusp forms of squarefree
level*, arXiv:2201.08760v2. Read in the arXiv source: the abstract, the statement of the
trace formula with Hecke operators (attributed there to Strömbergsson) and the passages
on the coefficients at the primes of the level. The formula is stated for Hecke
operators `T_n` with `(n, N) = 1`. The parities are separated by `t(n, h) ± t(-n, h)`.
The signs of `a_p` for `p | N` are found afterwards by testing every combination. The
computations cover squarefree levels `2 <= N <= 105`.

**[LD]** D. Lowry-Duda, *A database of rigorous Maass forms*, arXiv:2502.01442v1. Abstract
only.

**[CLLL]** D. Choi, M. Lee, Y. Lee, S. Lim, *The number of automorphic representations
of GL_2 with exceptional eigenvalues*, arXiv:2402.11761v1. Title, authors and abstract
only, from the arXiv metadata, which list these four authors; the line of the search
tool in `prior-work.md` shows the first three. It bounds the number of representations
with non-tempered archimedean components; it is not used here.

**LMFDB**, collection `maass_rigor` (rigorous Maass forms on Gamma_0(N)), read through
the public API on 2026-12-06: spectral parameter, symmetry and Fricke eigenvalue of the
lowest forms of levels 1, 2 and 6. These 17 values are copied into
`check_known_maass_forms.py`.

**isitsolved.com**, page of the Langlands programme, read on 2026-12-06: "Best bound
lambda_1 >= 975/4096 (Kim-Sarnak); verified for Gamma_1(N), N <= 880."

## Not read

* H. H. Kim and P. Sarnak, appendix to Kim's paper on the symmetric fourth power (the
  bound 975/4096). The bound is quoted from the isitsolved page above, not from the
  paper.
* A. Strömbergsson's notes on the explicit trace formula with Hecke operators, which
  [SH] uses. Whether these notes contain a formula for the Atkin-Lehner classes was not
  checked; the statement in [SH] is restricted to `(n, N) = 1`.
* The density results for exceptional eigenvalues (Huxley, Iwaniec, Luo-Sarnak,
  Blomer-Brumley and others). They are not used.

## Standard facts used without a source read in this work

Listed in section 7 of `proof.md`.
