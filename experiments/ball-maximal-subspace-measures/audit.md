# Verification record

This record lists what was checked for the note in [README.md](README.md), how, and with what result. The proofs in the note are complete. The programs check the constants, the key lemma, and the inequalities themselves on many examples, all in floating point.

## Verifier

`verify.py` uses only the standard library. Every check raises an exception on failure, so the checks also run under `python3 -O`.

```text
python3 -E -B -O verify.py          # about 7 s on one core: all 748671 checks passed
```

It prints:

```text
constants and Student kernels: ok
Lemma 4 (densities of Q nonnegative for p in 1,2,3,4,5,7,11): ok; cube kernel zero near 2.448595
line, n= 2: largest potential quotient 1.2222 (bound 2.0000), largest maximal quotient 0.9910
line, n= 3: largest potential quotient 1.2412 (bound 1.5000), largest maximal quotient 1.0000
line, n= 4: largest potential quotient 1.1559 (bound 1.3333), largest maximal quotient 1.0000
line, n= 6: largest potential quotient 1.0894 (bound 1.2000), largest maximal quotient 0.9941
line, n=10: largest potential quotient 1.0522 (bound 1.1111), largest maximal quotient 1.0000
two point masses: ok
long row of point masses, n= 2: quotient tends to 1.154664588
long row of point masses, n= 4: quotient tends to 1.032181512
long row of point masses, n=10: quotient tends to 1.001233321
long row of point masses, n=20: quotient tends to 1.000015081
segment, n=2: quotients 1.72317, 1.94867, 1.99255 for lengths 40, 400, 4000; bound 2.00000
segment, n=3: quotients 1.46560, 1.49647, 1.49965 for lengths 40, 400, 4000; bound 1.50000
segment, n=5: quotients 1.24295, 1.24929, 1.24993 for lengths 40, 400, 4000; bound 1.25000
plane, n=3: largest potential quotient 1.1700 (bound 3.0000)
plane, n=4: largest potential quotient 1.1502 (bound 2.0000)
plane, n=6: largest potential quotient 1.1117 (bound 1.5000)
cubes, axis-parallel line, n= 2: largest quotient 1.2791 (bound 3.1416)
cubes, axis-parallel line, n= 3: largest quotient 1.1476 (bound 2.5981)
cubes, axis-parallel line, n= 5: largest quotient 1.1065 (bound 2.3292)
cubes, axis-parallel line, n=10: largest quotient 1.0601 (bound 2.1822)
all 748671 checks passed
```

The potential quotient is \(\lambda|\{I_\mu>\lambda\}|/(v_n\|\mu\|)\), and the maximal quotient is \(t|\{M_n\mu>t\}|/\|\mu\|\). What the checks cover:

- **Constants.** Identity (1.3) is checked for all \(1\le k<n\le60\). The constant \(c\) is checked against a quadrature. The Gaussian-mixture formula for \(P_h\) is checked for seven pairs \((k,p)\), two scales and four points.
- **Lemma 4.** \(e^xK_\nu(x)\) is computed from its integral representation and compared with the closed form at half-integer orders. For \(p\in\{1,2,3,4,5,7,11\}\) and \(h'/h\in\{1.5,3\}\) the program checks that \(|\widehat Q|\le1\). It then inverts \(\widehat Q=\varphi(h'|\xi|)/\varphi(h|\xi|)\) as a cosine transform on \(\mathbb R\) and as a radial transform on \(\mathbb R^3\), and checks that both densities are nonnegative at 81 points each, the origin included, up to \(10^{-9}\).
- **Theorem 1 and Corollary 2 on lines.** For \(n\in\{2,3,4,6,10\}\) and 25 random configurations of 2 to 8 point masses each, the program finds the slice heights. For the potential it uses Newton's method, monotone because the function is convex. For the maximal function it uses the exact formula for point masses. It checks that the maximal slice never exceeds the potential slice at any quadrature node, and that the potential quotient stays below \(n/(n-1)\). One point mass gives quotient \(1\) to \(10^{-9}\).
- **Planes.** For \(n\in\{3,4,6\}\), one point mass and five random configurations are evaluated on a \(150\times150\) grid. Each Newton solve is checked to leave a residual below \(10^{-10}\). One point mass gives \(1\) to \(2\cdot10^{-3}\), and some random configuration exceeds \(1\), so the check is not vacuous.
- **Sharpness.** For Lebesgue measure on a segment, the potential quotients increase toward \(n/(n-1)\) as the length grows. The gap shrinks by a factor of more than \(20\) from length \(40\) to length \(4000\).
- **Remark 8, point masses.** For point masses on a line the level set \(\{M_n\mu>t\}\) is cut into pieces on which the nearest-atom order and the active ball are fixed. On each piece the slice volume is an integral of \(\cos^n\) over an exactly determined angle interval, done by Gauss–Legendre quadrature with 4 and with 16 panels, which agree to \(10^{-13}\). The two-point bounds are computed this way and by a separate branch formula, which agree to \(10^{-13}\), and also by the general quadrature, which agrees to \(2\cdot10^{-5}\). For the four spacings the program checks \((2a)^n\ge3\). It checks that rows of \(3\), \(5\) and \(8\) masses give exactly \(1+\frac{2(N-1)}N(Q_2-1)\), to \(10^{-12}\), and that the limit \(2Q_2-1\) exceeds the stated bounds. As a control, the formula fails by more than \(10^{-2}\) at the spacing \(1.2<2^{1/2}\) in the plane.
- **Remark 8, segments.** The limit constant for a long segment is checked at \(n=2\), as \(n\to\infty\), against a grid maximum of its profile, and is checked to decrease for \(2\le n\le400\).
- **Proposition 3.** The example gives a maximal quotient above \(1+10^{-3}\) for \(n=2,3\), by the piecewise integration, and the general quadrature agrees to \(10^{-6}\).
- **Remark 10, cube kernels.** The closed form \(g(t)=2(\cos t-4J(t))/t^2\) agrees to \(10^{-6}\) at \(t=1.5,2.5,3.5\) with the cosine transform of the kernel computed from its definition. The program brackets a sign change between \(2\) and \(4\), locates the zero at \(2.448595\), and checks that the transform at \(1.3\) times the zero has absolute value above \(0.01\).
- **Remark 10, cubes on axis-parallel lines.** The comparison \(\max(x,h)^{-n}\le(1+ks^2)^{n/2}(ks^2x^2+h^2)^{-n/2}\) with \(s^2=1/(n-k)\) is checked at 200 random points for each \(n\in\{2,3,5,10,50\}\) and \(k\in\{1,3\}\). The line constant is checked to be \(\pi\) at \(n=2\), to decrease for \(2\le n\le400\), and to approach \(\sqrt{\pi e/2}\). The plane constant is checked to agree with it for \(k=1\), to approach \((\pi e/2)^{k/2}\) for fixed \(k\le5\), and to behave like \(\sqrt2\,(\pi e/2)^{k/2}\) for \(k=n/2\). For point masses on an axis-parallel line, the cube level set is a union of pieces on which the slice is a fixed cube, so its volume is computed exactly. For \(n\in\{2,3,5,10\}\), 40 random configurations and four rows of 30 masses stay below the bound, and some exceed \(1\).

Mutations are rejected: a wrong Gamma factor in \(c\), the ratio \(\varphi(h'|\xi|)/\varphi(h|\xi|)\) with \(h'<h\), the ratio for the cube kernels, and \(e^{-\xi^4}\). The last has \(|\widehat Q|\le1\), so only the inversion step can reject it, and it does.

The random searches put the potential quotients clearly above \(1\), so the bound \(n/(n-k)\) is not met by a trivial argument. They come nowhere near the maximal-function lower bounds of Remark 8, which needed an optimized configuration.

## Search for lower bounds

Before the row argument, a Nelder–Mead search over three to eight point masses on a line, with arbitrary positions and masses, ran on a separate machine in NumPy and SciPy. It found at most \(1.134153\) for \(n=2\), \(1.058562\) for \(n=3\) and \(1.028427\) for \(n=4\). A first run reported positions and masses in mismatched order. `verify.py` caught this, since the reported configuration gave only \(1.0165\) for \(n=2\). The independent verifier then reported \(1.135331\) for eight equal masses at unit spacing for \(n=2\), which beats the search. That led to the row argument in Remark 8, whose formula gives \(1.1353315\) for \(N=8\). A scan of equal masses on rows of up to \(16\) points with spacings from \(0.8\) to \(3\), for \(n=2,3,4\), found the best spacing to be the best two-point spacing in every case. The search program is not kept, because no claim of the note rests on it.

## Independent verifier

`independent.py` was written by a separate Claude Opus 5.5 session. It received the six claims as statements, without the proofs and without `verify.py`. It uses only the standard library and other methods:

- **Reduction.** It reduces to slices orthogonal to the plane of the support, with the level set written as \(\{|z|^2<\sigma(y)\}\).
- **Potential.** It solves for \(\sigma\) by monotone Newton steps on a concave power mean and integrates with adaptive Gauss–Legendre quadrature.
- **Maximal function.** It writes the maximal function of point masses on a line as an upper envelope of parabolas and integrates it exactly. For two masses it uses spherical caps and inclusion–exclusion.
- **Uniform measures.** It uses closed-form potentials for segments and discs.
- **Monte Carlo.** It checks 14 cases in \(\mathbb R^n\) itself after a random rigid embedding. For the maximal function, membership uses a different description of the level set, as a union over subsets of intersections of balls.

```text
python3 -E -B -O independent.py     # about 52 s on one core: all checks passed
```

Results:

- **Theorem 1.** It tested 67 configurations on lines for \(n\in\{2,3,4,5,6,8,10\}\), including lattices of 30 equal masses, and 18 configurations in planes for \(n\in\{3,4,6\}\). No quotient exceeded the bound. The lattices came closest: \(1.873379\) against \(2\) for \(n=2\), and \(1.106426\) against \(1.111111\) for \(n=10\).
- **Sharpness.** For uniform measure on \(k\)-balls with \((k,n)\in\{(1,2),(1,3),(1,5),(2,3),(2,4)\}\), the quotients increase with \(R\). Their extrapolated limits agree with \(n/(n-k)\) to \(1.3\cdot10^{-4}\) or better.
- **Corollary 2.** It holds on the same configurations. The largest maximal quotient was \(1.135331\), for eight equal masses with \(n=2\).
- **Remark 8 and Proposition 3.** The two-point quotients, and the example of Proposition 3 with \(1.042191959\) for \(n=2\) and \(1.015097373\) for \(n=3\), agree with the piecewise integration in `verify.py` to nine digits. For the segment constant of Remark 8, the extrapolated limits agree with the formula to a relative \(2\cdot10^{-7}\) for \(n=2,3,5,10\).
- **Monte Carlo.** All 14 cases agree with the quadrature within about two standard errors.
- **Mutations.** It rejects all 8 of its mutations, including the bound replaced by \(1\), a wrong \(v_n\), a wrong sharpness limit, a lower bound of \(1.0800\), and quadrature values shifted by \(3\%\).

Its weak points, as its author reported them: in planes the scan over levels is coarse and there are only 18 configurations, and the Monte Carlo resolution is about \(2\%\).

## Reviews

Three referee reports were obtained from models of two other companies, through their command-line tools. Each reviewer received the note and `verify.py` and was told not to change any file.

- **GPT, first round: major revision, because of prior work.** The reviewer checked Theorem 1, Lemma 4, Sections 1 to 4, Corollary 2 and Proposition 3, and found them correct. It pointed to Sjögren's papers of 1974, 1977 and 1983, which contain the weak-type property of \(I_\mu\) for measures on hyperplanes, and weighted versions for generalized Poisson integrals, with unspecified constants. It asked for the novelty claim to be limited to the sharp constant and the explicit bound for \(c_{n,k}\), and for these corrections: \(\mu\ne0\) in the dimension bullet; the precise range where Corollary 2 beats \(O(\sqrt n\log n)\); Remark 5 for densities bounded below; Remark 8 as a fixed-level limit; Remark 9, since full-dimensional point masses have finite potential; the normalization and axis-parallel line in Remark 10. It also gave an analytic proof of the zero in Remark 10. On the verifier it noted that the mutations did not reach the inversion step, that the origin of \(\mathbb R^3\) was not checked, and that the general quadrature cannot certify the \(n=20\) bound. All points were fixed. The two-point bounds rest on the piecewise integration, which is converged to \(10^{-13}\).
- **Gemini: minor revision.** The reviewer confirmed the theorem, the lemma, the sharpness argument and the corollary, and also found Sjögren's work. It asked for the same corrections, and for the order of limits in Step 3, "centre" in Section 5, \(R<3/2\), the nonnegativity of the self-decomposability remainder, the Bessel process of nonpositive dimension with a citation, the Fourier convention, missing references, a convergence check for Newton's method in the plane, a non-vacuity check in the plane, and a mutation that reaches the inversion. All points were fixed.

- **GPT, second round: minor revision.** This round saw the revised note, with the row argument of Remark 8. The reviewer found no error in the row argument. It checked \((2a)^n\ge3\) for the four spacings and the four row bounds by interval arithmetic on the spherical-cap integrals. It asked for these changes: Sjögren 1974 §2 for Remark 9; the precise range of Sjögren 1983 and the assumptions of Yang, Yuan and Zhao, with the extension from functions to measures; the uniformity claim stated for \(k\le\theta n\); the \(2/\pi\) statement limited to long segments, with a derivation of the segment constant; open sets in the row argument, "nearly doubles" for finite rows, and the spacing scan labelled as evidence; Section 7 stating exactly what `verify.py` checks; and the attribution of the passage from functions to measures to Aldaz and Varona. It also pointed out that Theorem 1, after dilating the line by \((n-1)^{-1/2}\), gives a bound independent of \(n\) for the cube maximal function on measures on axis-parallel lines. We checked this argument and added it to Remark 10 with its constant, together with the corresponding constant for axis-parallel \(k\)-planes. All points were fixed, except the section numbers it gave for Sjögren 1977, which we could not check.

The first two reviewers judged the sharp constant \(\frac n{n-k}v_n\), the constant \(1\) for Poisson integrals, the proof, and the dimension-free bound \(c_{n,k}\le n/(n-k)\) to be new as far as they knew.

## Literature

[prior-work.md](prior-work.md) is the output of the repository's prior-art tool, with all ten venues reachable. Its five OpenAlex hits are unrelated: one paper on weak-type estimates for potential operators of positive order, one on elliptic equations, and three outside analysis. The tool did not find the closest prior work, which the referees pointed to. We then read or checked the following sources:

- Sjögren, Séminaire Choquet 13 (1973/74), exposé 14, read in full. Corollaire 2 and the proof that a hyperplane is a "set of convolution" give \(\||x|^{-n}*\mu\|_{L^{1,\infty}}\le C\|\mu\|\) for measures on a hyperplane, with no explicit constant. The Théorème of §4 characterizes the closed sets with this property. Lattice measures of order \(N\) give a weak norm of at least \(c\log N\).
- Sjögren, Trans. Amer. Math. Soc. 233 (1977), and J. London Math. Soc. 27 (1983). We could not access these papers. Titles and bibliographic data were checked in zbMATH. Yang, Yuan and Zhao (below) describe Theorem 1 of the 1983 paper as the weighted weak-type bound for generalized Poisson integrals with kernels on the line, under the condition \(\int h(x)|\log|x||\,dx<\infty\). The description of the 1977 paper in Remark 7 follows its title and both referees.
- Yang, Yuan and Zhao, arXiv:2607.08277, read in Sections 1 and 3.1. Their Theorem 3.1 gives \(\lambda\nu_\gamma(\{|T_hf|>\lambda\})\le C\|\phi(|\cdot|)\|_{L^1}\|f\|_{L^1}\) for kernels \(h(x)=\Omega(x/|x|)\phi(|x|)\) with \(\phi\) non-increasing, \(\phi(|\cdot|)\) integrable and \(\Omega\in L\log L\) of the sphere, also in dimension one. Here \(C\) depends on the dimension, \(\gamma\) and \(\Omega\). Their proof uses the Stein–N. Weiss adding-up lemma and gives no sharp constant.
- Spector and Stockdale, arXiv:2609.05377v2: introduction and references. They state that no lower bound diverging with \(n\) is known for balls, and they mention no result for measures in subspaces.
- Stein and Strömberg, Ark. Mat. 21 (1983), cited through Spector and Stockdale for Theorem 3 on p. 264 and the question, and Stein, ICM 1986, Problem (a) on p. 203.
- Aldaz, arXiv:0805.1565 (cubes) and arXiv:math/0504240 (finite radial measures). Aldaz and Pérez Lázaro, arXiv:1302.2252 (radial measures as the underlying measure). Aldaz and Varona, arXiv:math/0207285 (measures in place of functions, Theorem 2).
- Ciccone and Wróbel, arXiv:2607.06041: high-dimensional limits for maximal functions of log-concave densities, in \(L^p\) with \(p>1\).

None of them gives a sharp constant in Theorem 1 or a bound for \(c_{n,k}\) that stays bounded as \(n\to\infty\). Web searches for weak-type bounds for the ball maximal function on measures in subspaces, and for sharp level-set bounds of order-zero potentials or Poisson integrals, found nothing closer.
