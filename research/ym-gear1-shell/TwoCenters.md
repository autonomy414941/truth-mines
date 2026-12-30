# The square-root test LXXI. Two centers remove the link hypothesis and give 1.15 and 3.20

For **every** SU(2) Wilson solution on all links of the unit lattice \(\mathbb Z^4\), we get
\[
 \boxed{\qquad \sum_p s_p\le 12\pi^2/11\quad\Longrightarrow\quad
    \max_p s_p<23/20,\quad \max_e D_e<16/5 .\qquad}                            \tag{1}
\]
Here \(s_p=1-\tfrac12\operatorname{Tr}U_p\), \(D_e=\sum_{p\ni e}s_p\), geometric plaquettes counted once. No sign assumption on the traces, no prior link estimate, no assumption of stability. The proof includes integer witnesses for the whole chain. In particular the previously reported Gear 2 bounds on the two maxima need not be imported.

Consequently every face has \(\operatorname{Re}P_p>-3/20\), and \(|\operatorname{Im}P_p|^2\ge .85\,s_p\) with strict inequality on each nonidentity face. The staples at each link sum to a **positive** multiple of that link, of coefficient strictly above 2.8. If \(\sup|\operatorname{Im}P_p|\le\sqrt{391}/20\), then all normalized traces are at least \(3/20\). These are local restrictions. There is no assertion yet that a finite-action solution under this budget must be flat except on the smaller range proved earlier.

## 1. The induction has a starting point

The maxima exist because of summability (\(\sum_eD_e=4\sum_ps_p\)). Recenter when specified below. Use the 30-path and mixed moment proof in LXX, with two extensions.

1. In a **face** test with diagonal depth r, impose the two diagonal tests on all plaquettes in \(P_{r-1}\). The entry “none” omits every inequality involving an a priori link cap. The bound 288 in (4) of LXX only uses \(s_p\le2,D_e\le12\).
2. In a **link** test set \(E\) equal to a maximizing link, start at its six incident faces, use the same shell expansion and write \(d=D_E\). The face cap c is uniform. No particular face has to maximize. The averaging group now fixes E, with a reflection of its own direction and signed permutations of the three other directions (order 96). In the doubled coordinates with \((1,1,0,0)\) parity at vertices, E is centered at \((0,1,0,0)\). Use affine permutations relative to that point. The link program always uses \(0\le s_p\le c\) on every diagonal including the face at the origin.

Use the scalar Gram lists of LXX with d in place of the maximal face, expanding d as the sum over the initial six. The other linear inequalities for \(l\le d\le h\) use only the products
\[
 \begin{gathered}
   (d-l)(h-d),\qquad \{d-l,h-d\}\{s_p,c-s_p\},\\
   \{s_i,c-s_i\}\{s_j,c-s_j\},\qquad
   (d-D_e)\{s_i,c-s_i,d-l,h-d\},\qquad
   (d-D_e)(d-D_f)
 \end{gathered}
\]
and individual nonnegative factors. A product of sets denotes all choices. Again a subset suffices. Use the same exact link force equations, vertex, triangle and path Gram constraints.

## 2. The order of the tests

Each row gives an exact lower bound rounded down on the sum of defects in the specified patch. All exceed \(10.76685>12\pi^2/11\), using \(\pi<355/113\). A face row lists any link bound used and a link row lists the face bound used. Depth is counted from the face or link initial list.

| witness | centered at | maximum interval | other bound | depth | r | lower bound |
|---|---|---|---:|---:|---:|---:|
|free130|face|1.30–1.45|none|4|3|10.81166903|
|free145|face|1.45–1.50|none|4|2|10.84910784|
|free150|face|1.50–1.55|none|4|2|10.91011504|
|free155|face|1.55–1.62|none|4|2|10.95508825|
|free158|face|1.58–2.00|none|4|2|10.76793186|
|link400|link|4.00–5.00|1.40|3|2|11.83148946|
|link450|link|4.50–8.40|1.40|2|2|11.16198556|
|star120,125,140 (LXX)|face|1.20–2.00|4|4|2|10.76875143|
|link380|link|3.80–4.00|1.20|3|2|11.69287883|
|free115|face|1.15–1.20|4|4|3|11.07180336|
|link350|link|3.50–3.80|1.15|3|2|11.31392463|
|link320|link|3.20–3.50|1.15|3|2|10.86090761|

The first five rows give \(s_{\max}<1.30\) unconditionally under the action hypothesis. Then \(d\le 6s_{\max}<7.8\) so the next two give \(d<4\). LXX now applies without any external input and gives \(s_{\max}<1.20\). The next two rows give \(d<3.8\) and \(s_{\max}<1.15\). The last two give \(d<3.2\), proving (1). No sums of possibly overlapping patch costs have been taken.

## 3. Verification

Use `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with the same revision as `TwoCenters.md`. In that directory run

    python3 -B -O -W error starchain.py
    python3 -B -O -W error tetrastar.py

The first regenerates the integer forms, checks all the witnesses in the table and uses separate processes when changing the symmetry. The second tests the generators against a noncentral stationary solution. Assign the four constant unit links \((0,i,j,ij)/\sqrt3,\ i,j\in\{-1,1\}\) to the four directions. With these tetrahedral directions, conjugation of an imaginary vector by any link is reflection through its line, and the sum of the four line projections is \(4I/3\). Thus the staple sum at a link is parallel to the link. Every face has cosine \(-7/9\). The link sum of defects is \(32/3\). Either lattice reflection or a permutation of the tetrahedral labels preserves the scalar data (an odd permutation can be implemented with a simultaneous overall sign and a proper rotation). We test the full face and link programs with intervals and bounds containing these values. All moments used have denominators dividing \(9^3\). A fraction-free positive semidefinite test checks the two sets of Gram blocks, including the singular ones. This fixture has infinite total action and serves only as an orientation and consistency check.

The extra data are integer linear multipliers and integer Gram factors, evaluated by the coefficient-by-coefficient rule of LXX. Numerical fits, including fits stopped by numerical errors, are excluded from the proof calculation. Only the standard library is needed. The 1.15 and 3.20 bounds concern the classical stationary problem and do not supply the weak quantum crossover.
