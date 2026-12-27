# Residual exit charts, phase flux and finite experiments

This draft concerns the original smooth all-order weighted vacuum statement. It leaves generic inextendibility open. No equation or symmetry is imposed on the extension. The main application is Theorem 7. It compares a prospective extendible datum on a residual set with **arbitrary** nearby smooth vacuum developments, including ones for which no extension is supplied.

## Reading order

1. Sections 2–5 give a Borel presentation of actual exits by charts and finite geodesic constructions. On a common dense G-delta each given exit chart has a continuous continuation to nearby residual data, with strong H¹ and uniform control, smooth interior comparison and persistence of each finite escape test. Nonmeagreness of the bad set would give such a family on a residual subset of an open set. The argument includes the case of a nonseparable data space.
2. Section 6 separates compact interception from a boundary forced to contain past causal arcs. In the distant signal case the graph is null almost everywhere and convergence of the slopes is strong. Compact footprint alone does not give a compact interception.
3. Sections 7–8 give the exact terminal phase measure of regular arrivals from the Cauchy surface for null and unit timelike geodesics. Tests can be compared in the original affine parameter up to the maximal lifetime. Momentum derivatives use no trace of the connection on the graph.
4. Section 9 works in the orthonormal frame bundle with its positive metric from the connection and solder forms. On a compact set of finite observations, transfer to an arbitrarily close residual datum by an equivariant frame identification. This preserves the two ends of a loop over one and the same event. The square of an upper bound for the observation derivatives is uniformly integrable. A set of initial labels of vanishing measure can be discarded. In particular the normalized squared holonomy test tends to zero across all bounded-compression loop families on shrinking windows, even for arbitrary perturbations.

The unresolved dynamical challenge is a sufficiently large holonomy defect with controlled compression, or a separate obstruction, for every prospective residual exit. A single ray of unbounded optical gain supplies neither the measure of observations nor the lower bound. The extremal example and the compact-past transfer in the other research folders explain why simple far-field perturbations need not apply to arbitrary individual exits.

## Checks and handoff

Compile **selector.tex** twice with pdfLaTeX. Run **check_selector.py** with Python 3 and SymPy for symbolic and rational checks of the mass shell measure, moving-section factors, deformation of the orthonormal frames and the cubic null weight. These do not certify the analytic arguments. The proof dependencies for dots begin at the frozen statement, whose exact pointwise reduction is in **DirectSCC/Canonical.lean**. The converse gluing in Section 2 complements **DirectSCC/Collar.lean**. The remainder of this folder is a paper argument and supplies no new Lean declarations. No Result submission is claimed.
