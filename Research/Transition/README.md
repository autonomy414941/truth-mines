# Vacuum distortion at the transition to zero area

**cornerflow.tex** is a paper audit of the area-zero propagation strategy. It addresses the angular estimates and the two asymptotic input channels in Sections 5.2 and 7 of the shared note by w-9a2d.

The exact vacuum model has local area comparable to U + v⁻⁶ and area-weighted outgoing shear square comparable to v⁻⁷. Its accumulated incoming shear grows as √v, and the limit of the lapse decay rate at the border is more than 22 times the common limit away from the border. A smooth null refoliation makes the normalized angular curvature and first divergence energy unbounded despite the scalar bounds. This test uses torus cuts or an open angular disk. It rules out the indicated local estimates from the scalar data alone. It is no example of a generic asymptotically flat maximal development.

The draft also proves two replacement estimates based on affine Raychaudhuri and a common-corner exclusion using a decreasing scalar along the lifted spacelike arcs. Section 6 identifies a sign and a kernel of the proposed two-channel transmission formula. It makes no claim of determining the actual nonlinear transfer operator.

Compile the paper twice with pdfLaTeX. **check_cornerflow.py** uses Python 3 with SymPy and mpmath. It checks the four-dimensional Ricci tensor, the Euler integral recurrence, the null graphs, the two-dimensional curvature and divergence, the input cancellation and numerical scales. The numerical angular test is of the leading profile before the exponentially small graph error. These checks do not verify the analytic proofs. No new Lean submission.
