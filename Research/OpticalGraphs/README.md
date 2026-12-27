# Can two limiting optical values fill an exit chart?

Research draft for the strong cosmic censorship problem. See [slab.tex](slab.tex) for the full statements. Typeset with pdflatex twice. Run [check_slab.py](check_slab.py) with Python 3 and SymPy. There is no implementation of the generic claim here.

A Hamilton–Jacobi identity bounds the gap to the terminal optical value on every observed subball. A path in a spacelike chart slice follows a succession of incoming angular flows, each frozen at the lower endpoint of its interval. Its total length is bounded even if the other optical coordinate folds back many times. The estimate uses the incoming affine length and the screen norm of the commutator of the two null directions. It requires neither a limiting shift nor bounds on its angular derivatives.

The source must have the specified optical domain. Null convergence suffices for the two Raychaudhuri estimates. The target only needs continuity and nondegeneracy. The paper includes sufficient conditions for exponential and polynomial rates. It leaves the source estimates from generic Cauchy data and the classification of possible future exits open.

The script checks the graph and path identities on 128 exact rational jets, the flat sharp example, folds, mesh bounds and rate thresholds. It includes two tests for the companion compact-footprint audit, namely a vacuum Rosen metric with arbitrarily high shear peaks and the Misner affine and curvature calculation. The analytic proofs need independent review.
