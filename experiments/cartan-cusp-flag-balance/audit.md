# Verification and review

## Exact arithmetic

- `verify.py` certifies the strict winner comparisons on each of 192 open simplices by checking their vertices and barycenters. It checks the mass of each translated four-cycle event and rational root brackets at three values of the parameter. A wall control detects nonunique winners. In a separate test, the signed degree of a periodic piecewise-affine map is zero at 293 rational targets with preimages. Reversing the orientation of one triangle and re-evaluating the degree is detected at 78 targets.
- A clean-room Claude Opus independent calculation produced the difference-basis representation, determinant and row-space routines used in `independent.py`. The final driver exercises the results used in the paper. Including normalization, the cumulative ranks in successive exterior degrees are 2 in dimension two, 5 and 6 in dimension three, and 10, 19 and 20 in dimension four. The uniform alternating-subgroup control passes the lower-degree tests and fails the determinant test. The uniform square-symmetry law passes every exterior test.

- A separate blind calculation supplied the affine Weyl chamber enumeration and Newton-basis reduction in `independent_quartic.py`. This enumerates eight coroot cosets times 24 chambers and tests all root orderings in the searched translates. A reduced basis must agree with its Vandermonde covolume exponent. The published driver uses the asymptotic arithmetic from that implementation. It recovers all 24 labeled masses, including 7/192 for the identity. With its representatives, omitting all unit translates loses 24 chambers. Using the unreduced power basis gives the wrong reading at all 192 chamber centers.

The finite checks provide exact certificates for the volume calculation and test the algebraic consequences of stationarity. The analytic estimates for arbitrary invariant probabilities are proved in the manuscript.

## Mathematical audits

A tools-disabled Claude Opus proof session received only the general mathematical questions, without the manuscript, the representation checks or the quartic example. It independently derived the exterior identities, the dimension-three uniformity law and the quantitative Weyl error. Its heights were minimum covolumes of rank-*k* sublattices. It used Minkowski's second theorem to identify the minimizing sublattice at a large gap and averaged Stokes' identity on expanding balls to prove cancellation of its orbit minors. It also recovered the symmetric split-unit example and the formal square-symmetry obstruction. The sharper angular estimate restricted to the deep region and the Borel-weighted radial parity estimate were checked in the separate manuscript review.

A blind quartic review received the polynomial and the qualitative claim, without the table, proofs or scripts. Claude Opus recovered the three fractions, their correspondence to the positions of the close pair, the identity probability, and the sign-period argument. Its independent code is the source of the coroot and covolume routines in the quartic replay. Only the asymptotic arithmetic is needed here.

A separate read-only manuscript review confirmed Theorems 1–3 and independently derived the quartic law using the box in differences from the first coordinate. The review requested a signed interval for the symmetric family's root estimate, an explicit subsequence hypothesis in the corollary, a degree control that recalculates a changed map orientation, and access to the source and audit notes. The revisions supply these, the box proof of chart coverage, and explicit sign and measurability conventions.

On rereading the revisions, the manuscript referee returned **ACCEPT** and confirmed the elementary box argument as well as closure of all four requests. The referee worked read-only. The three executable arithmetic checks were separately replayed.
