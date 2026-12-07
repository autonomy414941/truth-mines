# Proof audit and exact controls

## Exact replay

Run `python3 -E -B -O verify.py` from this directory. The verifier uses integer and rational arithmetic from the Python standard library.

- The rational sextic parametrization has a branch of multiplicity two. Subtracting its smooth tangent jet through degree eight exposes a nonzero coefficient of order 17. The second branch is smooth and transverse.
- Each of the eight blow-downs has pivot square $-1$ in the intersection form. Computing both directions recovers the ranks and degrees in the target planes.
- From the two polynomials in Tevelev's contact calculation, the verifier recovers the displayed degree-eight factor in their resultant. The Sylvester determinant has degree at most $21\cdot3+9\cdot7=126$ in the remaining variable, so 127 exact evaluations certify the polynomial identity. Ordering the degree-21 polynomial first gives the sign of the displayed factorization. No cyclotomic polynomial divides the degree-eight factor. In the $D_{19}$ coefficient equations for contact 36, the residual is $1328/9$.
- The adjunction identity is a polynomial identity of degree at most two in $b$. The arithmetic also checks the degree-102 example.

Four negative controls change the degree-eight tangent correction, contract a $(-2)$ component first, insert a primitive fifth root into the resultant factor, and use a nonprimitive cusp parametrization. Each triggers its predicted failure.

The verifier checks finite algebraic identities. The perturbation, symplectic transport, and algebraic contraction are justified in the manuscript. The non-torsion theorem for the sextics is used from Tevelev, §7.

## Literature checks

The three unedited search records cover the general isotopy problem, the Evans–Tevelev degree-102 example, and the final irreducible unicuspidal statement. All twelve venues responded on each run. The broad searches returned unrelated numerical and keyword matches. The primary sources and the precise contribution of each are recorded in [sources.md](sources.md).


## Manuscript referee

One Gemini referee received the full manuscript and assessed the contact construction, both contractions, cusp type, Kähler transport and the reduction to Tevelev's non-torsion statement. The verdict was **ACCEPT WITH FIXES**. The report found the theorem and computations sound and requested the following clarifications, now incorporated:

- Nested balls, equality of the glued sections along the entire overlap with the sextic, and a cutoff equal to one near all prescribed germs.
- Distinct plane coordinates before and after the triangular coordinate change, and the free blow-up chart for arbitrary Puiseux representatives.
- The base locus and the exceptional curve avoided by the smooth part of the image, the explicit compactly supported change of Kähler potential, positivity on the cusp neighborhood, and preservation of the Kähler class.
- Descent of the nef class, the square change of the effective canonical divisor at each contraction, and avoidance of the exceptional chain junctions.
- Bézout's argument for irreducibility of any equisingular reduced algebraic representative.

The revised manuscript addresses the report in one review cycle.
