# Exploration checkpoint: a stable rank-eight mixed pair in F37

**Not a machine-checked proof.** These equations and the arithmetic are a
reproducible checkpoint; the mixed-cycle specialization and nonvanishing
require a proof certificate or formalization. Run node check_spectra.js
in this directory for the exact arithmetic. No new PR is requested.

In the coordinates x=1-rt, y=r+t, put s=1+r^2, u=1+t^2. For b,d in F37
consider the double plane with affine branch
```
F=(x^2+y^2)^3 + b[(2x+y^2)^3-3(x^2+y^2)(2x+y^2)] + d.
```
Under the substitution, the branch is s^3*u^3+b(s^3+u^3)+d.
Take (b,d)=(-1,2) and (17,20). The first plane has an A5 singularity at
infinity; the second has two A2 singularities at x=1, y^2=-1 and is smooth
at infinity. For an affine check put X=x^2+y^2, S=2x+y^2: away from x=1
and y=0 the gradient test reduces to S^2=X and X^2=bS, forcing d=0 or
d=b^2 for a singularity. Neither occurs. At y=0 a direct derivative gives
the same exclusions. At x=1, F=(1+b)X^3+b+d. In the second case write
x=1+h and S=X+1-h^2; local leading terms are (1+b)X^3-3b h^2.
At the first infinity point (x,y,z)=(0,1,0), use h=x-z and the
identity S=X+z^2-h^2 in the homogeneous branch. The equation is
h^2 times a unit plus (d-1)z^6; that gives A5. The other infinity
points are simple. Thus the resolutions are K3 surfaces.

As in Draft #782, swap of r and t is the degree-two cover of the double
plane. The commuting coordinate sign changes are conjugate by swap.
Their product descends to y->-y, whose non-symplectic tame quotient is
rational. Therefore the transcendental swap-invariants are isomorphic
to the t-sign-invariants in the odd r-sign part. This is split by finite
algebraic transfer. The t-sign quotient is the j=0 elliptic family and
its odd twist has parameter
```
(s^3+b)^2*(b*s^3+d)*(s-1)^3.
```
The auxiliary E:y^2=x^3+1 and the primitive-sixth sector of the normalized
cyclic degree-six cover with this parameter give the transcendental
coefficient. Both s=0 and infinity are good and are counted in the
Euler trace formula. The branch exponent lists on the two curves are
[5,2,2,1,1,1] and [2,2,2,1,1,4].

The two full first and second traces are (-16,626) and (37,-3811).
The exact reconstruction via the two CM quartics is in the verifier,
which prints the quartics and octics. The first and second Newton
polygons have slopes (0,1^6,2) and ((1/2)^2,1^4,(3/2)^2), hence the
heights are 1 and 2 once the packets are identified. Each quartic
over Q(omega) is irreducible with group S4: modulo 7 each has a
4-cycle; the first at 19 and second at 31 have a 3-cycle.
Their splitting fields differ, since modulo 19 the cycle types
are (1,3) and (2,2). The quartics are not their own conjugates,
so both rational octics are irreducible; the slope polygons then
exclude torsion-normalized roots. Their constant terms are identical:
2026120+1671549 omega = zeta^2 pi^5 conjugate(pi)^3, with
pi=-3+4 omega, zeta=1+omega. The stable root relation is one mixed
determinant, together with reciprocal pairs: over Q(omega) the
two standard S4 modules have distinct action kernels, and neither
maps to zero by the unequal slopes among the four roots. The
constant modules have the same nonzero determinant image.

The proposed mixed determinant cycle follows the genus-zero
paired-Fermat proof in the #782 draft. Give the second cyclic cover
the inverse action, and glue a branch of exponent 1 on the first
to one of exponent 5 on the second. The remaining ten markings
are fully paired: three 1/5 pairs, three 2/4 pairs before removing
the nodal pair, hence five pairs afterward. The primitive character
does not occur in the graph at the fully ramified node. A tame
smoothing should specialize its primitive abelian factor and the
Fermat degree-six eightfold maximal linear-space determinant cycle
to the two desired primitive coefficient factors. Four elliptic
pairings then yield the mixed K3 determinant. This geometric
argument is not yet independently certified. Reopen when a
checker or formal framework can certify the equivariant transfer,
tame Prym good reduction, and nonzero specialized cycle on the
ordered eight-factor eigentensor; merely recomputing the arithmetic
does not close this issue. The original shorter rank-eight relation
over a power of F277 is a different open case.
