# Removing the binary ratio-four restriction

The companion arithmetic-free candidate excludes A B/(A+B)^2=16/75
so that every limiting binary restricted Hessian has no eigenvalue
ratio four. This addendum removes that restriction. It applies only
to the proof of nonemptiness of the heavy-Hessian hypotheses. The
separate inner-pair ratio-four argument in §2 of the main manuscript
is still required for the three final light masses.

**Combined claim.** For every A,B>0, for all sufficiently small fixed
c>0, all sufficiently small real positive triples of additional
masses have finite physical planar six-body fibre for (A,B,c,
mu_1,mu_2,mu_3). No ratio or arithmetic hypothesis on the mu_i is
assumed. The analytic proof is a candidate for independent review,
not a formalized theorem for arbitrary masses.

## The only remaining case

Scale the binary total mass to one, so its normalized gap is one,
and choose the binary mass fractions α,β. For αβ=16/75 the
ratio-four Hessian occurs only at the triangular restricted
equilibria, with eigenvalues λ=3/5 and η=12/5. The actual
restricted Hessian for the heavy triple containing c can have a
potentially repeated limit only when the c-heavy and the test point
both approach the same triangular binary point, and their separation
follows the smaller eigenaxis. In all other cases §3 of the
companion proof already gives a simple, invertible limit. In
particular the larger-eigenaxis limit is indefinite and simple.

We can choose the upper triangular point and α-β=sqrt(33)/15 by
reflection and exchange of the primaries. Its direction vectors
to the primaries are

    v_1=(1/2,sqrt(3)/2),  v_2=(-1/2,sqrt(3)/2).

Use oriented orthonormal eigenbasis

    e=(sqrt(11),-1)/sqrt(12),  f=(1,sqrt(11))/sqrt(12)

for the smaller and larger eigenvalues. Put B=D³G_0 at the
binary triangular equilibrium, where G_0 is the restricted
potential, so the quadratic position term contributes no third
derivative. Exact contraction with the two unit directions gives

    B112 = B[e,e,f] = sum_{j=1}^2 m_j
                   (3-15(v_j dot e)^2)(v_j dot f)
         = 2 sqrt(11)/15 != 0.

This follows from the third derivative of 1/r at r=1; the symbolic
companion verifies the eigenvectors, eigenvalues and both signs of
the possible labels (the displayed representative suffices by
isometry).

## Splitting the repeated limiting Hessian

Consider any sequence in the remaining case with c tending to
zero. Up to a rotation fixing the primary line, the two primaries
and c-heavy position differ by O(c) from their binary limits.
Indeed the primary force residuals induced by the c-heavy are O(c)
since it tends to a noncollision triangular point, and the binary
rotation-slice Jacobian is invertible. In the binary field of those
actual positions the c-heavy solves the exact critical-point
equation; nondegeneracy of the triangular binary critical point
then gives its own O(c) displacement. Denote the c-heavy by p_c
and the binary residual field by P_c.

Put δ=c^(1/3) and write the test point as p_c+δ y. Subtract its
field equation from the exact c-heavy equation in the binary field
(P_c(p_c)=0), and divide by δ. This gives

    H0 y - g(y) + (δ/2) B[y,y] + O(δ²) = 0,
    g(y)=y/|y|^3,

where H0 is the binary triangular Hessian. The O(c) displacement of
the centres only changes the displayed field derivatives by
O(δ³). The usual difference equation first gives
y -> y0=±R e with R=λ^(-1/3). We take +, the other sign reversing
the first-order correction. At this point the Jacobian
H0-Dg(y0)=3λ I is invertible. Consequently the exact solutions in
this regime satisfy

    y = y0+δ y1+O(δ²),     y1= -R² B[e,e]/(6λ).

The actual test Hessian is DP_c(p_c+δ y)-Dg(y). Its expansion is

    3λ I + δ [B[y0,·]-D² g(y0)[y1,·]] + O(δ²).

In the e,f basis the entries of the second term of the derivative
of g are obtained from

    D² g(R e)[u,·] = R^(-4) [[6 u_1, -3 u_2],
                             [-3 u_2, -3 u_1]].

Since R³ λ=1, substitution gives the first-order Hessian matrix

    R [[2 B111,        B112/2],
       [B112/2, B122-B111/2]].

Its off-diagonal entry is nonzero by the exact binary contraction.
For the other smaller-axis direction the first-order term changes
sign but is still nonzero. A symmetric real two-by-two matrix with
a nonzero off-diagonal entry has different eigenvalues. Both
eigenvalues also stay positive because the limiting value is
3λ>0. Therefore every sufficiently late test Hessian in this
remaining regime is nonsingular and simple. This contradicts
any alleged sequence of exceptional restricted Hessians c->0.

It follows that the heavy-triple hypothesis in the analytic
finite-fibre argument is now proved for **every** positive binary
mass ratio, by taking c sufficiently small. There is no change
to the hypotheses or proof of the later three-light arguments.
