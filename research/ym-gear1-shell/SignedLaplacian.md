# The square-root test XVII. A signed Poisson equation and three exact projections of the shell defect

A way to keep the stationarity terms on the central cube and its neighbors together. See XVI. This version also works after a chiral projection. In particular, **the entire nonconstant part in the corner signs contributes the same work to both chiralities**. Discarding that work from just the smaller chirality can be very costly.

## 1. Exact equation, including the off-shell correction

At a vertex x let \(T_i^\pm\) be translation by \(\pm e_i\) with adjoint transport back along the link, \(L_i=2-T_i^+-T_i^-\), and \(L_A=\sum_i L_i\). Keep all 16 sign vectors \(\sigma\) on axes 0123. Signs are held fixed under translation. Write \(E_i\) for averaging just sign i and \(E\) for averaging them all. The signed curvature, its outgoing derivative, force and Bianchi defect are
\[
 V_{ij}=\sigma_i\sigma_j\,\mathrm{Im}\,P_{\sigma_i i,\sigma_j j}(x),
 \quad \partial_i=\sigma_i(T_i^{\sigma_i}-1),
 \quad \rho_j=\sum_{i\ne j}E_i(\sigma_i V_{ij}),
 \quad B_{kij}=\partial_k V_{ij}+\partial_i V_{jk}+\partial_j V_{ki}.
\]
The plaquette starts in the first displayed direction. Thus \(V_{ji}=-V_{ij}\). The sum of the six imaginary parts starting along signed j equals \(-2\sigma_j\rho_j\).

**Proposition.** For every link field,
\[
 \boxed{\ M_{ij}:=L_A V_{ij}+2(\partial_i\rho_j-\partial_j\rho_i)
             =-2\sum_{k\notin\{i,j\}}E_k(\sigma_k B_{kij}).\ }                 \tag{1}
\]
For \(M=L_A V\) at a given oriented face we need stationarity just on its four bounding links. This uses the Bianchi defects directly, with **no derivative estimate** on the defects. In particular, summing over the corners of a central four-cube uses the equations on its 32 links.

To prove (1), fix the other signs and write \(V_{ij}=a+\sigma_i b\). Reversing the i edge in the same face gives \(T_i^+(a-b)=a+b\), and reciprocally \(T_i^-(a+b)=a-b\). Substitution gives \(L_i V_{ij}=-2\partial_i b\). On the right of (1) each term before multiplication by \(-2\) is
\[
             -L_k V_{ij}/2 +\partial_i E_k(\sigma_k V_{jk})
                              +\partial_j E_k(\sigma_k V_{ki}).
\]
The two omitted in-plane derivatives give precisely the missing \(L_i,L_j\) by the shared-face identity. This proves (1).

## 2. What part of B actually enters

Use a sum over increasing planes or triples, Euclidean color metric, probability average on signs. Expand in the orthonormal Walsh basis \(\sigma_I=\prod_{i\in I}\sigma_i\). Let \(V_l,M_l,B_l\) be the degree l parts. A component depends only on signs in its plane or triple. In particular \(B_0\) disappears in (1).

Fix \(z=1,2,3\) and an increasing list J of \(3-z\) axes. Let \(S=J^c=\{s_0<\cdots<s_z\}\). For increasing subsets \(I\subset S\) of size z put \(b_I=E(\sigma_I B_{I,J})\), orienting the triple by concatenation. Define \(m_H=E(\sigma_H M_{H,J})\) analogously for \(|H|=z-1\). By (1), m is \(-2\) times interior product of b with the all-ones vector on S. Thus pointwise
\[
 \sum_H |m_H|^2 =
        4(z+1)\sum_I |b_I|^2-
           4\left|\sum_{r=0}^z (-1)^r b_{S\setminus\{s_r\}}\right|^2 .        \tag{2}
\]
Indeed exterior and interior multiplication by the same vector have complementary squared norms adding to its squared length times the input squared norm. The final square is the exterior product. All J together partition both sets of coefficients, giving
\[
 \|M_0\|^2\le8\|B_1\|^2,\quad
 \|M_1\|^2\le12\|B_2\|^2,\quad
 \|M_2\|^2\le16\|B_3\|^2 .                                                     \tag{3}
\]
The constants are exact operator norms squared on unrestricted alternating coefficients. No claim that all the directions occur on Wilson solutions is needed.

On a torus or on the infinite lattice at finite action take norms also over x. Put \(N_l=\|V_l\|^2,\ N=\sum_l N_l,\ D_l=\langle V_l,L_A V_l\rangle,\ D=\sum_l D_l\). Let I now denote the part of D using only the two in-plane directions of each face. Then
\[
 I=4N_1+8N_2,\qquad
 D^2\le(8N+I)\sum_{z=1}^3\|B_z\|^2,\qquad
 (D_1+D_2)^2\le 3I(\|B_2\|^2+\|B_3\|^2) .                                   \tag{4}
\]
The last two require stationarity. For the first, \(T_i^+V_{ij}-V_{ij}\) equals \(2b\) for \(\sigma_i=-1\) and \(2T_i^+ b\) otherwise. Sum its square, counting every present sign once. Then (3) and Cauchy applied to \(D_l=\langle V_l,M_l\rangle\) prove (4). All such scalar products converge by square summability and boundedness of translation. Unlike an estimate on the full defect, the last bound charges the nonconstant part of V only to sign degrees 2 and 3 of B.

## 3. Chiral work and angular remainder

Use \(*\) pairing 01 with 23, 02 with \(-13\), 03 with 12, \(P_s=(1+s*)/2,\ s=\pm1\). Put \(h_s(x)=\|P_s V(x)\|\) in the plane and sign norm at a vertex. The complementary planes share no sign variable. Therefore, pointwise,
\[
 \begin{split}
 h_s^2&=\|P_s V_0\|^2+(\|V_1\|^2+\|V_2\|^2)/2,\\
 W_s:=\langle P_s V,P_s M\rangle
      &=\langle P_s V_0,P_s M_0\rangle
             +(\langle V_1,M_1\rangle+\langle V_2,M_2\rangle)/2 .
 \end{split}                                                                  \tag{5}
\]
Here the subscript 0 always means degree zero, i.e. the clover average. In particular on summing for stationary data, the second line gives the exact energy \(\|\nabla_A P_s V_0\|^2+(D_1+D_2)/2\) with a nonnegative common contribution.

For \(h_s>0\) and the force term zero the scalar equation with the ordinary positive Laplacian L is
\[
 Lh_s(x)=\frac{W_s(x)}{h_s(x)}
           -\sum_{y\sim x}h_s(y)(1-\gamma_s(x,y)),                             \tag{6}
\]
with cosine between the two projected arrays after transport to x. Take the cosine zero on a zero edge product and the quotient zero at a zero vertex. This follows by expanding the inner product with \(L_A P_s V\). It applies also to one sign, and to the RMS over corners of a **cube** indexed by x, using \((x+a,\sigma=1-2a)\), \(a\in\{0,1\}^4\), with comparisons at corresponding vertices using the individual links. Formula (5) is for the signs **at a common vertex**.

## 4. Numerical distinction between work and the actual Laplacian

The script below checks (1) at random links, the integer incidence behind (2), its numerical evaluation, (3) and (5). It also reads the XI 640-link solution. At the sixteen central vertices all incident face equations used in (6) hold. The observed arrays in order \(+,-\) are
\[
 W_s/h_s^3\simeq(3.231713,\ 39.619008),\qquad
 (Lh_s)/h_s^2\simeq(2.79222695,\ 5.31527778).
\]
These are floating point diagnostics. They illustrate the importance of the angular subtraction. They assert no full-action bound on a completion and no global stationary example. The next note gives exact obstructions even after subtracting the angles.

Run the algebra with Python and NumPy. The optional --patch check uses shell192, shellflux and shell640 with python-flint.
