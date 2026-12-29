# The square-root test VII. Exact boundary flux of the combined remainder and the nine-cube test at 192 stationary links

The one-shell configuration in OneShell.md and the identity of Facet.md are used below. This tests a possible strengthening of a local scalar Green estimate.

## 1. An exact local identity

Use IV's corner measure, so \(G_i=\sigma_i(S_i-F_i)V\) with \(S_i\) the step to the opposite vertex along i followed by a flip of its corner sign and transport back, \(F_i\) the sign flip at the same vertex. Write \(K G=\sum_i\iota_i G_i,\ W G=\sum_i e_i\wedge G_i\), where \(\iota_i\) is contraction. Write \(P_0 G=G-(K^*K+W^*W)G/3\). At C denote by \(\langle\cdot\rangle_C\) the mean over 16 corners. Use the standard norm on two-forms (six coefficients). The quantities in P are
\[
 e_C=\sum_{D\sim C}(\sqrt{u_D}-\sqrt{u_C})^2,\quad
 s_C=h\langle |P_0(G+3q\otimes V/(2h))|^2\rangle_C,\quad
 q_i=\sigma_i(h-F_i\eta),\quad h=\eta_C.
\]
Allocate half of each edge of IV (2) to C, calling this \(\ell_C\), so that \(\sum_C\ell_C=\mathcal L_\eta/16\) in P's convention. Set \(A_C=e_C+h Y_C-\ell_C-s_C\), so the full remainder is \(\sum A_C-2cR\).

For neighbors C,D with common facet normal i let \(f=\eta_D\), \(J_C=J_{C\mid D},J_D=J_{D\mid C}\). In the following mean over the eight shared vertices, use the corner for C:
\[
 \begin{split}
 \Delta_{CD}&=u_D^2-u_C^2+(O_{C,i}-O_{D,i})/2,\\
 a_{CD}&=3\big\langle\sigma_i\, V\cdot(P_0 G)_i\big\rangle_{C\mid D},\qquad
 p_{CD}=(\Delta_{CD}+a_{CD})/2,\\
 \Phi_{CD}&=f p_{CD}-h p_{DC}
             -\tfrac38(f-h)^2(J_C/h-J_D/f).
 \end{split}
\]
Then \(\Phi_{CD}=-\Phi_{DC}\) and **off shell**
\[
       A_C=e_C-\tfrac23h\langle|KG|^2\rangle_C+\sum_{D\sim C}\Phi_{CD}.        \tag{1}
\]
In particular if the full six-face equations hold on the union of links of a finite set H of cubes,
\[
              \sum_{C\in H} A_C=\sum_{C\in H} e_C+
                   \sum_{C\in H,\ D\notin H,\ D\sim C}\Phi_{CD}.              \tag{2}
\]
This uses one shell of data about H. The \(KG\) term in \(p_{DC}\) only uses tangential link equations on the shared facet, since \((K^*KG)_i=e_i\wedge KG\). Those links are also in C. The remaining part uses only C,D. Consequently (2) is valid even if the field is not given beyond the neighboring cubes, provided the needed weights are supplied. For instance extend links and weights arbitrarily away from those cubes before applying (1).

To prove (1), the rank-one identity \(|P_0(q\otimes V)|^2=2|q|^2|V|^2/3\) gives
\[
 A_C-e_C=h(Y_C-\langle|P_0G|^2\rangle_C)
     -\sum_{D\sim C}(h-f)p_{CD}
     -\tfrac38\sum_{D\sim C}(f-h)^2(J_C/h-J_D/f).
\]
Indeed in \(s_C\) a given directed facet contributes half the corner average there, and the summands from \(\ell_C\) have the symmetric half allocation. The last sum cancels on summing over C. For an arbitrary field on a finite large torus sum the identity and compare the coefficient of each h using IV (1), valid for **every** positive weight. One gets
\[
 Y_C-\langle|P_0G|^2\rangle_C+
   \tfrac23\langle|KG|^2\rangle_C=\sum_D(p_{CD}-p_{DC}).
\]
Substitution proves (1). Arbitrary finite link neighborhoods can be copied to large tori for this coefficient comparison.

## 2. The test of the proposed combined inequality

Take H equal to the central cube and its eight facet neighbors. In VI use the upper witness at \(\theta=.6\). All 192 links of H satisfy the equations. The union of H and its facet neighbors is the cube neighborhood of radius two in the lattice 1-norm. It uses only VI's \(V_2\), with action 8.081946 or less and peak sine below .296. Let
\[
 c=4/\sqrt6,\quad R_H=\sum_H u_C^2,\quad z_H=\sum_Hu_C^3/R_H,\quad
 G(z)=2c\left(\frac{\sqrt{6/11}}{\sqrt{1+z^2/24}}+\frac{c z}6\right)^{-1}.
\]
Substituting H for the entire lattice in the *proposed upper on the combined remainder*, a possible local target would be
\[
                        \sum_H A_C/R_H \le G(z_H).                            \tag{3}
\]
No scalar lower bound on a small finite region is assumed. This tests the upper estimate only. We find \(R_H\simeq2.99711609,\ z_H\simeq.58548122,\ G(z_H)\in(3.65863,3.65865)\). The following values are rounded. Here \(u_0\) refers to the central cube.

| weights | central \(A_C/u_C^2\) | \(\sum_H\ell_C\) | \(\sum_H s_C\) | \(\sum_H A_C/R_H\) |
|---|---|---|---|---|
| \(1/u_C\) |4.05339|.443668|.364602|3.82348|
| P (17), max taken in the supplied neighborhood |4.00220|.559430|.421208|3.57374|
| \((1/u_C+1/u_0)/2\) |3.92927|.778372|.662474|3.24725|
| \(1/u_0\) |3.70914|0|2.440430|2.54855|

Thus **even the nine-cube (3) with complete one-shell stationarity fails for the reciprocal weight**. The counterexample does not refute a bound summed over all space. And (3) for a different weight remains a separate question. In the second row the cap defining P's neighboring maximum is the maximum over the given cubes including the cube itself. The field beyond them could change the outer weights. All four rows have \(\sum_H e_C\simeq .77049216\). The variation of the total with the weights comes only from the exterior boundary in (2). In particular a different weight optimized separately for each anchor need not cancel on summing over anchors. Simply taking the best local row at each anchor would require a further argument.

## 3. Reproduction

Place shell192.py from VI alongside the following script. Use python-flint with assertions. This compares the two formulae on all nine cubes separately by an interval residual check, after computing the interior curvature by V (2). It encloses all four final quotients and the scalar threshold independently of the proof of flux cancellation.
