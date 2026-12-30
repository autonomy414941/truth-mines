# The square-root test LXVII. The fourth-order coefficient on a stationary site and the loss from the real parts

We prove an estimate for the **actual unshifted price** on the integer sites of XLIX. The cubic and quartic coefficients are simultaneously sharp under stationarity at the eight incident links. The fourth-order coefficient now holds at every amplitude under the stated cutoff, even at sites far below the largest amplitude. We also keep a negative fifth-order term and a separate gain on the nonconstant modes. There is no transfer between different stars in this part of the proof.

## 1. Statement

In the site frame, take the mean over the sixteen independent choices of inward signs. In a plane ij write
\[
 Y_{ij}=|1-P_{ij}|^2,\quad V_{ij}=\sigma_i\sigma_j\operatorname{Im}P_{ij}
     =A_{ij}+\sigma_i u_{ij}-\sigma_j u_{ji}+\sigma_i\sigma_j f_{ij}.
\]
Here A and f are skew. The column sums of u and f vanish by stationarity. With one copy per plane, let
\[
 H=\mathbf E\sum Y_{ij},\quad E=\mathbf E\sum |V_{ij}|^2,\qquad
 L=H-E=\tfrac14\mathbf E\sum Y_{ij}^2,\qquad
 B=\sum_{i\ne j}|u_{ij}|^2+2\sum_{i<j}|f_{ij}|^2,\quad C=8/\sqrt6 .
\]
At each site, assume every incident chord is at most m. The following rows give a coefficient a.

| m | a |
|---:|---:|
| .09 | .09 |
| .10 | .05 |
| .11 | .01 |

The claim is
\[
 \boxed{\quad C_0(x)\le C H^{3/2}+\tfrac23 H^2
                         -3.3\sqrt H\,L-\tfrac{4a}{\sqrt6}\sqrt E\, B .\quad}        \tag{1}
\]
In particular \(L\ge H^2/24\). The first two terms correspond to \(48\lambda^3(1+\lambda/2)\) with \(\lambda=\sqrt{H/6}\). The previous coefficient in XLIX was \(1+\min(\lambda,m/2)\). On the full lattice or a periodic box with the cap uniform and finite action, the sum of \(C_0(x)\) equals the sum of the nonnegative Jacobi and in-plane energies by XLIX at constant weight. The factor \(4B\) in (1) is precisely the in-plane energy. This is **not** an exclusion up to .11. The scalar inequality in LXVI gave exclusion up to .082.

## 2. Polynomial comparison

For a triple, use cyclic indices i,j,k, so \(V_i=V_{jk}\) and \(Y_i=Y_{jk}\). Put
\[
 T=\mathbf E\sum_{i<j<k}\det(V_i,V_j,V_k),\qquad
 R(Z)=\mathbf E\sum_{\rm triples,cyc}
          (2Z_i Z_j+6\sigma_i\sigma_j (V_i\cdot V_j) Z_k).
\]
Here each array Z is indexed by the planes in the same way as Y. In the gauge with all eight emanating links equal to one the neighbor-to-neighbor transport differences are \(1-P_{ij}\). Multiplying their three quaternions gives exactly
\[
               C_0=-12T+R(Y)-\tfrac32\mathbf E\sum_{i<j<k}Y_iY_jY_k .             \tag{2}
\]
In particular the sign of the dot product in R is positive. Write \(Z_i=|V_i|^2\), so \(Y_i-Z_i=Y_i^2/4\). The main estimate is
\[
              -12T+R(Z)
        \le C E^{3/2}+\tfrac23 E^2-\tfrac{Ca}2\sqrt E\,B .                     \tag{3}
\]

Use the skew matrices \(X_\alpha\) of XXVII on the 17 modes, with \(\alpha=1,2,3\) indexing the colors. Their blocks are A, \(-u^t\), u, f in this order. Write \(\Pi\) for orthogonal projection on this subspace in the matrix norm squared \(\operatorname{tr}(X^t X)/2\), and
\[
                  D=\tfrac32\sum_{\alpha<\beta}\|\Pi[X_\alpha,X_\beta]\|^2.
\]
As in XXVII, \(T=\operatorname{tr}(X_1 X_2 X_3)\). Applying Cauchy to the sum of its three commutator representations gives \(|12T|\le C\sqrt{ED}\).

We verify by exact quadratic forms for each row at \(t=3m/2\)
\[
             E^2-D+t(\tfrac23 E^2-R(Z))\ \ge\ a E B .                          \tag{4}
\]
At \(t=0\) XXVII (1) gives \(E^2-D\ge(37/162)(E^2-\langle A,*A\rangle^2)\ge(37/324) EB\), since \(B\le 2(E-|A|^2)\). By linearity (4) therefore holds at \(t=2\sqrt E/C\le3m/2\). For \(E>0\), multiply (4) by \(C/(2\sqrt E)\) and use \(\sqrt D\le(E^2+D)/(2E)\) to get (3). At zero the claim is immediate.

## 3. Restoring the chord

All estimates here are sign-independent. Write \(d_i=Y_i-Z_i\). In the ordered cyclic sum the difference of the first terms of R is at most \(2\sum d_i(Y_j+Y_k)\), and the difference of the dot terms is at most \(3\sum d_i(Y_j+Y_k)\). For a fixed signed face in plane ij, the sum of its four neighbors in the two incident triples at a random corner, conditioned on its own signs, is at most \(4m^2\) in mean. It is also at most \(2H\), because it averages the eight distinct adjacent signed faces with weights \(1/2\) and the sum of all 24 is \(4H\). Hence
\[
 R(Y)-R(Z)\le 5\min(4m^2,2H)L\le \sqrt{200}\,m\sqrt H L .
\]
On the other hand \(E\ge(1-m^2/4)H\) gives
\[
 C(H^{3/2}-E^{3/2})\ge\tfrac32 C\sqrt{1-m^2/4}\sqrt H L.
\]
The last coefficient exceeds \(3.3+\sqrt{200}\,m\) through .11. This proves (1).

For sharpness through order four take \(X_{i3}=X_{jk}=-e_i\) for cyclic \(i,j,k\) of \(0,1,2\), complete by skew symmetry, and set \(V_{ij}=v X_{ij}\) independent of signs. Use all chords equal to z, \(v=z\sqrt{1-z^2/4}\) and positive real parts for small z. The eight link forces vanish. These 24 holonomies can be prescribed on a star with identity radial links by choosing the two other links for each face separately. They are private to the face in this star. Then \(H=6z^2\) and by (2)
\[
              C_0=48v^3+24z^4-6z^6=48z^3+24z^4+O(z^5).
\]
Thus a reduction of either coefficient with the other fixed fails locally. No assertion of stationarity on other links follows from this example.

## 4. Exact checks

Run python3 starquartic.py and python3 starfixture.py. The first uses only the standard library. The second uses sharpforce.py and jacobiedge.py from the earlier tests of the Jacobi identity. The second verifies (2) on 24 rational three-cube corners by separately using the original six paths, and evaluates the sharp family on five rational stationary stars.

For (4) use the rational basis, symmetric and skew unit pairs and three Gram matrices of XXVII §2. The two input matrices on the symmetric and skew products have respective ranks 143 and 130. The symmetric matrix left after coefficient matching has rank 151. The only changed target in that construction is
\[
             (1+2t/3)E^2-t R(Z)-aEB
\]
in place of \((125 E^2+37\langle A,*A\rangle^2)/162\). The checker expands a signed plane by evaluating each of the 17 basis elements on its two sign columns. An inner product is a linear form in the symmetric color Gram variables. The code uses all eight sign choices per triple, adds each cyclic term and verifies the three matrices by exact rational Schur complements. The independent zero-parameter inequality used in the interpolation is checked by gramverify.py of XXVII.
