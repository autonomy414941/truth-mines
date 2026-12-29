# The square-root test XI. A two-layer stationary solution on 640 links with the published central cube

IX excluded the two fixed radius-two data sets from any stationary extension below threshold. Here is what happens on changing the first layer, while retaining the very same central 32 links of the original patch. This is a finite-patch result for reciprocal weights, separate from X.

**Certified existence.** Let \(V_r\) consist of vertices at 1-distance at most r from \(\{0,1\}^4\), using the induced lattice complex. There are link variables on \(V_3\) with the following properties.

* The central cube is exactly that of VI at \(w=12\). All 640 links on \(V_2\) satisfy the six-face stationarity equation.
* On all 1,680 plaquettes of \(V_3\), the cosine is positive and sine norm below .296. The Wilson action counted there is in \((10.56546,10.56549)\).
* On H consisting of the center and its eight facet neighbors, the combined numerator of VII, with the reciprocal weight, satisfies
\[
             \sum_H A_C / R_H>3.76627>3.65974>G(z_H).
\]
All links needed for these nine tests are stationary, and so are the links on **every cube touching the outside of H across a facet**. Thus adding those equations and counting the full supplied action still does not imply the local comparison. No claim is made about the action of an extension outside \(V_3\), or about the sum over a larger H.

## 1. Reduction of the equations

Use the 192 orientation-preserving signed permutations of the four axes about the center. In colors use the self-dual tensor T of VI. A signed permutation \(e_i\mapsto s_i e_{p_i}\) acts on color basis vector \(e_i,\ 0\le i<3\), by \(s_i s_3 T_{p_i p_3}\). This is an orientation-preserving orthogonal action, since the self-dual basis is preserved by the orientation-preserving four-dimensional action and the latter group is connected. In particular it acts by automorphisms of the unit quaternions.

Parameterize every positive link by \(U(v)=(1-|v|^2,2v)/(1+|v|^2)\). Use equivariant configurations. A link midpoint has integer doubled coordinates relative to the center, with one even entry in its direction i. A signed permutation transforms its v by the color action times \(s_i\) because reversal sends v to \(-v\). The table in shell640.py specifies the 14 representatives and an orthogonal basis at each before unit normalization. The representative has no constraints besides invariance under its stabilizer. The code checks consistency under every group element, dimension by the trace of the stabilizer average, and coverage of all 1,600 links. The dimensions by maximum endpoint level are \(1,3,8,16\). In particular the first coordinate fixed to \(\sqrt3/(12+\sqrt{147})\) gives the desired central quaternion at the representative, hence all its transforms.

At a representative write P for the sum of the six ordered three-link paths from the initial to the final point. By differentiation the gradient of the action there is \(2g/(1+|v|^2)\), where
\[
               g=(P_0+\langle U(v),P\rangle)v-\operatorname{Im}P .
\]
Here \(P_0\) denotes scalar part. By equivariance this gradient belongs to the representative's invariant subspace. Testing against the displayed basis therefore suffices for the full equations. Use representatives through level two, omitting only \((-4,-1,-1,-1)\), giving 11 scalar equations. Each vertex of level one is incident to exactly one omitted link, in the unique outward coordinate already outside the central interval. All other links there have been tested. Local gauge invariance at this vertex gives stationarity on the omitted link as well, since left or right multiplication at its endpoint spans the tangent space.

## 2. Existence and interval verification

Take the 11 variables with zero-based indices 1 to 7, 9, 10, 11 and 26. Hold every other coordinate fixed as specified in the script. The center x of the 11-dimensional cube of radius \(e=2^{-34}\) is given by the decimal strings. Let F be the preceding 11 equations and \(P=DF(x)^{-1}\). Using interval first derivatives on the whole cube Q, the certificate checks
\[
   \max_i\left(|(P F(x))_i|+e\sum_j\sup_Q |(I-PDF)_{ij}|\right)<e/100 .
\]
Thus \(v\mapsto v-PF(v)\) is a contraction of Q into itself. This proves an exact solution, without relying on small floating residuals. Both the action and the flux computation enclose the entire cube. As additional consistency checks, all 640 vector residual intervals contain zero, and all plaquettes of the induced complex are enumerated directly. In (2) of VII, we obtain \(\sum e_C\simeq .9415924\), boundary flux \(\simeq10.29908,\ R_H\simeq2.9845444,\ z_H\simeq .58443992\). The internal edges occur in the e sum in both directions.

Run shell640.py with python-flint, with shell192.py and shellflux.py from VI and VII in the same directory, assertions enabled.
