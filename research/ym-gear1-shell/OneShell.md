# The square-root test VI. Exactly stationary on all 192 links of the first shell and a sharp local cost by transport duality

Paper proof with rigorous interval witnesses. Use the central data P restated in §4. Normalize \(S_{\rm def}=\sum (1-\operatorname{Re}P_p)\), unit quaternions, one count per geometric plaquette. Work in the unit lattice, with no identifications.

## 1. Result and scope

Let \(C=\{0,1\}^4\), and let \(V_s\) consist of vertices at lattice distance at most s from C. Fix **all links with both ends in \(V_1\)** as in P. These are precisely the union of the links of C and its eight neighbors across facets. Vary the additional links with both ends in \(V_2\). Impose all six-plaquette stationarity equations at every one of the 192 fixed links. For the sum \(S_{\rm inc}\) over the 552 plaquettes incident to one or more fixed links,
\[
 \boxed{\quad
 7.02074984762986 < \min S_{\rm inc} < 7.02074984762995 .
 \quad}                                                                          \tag{1}
\]
The lower estimate has **no symmetry or small-amplitude constraint on the completion**. At the upper witness all 624 plaquettes of \(V_2\) have positive real part and sine norm below .296. Their total action is strictly between 8.08194525 and 8.08194526. Thus (1) holds even with these pointwise constraints. Compactness gives a minimum without strict constraints. With strict constraints read min as inf unless attainment is separately known.

In particular, even enforcing stationarity on **all eight neighbors** cannot eliminate P's central excess merely by charging the action of the incident plaquettes, or even all plaquettes in \(V_2\). Conversely, make just one change in P's prescription \(b_j=\theta p_j+(1-\theta)\bar p\), with \(\theta=.2\) or .85 in place of .6. Then \(S_{\rm inc}>11.23>12\pi^2/11\) for every such stationary completion. These are examples of actual exclusions by the bound below. The .85 test already works with small faces on the specified core. In §3 we give the inequality for **arbitrary fixed core data**.

This is a finite subcomplex. No stationarity is imposed on the other links of \(V_2\). Extending by identity or any other prescription can incur further action. There is no counterexample here to the global stationary gap.

## 2. Coordinates for the shell

Call the distance of a vertex its level. Each vertex has a unique nearest \(x\in C\). Use the sector of positive or negative normal direction determined by x, so the normal to axis i points out of C from x. Write \(x_i\) for the first outward vertex along i in this section, \(x_{ij}\) for two outward steps, allowing \(i=j\). Gauge all the first outward links to one. The 192 specified links have types

* 32 central edges A,
* 64 outward normals,
* 96 edges \(X_i(e)\) parallel to \(e=(x,y)\) in C, displaced by normal i, with e tangent to the corresponding facet.

A normal index on X is always distinct from the direction of e. In the original frames this gauge replaces the prescribed parallel link by the path to it, along it, and back. Equivalently \(X_i(e)=B_i(e) A(e)\) as in P. Orient e by increasing its varying coordinate. Reverse orientations always use the inverse. The residual on central links is zero because the exterior imaginary parts are the negatives of the \(b_j\), which have the same sum as the three interior imaginary parts at each central link. This works for all the indicated \(\theta\).

The core contains 24 central faces, 96 mixed faces incident to central edges and 48 tangential faces on the parallel outer three-cubes. Their action is \(S_0\). For the outward edge at x along i denote by \(r_i(x)\) the sum of its three core plaquette vectors in the x frame. Similarly \(d_i(e)\) is the sum of the three core vectors at \(X_i(e)\) (one back to C and two in its own three-cube). All vectors in a link equation start along that link.

For \(i\ne j\), the transport from \(x_i\) through \(x_{ij}\) to \(x_j\) is \(Y_{ij}(x)\). It is also the outward-outward holonomy based at x. Thus \(Y_{ji}=\overline{Y_{ij}}\), and the normal equations are
\[
       \sum_{j\ne i}\operatorname{Im}Y_{ij}(x)=-r_i(x).                         \tag{2}
\]
They imply \(\sum_i r_i=0\), which for our data also follows directly from central stationarity and antisymmetry at each vertex. For each parallel edge \(X_i(e)\) the three new faces have holonomy \(X_i(e)\overline{Z_{i,j}(e)}\) where j runs over the three axes transverse to e, **including i**. Here \(Z_{i,j}\) follows the other three sides from \(x_i\) to \(y_i\). For \(i\ne j\), the same outer tangent edge serves the two faces, so
\[
 Z_{j,i}(e)=\overline{Y_{ij}(x)} Z_{i,j}(e)Y_{ij}(y).
\]
The three-face completion equations are
\[
 d_i(e)+\sum_j\operatorname{Im}(X_i(e)\overline{Z_{i,j}(e)})=0.                    \tag{3}
\]
This accounts for another 96 outward-outward faces and 288 mixed faces, giving 552. The other 72 faces are tangential at level two. All of these data on the new edges are realized by taking the second outward steps along i from \(x_i\) equal to one, and for \(i<j\) the steps \(x_i\to x_{ij}\) equal to one and \(x_j\to x_{ij}\) equal to \(\overline{Y_{ij}}\). Then assign the \(Z_{i,i}\) and \(Z_{i,j}\) for \(i<j\) directly as tangent links. These gauges are for constructing a completion. There is no loss in analyzing arbitrary completions via the same Y and Z.

For a first bound independent of the later duality, (2) in imaginary coordinates has minimum squared norm solution \(y_{ij}=(r_j-r_i)/4\). Indeed the difference has zero row sums and is orthogonal to this solution by skew symmetry. Therefore \( \sum_{i<j}|y_{ij}|^2\ge\tfrac14\sum_i|r_i|^2\) for any solution. Applying \(|\operatorname{Im}P|^2\le2(1-\operatorname{Re}P)\), and Cauchy to (3), gives
\[
 S_{\rm inc}\ge S_0+\tfrac18\sum_{x,i}|r_i(x)|^2+\tfrac16\sum_{e,i}|d_i(e)|^2 .
\]
If T is the sum of the squared sine amplitudes on the outer eight three-cubes and M that on the mixed core faces, V (3) gives
\(\sum|d_i|^2\ge(\sqrt{3.038 T}-\sqrt M)_+^2\) under its core amplitude and cosine hypotheses, by the reverse triangle inequality on all 96 edges.

## 3. Dual lower bound with arbitrary exterior fields

Fix vectors \(\lambda_i(e)\) and put \(L_i=(1,\lambda_i)X_i\) in quaternion notation. Add (3) dotted against those vectors to the cost. Minimizing the linear functions of the unit quaternions Z, using the common edge constraint in each distinct pair, gives
\[
\begin{split}
 S_{\rm inc}\ \ge\ S_0
 &+\sum_{e,i}(\lambda_i\cdot d_i+1-|L_i|)
    +\sum_{x,i<j}(1-\operatorname{Re}Y_{ij}(x))\\
 &+\sum_{e,i<j}\left(2-|L_iY_{ij}(y)+Y_{ij}(x)L_j|\right).                    \tag{4}
\end{split}
\]
For example, the two linear terms from an \(i<j\) pair are the negative scalar product of \(Z_{i,j}\) with \(L_i+Y_{ij}(x)L_j\overline{Y_{ij}(y)}\). Indices on any e sum are restricted to normals transverse to e. There are 96 distinct pairs.

Let \(Y^0\) be any unit trial transports satisfying (2). For each pair of the last sum, put
\[
     D=L_iY_{ij}(y)-Y_{ij}(x)L_j,\qquad
     p=|L_iY^0_{ij}(y)+Y^0_{ij}(x)L_j|>0.
\]
The pair term equals \(2-\sqrt{2|L_i|^2+2|L_j|^2-|D|^2}\), a convex function of D on its ball. It is at least
\[
                     2-p+\langle D^0/p,D-D^0\rangle .
\]
Denote by G the gradient of the affine bound in all Y variables with \(i<j\). Start at the quaternion \(-1\) from each outward-outward face. For each pair add \(\overline{L_i}D^0/p\) at y and subtract \((D^0/p)\overline{L_j}\) at x. For arbitrary vectors \(h_i(x)\) replace \(G_{ij}(x)\) by \(G'_{ij}(x)=G_{ij}(x)+(0,h_i(x)-h_j(x))\) by (2). If W is the right side of (4) evaluated at \(Y^0\), the final lower bound is
\[
 \boxed{\qquad S_{\rm inc}\ge W-
        \sum_{x,i<j}\big(|G'_{ij}(x)|+\langle G'_{ij}(x),Y^0_{ij}(x)\rangle\big).
 \qquad}                                                                         \tag{5}
\]
It uses only the known core, the trial and the dual witnesses. It also holds for an arbitrary core with nonzero real costs, provided it has a stationary completion. For the choice of h below, project \((G_{ij,0}/Y^0_{ij,0})\operatorname{Im}Y^0_{ij}-\operatorname{Im}G_{ij}\) onto differences by extending it skew symmetrically and taking one fourth the row sums. Only our trial needs nonzero real parts here.

## 4. Exact upper witness and arithmetic

For an explicit restatement of the data use \(s_i=1-2x_i\) where here x is a bit vector and its subscript denotes a component. Set \(T_{i3}=e_i,\ T_{12}=e_0,\ T_{20}=e_1,\ T_{01}=e_2\), antisymmetric, \(i=0,1,2\) in the first convention. For each edge from x in the inward direction k use
\[
  A=\frac{(12,s_k\sum_j s_jT_{jk})}{\sqrt{147}},\quad
  p_i=\operatorname{Im}(\text{face along k then i into C}),\quad
  v_i=\theta p_i+\tfrac{1-\theta}3\sum_{j\ne k}p_j,\qquad
  X_i=(\sqrt{1-|v_i|^2},v_i) A.
\]
This is P after radial gauge. For the reversed edge each imaginary p is negated and transported, so the X prescription is consistent.

Use the color frame \(B_{ij}(x)=(s_i s_j T_{ij},s_i s_k T_{ik},s_i s_l T_{il})\), choosing k,l so that the parity of the permutation \(i,j,k,l\) is the parity of the sum of bits of x. Frames here are lists of vectors, so \(B z\) denotes the linear combination with coefficients z. The trial is determined by
\[
 \operatorname{Im}Y^0_{ij}(x)=(r_j-r_i)/4+a\,B_{ij}(x)(-1,1,0)^t/\sqrt2
\]
with positive real part. The extra term is skew and has zero row sums. Indeed in the signed coordinate axes, whose orientation compensates the choice of permutation, the complementary planes have equal signed T vectors in an even frame, so the vector \(s_i s_k T_{ik}\) equals \(-s_j s_l T_{jl}\) on swapping i,j in this formula. For fixed i the corresponding map \(j\mapsto k\) cycles the remaining three choices. This proves (2). For \(e=(x,y)\) of direction k use
\[
       \lambda_i(e)=\tfrac12\big[B_{ki}(x)z-\operatorname{Ad}(X_i(e))B_{ki}(y)z\big] .
\]
For .6, \(z=(-.069386,-.0270836,-.0251519)\) and \(a=.1297633\), all input decimals exact. Other dual witnesses are in the second script.

For an upper witness take \(Y=Y^0\). Set \(Z_{i,j}\), \(i<j\), to the normalization of \(L_i+Y_{ij}(x)L_j\overline{Y_{ij}(y)}\). Use the common-link formula for \(Z_{j,i}\). Set
\[
 b_i=d_i+\sum_{j\ne i}\operatorname{Im}(X_i\overline{Z_{i,j}}),\qquad
 Z_{i,i}=(\sqrt{1-|b_i|^2}, b_i) X_i .
\]
All radicands are strictly positive and all normalizations nonzero as checked by the intervals below. The last face thus contributes exactly \(-b_i\), proving (3), including at the other orientation by common transport. This establishes exact stationarity by construction. Merely enclosing zero in the computed forces would not suffice.

Run shelldual.py with python-flint and assertions enabled. The code constructs individual links, visits all faces, verifies the cap and enclosure, then applies (5) independently. The optimality loss in (5) is below \(3.4\,10^{-14}\) at .6, W is about 7.020749847629896. For the core fixed here a uniform proof via the first shell must therefore use the *distribution* of the terms or further exterior constraints. We test the combined remainder directly in the next note.
