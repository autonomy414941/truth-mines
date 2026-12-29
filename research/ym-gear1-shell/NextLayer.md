# The square-root test IX. The next layer rules out both fixed nine-cube examples below the action threshold

This addresses the radius-one test in VII and the modified weight in VIII. We generalize the dual of VI to arbitrary depth, including outer edges shared by more than two face constraints.

**Claim.** Prescribe all links through vertex level two, as in either of the following rows. Any extension stationary also on the 448 links of maximum endpoint level two has action at least the last column, counting each geometric plaquette once. In particular both costs exceed \(12\pi^2/11=10.76684116\ldots\).

| prescribed data | action on 624 faces, rounded | further cost, lower | total, lower |
|---|---:|---:|---:|
| VI, \(w=12,\theta=.6\) | 8.08194525 | 2.71524 | 10.79718 |
| VIII, \(w=11,\theta=.6\) | 8.37795583 | 5.16826 | 13.54621 |

No cap, sign of cosine, symmetry, or choice of gauge is imposed on the extension. The claim holds on \(\mathbb Z^4\) and on any quotient containing this patch without identifications. It excludes these prescribed 624-face examples from a global stationary field below threshold. It leaves open different level-two completions of the same inner data, and the general inequality for the combined remainder.

## 1. Boundary geometry

Use vertex level equal to lattice 1-distance from \(\{0,1\}^4\). Given all links on levels \(\le k\), consider the extra cost forced by stationarity on edges of maximum level k. Put S and T equal to levels \(k-1\) and k. In coordinate i, the outward step adds 1 for a component at least 1 and subtracts 1 otherwise. Write \(x_i\) for the shifted vertex in this section, \(A_i(x)\) for the link from x to \(x_i\) for \(x\in S\). The tangent edges are oriented along positive t from a coordinate equal to 0. From the fixed data compute

* \(r_i(x)\), sum of the three known face vectors on \(A_i(x)\), based at x and starting along this edge,
* \(d_e\), the same sum on a tangent edge e in T with link \(X_e\).

Each of the three other axes has exactly one step of nonincreasing level. The three corresponding squares give those known faces. The remaining faces are as follows.

1. For \(x\in S,\ i<j\), let \(Y_{ij}(x)\) be the holonomy of the two outward steps i then j followed by the reversed other path. Extend it to reversed indices by conjugation. Then
\[
 r_i(x)+\sum_{j\ne i}\operatorname{Im}Y_{ij}(x)=0. \tag{1}
\]
2. For each tangent e in T there are three faces \(F_{ea}\) obtained by one outward step a transverse to e. Thus \(d_e+\sum_a\operatorname{Im}F_{ea}=0\). Group these faces by their common outer tangent link Z starting at z of level \(k+1\). The number m in a group equals the number of coordinates of z outside \(\{0,1\}\). If the two outward links at the endpoints of e are P and Q, then \(F_{ea}=X_e Q\bar Z\bar P\).

At \(k=2\), \((|S|,|T|)=(64,160)\). There are 256 normal links and 192 tangent links to test. We count 384 faces of type 1 and 576 of type 2. There are respectively 96, 192 and 32 groups of sizes 1, 2 and 3. All these faces are distinct and outside the 624 already charged. Tangential faces wholly on level three can be dropped.

## 2. Lower bound at any depth

Use real Euclidean inner products on quaternions. Add the second stationarity constraints dotted against arbitrary vectors \(\lambda_e\) to the new action N. For \(L_e=(1,\lambda_e)X_e\), the terms of one group, apart from the fixed \(\lambda_e\cdot d_e\) accounted once per e, are
\[
 m-\left\langle Z,\sum_{e\ {\rm in\ group}}\bar P L_e Q\right\rangle
 \ \ge\ m-\sqrt{m\sum |L_e|^2-\sum_{\rm pairs}|D|^2}.                  \tag{2}
\]
Indeed this is polarization followed by Cauchy. Importantly, each pair difference D can be taken **linear in Y**, with known coefficients. For a pair come back from z in its two axes \(i<j\) to \(x\in S\), and let y be the other endpoint of the corresponding tangent edge at x. Write \(e_i=(x_i,y_i)\), and similarly for j. Then use
\[
 C_i=A_i(x)L_{e_i}\bar A_i(y),\qquad D=C_i Y_{ij}(y)-Y_{ij}(x) C_j.
\]
To check the norm, multiply \(\bar P_i L_{e_i}Q_i-\bar P_j L_{e_j}Q_j\) on the left by \(A_i(x)P_i\) and on the right by \(\bar Q_j\bar A_j(y)\). In this verification the subscript denotes the starting edge \(e_i\) or \(e_j\), so that \(P_i\) takes the outward j step. This works for every pair of a triple without choosing separate gauges.

Given any trial \(Y^0\) of unit quaternions satisfying (1), suppose the square root in (2) at the trial is \(p>0\) for every group. The trial need not be integrable. By concavity of square root, the lower bound in (2) is at least
\[
 m-p+\sum_{\rm pairs}\langle D^0/p,D-D^0\rangle .                     \tag{3}
\]
Use W equal to the sum of \(1-\operatorname{Re}Y^0\), \(\lambda_e\cdot d_e\), and \(m-p\) over their respective indices. Let B denote the real linear map from Y to all D. The gradient is \(G=-1+B^*(D^0/p)\). For arbitrary vectors \(h_i(x)\), put \(G'_{ij}=G_{ij}+(0,h_i-h_j)\). Equation (1) for both trial and true Y makes this change free in the linear term. Applying the supporting hyperplane inequality on each sphere gives
\[
 N\ \ge\ W-\sum_{x,i<j}(|G'_{ij}|+\langle G'_{ij},Y^0_{ij}\rangle).    \tag{4}
\]
No relaxation needs to be exact for the result.

The second computation uses the elementary bound \(\sqrt a\le m/2+a/(2m)\) in (2), then \(|D|^2/(2m)\ge\langle H,D\rangle-m|H|^2/2\). Thus for any H, h and \(\lambda\), independently of trial feasibility,
\[
 N\ge \sum_e(\lambda_e\cdot d_e-\tfrac32|\lambda_e|^2)
 -\tfrac12\sum_{\rm pairs} m|H|^2
 +\sum_{x,i} h_i(x)\cdot r_i(x)
 +\sum_{x,i<j}(1-|G'_{ij}(x)|),                                      \tag{5}
\]
now with \(G=-1+B^*H\). The coefficient \(3/2\) counts three occurrences of each tangent. Formula (5) does not require reconstructing groups in code. Enumerate tangent edges at S and transverse pairs i,j, using m equal to two plus the number of other coordinates outside the unit interval.

## 3. Certificates

Use \(\lambda_e=s d_e\) with \(s=.32,.55\) in table order. The initial imaginary part of \(Y^0_{ij}\) is \((r_j-r_i)/4\). Since \(\sum_i r_i=0\) is necessary for any completion, we can assume this algebraic identity. Always use the positive square root for the trial. With \(g=G_{ij}\) and \(q=Y^0_{ij}\), form
\[
 T_{ij}=(g_0/q_0)\operatorname{Im}q-\operatorname{Im}g,\quad T_{ji}=-T_{ij},\quad
 h_i=\tfrac14\sum_{j\ne i}T_{ij}.
\]
To improve the trial add \(\tau(T_{ij}-h_i+h_j)\) to its imaginary part, preserving (1) by the row-sum identity. For (4) use eight updates with \(\tau=.38\). The two lower bounds before rounding on N start at 2.71524576 and 5.16826055. For (5) choose \(H=D^0/m\), take one update with \(\tau=.45\) and recompute H and h. This independently gives \(N>2.71075,\ 5.09170\) respectively, also sufficient.

Run the following using python-flint with assertions, alongside shell192.py, shellflux.py and shellrobust.py from VI–VIII. The first script uses isometrically rotated pair differences and checks positive radicands. The second uses the displayed C formula directly. Both use outward-rounded ball arithmetic.
