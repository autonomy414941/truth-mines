# The square-root test LXXXI. The three-vector moment at a maximal face and a uniform four-fifths sine bound

In the setting of LXXIX, on the full lattice \(\mathbb Z^4\) suppose SU(2) Wilson stationarity at all links, \(S=\sum s_p\le12\pi^2/11,\ s_p=1-\Re P_p\) (Re half trace). Then
\[
      \boxed{\quad \Re P_p>3/5,\qquad |1-P_p|<2/\sqrt5,\qquad
                                      |\Im P_p|<4/5.\quad}                   \tag{1}
\]
This uses five shells and includes stationarity at the eight links out of a corner in a new family of mixed equations. We use no topology assumption. The last two bounds alone would not distinguish the two sine branches. The first inequality gives the branch directly.

## 1. Orientation at an eight-ray star

Fix a vertex x. Each of its 24 faces p joins two signed rays of distinct axes. Orient the square starting at x with the **smaller axis first**, independently of the signs. Write
\[
        P_p=1-s_p+v_p,\qquad T_{ijk}=\det(v_i,v_j,v_k).
\]
These vectors are plain imaginary parts at x, with no extra sign. At a link e from x write \(\epsilon_{pe}=1\) if its ray starts the path, and \(-1\) if its ray is the one used on the way back. The six terms starting along e use the conjugate plaquette in the latter case. Thus for all i,j,r from this star,
\[
 \sum_{p\supset e}\epsilon_{pe} T_{pij}=0,\qquad
 \sum_{p\supset e}\epsilon_{pe}\,s_r\langle v_p,v_i\rangle=0 .               \tag{2}
\]
Use all eight links at the vertex. The same incidence rows have rank seven per color since the ray graph is connected.

When three distinct squares form a chain of three edges of this graph, orient them consecutively, reversing whole loops as necessary. Write the resulting order as i,j,k and \(\sigma_i,\sigma_j,\sigma_k\) for the choices of loop or inverse. One can choose the middle sign positive. The real trace of the product, after cancelling all backtracks, satisfies
\[
 \Re W =
  \prod_{r=i,j,k}(1-s_r)
  -\sum_{\rm cyc}(1-s_i)\sigma_j\sigma_k\langle v_j,v_k\rangle
  -\sigma_i\sigma_j\sigma_k T_{ijk}.                                       \tag{3}
\]
The sign of the determinant follows from quaternion multiplication. The two junctures cancel four steps from the original twelve. Closure at the remaining ends saves two more. Among the 2024 unordered triples, 32 give six steps and 504 give eight steps. For these use (3) to determine T from the already oriented path algebra. For the other 1488 keep independent variables in \([-1,1]\), alternating in the arguments. The orbit label retains x. At a signed permutation one must also include the sign of the reordering of the two axes **within each face**, even for a symmetric trace variable elsewhere in the calculation.

For fixed r use the quaternion columns
\[
          1,\qquad v_i,\qquad (1-P_r)v_i .
\]
For the two latter lists take the same 17 indices selected by removing pivot columns of the incidence matrix. Taking a principal submatrix requires no particular choice of pivots. With \(G_{ij}=v_i\cdot v_j\), the extra Gram entries are
\[
 \begin{aligned}
 1\cdot ((1-P_r)v_j)&=G_{rj},\\
 v_i\cdot ((1-P_r)v_j)&=s_r G_{ij}-T_{rji},\\
 ((1-P_r)v_i)\cdot ((1-P_r)v_j)&=2s_r G_{ij}.
 \end{aligned}
\]
The Gram matrix is positive semidefinite, as are \(s_rG\) and \((.50-s_r)G\) on the 17 indices. For r the marked maximal face also use \((s_r-.40)G\) in the contradiction case.

## 2. Local action certificate

A nonflat finite-action field has a maximum \(s_o>0\). Assume \(s_o\ge.40\). By LXXIX the inputs \(s_o<.50,\ D_e<1.50,\ C_p<5.24\) are available. Use the LXXVI program about o, with five shells, diagonal depth three, weighted cells to depth two and six-step tests to depth three. Include the central \(C_p\) mask, the mixed columns on all first two shells of squares (seed and first enlargement), and the corresponding straight paths. Use §1 at the corners of o, including each choice of r. It suffices to use representatives under the stabilizer of o with the marked corner retained.

The resulting system has 12302 variables besides the fixed one, 1621 independent equality rows after the solver-free reduction, 19869 scalar inequalities and 6049 matrix blocks. As in LXX, take the integer sum of squares witness and minimize the residual on each variable box, including all signed errors. This gives
\[
           \sum_{p\in P_5(o)}s_p\ \ge\
                 \frac{26921900538743423}{2500000000000000}
                       >10.76876>10.76685>12\pi^2/11 .
\]
This proves (1). A numerical warning in the search has no role in this bound. The certificate is checked independently by integer arithmetic. In particular, no feasibility statement about a floating-point extremizer is needed.

## 3. Reproduction and limitations

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `TripleStar.md` run

    python3 -E -B -O -W error trinet.py

Use the argument `tail` if starting from LXXIX. The witness is trinet040.xz. The auxiliary test tripleaudit.py checks every determinant and 57624 Gram entries on an unforced rational configuration, then checks the stationary tetrahedral fixture with relaxed caps. It is a check of orientations and identities, separate from the lower bound. The preceding scalar comparison LXXX is independent of this step.

The small-chord result LXIX still leaves the interval above .086 and below \(2/\sqrt5\). In particular this is a restriction on a hypothetical stationary dislocation. It gives neither full exclusion nor a thermal trigger.
