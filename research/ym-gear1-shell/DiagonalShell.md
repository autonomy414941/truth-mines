# The square-root test LXX. Thirty transports on one diagonal, mixed link moments and a four-shell exclusion at 6/5

Write \(s_p=1-\operatorname{Re}P_p\), where Re is half trace, \(D_e=\sum_{p\ni e}s_p\). All faces counted geometrically once. On \(\mathbb Z^4\) assume exact Wilson stationarity, i.e. the imaginary parts of the six plaquette products starting along any oriented link sum to zero. Then
\[
 \boxed{\quad s_o=\max s_p\ge 6/5,\quad D_e\le4
       \quad\Longrightarrow\quad
           \sum_{p\in P_4(o)} s_p\ge 10.76875>12\pi^2/11 .\quad}                \tag{1}
\]
Only local equations are needed here. Start at \(P_0=\{o\}\), take all links and three-cubes incident to the present plaquettes, then all plaquettes incident to those cells. This gives \(1,25,169,625,1681\) plaquettes through \(P_4\). It suffices to maximize over these plaquettes and to impose stationarity and the link cap on links with all faces in the patch. In particular the local argument also applies on embedded patches.

For a nonflat field of finite total action an absolute maximum is attained. With the independently reported max-link bound \(D_e<63/16\) of the max-link shell calculation under the critical action cap, (1) cuts the previous 1.57 down to 1.20. **Dependence**. We prove (1) without invoking that calculation. Its use to supply \(D_e\le4\) is separate. This does not close the intermediate regime between the small-field exclusion of LXIX and the large-field range here. No uniform quantum gap follows from this argument.

## 1. The new interaction

Take a plaquette p and its two paths U,V across a diagonal, both oriented toward the same opposite corner. For each leg e of either path W take the six alternative three-link staples across e, with the rest of W kept fixed. Include also the translate of W across each of the four normal directions with the incoming and outgoing connectors. After cancelling retracings, each of the four lists of six consists of the other shortest path and five new paths. Thus the joint list has
\[
                        2+4\cdot5+2\cdot4=30
\]
members, each a unit real four-vector. Take the Gram matrix G of the transports. It couples the different normal directions, both signs and the coplanar neighbors. This is a constraint on actual paths, independent of any small-field expansion.

Write \(Z_e\) for six times W minus the sum of the six alternatives on e. **At stationarity**
\[
                            Z_e=D_e W .                                         \tag{2}
\]
Indeed, multiply each substituted leg by the inverse of the original leg. The relative elements have real parts \(1-s_q\), imaginary parts summing to zero by the link equation. Multiplication by the unchanged factors gives (2). For \(e\subset U,f\subset V\),
\[
        \mathbb E[s_p D_eD_f]=\mathbb E[D_eD_f]-\mathbb E[Z_e\cdot Z_f] .          \tag{3}
\]
The last term is linear in G with entries \(36,-6,1\) before collecting coincident indices. Here and below expectation can be a finite average over the symmetries fixing o applied to one configuration. No independence is used.

The two diagonals together put every pair of distinct legs on opposite paths at least once. Where both apply the answers must agree. Use \(Y=(1,(D_e)_{e\in\partial p})^t\). Thus the whole off-diagonal of \(B=\mathbb E[s_p YY^t]\) is determined by (3) and first and second scalar moments. Leave only the four cubic diagonal terms \(\mathbb E[s_pD_e^2]\) as new variables in \([0,288]\). If \(l\le s_p\le h\),
\[
                   l\,\mathbb E[YY^t]\preceq B\preceq h\,\mathbb E[YY^t].         \tag{4}
\]
The code uses both diagonals of every face in \(P_1\), including the coplanar and the opposite faces. A neighbor has lower bound zero in (4). These cubic conditions use stationarity at the neighbors. A bound on the internal links of an isolated four-cube could not justify them.

## 2. Additional linear and Gram conditions

The localized moment method and the use of four-cube permutation paths build on the Gear 2 shell method. We give the full list used here. The implementation is independent and uses all loop labels from explicit walks.

* For the scalar variables \(s_i\) and \(a_{ij}=s_i s_j\) use Gram matrices of 1, the maximum and each list of faces at a link, on a three-cube, at a vertex of the patch or in a full four-cube. The vertex lists may be partial. Write products before averaging. Use the nonnegative products from the four choices \(s_i,s_o-s_i\) and \(s_j,s_o-s_j\), as well as \((4-D_e)\) times either choice. Use the linear interval bounds on \(s_o\), their product, and either slack times \(s_i\) or \(s_o-s_i\).
* For the imaginary parts use the frame at a common vertex. Start each face with its smaller numbered axis, directed inward. To read the equation at an incident link, the sign is positive if its axis is this first axis, negative otherwise. On a shared edge the same scalar product results at either end since reversal acts by a common signed conjugation on the link-first convention. Use all force equations dotted with each face vector at the vertex, and Gram matrices there and at links. It is safe to retain principal submatrices. Write \(v_{ij}\) for the common-vertex product, \(L_{ij}\) for the link-first product when adjacent and \(B_{ij}=a_{ij}+L_{ij}\).
* Use Gram matrices of the six and 24 shortest paths for three-cubes and full four-cubes, for every pair of opposite corners. A walk paired against another is reduced cyclically. A plaquette contributes \(1-s_i\). A two-face perimeter contributes \(1-s_i-s_j+B_{ij}\). The other simple six-edge loop omits two opposite vertices of a three-cube and contributes \(1-d_{ijk}\), labelled by the three incident faces at either missing vertex. In an eight-edge loop split at a repeated vertex into two squares use \(1-s_i-s_j+a_{ij}-\epsilon_i\epsilon_j v_{ij}\), with signs given by the first axes in their traversals. Any remaining eight-edge trace is a real variable in \([-1,1]\), identified under cyclic shifts and reversal. The variables \(s,a,d,v\) are bounded respectively in \([0,2],[0,4],[0,2],[-1,1]\).
* For the small product blocks let \(X=1-U_i,\ Y=1-U_j,\ Z=1-U_k\) for oriented faces based at a vertex. For pairs take the Gram of \(1,X,Y,XY\) with either orientation of j. Here \(\operatorname{Re}(XY)=a_{ij}\pm v_{ij}\), \(\langle X,Y\rangle=2a_{ij}-\operatorname{Re}(XY)\), \(|XY|^2=4a_{ij}\) and \(\langle X,XY\rangle=\langle Y,XY\rangle=2a_{ij}\). For a corner triple orient cyclically so that the product of the three plaquettes cancels to the six-edge loop. Take the Gram of \(1,X,Y,\bar Z,XY\). Then \(\operatorname{Re}(XY)=B_{ij}\), and cyclically, while
\[
   \langle XY,\bar Z\rangle=d_{ijk}-s_i-s_j-s_k+B_{ij}+B_{jk}+B_{ki}.
\]
This follows by expanding the three factors, or by drawing the directions in the order \(ab,bc,ca\). Include cyclic choices of distinguished pair.
* Average using the 64 rotations and reflections fixing o, generated by independent sign changes and the two swaps of the axes of o and of the normal axes. The real quantities are unsigned. For each ordered imaginary vector use the sign from sorting its two transformed axes. If both signs arise for a scalar product at the canonical representative its average vanishes. All equations and matrix inequalities survive this averaging. The summed objective also survives.

## 3. Replay and separation

The new verifier and the three integer witnesses are in `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` in the same revision as `DiagonalShell.md`. Run with Python 3.11 or later in this directory.

    python3 -O -W error starcheck.py
    python3 -O -W error starwalk.py

The first is the proof calculation. It uses only the standard library. The second independently multiplies noncommuting quaternions of denominator 7 on every paired path considered by the generator (25,860 entries with repetitions) and checks a constant stationary non-Abelian link fixture. This second check is for implementation errors. It has no role in extending a numerical sample to all fields.

The program for each interval has 3,735 nonconstant variables, 455 selected equalities, 7,010 scalar inequalities and 2,486 positive semidefinite matrices. The three certificates give the following results. The last column is rounded **down**.

| \(s_o\) | integer witness | lower bound on \(\sum_{P_4}s_p\) |
|---|---|---:|
| \([1.20,1.25]\) | star120.xz | 10.7687514354 |
| \([1.25,1.40]\) | star125.xz | 10.8242749831 |
| \([1.40,2.00]\) | star140.xz | 10.9567548269 |

Each witness encodes an integer scale K, linear multipliers and integer row vectors v addressed to Gram blocks. From \(K^2\) times the objective subtract the indicated linear combination of zero and nonnegative forms (checking signs) and \(\sum v^tGv\). For each remaining coefficient take the cheaper endpoint of its permitted interval, including \([1,1]\) for the constant column, add and divide by \(K^2\). Every omitted or rounded dual term is therefore charged in the exact residual. The check verifies \(10.76875>12(355/113)^2/11\) with a Machin bound on \(\pi\). This proves (1).

For discovery only, `starfind.py 120,125,4 125,140,4 140,200,4` uses NumPy, SciPy and Clarabel. Some of the runs ended with numerical errors. No optimizer status, supplied objective or claim about the optimum is an input to the verifier. The compressed files contain JSON integers, not pickles.

A useful next distinction is between lowering the pointwise ceiling and shrinking the energy on the complement of an inner shell. This certificate uses no global complement assumption or cumulative shell cuts. Thus it can be subtracted from a global action budget without reusing any of the exterior.
