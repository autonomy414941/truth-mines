# The square-root test LXXIV. Neighbor-weighted cubic moments, the six-link residual, a .75 cap and pinning an arbitrarily long strip

On \(\mathbb Z^4\) let U be an exact SU(2) Wilson solution at every link. With Re equal to half trace, write \(s_p=1-\operatorname{Re}P_p,\ D_e=\sum_{p\ni e}s_p\). Geometric plaquettes are counted once. We get
\[
 \boxed{\sum s_p\le 12\pi^2/11\quad\Longrightarrow\quad
        s_p<.75,\qquad D_e<2.35,\qquad \sum_{f\subset\partial p}D_f<6.946.}        \tag{1}
\]
In particular every half trace exceeds .25 and every plaquette chord is below \(\sqrt{1.5}\). The last inequality in (1) is at **any** plaquette. It is useful also after multiplication by the nonnegative action of a neighboring face. No topological assumption is used.

For any straight strip of unit width in a coordinate plane, including a doubly infinite one, allow simultaneous arbitrary changes of all its links, including the rungs. If the link differences are square summable, then
\[
          S(V)-S(U)\ge \tfrac1{40}\sum_e |V_e-U_e|^2.                           \tag{2}
\]
This is a fixed-exterior, classical result. It does not exclude the remaining intermediate non-Abelian amplitudes and does not supply an infinite-volume quantum seed.

## 1. Lifting the six faces at a time

Use LXXIII, which gives \(s_{\max}<.86,\ D_{\max}<2.58\). Continue with the face and link patches of LXX and LXXI, at depth four. Keep their 30-path mixed moments. We give the additional inequalities used in the computation, with products written **before** averaging over the center stabilizer. In particular we do not take products of expectations.

For this addition use the links and three-cubes meeting the first face shell (including the center set). Each cell has six incident plaquettes. Let h be the available face cap. For each incident t take the two weights \(s_t,h-s_t\). Use both weighted Grams of \(1,(s_i)_{i=1}^6\). Also use \(s_i s_j s_t,\ (h-s_i)s_j s_t,\ (h-s_i)(h-s_j)s_t\ge0\) for distinct i,j, t unrestricted within the list. On a link with local cap u also take the weight \(u-D_e\) on this scalar Gram. Here \(u=2.58\) for face centers, \(u=4\) for link centers, which is deliberately weaker than (1)'s input.

* At a link, apply both weights to the Gram of the six imaginary vectors in a common frame, using a principal minor on five. Dot the force with every such vector, multiply by \(s_t\) and set the result to zero, including the sixth.
* In a three-cube, for each diagonal take both weighted Grams of its six shortest transports. Each off-diagonal entry is a weighted real part of a circuit of length four or six. Denote the action on the non-perimeter hexagon omitting a corner and its opposite by d. Either triple of faces at a missing corner specifies d, also when multiplied by \(s_t\).

New variables are products of three actions (box \([0,8]\)), of one action by an imaginary inner product (\([-2,2]\)), and \(s_t d\) (\([0,4]\)). For the signed inner product, transform t by the **same** symmetry used on the other two faces, then sort only the vector pair, with the two axis signs as in LXX. Products are shared among cells.

## 2. Cross terms at a corner

At a corner order the planes \(ab,bc,ca\) cyclically in increasing axes \(a<b<c\). Use their inward orientations just written. Denote the three defects by \(X_i=1-P_i=s_i+v_i\), where now \(v_i=-\operatorname{Im}P_i\) in these orientations. Write \(B_{ij}=s_i s_j-v_i\cdot v_j\). This equals LXX's B since one shared edge is traversed first and the other last. The triple product \(P_iP_jP_k\) reduces to the hexagon. Thus the oriented volume is known from lifted entries,
\[
 (v_i\times v_j)\cdot v_k =
 s_i s_j s_k-\sum_{\rm cyc}s_i (v_j\cdot v_k)
       -d+\sum_i s_i-\sum_{i<j} B_{ij}.                                      \tag{3}
\]
Indeed \(\operatorname{Re}(X_iX_jX_k)=d-\sum s_i+\sum B_{ij}\). Simultaneously negating the imaginary vectors to pass from P to X preserves all pair entries. One must still reverse the third plane relative to the increasing-axes convention.

Set \(Y=(1,s_i,s_j,s_k,v_i,v_j,v_k)\), viewed as seven quaternions. For each r among i,j,k include the 13 by 13 real Gram of Y and \(X_rY\) omitting the duplicate linear combination \(X_r\cdot1\). Products of two entries multiplied on the left by \(X_r\) simply multiply their original dot product by \(2s_r\). In the cross terms the only volume is (3), up to sign, since
\[
             (X_r v_i)\cdot v_j=s_r (v_i\cdot v_j)+(v_r\times v_i)\cdot v_j .
\]
The real projection of \(X_r v_i\) is \(-v_r\cdot v_i\). This keeps the oriented non-Abelian interaction and does not require fourth-order variables.

## 3. Close the short-path tests under more displacements

In addition to the previous shortest and diagonal lists, take the following Grams, in ordinary lattice units.

* From \(x-e_i\) to \(x+e_i\) at either endpoint x of each tested link, use the two-step path and the 18 paths obtained by moving its first step, last step, or both by one of the six signed normals, with connectors.
* For each p in the first shell or center set, take boxes centered at p with axes of p occurring once each and any additional axis occurring twice (allowing repetition of an axis of p). Take all shortest paths for each diagonal. This adds shapes \(2,1,1\) and \(3,1\).

For every perimeter W of two faces sharing a tested link and for every non-perimeter hexagon of a tested three-cube, write \(g=\operatorname{Re}W\). At each of its six steps e let R be the sum of the real traces with that step replaced by its six staples. The stationarity identity, used **separately on every step**, is
\[
          M=R-6g+D_e=D_e(1-g).                                                 \tag{4}
\]
Multiplying the unchanged prefix and suffix around the staple sum proves it, even with cancellation after substitution. The left side needs only the eight-edge label convention in LXX. In the absence of stationarity \(R-(6-D_e)g\) is the real part of the oriented imaginary staple sum times W based at e.

Take \(M\le u(1-g)\). Let A be the union of the minimal filling lists of W used here, the two tiles for a perimeter, or both three-face choices at the missing corners. For \(p\in A\) incident to e take \(k_p=s_p(1-g)\) from the weighted moments and require \(0\le k_p\le\min(2s_p,h(1-g))\). For each such filling list F,
\[
     0\le M-\sum_{p\in A,\,p\ni e}k_p
         \le |F|\sum_{\substack{p\ni e\\p\notin A}}\sum_{t\in F}s_p s_t .        \tag{5}
\]
The remainder is zero if there is no such p. This is the chord triangle inequality for the product over F followed by Cauchy. It is precisely a neighboring-amplitude constraint. The computation does not absorb each isolated three-cube.

## 4. Three integer checks

Use the following rows. All cap assumptions for the first two rows come directly from LXXIII. The last uses the face conclusion of the second. The diagonal depth column refers to LXX's 30-path tests.

|data|center|diagonal depth|hypotheses beyond stationarity|certified result|
|---|---|---:|---|---|
|turnedSum|arbitrary face o|3|\(s\le.86,\ D\le2.58,\ \sum_{P_4}s\le10.76685\)|\(\sum_{f\subset\partial o}D_f\le6.945863007\)|
|turned075|maximum face|3|\(s_{\max}\in[.75,.86],\ D\le2.58\)|patch action \(\ge10.95934348\)|
|turned235|maximum link|2|\(D_{\max}\in[2.35,2.58],\ s\le.75\)|patch action \(\ge11.31008846\)|

For the arbitrary face remove the conditions saying that o maximizes the action. Use the products of the nonnegative choices \(s_i,h-s_i\) and \(s_j,h-s_j\), and the products of either choice with \(u-D_e\) where used. Include the Gram of one and the faces on all four link stars, and use the objective \(-\sum_{f\subset\partial o}D_f\). Thus no selection of a large individual face is needed to obtain that row. As \(12\pi^2/11<10.76685\), the three checks prove (1).

## 5. An entire strip

Use the tridiagonal inequality (3) of LXXIII with prices \(1.8,3.6,1.8,3.6\), starting with a rung. Its first three leading minors have positive constant and nonnegative coefficients in \(x=1-c\). Its last is
\[
                  11544/625-(68/5)x-4x^2\ge15051/2500\quad (x\le.75).
\]
Every other plaquette touches at most one link of the strip. The price on any link sums to at most 3.6, so the real coefficient left is at least \(6-2.35-3.6=1/20\). This proves (2) for finite strips, and then for infinite strips by the square-summable approximation in LXXII. The same proof handles multiple such strips when no outside plaquette touches two changed links. It does not assert a bound for arbitrary adjacent parallel strips in a plane.

## 6. Checks

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `Turned.md`, run the following commands.

    python3 -E -B -O -W error turned.py
    python3 -E -B -O -W error sataudit.py
    python3 -E -B -O -W error wardaudit.py
    python3 -E -B -O -W error wardaudit.py link

The first command replays the whole chain, or append `tail` for just the new rows. The computation uses JSON integers and the adverse box residual of LXX. No solver status, fit accuracy or floating point tolerance is part of the proof. The other three commands are implementation checks. They include 336 concrete weighted cube Grams, 3,420 detour checks including the nonzero residual, and the full programs on noncommuting tetrahedral stationary links with the caps raised to cover that configuration. In the latter test \(D=32/3\), so the auxiliary cap 4 used under the actual hypotheses must also be raised.
