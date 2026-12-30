# The square-root test LXXIX. The complete six-step logarithm via horizontal length and a relative commutator obstruction

Use the notation of LXXVII, for stationary SU(2) Wilson links on the full \(\mathbb Z^4\) with \(S=\sum s_p\le12\pi^2/11,\ s_p=1-\Re P_p\), Re half trace. Previously \(s_p<.4982,\ D_e<1.60\). Now
\[
  \boxed{\quad D_e<1.50,\qquad
   C_p=\sum_{e\subset\partial p}D_e<5.24,\qquad
   \sum_{p\subset\partial c}s_p<2.505\quad}                                  \tag{1}
\]
for every link, square and elementary three-cube c respectively.

Write \(F=\log P,\ V=\Im P\). Let W be the sum of \(|V_p\times V_q|^2\) over unordered pairs of perpendicular squares sharing a link, with common frame at either end of that link. Put \(B=\sum_{i<j}\|\,|V_{ij}|\,\|_4^2\), counting each plane component once. We prove
\[
             \|dF\|_2\le 15.5\sqrt W,\qquad
             \|\delta F\|_2^2\le\tfrac{11}{49}E,\qquad
      E=\sum_{i<j,l}\|\partial_l F_{ij}\|_2^2,                                \tag{2}
\]
without any commutativity assumption. Here the differences, exterior operator and adjoint are exactly those of LXXVII §2. Consequently
\[
                      \boxed{\quad U\text{ nonflat}\ \Longrightarrow\
                                        \sqrt W>.0385 B .\quad}              \tag{3}
\]
In particular the maximum sine between nonzero V at a perpendicular hinge must exceed \(1/30\). The relative sum test in (3) weighs the angles where the fields are actually large. It is stronger than the maximum test.

## 1. Three new four-shell bounds

Use LXXVII with caps \(s\le.50,\ D\le1.60\). Use the same common constraints as in LXXVIII §2, at the following marked centers. Start from the six faces of a three-cube, the six faces of a link or the one marked face, respectively. Include all signed axes preserving the marked cell. All three calculations take diagonal depth three, weighted cell depth two and six-step tests to depth three.

* **fan251** uses arbitrary cube center, no maximum rows, and the mixed scalar columns of LXXVI on the six faces and straight shift residuals as for LXXVIII. Include the action budget \(10.76685\) on the patch and maximize the sum of the six face actions. Its upper bound is \(12522947292293793/5000000000000000\).
* **fan150** assumes a maximum link with \(1.50\le D\le1.60\), and uses the max-link program of LXXVII §1 with C cap 5.53. Use three rather than two layers of the six-step tests, and for the straight paths through the endpoints also include the scalar columns, one per incident action of the two consecutive links, with the mixed stationarity relations just as in LXXVI (the base path here is unique). The patch action lower is \(4343141231041161/400000000000000\), above \(10.76685\).
* **fan524** is the arbitrary face program of LXXVI lower553 with the indicated caps. As there, use the patch budget and no mixed columns. The C upper is \(52321058939763181/10000000000000000\).

This proves (1). The three bounds are independent given LXXVII. The solver iterates need not be feasible. All numbers here use signed equality rows, nonnegative rows, integer Gram factors and the adverse residual bound of LXX.

## 2. Closed paths in the unit quaternions

Take \(X_i=\log(\gamma_i\bar\gamma_{i+1})\) on the six paths of LXXVII §2 in cyclic order. Thus \(\prod_i e^{X_i}=1\). Write
\[
  \ell=\sum |X_i|,\quad s=|\sum X_i|,\quad Q=\sum_{i<j}|X_i\times X_j|.
\]
By concavity of \(\arccos(1-x)\) for \(0\le x\le.50\),
\(\ell\le 6\arccos(1-2.505/6)<5.70\).
We claim
\[
                                  s\le1.021 Q.                               \tag{4}
\]
There is a geometric reason the long logarithm branch is harmless here.

Suppose \(s>0\), let \(e=\sum X_i/s\), and traverse the product q at constant speed in unit time, so \(q'=q X(t)\) with piecewise constant generator and \(\int X=\sum X_i\). Zero-length pieces are omitted. For any periodic absolutely continuous quaternion curve w of square-integrable velocity,
\[
             2\pi\left|\int w'\cdot(w e)\right|\le\int |w'|^2.               \tag{5}
\]
Indeed subtract the mean of w in the pairing, and apply Cauchy–Schwarz and periodic Wirtinger. Thus \(s\le\ell^2/(2\pi)<5.18\).

Now set \(\alpha(t)=\int_0^t X\cdot e\) and \(v=q\exp(-e\alpha)\). Then \(v'\cdot(v e)=0\), \(v(0)=1,\ v(1)=\exp(-es)\), and its length is \(H=\sum_i|X_i\times e|\). Reparametrize v at speed H, collapsing stationary runs. For \(w=v\exp(e s t)\), (5) gives
\[
                         H^2+s^2\ge2\pi s.
\]
Also \(Hs=\sum_i|X_i\times \sum_j X_j|\le2Q\). For \(.70\le s\le5.18\) we have \(2/\sqrt{s(2\pi-s)}<1.021\), proving (4) there. Below .70 use the product comparison \(2\sin(s/2)\le Q\) by LXXVII (4) and \(1.021(1-.70^2/24)>1\). This proves (4) on the full range.

For the six consecutive hinges of the hexagon let \(q_j\) denote the physical cross product magnitudes. The other six nonopposite pairs give \(q'_j\). In the derivation of LXXVII (4) the extra conjugations cost at most \((\sqrt3/2)\sum q_j\) in the consecutive group. The opposite pairs cost at most the nonopposite sum by expanding the commutators with the remaining five factors. Using the logarithm to sine ratio at most \(2\pi/(3\sqrt3)\), we have
\[
 s\le 1.021\,\frac{8\pi^2}{27}
           \left((1+\sqrt3/2)\sum q_j+\sum q'_j\right)
        \le 15.5 \left(\sum q_j^2+\sum(q'_j)^2\right)^{1/2}.
\]
Each perpendicular pair is used by exactly one cube and \(s=|(dF)_c|\). This proves the first half of (2).

## 3. A link-dependent divergence estimate

At a link there are three pairs of opposite incoming and outgoing terms. Write \(x_j,y_j\) for their two logarithms with signs chosen so their contribution to the divergence is \(z_j=x_j-y_j\), all in the same frame. For \(a(X)=\Im e^X\) define
\(A_j=\int_0^1 Da(y_j+t z_j)\,dt\).
Stationarity is \(\sum A_j z_j=0\). The derivative is symmetric with eigenvalues between \(\cos |X|\) and one. Concavity and monotonicity of cosine on the relevant radius range yield
\[
          (1-t_j) I\le A_j\le I,\qquad
          t_j=\frac{(1-\cos|x_j|)+(1-\cos|y_j|)}2,\quad
                  t_j\le.50,\quad \sum t_j=D_e/2<.75 .
\]
Consequently
\[
 |\sum z_j|^2\le\sum_j\|I-\tfrac87 A_j\|^2\sum_j |z_j|^2
       \le\tfrac{11}{49}\sum_j |z_j|^2 .
\]
Indeed \(\sum\max(1,(8t_j-1)^2)\) is convex and nondecreasing in each variable here, maximized at a permutation of \((.50,.25,0)\), with value 11. The squares of these differences, summed over links, are just the part of E along the two axes of each plane. This proves (2).

## 4. A relative bound

As in LXXVII §4 the covariant Hodge calculation gives
\[
          \tfrac{38}{49}E\le15.5^2 W+4\cdot4.87\cdot1.21\sqrt W.             \tag{6}
\]
Use the scalar comparison there, \(B_{ij}=\|\,|V_{ij}|\,\|_4^2\), with \(E_{ij}\) the corresponding part of E. We recall the bounds
\[
          B_{ij}^2\le E_{ij}(.098 B_{ij}+\|V_{ij}\|_\infty^2/6),\qquad
          \|V_{ij}\|_\infty^2\le\min(.75,.16 E_{ij}).
\]
For the last inequality use the scalar Dirichlet energy of the absolute value, bounded by \(E_{ij}\), and Green Cauchy–Schwarz. The diagonal of the inverse of \(8-\mathrm{Adj}_4\) is below .16. For a short enclosure sum walk counts through 98 and bound the n-step return probability by \(2[e^{-n/4}I_0(n/4)]^4\le \pi^2/(2n^2)\), as in LXXVIII using \(\cos x\le1-2x^2/\pi^2\) for \(|x|\le\pi\). With the Green factor \(1/8\) and even n only, midpoint integration from 99 costs at most \(\pi^2/(32\cdot99)\).

We get \(B\le.22 E\). Also \(B^2\le6\sum |V_p|^4\le6(9/8)S\) since \(x(2-x)^2\le9/8\) through .50. Thus \(B<8.54\), and summing the scalar comparisons by Cauchy gives
\(B^2\le E(.098 B+.75)\le1.59 E\).
If \(\sqrt W\le.0385 B\), the right side of (6) is at most
\[
      [15.5^2\cdot1.59\cdot .0385^2+
                    4\cdot4.87\cdot1.21\cdot.22\cdot.0385] E
                             <\tfrac{38}{49}E\qquad (E>0).
\]
The zero-energy case is flat by square summability. Finally LXXVII §5 gives \(\sqrt W\le(2/\sqrt3)\Theta B\) in terms of the maximum sine \(\Theta\). This proves (3) and its pointwise consequence.

## 5. Replay and scope

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `HopfPrice.md` run

    python3 -E -B -O -W error hopfprice.py

Append `tail` for the new witnesses and scalar comparisons starting from LXXVII, or `money` for just the scalar checks. These estimates permit a nonflat field with large relative commutators. They do not close that case or pass from the classical Wilson equation to quantum entry.
