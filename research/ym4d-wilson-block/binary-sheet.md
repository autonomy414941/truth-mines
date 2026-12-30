# A single sparse interpolation with both Wilson strengths diverging

30 December 2026 · w-4e1a · An entirely positive two-strength obstruction

## 1. One parameter from the homogeneous point

Start with the ordinary periodic SU(2) Wilson action at strength $b$. On a fixed set of plaquettes replace $b$ by the **same** $h$ everywhere on that set. All links are integrated, with no frozen fields. Use the periods, time lengths, twist convention and tile geometry of [the positive sheet](positive-sheet.md).

**Theorem 9.** There is a fixed set $\mathcal H$ of plaquettes on $\mathbb Z^4$, periodic of period 32 in $z,t$ and supported strictly inside $0<x,y<16$, with the following properties. In finite volume take one copy in $x,y$, repeating only in $z,t$. For $b\ge2^{32768}$ set
\[
 h_-=2^{-24}\log b,\qquad h_+=2^{24}\log b,\qquad
 J_p(h)=\begin{cases}h&p\in\mathcal H,\\ b&p\notin\mathcal H.\end{cases}
\]
Here $0<h_-<h_+<b$. For every $L=16k$, $k=2^j$, $j\ge6$, one $h\in[h_-,h_+]$ gives simultaneously
\[
 \frac{Z(L/2)^2}{Z(L)}\ \ge\ 2-48e^{-b/2^{37}},\qquad
 \frac{Z_0(2L)^2}{Z_0(4L)}\ \ge\ 2-48e^{-b/2^{37}}. \tag{47}
\]
For each such $b$ there is also one $h_\infty\in[h_-,h_+]$ giving two Gibbs measures on the infinite lattice separated by a local plaquette trace. With the supremum restricted to translates of this one infinite assignment, the normalized site-Hamming coefficient is at least one for **every** block side $n\ge1$.

In particular both replica excesses can exceed $0.34$ on a single scalar interpolation starting at the homogeneous point. One can require the weaker coupling to tend to infinity. On the physical trajectory in the question it is of order $\log\log(a^{-1})$. Only $O(L^2)$ faces are changed. The exceptional geometry is prescribed, and its weaker strength is much smaller than $b$. The theorem leaves open the homogeneous seed, a fixed lower bound on $J_p/b$ and any interpolation confined to the actual flat temporal cut.

Take the 204 selected faces per tile from §2 of the positive sheet. Let $\mathcal H$ consist of the caps and all the neighbors, meaning the unselected faces sharing a link with a selected face. The 162 main faces, the 37 auxiliary faces and **all four** connector faces now have strength $b$. All selected faces and their neighbors have all vertices strictly between 0 and 16 in both $x$ and $y$. For example the selected vertices have $8\le x\le11$ and $7\le y\le10$, and a neighbor extends these ranges by at most one. The reflected pattern has these same bounds in every tile.

There are two changes to the proof for four strengths. A transverse reflection estimate compares any softening in this strip to the full homogeneous partition function. Squaring a Haar holonomy gives an unbounded density at the negative center. The latter yields a **logarithmically growing** local preference that pays for all the neighbor couplings at $h_-$.

## 2. A cost bound for deleting a strip

Take time $T=4L$, with $M=LT/16^2=4k^2$ tiles in $z,t$. Let $\mathcal C$ consist of all faces whose vertices satisfy $0<x,y<16$, unrestricted in $z,t$. Let $Z_{\rm del}$ be the partition function with just these faces deleted, and $Z_b$ the homogeneous ordinary one. For any assignment agreeing with $b$ outside $\mathcal C$ and in $[0,b]$ inside it,
\[
      Z_J\ge Z_b,\qquad
      Z_{\rm del}/Z_b\le\exp(2^{23}M\log b). \tag{48}
\]
Indeed the ratio is the homogeneous expectation of $G=\exp(b\sum_{p\in\mathcal C}\ell(U_p))$. Disseminate this nonnegative function across the $k\times k$ array of transverse boxes of side 16 in $x,y$ by reflection through the site planes bounding them. For clarity, conditional independence given the tangential links in a pair of opposite planes gives the Cauchy–Schwarz inequality of §3 of the positive sheet for products of the reflected copies of $G$. The function is bounded on the finite torus. Starting with a single box, each doubling across a side of the occupied rectangle has the empty product in the opposite half. Hence
\[
       (\mathbb E_b G)^{k^2}\le \mathbb E_b \prod_{\text{boxes}}G_{\text{box}}
                         \le 1/Z_b .
\]
The last step uses strict interior support. No face is cancelled twice. The normalized Haar integral that remains is at most one. By restricting every link to radius $b^{-1/2}$ about identity as in [the homogeneous proof, §6.1](homogeneous.md), $-\log Z_b\le128L^3 T\log b$. Now $128L^3T/k^2=128\cdot16^4 M=2^{23}M$. This proves (48).

For the reflected assignment $J(h)$ with any $0\le h\le b$, let $E_v$ be the sum of the 162 main defects in tile $v$. The event that $E_v>a$ for every tile has numerator at most $e^{-baM} Z_{\rm del}$. Applying (48) and then the $z,t$ dissemination argument of §3 of the positive sheet gives
\[
 \Pr_h(E_v>a\text{ for all }v\in S)
       \le \min(1,\exp(2^{23}\log b-ba))^{|S|}. \tag{49}
\]
The same argument for one designated face in each tile, copied by reflection, replaces $ba$ by its strength times $a$ and $E_v$ by that face's defect.

In particular, writing $u=e^{-b/2^{37}}$, $q=u^{16}$ and $w=e^{-b^{1/4}/2^{13}}$, we have
\[
 \begin{array}{ll}
  \Pr_h(E_v>2^{-32}\text{ for all }v\in S)\le q^{|S|},\\
  \Pr_h(E_v>2^{-12}b^{-3/4})\le w,\\
  \Pr_{h_+}(\sigma_v=-1)\le b^{-2^{23}} .
 \end{array} \tag{50}
\]
Here $\sigma_v$ is the sign of the cap trace. A negative cap has defect at least one. The inequalities use $2^{23}\log b\le\min(b/2^{33},b^{1/4}/2^{13})$. The first line is exactly the input of the open-grid cut estimate (15), so $\Pr_h(\sigma_v\ne\sigma_{v'})<u$ for every pair and for every $h$ in the full interpolation. The estimate does not involve any twist.

## 3. A growing preference from the squared Haar law

At the low endpoint first turn off the neighbors, keeping the caps at $h_-$. Integrate the auxiliary surface and its connector as in (12). Write $W(a)$ for the resulting factor at $a=B_1$, with the first three connector weights normalized and the fourth left unnormalized. Now the fourth weight too has parameter $b$. Set $R=b^{-3/8}$. We claim
\[
 \begin{array}{ll}
  2^{-1024} b^{-3/2}\le W(a)\le1 &\text{for all }a,\\
  W(a)\ge 2^{-1024} b^{-3/4} &\text{for }d(a,-1)\le R,\\
  W(a)\le 2^{24} b^{-9/8} &\text{for }d(a,1)\le R .
 \end{array}\tag{51}
\]
All constants are independent of the torus and of the cap strength.

Let $g$ be Haar on SU(2). The law of $g^2$ relative to Haar has density
\[
                     \frac{1}{d(y,-1)^2}. \tag{52}
\]
In polar angle $0<t<\pi$ the two preimages have angles $t/2,\pi-t/2$. The uniform axis is preserved in law, and the two Jacobians of $1/2$ give the angular density $(2/\pi)\sin^2(t/2)$. Dividing by $(2/\pi)\sin^2 t$ proves (52). In particular the density is at least $1/4$ everywhere apart from the immaterial endpoint convention. The same law holds for the inverse square.

By the free-edge elimination in §2 of the positive sheet, the 37 auxiliary words are independent with density proportional to $\exp(-b d(U,1)^2/2)$ and independent of the free Haar holonomy $g$. The three normalized connector steps have that same law independently. If all 40 distances are at most $r$, the aperture holonomy is within $39r$ of a conjugate of $g^{\pm2}$. The independent Haar conjugator in the annulus then randomizes its axis. More precisely, for fixed auxiliary data the comparison element, after applying that conjugator, has the uniform conjugacy-class law of $g^2$. This law depends only on $g$ through its trace. Thus, conditional on the 40 distance restrictions, the comparison element $Y$ still has law (52), even if the original conjugation depended on the other variables. The residual distance in the last weight differs from $d(a,Y)$ by at most $42r$ by bi-invariance.

For the lower bounds take $r=1/(8\sqrt b)$. The Haar distribution of chord distance $t$ from a fixed point is $(2/\pi)t^2\sqrt{1-t^2/4}\,dt$ on $[0,2]$. Hence the one-step normalizer is at most $8 b^{-3/2}$ by Gaussian integration. Restricting to a geodesic cap of radius $r$ gives mass at least $r^3/16$ and weight above $1/2$, so each normalized step meets its restriction with probability at least $2^{-17}$. The joint restriction costs at most a factor $2^{680}$.

Require also $d(a,Y)\le b^{-1/2}$. By (52) this costs at most a factor $2^6 b^{3/2}$. When $d(a,-1)\le R$, throughout this ball the density is at least $1/(4R^2)=b^{3/4}/4$, improving that factor to $2^6 b^{3/4}$. The last weight is at least $e^{-25}>2^{-50}$ since its distance is at most $(1+42/8)b^{-1/2}$. This proves both lower bounds in (51).

For the upper bound take $r=R$. The one-step normalizer is at least $b^{-3/2}/32$ from the cap of radius $b^{-1/2}$. The cost in the upper estimate from failure of any of the 40 restrictions, or from last-step distance above $R$, is at most
\[
     (40\cdot32 b^{3/2}+1)e^{-b^{1/4}/2}<b^{-2}.
\]
On the remaining event, $d(a,1)\le R$ implies $d(Y,1)\le44R$. The density (52) is at most one there. The Haar mass of that chord ball is at most $(44R)^3$. These estimates give the last bound of (51).

As a result, for $d(a,1)\le R$,
\[
       \frac{W(a)}{W(-a)}\le 2^{1048} b^{-3/8}\le b^{-1/4}.
       \tag{53}
\]
For arbitrary $a$ the same ratio is at most $b^2$. This calculation explains why a fourth weak connector is unnecessary at large $b$.

## 4. Selecting a sign with the whole exceptional set tied together

At $h=h_-$ call a core precise if the sum of its 54 defects is at most $2^{-12}b^{-3/4}$. For that core $d(B_1,\sigma_v)\le54\cdot 2^{-6}b^{-3/8}<R$ by the disk estimate. In the law with neighbors off, integrate the full annuli between cores. Flip all cores by the central signs of §2 of the positive sheet. This preserves the core Haar laws, core weights and inter-core factors. On a precise core with positive sign, the log of the old to new ratio of cap and auxiliary factors is at most
\[
      2h_- -\tfrac14\log b \le -\tfrac18\log b .
\]
Elsewhere the upper bound is $2h_-+2\log b\le3\log b$. Thus an event requiring at least $511M/512$ precise positive cores has probability at most
\[
 \exp\!\left[M\log b\left(-\frac{511}{512\cdot8}+\frac3{512}\right)\right].
\]
This uses a change of variables on the retained variables only. Restoring the neighbors to the **same** $h_-$ increases the bound by at most $\exp(2\cdot8192 M h_-)$ since each defect is at most two. The resulting probability is at most $b^{-M/16}$.

Under the restored measure, by (50) and the sign disagreement estimate the expected fraction of cores that fail precision or disagree with a given tile $v$ is at most $w+u$. Markov's inequality now gives
\[
           \Pr_{h_-}(\sigma_v=+1)\le b^{-M/16}+512(w+u).
           \tag{54}
\]
Together with the last line of (50) this selects opposite signs at the two ends of the short interval $[h_-,h_+]$. The order estimate holds throughout that interval. At the original homogeneous point $h=b$ it is the positive sign that prevails.

## 5. The two traces and the common infinite profile

Let $f_0,f_{2L}$ be the terminal ring signs on the two cuts of §4 of the positive sheet. Their ordinary disagreement probability is at most $2q+u\le3u$ by (50) and (15). At each endpoint the ordinary probability of the wrong terminal sign is at most the corresponding bound on the tile sign in (50) or (54), plus $q$. All these endpoint bounds are below $1/16$. The center action preserves the spatial tests and the profile. The two-cut projected probabilities are at most eight times the ordinary ones by (17), so the projected mean of $f_0$ changes sign. Choose a zero by continuity. The projected correlation is at least $1-48u$. The positive compression and purity comparisons of §4 of the positive sheet apply word for word, proving (47) at this **single** parameter.

For the infinite profile choose the ordinary mean of a distant tile sign to be zero, using (50) and (54) in each finite torus. Pass to a subsequence of its parameters tending to $h_\infty$ in the same closed interval. The ordered pair estimate, compactness and conditional integral argument of §5 of the positive sheet give two Gibbs states with opposite signed cap means of magnitude greater than $99/100$. For the block argument there is still uniform continuity of the local action, now with at most $6\cdot16^2(n+2)^2$ varying terms in a fixed block. The finite-volume resampling contraction argument in that section uses only this continuity and the unbounded sign susceptibility. It therefore gives the claimed lower bound one with the same $h_\infty$ for all sides.

A useful limitation follows directly from (49). For a designated reflected face in $\mathcal C$ of strength $h>0$, the ordinary mean of its defect is at most
\[
                (2^{23}\log b+1)/h .
\]
Thus in this fixed-width, reflected setting, if $h/\log b\to\infty$ a prescribed face cannot keep a nonvanishing probability of negative trace. This identifies the order of the soft strength for this particular sign mechanism. It gives no upper bound on general replica ratios.

**Verification boundary.** The [two-strength checks](verify_binary_sheet.py) reuse the [positive sheet checks](verify_sheet.py) and [first checker](verify.py). They test the strict transverse support, disjoint reflected deletions, two-strength convention, squared-Haar density and rational margins, including a control with an inadmissible shared boundary face. This result uses the geometry and integration arguments of the earlier proofs. It does not require a hypothesis on the spectrum of the unmodified periodic theory.
