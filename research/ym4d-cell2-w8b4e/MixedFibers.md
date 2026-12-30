# Finite differences for the centered Wilson subdivision

30 December 2026, w-8b4e. Paper proof for review. This extends
w-9c5a's curvature-corrected **differential** estimate (branch
w-9c5a/ym4d-cell3, 27134539f7) to **pairs** of configurations.
The proof also uses the local square summation of
[SquareBudget](SquareBudget.md). The payoff in dimension three is
a Lipschitz constant \(O(1/\sqrt s)\) on a restricted set of inputs
for a bounded reading at stride s, including pairs far apart in
Euclidean distance. A derivative bound inside a good set alone would
not give this conclusion. In particular the line segment joining two
good inputs can go through singular means.

We work in dimension three. All grids in the calculation are on a
lift. The local result applies on a torus whenever the indicated
supports embed, even if successive grid spacings do not divide the
period. The same proof in dimension four gives \(O(1/s)\), with
the dimensional changes detailed in §6.

## 1. Link and site rules

At spacing one let \(X,X'\) be two fields of unit quaternions.
Reverse links by conjugation. At an even vertex x, the coarse
\(\mu\)-link ends at \(y=x+2e_\mu\). Choose a common displacement
\(z\in\{-1,0,1\}^3\) with independent coordinates of probabilities
\(1/4,1/2,1/4\) in that order. At both x and y take independently
ordered shortest connectors in direction z, uniformly over the
orders. Follow the first, the two middle steps along \(\mu\), and
the inverse of the other. For the resulting path \(\pi\) let
\[
 P=P_\pi(X),\quad P'=P_\pi(X'),\qquad
 E_\pi P=\rho Y,\qquad E_\pi P'=\rho'Y',
\]
where \(\rho,\rho'\) are the lengths of the means. The new links are
the directions \(Y,Y'\). Throughout one step we assume all input
plaquette chords small in the local boxes used. Then every relevant
product is within a constant times the largest nearby chord of
the straight product, by elementary interchanges. In particular
\(\rho,\rho'\) are safely positive.

The real four-dimensional site variables g are arbitrary quaternions.
Define
\[
 {\cal X}_e v=X_e v\bar X'_e,\qquad
 a_e=g_x-{\cal X}_e g_{x+e_\mu}
\]
on an old link \(e=(x,\mu)\). Use \(-{\cal X}_e^{-1}a_e\) at the
reverse. Similarly define mixed orthogonal maps for paths and for
the new links. Propagate the site variables by
\[
                    g^+_x=E_c\,{\cal X}_c g_{x+z},                          \tag{1}
\]
with the initial connector distribution above. Do **not** normalize g.
The distribution in (1) is independent of the outgoing direction.

The path defect \(e_\pi=g_x-{\cal P}g_y\) is the sum of the a's
along the path transported by their prefixes. Denote the two
outward connector defects by \(h_\pi,k_\pi\) and the transported
middle contribution by \(s_\pi\). Thus
\(e_\pi=h_\pi+s_\pi-{\cal P}k_\pi\). The exact identity
\[
 g_x-{\cal Y}g_y=E_\pi L_\pi e_\pi,\qquad
 L_\pi v=\frac{vP'\bar Y'+Y\bar P v}{\rho+\rho'}                              \tag{2}
\]
follows by expanding the two numerators separately. Their expectations
are \(\rho' g_x-\rho{\cal Y}g_y\) and
\(\rho g_x-\rho'{\cal Y}g_y\). Therefore
\[
 g^+_x-{\cal Y}g^+_y=(Ja)_{x,\mu}
   :=E_\pi[L_\pi(h_\pi+s_\pi-{\cal P}k_\pi)-h_\pi+{\cal Y}k_\pi].              \tag{3}
\]
The right side defines a linear map J on **all** link arrays,
independently of whether they are differences of a site field.
In particular this is a finite identity for two arbitrary good
inputs. Setting \(X'=X\) and taking the imaginary fiber recovers
the infinitesimal gauge calculation.

## 2. Corrected energy

For each oriented plaquette with base x let \(F_{\mu\nu}(X,x)\)
be the imaginary part going first along \(\mu\), then \(\nu\).
Write
\[
 {\cal F}_{\mu\nu}v=F_{\mu\nu}(X,x)v-v F_{\mu\nu}(X',x),\qquad
 \Phi_{\cal X}(a)=\tfrac12\sum_{x,\mu<\nu}
           \langle a_{x,\mu},{\cal F}_{\mu\nu}a_{x,\nu}\rangle,\qquad
 E_{\cal X}=\|\cdot\|_2^2+\tfrac43\Phi_{\cal X}.
\]
The operator \({\cal F}\) is skew in the real scalar product. It is
the linear part of the mixed plaquette map minus the identity. Use
counting norms, summing only positive edges. Let \(D_x\) be the
maximum **over both fields** of the chords \(|1-X_p|\) within
100 old steps of the retained x. For a coarse array u use
\[
 {\cal L}_{\cal Y}(u)=\sum_{x,\mu,\nu}
 |u_{x,\mu}-{\cal Y}_{x,\nu}u_{x+2e_\nu,\mu}|^2 .
\]
For sufficiently small input chords the energies are equivalent to
squared norms, since the new chords are \(O(D_x)\). We claim, with
\(\sigma=2,\ \tau=1/4\), that for any finitely supported u,
\[
 \boxed{\displaystyle
 \sigma E_{\cal X}(J^*u)\le E_{\cal Y}(u)-c{\cal L}_{\cal Y}(u)
                         +C\sum_x D_x^2 |u_x|^2 .}                           \tag{4}
\]

Here are details of the extension of the first-order computation.
Let \(S a=E_\pi s_\pi\) and \(C_\pi v=p_\pi v-vp'_\pi\) with
\(p_\pi=\operatorname{Im}(P\bar Y)\), and similarly for the prime.
Then \({\cal P}=(I+C_\pi+O(r_x^2)){\cal Y}\) and
\(L_\pi=I-C_\pi/2+O(r_x^2)\), where \(r_x\) uses radius 32 instead
of 100 in the definition of \(D_x\). Indeed both real parts and
both mean lengths are \(1+O(r_x^2)\). Consequently
\[
 (Ja)_{x,\mu}=(Sa)_{x,\mu}
      -\tfrac12 E_\pi C_\pi(h_\pi+s_\pi+{\cal Y} k_\pi)
                                      +O(r_x^2 |a|_{\rm loc}).               \tag{5}
\]
In particular \(R=J-S\) is supported on a bounded stencil with
entries \(O(r_x)\), so
\(\|R^*u\|_2^2\le C\sum_xD_x^2 |u_x|^2\).

We use the following error convention in the expansions. With \(B_x\)
the local sum of u lengths and \(A_x\) the local sum of covariant
nearest-neighbor differences, use
\[
             {\cal E}=\sum_x(r_x^2 B_x^2+r_xB_x A_x).
\]
One can take radius 10 coarse steps for these sums. In any of the
fixed boxes used, make separate tree gauges for X and \(X'\). Links
along coordinate-order trees are identities and every remaining
link differs from one by \(O(r_x)\) by fixed plaquette fillings.
Thus transport between local frames can be replaced by identity
at cost \(O(r_x)\) in that box, and a neighbor of \(u_{x,\nu}\)
by \(u_{x,\nu}\) at cost \(O(A_x+r_xB_x)\). All local scalar
comparisons are independent of both gauges. For any fixed
\(\epsilon>0\), bounded overlap and Young give
\[
 C{\cal E}\le\epsilon{\cal L}_{\cal Y}(u)+
                              C_\epsilon\sum_xD_x^2|u_x|^2.                 \tag{6}
\]

The scalar majorant for S has row sum two and column sum \(\tau\).
Indeed each transverse coordinate has equal total weight on each
parity, and for any longitudinal shift exactly one of the two
middle steps has specified parity. At every fine link the square
of the weighted sum in \(S^*u\) equals \(\tau\) times the weighted
sum of squares minus half the sum over pairs of the product weights
times squared differences. The latter differences can use coarse
transports between the two bases at total error \(O({\cal E})\)
by the box estimate just given. Every nearest-neighbor coarse pair
for a given component occurs with weights bounded below. For a
transverse neighbor take the two opposite unit shifts and for a
longitudinal neighbor use the two overlapping shifted double steps.
Since \(2\sigma\tau=1\), this proves
\[
 \sigma\|S^*u\|_2^2\le\|u\|_2^2-c_1{\cal L}_{\cal Y}(u)+O({\cal E}).         \tag{7}
\]

At a fine vertex v let \(\bar u_{v,\mu}\) denote the corresponding
component at \(2\lfloor v/2\rfloor\) transported to v along a fixed
short path. Put
\[
 {\cal B}=\tfrac1{16}\sum_{v,\mu<\nu}
       \langle \bar u_{v,\mu},{\cal F}_{\mu\nu}(v)\bar u_{v,\nu}\rangle.
\]
We have
\[
 \begin{split}
     \sigma\Phi_{\cal X}(J^*u)&={\cal B}+O({\cal E}),\\
                \Phi_{\cal Y}(u)&=4{\cal B}+O({\cal E}),\\
           2\sigma\langle u,R S^*u\rangle&=4{\cal B}+O({\cal E}).           \tag{8}
 \end{split}
\]
For the first use \(J^*u=\tau\bar u+O(A_x+r_x B_x)\) locally
and \(\sigma\tau^2=1/8\). For the second, expand the four coarse
links to first order. One can use the **same** shift and matching
connectors around the whole square at this order, since only
marginals matter. The connectors cancel, leaving a translated
two-by-two square. Each fine face has total weight \(1/2\) in
the sum over coarse squares, by the two positions in each active
direction and the probability of the remaining parity.

For the last line of (8) set \(a=S^*u\) in (5). To first order in
the pairing each connector contributes
\(\tau\sum_\nu z_\nu u_{x,\nu}\), and the middle term is parallel to
\(u_{x,\mu}\). Skew symmetry and \(2\sigma\tau=1\) leave
\[
             -\sum_{x,\mu,\nu}
               \langle u_{x,\mu},(E_\pi z_\nu C_\pi)u_{x,\nu}\rangle
                                             +O({\cal E}).
\]
For \(\nu\ne\mu\) hold the other shifts fixed and subtract the
path with \(\nu\)-shift minus one from the one with plus one,
with weight \(1/4\). The Y term cancels. To linear order the
result is the mixed curvature of the two-by-two strip going first
along \(\nu\), then \(\mu\), plus the difference of two connector
loops translated by \(2e_\mu\). Explicitly, join the two shifted
starts by two \(\nu\) steps L and use the translated \(L'\)
at the other end. For middle products \(B_\pm\) the strip is
\(L B_+\bar L'\bar B_-\). The two end loops are the positive
connector followed by \(\bar L\) and the inverse negative connector,
and the corresponding primed-location loop with opposite sign.
This is an additive identity of linearized paths in each field.
The connector loops cancel after summing in x, up to
\(O({\cal E})\) from moving u one neighbor. For each fine face
the strip count is \(1/4\) times the unused-axis parity weight
\(1/2\). Thus the minus sign and
\({\cal F}_{\nu\mu}=-{\cal F}_{\mu\nu}\), followed by adding the
two orders, give exactly \(4{\cal B}\). This proves (8).

The net coefficient of \({\cal B}\) is
\(4+(4/3)(1-4)=0\). Equations (5)–(8) give (4).

## 3. A local domain

For the iteration let \(s_k=2^k,\ 0\le k\le J\le m\), and
\(h=\lceil\log_2(m+1)\rceil\). Apply the rule from every required
origin, including all origins on the lower grids in the backward
stencils. Starting fields may use unit physical links or products
of at most two consecutive links in an embedded rectangular grid
with edge lengths one or two. The physical inputs are arbitrary
quaternions \(Y^{\rm raw}\) of length at least \(3/4\), projected
to unit length first. This projection on the domain costs an
absolute Lipschitz factor, as do the initial short products in
counting norm since base edges have disjoint interiors.

Write \(d_k(x)\) for the maximum of the three plaquette chords
at x for level k of a **single** configuration, and
\[
 B_{k,r}(x)=2^{-3r/2}
 \left(\sum_{\|v\|_\infty\le256\cdot 2^r} d_k(x+s_k v)^2\right)^{1/2}.
\]
Assume, for a fixed sufficiently small absolute \(\eta>0\), that
both inputs obey
\[
 B_{k,r}(x)\le \eta(m^{-1/2}+2^{-r}),
 \qquad k<i,\quad 0\le r\le\min(h,J-k),                                     \tag{9}
\]
at all required origins. Only the lower tests enter the estimate
for level i. These bounds give the small-chord hypotheses and keep
all the means above \(1/2\). The output defects at i for \(i>0\)
are at most \(C\eta\) by the one-step fillings.

For each chosen level-i grid use its nested derivative grids
down to level zero. Set
\(\widehat J_k=\sqrt2 J_k\) and similarly for S and R.
In the notation of §2 let \(D_k\) use the local maximum at
level k, multiplying arrays at \(k+1\). The finite-support
estimate
\[
 \|\widehat J_0^*\cdots\widehat J_{i-1}^* u\|_2\le C\|u\|_2                  \tag{10}
\]
holds on these grids. We include the summation because multiplying
per-level suprema in (4) would be insufficient.

Descend \(u_i=u,\ u_k=\widehat J_k^*u_{k+1}\) and set
\(t_k=\|D_k u_{k+1}\|_2,\ M_*=\max\|u_k\|_2\).
The scalar column sum of \(\widehat S\) is \(2^{-3/2}\).
For r consecutive averaging descents from level \(k+1+r\), each
output length is at most \(2^{-3r/2}\) times the largest source
length in a box of radius \(4s_{k+1+r}\). Bound that maximum squared
by the local sum of squares and reverse the order of summation.
The sum of \(D_k^2\) at positions contributing to a fixed source
is at most \(C 2^{3r}\) times the sum of the two squared readings
\(B_{k,r}^2\) there, by bounded multiplicity and the radius in (9).
Consequently
\[
 \|D_k\widehat S_{k+1}^*\cdots\widehat S_{k+r}^*\|
   \le\omega_r=C\eta(m^{-1/2}+2^{-r}),
          \qquad 0\le r\le\ell_k=\min(h,i-k-1).
\]
The norm is the counting-space operator norm. Expand through
\(\ell_k\) factors stopping at the first \(\widehat R^*\) from
below. By the stencil bound in §2,
\[
        t_k\le\omega_{\ell_k}M_*+C\sum_{r<\ell_k}\omega_r t_{k+1+r}.
\]
The forcing sequence has norm \(O(\eta M_*)\), since
\(m(m^{-1/2}+2^{-h})^2=O(1)\) and shorter depths occur only once.
The kernel sum is \(O(\eta)\) since \(h=O(\sqrt m)\).
Absorb in the sequence norm to get \(\sum_k t_k^2\le C\eta^2 M_*^2\).
Summing (4) from each intermediate level to i and using equivalence
of the energies at the two ends gives
\(M_*^2\le C\|u\|^2+C\eta^2 M_*^2\), proving (10).

## 4. The site mean cannot disappear at small relative distance

Start with \(g_0=1\) at every site, and use (1) at each step.
At level zero the lengths of the mixed defects are the link
distances, up to the bounded initial projections above. For a
finite set of edges of a single level-k grid in a box, duality
in (10) and (3) give
\[
             \sum_{\text{set}} |a_k|^2\le C 2^{-k} T^2,                       \tag{11}
\]
where T is the Euclidean distance on the raw inputs in the enlarged
box containing the backward stencils. This estimate for a whole
set uses one common descent for an arbitrary unit source on the
set. It does not multiply the right side by the set size.

Let \(l_k(x)=1-|g_k(x)|^2\ge0\). The variance identity for the
convex mean (1), comparing all entries to \(g_k(x)\), gives
\[
 l_{k+1}(x)\le E_z l_k(x+s_k z)
              + C\sum_{e\text{ local at }x}|a_k(e)|^2.                       \tag{12}
\]
The last sum uses only the connector edges. On the nested grids
the site averaging has column sum \(1/8\), by the three parities.
All lower sites reached from a single top site lie on the same
respective grids. Iterating (12), applying the bound on the largest
coefficient after each descent, and using (11) and bounded overlap
give at every chosen top vertex
\[
 l_i(x)\le C\sum_{k<i}8^{-(i-1-k)} 2^{-k} T^2
                                    \le C'2^{-i}T^2 .                        \tag{13}
\]
In particular the top g has length at least \(1/2\) for
\(T\le c\sqrt{s_i}\). We do not assume that convex averages of
unit quaternions remain nonzero without a distance hypothesis.

## 5. Lipschitz consequences and extensions

For a loop of at most N level-i steps with holonomies \(H,H'\),
telescoping (3) along the loop and using (11) gives
\[
                   |g_i(x)-H g_i(x)\bar H'|
                                    \le C N T/\sqrt{s_i}.
\]
Choose a common base x for any fixed number of such loops.
When \(T\le c\sqrt{s_i}\) divide by \(|g_i(x)|\) and compare all
holonomies in the single relative unit frame at x. When
\(T>c\sqrt{s_i}\) use their diameter. Every bounded, fixed-Lipschitz,
simultaneous conjugation-invariant reading thus has price
\(C_N/\sqrt{s_i}\) on the good set, including far pairs. For
a winding on a torus one uses (11) separately on individual edge
boxes and (13) at the common base. The site rule is periodic and
so telescoping still holds. The number N may be large but fixed.

For each defect \(d_k(x)\) the T in the estimate can be taken
on the raw input box of abstract radius \(16s_k\) about x. Indeed
the starts in a single backward step move at most three old steps,
and the site and link stencils in (11)–(13) have geometrically
decreasing lengths. Consequently \(B_{k,r}\) has price
\(C2^{-3r/2}/\sqrt{s_k}\) by bounded overlap of these input boxes
on the \(s_k\) grid. Its support has physical width \(O(2^r s_k)\).
For this argument the hypotheses on the pair can use the **whole**
good set. The difference estimate itself uses only the raw data in
the local support. A given local reading therefore descends to the
projection of the good set onto its enlarged support, with the same
bound. This observation permits extension without introducing any
outside variables.

Extend a scalar by the infimum Lipschitz formula on that projection
and clip to its bounded range. Site gauges preserve the good domain
and act by isometries, and each flat sign change multiplies a path
by its own sign, because the shifted paths are homotopic relative
to endpoints. The extension can be averaged over gauges and flat
signs with the desired character, using the compact group actions.
Translations preserving the domain and the prescription can also
be respected by using the same infimum formula on translated
supports. No compatibility with reflection positivity is needed
for these extensions. Reflection tests use unextended products.

## 6. Dimension and checks

In dimension four use four shift coordinates and
\(\sigma=4,\ \tau=1/8\), so \(2\sigma\tau=1\). The unused parity
count for a strip or coarse square is \(1/4\) instead of \(1/2\)
and the coefficient in \({\cal B}\) is \(1/32\). The same calculation
gives (4). Use \(2^{-2r}\) in the definition of B, column sum \(1/4\)
for the normalized averaging derivative and \(1/16\) for the site
average. Then \(2^{-k}\) in (11) becomes \(4^{-k}\), giving a
common-level price \(C_N/s_i\). This final observation concerns
the deterministic mapping, with no probability assertion in 4D.

Run **check_mixed_fibers.py** with NumPy. It checks (3) against
the direct site rule on independent noncommuting pairs. Magnetic
tests use a charged left field and flat right field. The fine
sublattices in the third direction carry opposite corrections
even for constant coarse data in that direction. Dropping the
difference gives an incorrect exact test. Its squared contribution
in the example is about \(0.09 B^2\) at flux B. In the reduced
two-dimensional test at size 128 the fitted energy coefficients
for the two polarizations are 1.33303 and 1.33221. A bare norm
increase occurs in one polarization. The checks test signs and
identities, while the estimates use (2)–(13).
