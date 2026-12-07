# Stable periodic billiards throughout a cone about the 45-degree line

**Theorem.** Let \(\alpha,\beta\) be the acute angles of an obtuse triangle, in either labeling. If
\[
                 |\beta-\pi/4|\leq \alpha/64 ,
\]
then the triangle has a regular periodic billiard trajectory whose side itinerary persists under all sufficiently small perturbations of the triangle.

Daniel Duncan proved stable existence on the entire central line and in the cone of half-width \(\alpha/256\) for \(\alpha\leq0.005^\circ\) and \(\alpha\geq18^\circ\). He explicitly left the bridge between the two ranges open. The theorem fills the bridge, includes both bounding rays, and quadruples that certified half-width down to arbitrarily thin triangles. For instance it covers the open strip \(0<\alpha<1^\circ,\ \alpha/128<\beta-45^\circ<\alpha/64\), with largest angle approaching \(135^\circ\). The eight itinerary templates come from Duncan. [Duncan, §6, Theorems 5–6 and the paragraph following their proofs](https://github.com/Vexpatrix/barrier-112-5-billiards/blob/4ad05ad88c3f70802156f72e00f989ea9a70a145/barrier-112-5-billiards.tex)

## Reusable core & next barrier

For a long fan of reflections write its length using an even integer \(N\), and keep its bounded phase \(u=\pi/\alpha-N\) as a variable. Unfold each word symbolically before bounding any heights. For these words the constant and linear terms of every projected height gap are rational polynomials in the scaled angles. After dividing by \(\alpha>0\), a one-sided quadratic estimate gives a **closed half-space** sufficient for a strict gap. Covering a prism by intersections of such half-spaces handles changes of itinerary arbitrarily close to the thin end, including their common faces. Section 3 gives the test.

For a uniform improvement of the \(112.4^\circ\) largest-angle theorem one must also cover triangles whose second acute angle is far from \(45^\circ\), including the thin end near \(67.5^\circ\). Our result is a family theorem. Duncan covers the exact \(112.5^\circ\) line and parts of its neighborhood. The existence of a periodic trajectory in every obtuse triangle remains open. [Tokarsky and Marinov, §§16–17](https://gwtokarsky.github.io/docs/Obtuse%20Billiards.pdf) · [Duncan, Theorems 1–4](https://doi.org/10.5281/zenodo.24766129)

## 1. Itineraries and a strict strip

Use radians. Put \(a=\alpha,\ d=(\beta-\pi/4)/a,\ N=2\lfloor\pi/(2a)\rfloor,\ u=\pi/a-N\). The physical phase has \(0\leq u<2\). We check its closure. For \(a\leq5/8\), \(N\geq4\). For \(a\geq5/8\) the largest angle \(\gamma=3\pi/4-(1+d)a\) is at most \(100^\circ\), since \(315/512>7\pi/36\). Schwartz's 100 Degree Theorem gives a stable periodic trajectory in that range. [Schwartz, Theorem 1.2](https://www.math.brown.edu/reschwar/Papers/Deg100.pdf)

Label the sides opposite \(A,B,C\) by \(0,1,2\), respectively. A block \((s,p,c)\) crosses side 0, then \(L=pN+c\) sides alternating between 1 and 2, starting on \(s\). All eight templates have \(p\in\{0,1\}\) and \(L\ge1\) for even \(N\ge4\). The signed occurrence count of each side (alternating signs along the itinerary) is affine in \(N/2\): increasing \(N\) by 2 inserts one pair per long block and preserves all block parities. The verifier checks all three counts vanish at \(N=4,6\). The product of the reflections in the original side lines therefore has identity linear part, by the alternating-angle formula for a product of an even number of plane reflections. The unfolded terminal copy is a translate by \(H\). This balance is an identity for each fixed actual word at every nearby triangle, including when \(N\) changes across that neighborhood.

Orient each crossed segment with the triangle being left on its left. Denote its initial endpoint by \(P\), terminal endpoint by \(Q\), and let \(h(V)=\operatorname{Im}(\overline H V)\). The sufficient test is
\[
                       \min_Q h(Q)>\max_P h(P).                 \tag{1}
\]
It forces \(H\ne0\). Choose a line parallel to \(H\) at a height strictly between the two extrema. It meets each crossed side in its relative interior in the outward direction since \(h(Q-P)>0\). Within each unfolded triangle convexity orders the incoming intersection before the outgoing one. Continuing periodically gives the translate of the first intersection by \(H\) one period later, hence a regular periodic orbit. Strictness and balance give persistence of the same itinerary by continuity. This is the unfolded-strip argument in Duncan, §2.

## 2. Computing all necessary heights

Start the unfolded copy with \(A=0\), \(AB=2i\sin(a+\beta)\), \(AC=2i\sin(\beta)e^{ia}\) as complex vectors. Up to the common rotation by \(i\) the directed base \(AB\) makes angle \(\theta\), initially zero. With orientation \(\sigma\in\{1,-1\}\), the direction of \(AC\) is \(\theta+\sigma a\) in the same convention. Across side 0, \(B\) stays fixed, \(\theta\) changes by \(-2\sigma\beta\), and \(\sigma\) changes sign. Along the following fan the pivot \(A\) stays fixed. At side 1 a reflection adds \(2\sigma a\) to \(\theta\), at side 2 it leaves \(\theta\) fixed, and each reflection reverses \(\sigma\).

Let \(\sigma\) now denote the orientation immediately after crossing side 0. Set \(e=\sigma\) for \(s=1\) and \(e=-\sigma\) for \(s=2\). After the entire fan the change in \(\theta\) is \(e[L+(L\bmod2)(3-2s)]a\). Within each parity \(j=0,1\) of fan crossings the far vertices lie at one radius from \(A\), with angular step \(2ea\) and indices \(h=0,\ldots,\lfloor(L-1-j)/2\rfloor\). The rim endpoints of this parity all have the same label in (1).

The checker tests every short-fan crossing. In a long fan set \(q=\lfloor(c-1-j)/2\rfloor\), \(b=\max(0,q+1)\). Test the pivot, the first \(b+1\) rim indices, and the last index \(N/2+q\) for each parity. If the last index is at most \(b\), all actual crossings have been tested (extra tests only strengthen the criterion). Otherwise the remaining arc has sweep
\[
             2a(N/2+q-b)=\pi+(2q-2b-u)a<\pi.
\]
Condition (1) on the tested points makes the endpoint heights relative to the pivot both strictly positive for an upper rim, or both strictly negative for a lower rim. The two rays lie in the same open semicircle of the appropriate sign. Their arc of length less than \(\pi\) lies in that semicircle. There the signed height with its sign chosen positive is a positive multiple of a concave sine. Its minimum on the arc is attained at an endpoint. This proves (1) for every omitted ray.

Represent an angle by \((k,m,n,q)\) for \(k\pi/4+(m+nu+qd)a\), with \(k\) taken modulo eight. A point is a finite integral sum of complex exponentials: a vector \(2i\sin(r)e^{i\theta}\) contributes \(e^{i(\theta+r)}-e^{i(\theta-r)}\). Substitute \(Na=\pi-ua\) in long-fan terminal angles. The final pivot gives \(H\). Multiplying each point by \(\overline H\) and taking the imaginary part now computes its height as a signed sine sum. Consolidate equal frequencies, applying oddness and antiperiodicity. The exact resulting heights for the eight templates involve only \(k=0,2\). The checker tests that fact wherever it uses Taylor coefficients.

## 3. Reaching the thin end

Write \(A_*=2^{-13}\), and let \(G\) be any tested upper height minus any tested lower height for one word. In a closed phase rectangle \(U\times D\), expand at \(a=0\):
\[
 G=C+aL(u,d)+a^2 Q(u,d)+R,\qquad
 |R|\le a^3 K,\qquad
 K=\tfrac16\sum_\nu |v_\nu|\max_{U\times D}|m_\nu+n_\nu u+q_\nu d|^3 .
\]
Here \(v_\nu\) are the consolidated coefficients of the gap. Terms with \(k=0\) supply \(L\), and terms with \(k=2\) supply \(C\) and the negative half-square in \(Q\). Bound \(Q\) below by summing independent rational intervals for the six monomials \(1,u,d,u^2,ud,d^2\), obtaining \(Q_-\). Put
\[
 b=\bigl(\lfloor128(Q_- - A_* K)\rfloor-1\bigr)/128 .
\]
For \(C\geq0\), on \(0<a\leq A_*\) the closed half-space
\[
                 C/A_*+L(u,d)+ba\ \geq\ 0                       \tag{2}
\]
implies \(G\geq a^2/128>0\), since \(C/a\ge C/A_*\). A positive constant term can also settle a gap directly by the derivative bound \(|\sin'|\le1\).

Intersect the sufficient half-spaces for each word and take the union over words. The checker discards candidates with an unsupported gap and removes constraints valid on the whole current box. It certifies the prism \([0,2]\times[-1/64,1/64]\times(0,A_*]\) in 13 rectangular phase pieces by exact polyhedral clipping. For clarity, when a word requires \(h_1,\ldots,h_s\ge0\), recurse with other words on the closed pieces \(h_1,\ldots,h_{i-1}\ge0,\ h_i\le0\). Everything left meets all requirements of the selected word. Empty pieces and pieces contained in \(a=0\) are terminal. Overlap on the cut planes preserves the non-strict comparisons in (2).

The initial prism vertices and all cuts are rational. Keep vertices in homogeneous integer coordinates together with their tight supporting planes. A cut retains the vertices on its positive side and the intersections of its boundary with edges crossing the plane. The endpoints of an edge in three-space share two linearly independent tight normals, counting the affine hull equations on a lower-dimensional face. The checker considers all such crossing pairs. Thus minima and maxima of affine forms over each residual polytope can be checked at the retained vertices, including when a cut leaves only a face.

## 4. Finite scales and replay

Between \(A_*\) and \(5/8\), the certificate supplies a binary subdivision for each dyadic scale \([2^{-j},2^{1-j}]\), \(j=13,\ldots,1\), truncating the last upper endpoint to \(5/8\). The two other root intervals are always \([0,2]\) and \([-1/64,1/64]\). The letters x, y, z bisect one interval, and A–H select a word in lexicographic name order. A leaf marked S verifies \((1+d_{\min})a_{\min}\ge7\pi/36\) and applies Schwartz. A leaf marked X verifies that no applicable even integer satisfies \(a(N+u)=\pi\) anywhere in the box. X is used only for \(a\ge1/4\), where it suffices to enumerate \(N=4,6,\ldots,14\). The rational comparisons use \(333/106<\pi<355/113\), also checked with the alternating arctangent series and Machin's identity.

For a selected word, write \(a_0,u_0,d_0\) for box centers, \(r_a,r_u,r_d\) for half-widths, and \(a_h\) for the upper endpoint. The variable part of each phase is \(M a_0+B\cdot t\), where \(M=m+nu_0+qd_0\) and
\[
 B=(M r_a,\ n a_h r_u,\ q a_h r_d),\qquad t\in[-1,1]^3 .
\]
The same three coordinates \(t\) work **simultaneously for all frequencies**: they represent \(a-a_0,\ a(u-u_0),\ a(d-d_0)\) normalized by \(r_a,a_h r_u,a_h r_d\). Taylor expansion to degree two has remainder at most \(\|B\|_1^3/6\). The checker adds the jets before bounding the coefficients of each gap. A linear or mixed term costs the absolute value of its coefficient, while a square term costs only its negative part. A strictly positive lower bound certifies (1).

All trigonometric bounds use integers scaled by \(2^{100}\). After halving to \(|x|\le1\), Taylor polynomials through degree 21 or 22 enclose sine and cosine using the next factorial remainder and outward-rounded interval operations. Double-angle identities restore the target argument. If the two central trigonometric enclosures have width at most \(\eta\), replacing them by their lower endpoints incurs total polynomial error at most \(\eta(1+\|B\|_1+\|B\|_1^2/2)\). Ten last-place units per frequency cover rounding of the ten polynomial coefficients. The absolute sum of termwise errors encloses the error of each height. Floating-point arithmetic used to propose a choice of leaf is unnecessary for replay.

Run the following from this directory with Python 3.11 or later.

    python3 -E -B -O verify.py

The cusp test covers 13 rectangles. The finite certificate has 3,292 strictly positive word leaves, 5,920 empty-physical-box leaves, and 5,272 applications of the 100 Degree Theorem. The controls compare the compressed endpoints against literal reflections of triangle vertices in the field \(\mathbb Q(\zeta_{24})\). They also test a missing open slab, an unbalanced itinerary, reversed or zero height gaps, and invalid leaf bypasses. The subdivision files propose a cover and the verifier reconstructs every box and every projected inequality.

## Data and attribution

The eight lists in `words.json` are reproduced from Daniel Duncan's `beta45_asymptotic.json`, with the earlier certificate and metadata omitted. The data are copyright 2026 Daniel Duncan and licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The subdivision, half-space cover and replay code here were constructed separately. [Original word data](https://github.com/Vexpatrix/barrier-112-5-billiards/blob/4ad05ad88c3f70802156f72e00f989ea9a70a145/anc/certificates/beta45_asymptotic.json)
