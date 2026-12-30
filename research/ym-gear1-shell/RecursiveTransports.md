# The signed replica estimate XXIX. Recursive spatial transports exclude periodic entry up to bare coupling to the power one minus little o of one

This strengthens the nonentry direction of XXVII by iterating a different path average. We use XXVIII, denoted T below. The transfer estimates are used **under the hypothesis of a small thermal defect**. This distinguishes the proof from the unconditional vacuum energy upper bound in XXVII.

## 1. Result

On the original isotropic Wilson lattice in \(d=4,5\), gauge group SU(2), bare coupling b in the exponent multiplying the real part of the fundamental quaternion, set
\[
 L=\log b,\qquad B(b)=b\exp[-10^6(\log L)^2].
\]
The constant in this illustration is intentionally very large. As \(b\to\infty\), uniformly on **all even** \(4\le N\le B(b)\), the ordinary periodic replica defect satisfies
\[
 \boxed{\quad D_N(b)=\log Z_b(N/2,N,\ldots,N)-\tfrac12\log Z_b(N,\ldots,N)
              \ \ge\ \frac{d-1}{2}\log2-o(1).\quad}                            \tag{1}
\]
This includes every range \(N\le b^{1-\delta}\) for fixed \(\delta>0\). For 4D U(1) the lower bound is
\[
                  D_N(b)\ge \tfrac3{10}\log[b/(N L^{120})]-O(1).               \tag{2}
\]
These are shared obstructions to an early entry. In particular, if \(D_N\le .01981\) at weak coupling then \(N>B(b)\) eventually. We make no inference in the opposite direction and obtain no lower bound on the infinite-volume mass gap. The physical side in the proposed two-loop descent is exponentially larger.

## 2. What will be constructed

Assume \(D_N\le L\), since otherwise the claims already hold. All probabilities in the construction are on the symmetric thermal torus of side N. Use T (1), (5)–(8). We write down deterministic observables that depend on a **single** hyperplane, despite using estimates in different directions to control them.

Choose any distinct oriented axes \(x,y,z,t\). In the plane perpendicular to t, with x axial, construct a unit transport \(U_n\) from a site to its x translate by n, for \(1\le n\le N/2\). It uses only the x,y,z links of that plane inside the axial interval. It is equivariant under gauge transformations. It conjugates under reflection interchanging the two ends. It has the same center parity, or U(1) seam phase, as the axial straight transport \(P_n\). Let \(D U_n\) denote a specified linear map on the ambient real link increments, tangent to the group at \(U_n\). On a fallback set it is set to zero, and no differentiability across that set will be needed.

For adjacent t planes call their link arrays X,Y **after** bringing the second back by the intervening t links. Write \(\Delta U_n=U_n(Y)-U_n(X)\), and define \(R_{n,X}=\Delta U_n-D U_n(X)(Y-X)\), with \(R_{n,Y}\) using the map at Y. Put
\[
 H_j=L^{500(j+1)}.
\]
For recursion depth j we will show, except on sets of probability smaller than every inverse power of b,
\[
 \begin{split}
 |U_n-P_n|&\le H_j\sqrt{n/b},\\
 |\Delta U_n|&\le L^{60}/\sqrt b,\\
 \max(|R_{n,X}|,|R_{n,Y}|)&\le H_j\sqrt n/b .                                 \tag{3}
 \end{split}
\]
The construction and all estimates apply at all translates and coordinate permutations. Depth zero is \(n<256\), where \(U_n=P_n\) and we use the ordinary product derivative projected onto the **tangent space of the output**. This last projection is important for T (7).

In any step with depth \(j\le4\log L\) we have, for all large b,
\[
 H_j\le \exp(3000(\log L)^2),\qquad
                L^{200} H_j^2\sqrt{N/b}=o(1).                                \tag{4}
\]
Thus losses polynomial in L at each depth are affordable. Constants denoted by C below are absolute, independent also of the depth.

## 3. Geometry of one level

For \(n\ge256\) let r be the largest odd integer at most \(\sqrt n\), m the largest integer of the parity of n with \(mr\le n-2\lceil\sqrt n\rceil\), and \(w=(n-mr)/2\). Then
\[
 n=2w+mr,\quad \sqrt n\le w\le3\sqrt n,\quad
 1\le m\le2\sqrt n,\quad w+r\le n.
\]
One child has length r. The depth is \(1+\text{depth}(r)\). It is at most \(4\log L\) for large b, since the logarithm of the child length is at most half the logarithm of n.

Put \(d_0=2^{\lfloor\log_2 w\rfloor}\), \(h=d_0/2\). Average over three integers \(Y_*,Z_*,A_*\) uniform and independent from 0 to \(h-1\). The first w axial units constitute a lead reaching the transverse displacement \((Y_*,Z_*)\).

* Go one step in x. For dyadic \(s=1,2,\ldots,d_0/2\) proceed from axial coordinate s to \(s+\lfloor A_*s/h\rfloor\). Increase the y coordinate from \(\lfloor Y_*s/d_0\rfloor\) to \(\lfloor2Y_*s/d_0\rfloor\), and then the z coordinate in the same way with \(Z_*\). Continue in x to \(2s\). After the last stage continue to w.
* At this offset use the product of m identical translated \(U_r\)'s, with their own internal averages already taken and normalized. Return to the axis by the reflected reverse of the lead.

Write \(\Phi_n\) for the average of these unit products. All paths of the construction stay within transverse offsets in \([0,n/2]\) relative to the start by \(w+r\le n\) and induction. They have the same displacement in the covering lattice. This proves the claimed seam transformations even when the origin is near a seam. The two leads use the same labels, so reflection conjugates the output. If \(|\Phi_n|\ge1/2\) take \(U_n=\Phi_n/|\Phi_n|\) and use the derivative of normalization on the product and average variations just specified, with the ordinary product derivative on the leads. Otherwise use \(U_n=P_n,\ D U_n=0\). These rules are measurable and covariant on the entire space. Reflection conjugates the variation, including on the fallback set.

### A deterministic derivative bound

Use numbers \(p_e\) independent of the links to majorize the operator norms of the variations from individual edges. For depth j we can take
\[
   \left(\sum_e p_e^2\right)^{1/2}\le K_j,\qquad
   \max_a\sum_{e:\,x(e)=a}p_e\le K_j,\qquad K_j=16^{j+1}.                     \tag{5}
\]
Here \(x(e)\) is the axial coordinate of the start of the positively parametrized link in the slab. This is immediate in depth zero. No transverse edge on either axial boundary is used.

For one lead take the edge use probabilities. At a stage s every marginal point probability of an entering transverse coordinate is at most \(2/s\). The two coordinates are independent and independent of the turn in x. For an axial edge condition on \(A_*\), and for a transverse edge use the turn probability \(1/s\) and the other transverse coordinate. Hence the largest load is \(4/s^2\) and the sum is at most \(3s\), with at most 3 in a fixed axial layer. The padding after \(d_0\) costs at most \(d_0/h^2\) in squared load, since the final offset is uniform. Including the initial edge, the squared load is at most 32.

In the middle, average the translated child loads. Each axial layer has sum at most \(K_{j-1}\) and maximum at most \(K_{j-1}/h^2\) by the uniform offset, so its squared load is at most \(16K_{j-1}^2/n\). Layers from distinct axial pieces have disjoint links. The norm of the derivative of normalization for \(|\Phi_n|\ge1/2\) is at most two. Thus \(4(64+16K_{j-1}^2)\le K_j^2\) and the layer sum also fits, proving (5). In particular in the ambient Euclidean norm a real component of the variation has operator norm at most \(L^{20}\).

## 4. Probability bookkeeping and short paths

For T (5) always set \(u=L\), use deterministic clipping bounds, and impose the conclusion **only when the relevant local bounds hold**. By T (3) the exceptional probabilities are \(O((b+1)e^{2L-L^2/8})\). For T (1) we will use thresholds at least \(L\) times the corresponding deterministic derivative norm bound divided by \(\sqrt b\), up to an absolute positive factor. Then the added Gaussian probabilities are also \(O(e^{-cL^2})\).

All events required at a single level form families of polynomial cardinality in b with a fixed exponent. In detail the labels are positions in a lattice of at most \(b^5\) sites, the finitely many axis choices, lengths and endpoints of a fixed number of arcs in \([0,N]\), at most three lead integers, and indices of at most two turns in a lead. The child is a single deterministic function at each origin and size, so no tuple of labels from all its descendants is needed. Subarcs in T (6)–(7) require at most \(N^2\) choices per product. We can take all such tests simultaneously and union bound. T (1) uses the failure probability of an earlier bound, which costs at most an additional factor polynomial in b at each stage. Thus the total failure probability is bounded by
\[
                   b^{C(1+j)}e^{-c L^2}\le e^{-c' L^2}
\]
for sufficiently large b, including a fixed number of uses per level. This also explains why estimates on high-probability sets may be used without ever putting the measure restricted to such a set into the transfer argument.

By T (1) with a constant linear variation, simultaneously for all adjacent tangent link pairs,
\[
                     |Y_e-X_e|\le L^2/\sqrt b .
\]
Projection onto the tangent at either end changes the linear increment by exactly \(|Y_e-X_e|^2/2\) in norm. Apply T (6)–(7) with a one-link axial slab to straight intervals of length \(v\le N/2\). The opposite path is joined by the normal connectors, so the individual U,V and projected variations obey the reflection law. We obtain
\[
 |\Delta P_v|\le C L^3\sqrt{v/b},\qquad
 |\Delta P_v-dP_v(X)\xi|\le C L^7 v/b                                       \tag{6}
\]
and the other endpoint version. The derivative in the second formula can be the ordinary ambient product derivative, since the projected input increments differ by \(O(L^4/b)\) per link. Projecting the output too only adds at most the square of the actual product change divided by two, in addition to the prior error. This proves depth zero in (3).

By T (8) the difference of the two routes across any coordinate rectangle of sides \(a,c\le N/2\), measured by the chord of the holonomy from one, is at most
\[
                    C L^4\sqrt{ac/b}.                                         \tag{7}
\]
An individual lead has \(O(L)\) straight runs of total length at most \(2w\). By (6) and the product rule its change is at most \(C L^5\sqrt{w/b}\) and the linearization error at either end is at most \(C L^{12}w/b\). To see the latter, telescope with future factors at one endpoint and past factors at the other. The error is bounded by the sum of the individual errors plus the sum of the pairwise products of change bounds, since both endpoint products are unitary. Also the lead differs from the route going straight in x to w and then stepping first in y and then in z by at most \(C L^6 w/\sqrt b\). Indeed sort its runs by adjacent interchanges using (7), at most \(O(L^2)\) rectangles. Each such estimate holds on the necessary hyperplanes, including after reflecting the lead.

## 5. Alignment at the next length

Assume (3) for the child length r, and abbreviate \(H=H_{j-1}\). The middle product M of the m children differs from its straight segment by at most
\[
                     C L H\sqrt{mr/b},                                        \tag{8}
\]
by T (6) with \(\rho=H\sqrt{r/b}\), \(U=U_r,V=P_r\). Also on any single normal step,
\[
                  |\Delta M|\le C L^{61}\sqrt{m/b},                            \tag{9}
\]
by T (6) with \(\rho=L^{60}/\sqrt b\) on the children. Relative to the axial direction these are repeated copies of one slab. Equation (4) verifies the smallness condition of T (6) in both uses.

It remains to compare the offset straight segment with the unshifted one, with connectors of lengths at most w. A direct use of the rectangle cost (7) here would lose a power of the child length. Instead consider one transverse shift, say along y. On each y plane approximate its central straight segment by a product M of **other** children of the same length r, constructed in directions x,z,t, taking y as normal. Such an estimate is available by the induction hypothesis on all permutations. Use (8) at the two ends and (9) throughout. T (8) on this sequence of planes gives the cost at most
\[
       2 C L H\sqrt{mr/b}+ C L^{62}\sqrt{wm/b}
             \ \le\ C(LH+L^{62})\sqrt{n/b}.                                  \tag{10}
\]
Here \(wm\le6n\). Use the corresponding change of orientation for a shift in z. The product used for comparison can involve t, but no t link has entered the definition of the original trial. All axial products have length at most \(n\le N/2\), and the shift arcs have length at most w. In particular the trace bound of T (5) is available on every one of these arcs.

Replace the leads by their sorted routes, the actual central product by its shifted straight segment via (8), and move that segment back by (10) twice. This compares every product in the average to \(P_n\), at total cost at most \(C(LH+L^{62})\sqrt{n/b}\). Hence \(\Phi_n\) is within this distance of \(P_n\), which in particular puts its length above \(3/4\) by (4). Normalization costs a factor at most two in distance to the unit target. This proves the first estimate of (3).

## 6. Why the linearization can be iterated

For a single t step consider the middle product of the actual trial. On each child take its specified variation on the increment between the two time slices. This is a tangent vector and conjugates when the slab is reversed. The configuration Y on the next plane brought back using time links uses only links of the child slab, including boundary links. Thus T (7) with \(\rho=L^{60}/\sqrt b,\ E_0=H\sqrt r/b\) proves the error estimate
\[
   |\Delta M-D M(X)\xi|
       \le L\sqrt m\,H\sqrt r/b+C L^{123}m/b
       \le C(LH+L^{123})\sqrt n/b .                                          \tag{11}
\]
Here \(D M\) means the product rule applied to the specified child variations. Reverse the temporal step for the other endpoint. The square root on m in the first term is essential. A linear accumulation would spoil (4).

Include both leads using §4 and (9). Since \(w,m\le3\sqrt n\), their changes and that of the middle are each at most \(C L^{61}n^{1/4}/\sqrt b\). Products of two such bounds cost at most \(C L^{122}\sqrt n/b\). Averaging, we have
\[
      |\Delta\Phi_n|\le C L^{61}n^{1/4}/\sqrt b,\qquad
      |R_{\Phi_n,X}|+|R_{\Phi_n,Y}|\le C(LH+L^{123})\sqrt n/b.
\]
By §5 both endpoints have norm at least \(3/4\), and their difference tends to zero. The normalizing map has bounded first and second derivatives on the intervening segment. Its remainder therefore adds only \(C L^{122}\sqrt n/b\). This proves the third estimate of (3).

Finally apply T (1) to the components of \(U_n\), using the vector fields given by the rows of \(D U_n\). By (5) each has norm at most \(L^{20}\) even on the fallback set. Take the threshold t of that inequality to be \(L^{50}/\sqrt b\). By (4) the remainders just obtained are below half this threshold on the good event. This proves the second estimate of (3) with room for all real components. This order of the proof does not assume the desired one-step estimate at length n.

## 7. Closing the circle

In each spatial direction take two copies of \(U_{N/2}\), concatenated on the spatial slice at a common basepoint. The resulting \(Q_i\) has the electric transformation required in T §4. On the good event, the change of the product and its distance to the thin winding loop are bounded by the sums of the two constituent bounds. On the exceptional set both costs are at most two. Thus the two quantities of T (9) satisfy
\[
     \eta\le C e^{6000(\log L)^2}N/b+o(1),\qquad
     \epsilon\le C L^{120}N/b .
\]
The exceptional contribution \(O(N e^{-c'L^2})\) is absorbed in the second bound. Apply T (10) for SU(2) and T (12) for U(1). This proves (1)–(2).

The construction estimates the thermal defect rather than a sign of the twisted coupling step. It rules out short polynomial seeds even for the genuine non-Abelian target. A proof of a successful periodic entry at the physical scale is still needed.

## 8. Geometry checks

The Python check below uses integer and rational arithmetic. It tests every split for \(256\le n\le200000\), very large integers near squares, and the lead loads with padding. For example w=31 has 512 leads, squared load \(1973/512\), and w=63 has 4096 leads, squared load \(15873/4096\). The checker does not stand in for the asymptotic probability estimates.
