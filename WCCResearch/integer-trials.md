# The exact draft using only integer affine events on each generator

**Lean-checked reduction, 30 December 2026.** The proof applies to the actual maximal flow, the actual lateral boundaries and the [unchanged research specification](https://github.com/autonomy414941/truth-mines/blob/3dd0deae0/TruthMines/Results/WeakCosmicCensorship/Statement.lean). It uses no optical or curvature theorem. The all-data conclusion of weak censorship remains open.

## 1. Test

For a marked spatial set $U$ write
$$
       J(U)=J^+(\iota U),\qquad I(U)=I^+(\iota U)
$$
in the development being tested, with marking $\iota$. Every ray below has tangent $T+N$ at the outgoing rim or $T-N$ at the incoming rim, with the prescribed initial unit energy. Use the cut-dependent unit normal from the initial metric.

For a fixed reference $R$ and index $n\ge0$, put $A=n+1$. Perform the following test.

1. At each $x\in\partial R$ the outgoing ray exists at affine time $A$ and its point lies outside $I(R)$.
2. There is a smooth enclosing cut $B$ with $\overline R\subset B$. For each $x\in\partial B$ there is a **positive integer** $j$ for which the inward ray exists at time $j+A$ and
$$
                  \gamma_x(j)\in\overline{J(R)},\qquad
                  \gamma_x(j+A)\notin I(B^c).                        \tag{1}
$$

The later existence condition makes the earlier evaluation legitimate. The integer can vary along the rim and is generally **after** the true crossing. No real crossing time is an input to the test. One still quantifies over every generator.

In [IntegerTrials.lean](IntegerTrials.lean), **complete_iff_integer** identifies complete future null infinity in any given development with one reference passing these tests for every $n$. **claim_iff_integer** is the following exact equivalence on the marked weighted constraint space. The proposed weak censorship claim holds if and only if at residual data there is one reference $R$ such that for each $n$ some globally hyperbolic vacuum development of the marked data passes the test. The development may depend on $n$. [NativeWitness.lean](NativeWitness.lean) passes each original finite test to every maximal development. There is no change of the topology or approximation of endpoints in this assertion.

## 2. Geometric facts in the formal proof

[RayOrder.lean](RayOrder.lean) proves the causal orientation of the prescribed phases and order along their actual maximal affine intervals. If $x\in\overline U$, a causal future point of $\iota x$ always lies in $\overline{J(U)}$. In fact take any point strictly timelike after the future point. It is strictly after $\iota x$ by push-up, hence after some marked point of $U$ by openness. Approximate the future point in this way. This deals with the open domain on the outgoing side.

[RayDeparture.lean](RayDeparture.lean) proves that every positive point on the ray lies in the chronological future of the slice. The partition by a Cauchy surface leaves only possible membership in the surface itself. If the ray returned to the slice, all intermediate points would belong to it. But the first component of a local adapted chart has strictly positive initial derivative, using the timelike normal and vanishing derivative along the marking. This rules out the return by uniqueness of the right derivative.

[MarkedOrder.lean](MarkedOrder.lean) proves acausality of the entire marking in the native finite causal chain convention. A smooth nonzero causal piece between marked endpoints would lie in the slice. At an interior parameter the time derivative in normal coordinates is strictly positive, contradicting the zero local time on the piece. A comparison with several pieces has the same contradiction at its last piece.

[FrontEndpoints.lean](FrontEndpoints.lean) combines these facts. The identity $\operatorname{int}J(U)=I(U)$ implies that at positive valid time the ray from $\overline U$ is on the lateral front exactly when it lies outside $I(U)$. Such membership implies membership at **every** earlier positive time by push-up. Also $\overline{J(U)}$ is a future set for the causal order. At a starting point $x\notin\overline R$ the marking is outside $\overline{J(R)}$. Indeed the product of $\iota\overline R$ with that singleton is compact and avoids the closed causal relation by acausality. Product neighborhoods separate them. Thus the first membership in (1), by connectedness of the image of the segment, gives a genuine positive crossing $s\le j$ of the lateral front. The later test gives the incoming boundary throughout $(0,j+A]$ and hence throughout the required $(0,s+A)$.

For the converse use an original finite trial at index $n+2$. Given its crossing $s$, take $j=\lfloor s\rfloor+1$. The later time $j+n+1$ is strictly less than the available upper bound $s+n+3$. The earlier one is past the crossing, so lies in the required closed future. The outgoing point at $n+1$ lies strictly inside the available interval too. This proves the equivalences without needing any endpoint convention for the original strict intervals.

## 3. Evaluating existence by continuous finite steps

[RayExhaustion.lean](RayExhaustion.lean) handles any open time domain in $\mathbb R\times X$ with $X$ metrizable and time fibers intervals containing zero. Choose a compatible metric and the maximum product metric. From $t=0$ advance by half the distance of $(t,x)$ to the complement of the domain, or by one if the domain is the entire space. These continuous positive steps stay within the domain and exhaust each positive fiber. Otherwise on a compact interval from zero to a missed valid time their sizes would have a positive minimum.

[PhaseClock.lean](PhaseClock.lean) proves joint continuity of the marked phase map for each fixed development and applies this argument to the actual geodesic flow. The formal existence test at a positive affine time $t$ asks for an integer step $k$ whose time is at least $t$. This works for **any** continuous cofinal family of strictly increasing step times starting at zero. Accordingly **complete_iff_integer** is uniform in that choice. No continuity across *different* developments is asserted for this auxiliary construction. The paper clock from [affine variation](affine-variation.md) instead has joint continuity in the marked data on its normalized null bundle and an explicit integral of geometric observables. The Lean reduction does not depend on that paper assertion.
