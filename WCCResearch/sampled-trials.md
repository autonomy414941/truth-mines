# Finite tables on the actual rims with a common integer bound

**Lean-checked reduction, 30 December 2026.** This strengthens [integer trials](integer-trials.md). Only a fixed sequence of labels on each smooth rim is tested. For each index a single finite bound on the observation times suffices for **every** sample count. Existence of such witnesses at residual data is still open.

## 1. A table

For each allowed cut fix a dense sequence on its rim once and for all. Work in any marked globally hyperbolic vacuum development $D$, using the notation $I(U),J(U),\gamma$ of [integer trials](integer-trials.md). Use any continuous increasing exhaustion of the actual affine time domains as there, writing $t_k(x,v)$ for step $k$ at the label $(x,v)$. For each fixed development such a clock is constructed in Lean. These steps need not be at uniformly spaced affine times.

Fix the single reference $R$, a length index $n\ge0$, an enclosing cut $B$ with $\overline R\subset B$, and a natural number $k$. Set $A=n+1$. In the table of size $m$ perform the following two tests on the first $m$ samples of the respective rims.

* Outgoing from $R$, at each sampled $x$ put $v=N_R(x)$. Require $A\le t_k(x,v)$ and $\gamma(A)\notin I(R)$.
* Incoming from $B$, at each sampled $x$ put $v=-N_B(x)$. Require **some** $1\le j\le k$ with
$$
            j+A\le t_k(x,v),\qquad
            \gamma(j)\in\overline{J(R)},\qquad
            \gamma(j+A)\notin I(B^c).
$$
The integer $j$ can vary with the sample. Each table has finitely many observations. Individual observations refer to the full causal geometry of the development. This is not a decision algorithm or a discretization of the Einstein equations.

[SampledTrials.lean](SampledTrials.lean) proves **claim_iff_sampled**. The exact generic claim of the [pinned research specification](https://github.com/autonomy414941/truth-mines/blob/3dd0deae0/TruthMines/Results/WeakCosmicCensorship/Statement.lean) is equivalent to the following assertion on the critical marked constraint space.
$$
  \text{At residual data }
  \quad\exists R\ \forall n\in\mathbb N\ \exists D,B,k\
       \forall m\in\mathbb N,\quad
       \overline R\subset B\ \land\ \text{the table of size }m\text{ passes}.
$$
The development can depend on $n$. Here the clock for each $D$ is the one constructed from the domain. The theorem **complete_iff_sampled** in an individual development allows every continuous cofinal clock. No joint dependence on the choice of development is used. The cut in the incoming test can change with $n$ but is fixed as $m$ varies.

## 2. The crossing time theorem

In an arbitrary fixed development, take any marked set $S$ with compact closure. Use any continuously parametrized family of initial labels $(x,v)$, $x\notin\overline S$ and $h_x(v,v)=1$. There is a relatively open set of labels for which the ray meets the lateral front for $S$ at a positive time. On this set the meeting time is unique and continuous. The point can be a cut point. Smoothness of the front at the intersection is unnecessary.

Here is the key strict comparison. If $\gamma(s)\in\overline{J(S)}$ at $s>0$ then $\gamma(t)\in I(S)$ at every valid $t>s$. By compactness of $\iota\overline S$ and closed causal order there is some $p\in\iota\overline S$ with $p\le\gamma(s)$. Indeed if no such point existed, the product of the compact set with the singleton would have a product neighborhood disjoint from the causal relation. Positive departure from the slice gives $p\ne\gamma(s)$. Join $p$ to $\gamma(s)$ by a maximizing causal affine geodesic. If $p$ were not strictly chronological to $\gamma(t)$, the time separation to $\gamma(t)$ would be zero. Thus the junction with the ray segment up to $t$ would be maximizing. The native maximizing-junction theorem forces positively proportional tangents at the join. Align the affine parameters there and scale the first segment to agree in velocity. Uniqueness on their common backwards interval makes the two starting points causally related. They are both on an acausal marking, hence coincide, contrary to $x\notin\overline S$. Openness of the chronological past now allows replacing $p$ by a point of $\iota S$.

This argument is formalized in [TerminalTangent.lean](TerminalTangent.lean) and [StrictEntry.lean](StrictEntry.lean). In [ContactTimes.lean](ContactTimes.lean) any contact is bracketed by arbitrarily close earlier and later valid times at which the ray is outside $\overline{J(S)}$ and inside $I(S)$ respectively. Both comparisons persist in the label. Continuity of the ray gives a contact for every nearby label, and the strict comparison bounds **any** such contact between the two times. These observations prove openness, uniqueness and continuity.

## 3. Compactness and closed observations

In [RimLabels.lean](RimLabels.lean) the supplied normal is continuous on the compact rim. There it equals the normalized metric dual of the defining differential. Off the rim the normal in the specification may be entirely discontinuous. In [LabelEvents.lean](LabelEvents.lean) the map
$$
                   (x,v)\longmapsto \gamma_{x,v}(\min(t,t_k(x,v)))
$$
is continuous for each $t\ge0$. This avoids evaluating the flow beyond its domain. With the closed budget inequality the value is exactly the requested one. The conjunction with a closed future test or with avoidance of an open chronological future is closed. At a fixed $k$ the union over the first $k$ positive integers is still closed. Thus if all tables pass for these witnesses, both whole rims pass the integer tests. The actual trials follow by [integer trials, §2](integer-trials.md).

Conversely, start with an original trial at index $n+2$. The outgoing rays are available through $A$. On the incoming rim the crossing time $s(x)$ is continuous by §2. The time $s(x)+1+A$ is continuous and strictly inside the available interval. For any continuous requested time $f$ on a compact family, valid everywhere, the open sets
$$
                       \{f<k,\ f<t_k\}
$$
increase and cover, so a single $k$ suffices. Apply this first to $A$, then to $s+1+A$ and take the larger index. For the incoming label take $j=\lfloor s\rfloor+1$. Then $s<j\le s+1$ and $j+A\le s+1+A<\min(k,t_k)$. The respective front properties give all the observations. This is [RimBudgets.lean](RimBudgets.lean).

The order of the quantifiers has content. Even for an open time domain with interval fibers and smooth local trajectories one cannot infer common existence from success on each finite sample separately. For instance on $[0,1]$ choose a dense sequence omitting $x_*$ and the open relative domain $t<1+|x-x_*|$. Every finite sample admits a finite budget for time one by cofinality. At $x_*$ time one is missing, so continuity rules out a single valid budget. This tests the topological inference, without proposing that these fibers arise from a vacuum solution.
