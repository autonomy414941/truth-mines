# A countable table of affine tests for each leading class

**Research result, 29 December 2026.** The global censorship claim remains open. We give a countable obstruction in each leading class with one preselected datum per basic patch. The tests use the full causal frontiers in the [marked vacuum draft](https://github.com/autonomy414941/truth-mines/blob/3dd0deae0e0b35eb6d4beb056ba453212b2854a8/TruthMines/Results/WeakCosmicCensorship/Statement.lean). We separate the Lean results from the analytic input needed to use the equivalence geometrically. Modules named below are in the [research folder](https://github.com/autonomy414941/truth-mines/tree/wcc-constraint-exterior-59e1/WCCResearch). They are scratch results on the unmodified draft.

## 1. The test

Write $X$ for an open dense part of the original weighted smooth space of marked vacuum data. For the intended application use the timelike data. At each derivative order $l$, take the pair
$$
  \left(\rho^{1+l}\partial^l(g-e),\ \rho^{2+l}\partial^l k\right)
      \quad\bmod C_0,\qquad \rho=(1+|x|^2)^{1/2}.
$$
Here $C_0$ denotes the continuous fields vanishing at infinity in the appropriate finite-dimensional target. Use the subspace topology on the image $T$ in the countable product of normed quotients. The fibers $X_t$ are Polish. The domain $X$ and the space $T$ need not be separable.

Assume the following exterior lifting property. For $a\in X$ and any relative open neighborhood $V$ of $a$, all sufficiently close leading classes have this property. **Every** datum of that class has a compact modification belonging to $V$. A compact modification agrees identically outside some compact set, allowing the set to depend on the datum and neighborhood. This is the hypothesis called ExactLift. It gives an open map $p:X\to T$ and makes the compact changes of any one chosen end dense in its own fiber.

In each fiber independently, choose any one such end, a countable basis $(d_k)$ and one marked datum $m_k\in d_k$ per nonempty basic set. The marks may all be compact changes of that end. Empty basic sets play no role. These choices are made **before** specifying the following tests.

Use a complete separable metric parameter space $Y$ with countable basis $(b_i)$. A menu assigns to $a\in X$, $y\in Y$ a choice of one reference for each development of $a$. It receives no length as input. For a menu $R$, define $U_n$ as the interior in $X\times Y$ of the following predicate at $(a,y)$.

* A maximal globally hyperbolic development exists.
* In every such development the selected reference generates on its outward front for all affine parameters in $(0,n+1)$. Some smooth enclosing domain satisfies the actual incoming crossing and post-crossing predicate at length $n+1$.

The outward normalization is $T+N$ and the inward normalization $T-N$ at the respective rims. The enclosing domain can depend on $n$. Set $U_{nt}=U_n\cap(X_t\times Y)$. The table in class $t$ consists of just the following bits, indexed by three natural numbers.
$$
 C(n,w,j)=
 \left[m_w\in\operatorname{int}_{X_t}
  \{x:\ \{x\}\times\overline{b_j}\subset U_{nt}\}\right].              \tag{1}
$$
A positive bit requires a neighborhood of **one** fixed datum, uniform over the indicated closed reference patch. There is no lower bound on the size of that neighborhood. In particular it need not contain $d_w$. One can certify a positive bit by a common enclosing domain with strict margins. Completeness of any one marked datum is never required.

### The obstruction

A position $(k,i)$ keeps the current data patch $d_k$ and allowed references $b_i$. A challenge consists of a nonempty basic $d_v\subset d_k$ and any natural number $n$. A reply $(w,j)$ is permitted if
$$
 \varnothing\ne d_w\subset d_v,\qquad
 \varnothing\ne b_j\subset b_i,\qquad
 \operatorname{diam} b_j\le 1/(n+1),\qquad C(n,w,j).
$$
Declare a position **lost** by the inductive rule that there is a challenge such that every permitted reply is already lost. This is the least set closed under the rule. A challenge without a reply is a base case. A proof of loss is a well-founded tree, with all possible replies as children. Infinite branching is allowed.

The table is **blocked** if some nonempty basic data patch has every starting position on every nonempty basic subpatch lost, for every initial reference index.

**Sufficient condition.** Under the preceding lifting and topology hypotheses, if the table is unblocked in residual $t\in T$, the original claim follows. Any menu suffices. One may use a smaller table consisting of any certified positive entries. This last assertion follows also by induction on the larger table's loss proofs, which restrict to loss proofs for a smaller table.

**Converse.** For a menu with the following two properties the sufficient condition using (1) is equivalent to the original claim.

1. Whenever a datum admits complete reference choices, some parameter gives complete choices.
2. At each complete menu choice every finite predicate used to define $U_n$ holds on a joint data and parameter neighborhood. These neighborhoods may shrink with $n$.

The chosen end and the marked basic points do not depend on the menu. Even the ordering of the lengths in a successful sequence does not have to be predicted. The statements use residual classes, allowing the exceptional set of classes to depend on the menu.

**Uniform failure patch.** If the original claim fails, fix any menu. There is a nonempty relatively open $V\subset X$ such that for residual $t$ every basic data patch meeting $V\cap X_t$ is lost with every initial reference index. This holds simultaneously for every countable data basis, every choice of marks in its nonempty sets, and every reference basis. Only openness of $p$ is needed here. The image $p(V)$ is a nonempty open set, so the obstruction is nonvacuous on residual classes there. The conclusion concerns failure of the test. If the menu is incomplete it need not detect every genuinely successful datum.

## 2. Why the obstruction is exact

This section records the formal arguments in ordinary notation. The results apply to arbitrary open tests on $M\times Y$ for any metrizable Baire space $M$.

Write $F(n,j)$ for the interior occurring in (1). For open sets $O_i\subset M$ put
$$
 Q(n,i)=\bigcup_{j:\ b_j\ne\varnothing,\ b_j\subset b_i,\
                 \operatorname{diam} b_j\le 1/(n+1)}
                 \left(F(n,j)\cap O_j\right).
$$
The following three conditions are equivalent on a fiber, with $S=\{x:\exists y,\ \forall n,\ (x,y)\in U_{nt}\}$.

1. $S$ is residual in $M=X_t$.
2. There are open $O_i$ with dense union such that for every $n,i$ one has $O_i\subset\overline{Q(n,i)}$.
3. The table is unblocked.

**From 2 to 1.** Off a countable union of nowhere dense sets, a point of $O_i$ belongs to $Q(n,i)$ for every $n,i$ for which the antecedent holds. Start in any $O_i$ containing that point and successively use $n=0,1,\ldots$. This gives nested nonempty parameter patches of diameters tending to zero. Choosing points in them gives a Cauchy sequence. Its limit belongs to every closure, so that the same menu parameter passes all tests. This proof also gives residual success locally on the union of the $O_i$ even if that union is not dense.

**From 3 to 2.** Take $O_i$ to be the union of basic data patches $d_k$ on which $(k,i)$ has no proof of loss. Its union over $i$ is dense by the initial condition in 3. Given a nonempty open subset of such a patch, challenge on a basic subpatch at any $n$. There is a permitted reply without a proof of loss. Its marked point belongs to the challenged open set and to $F(n,j)\cap O_j$. This proves the closure condition. In this argument the marked point can be far from the rest of the reply patch compared to the radius on which the test was certified.

**From 2 to 3.** No lost position can have $d_k\subset O_i$. Induct on its loss proof. The adverse challenge $d_v,n$ meets $Q(n,i)$ by the closure condition. For some permitted reference refinement $j$, take a nonempty basic data patch $d_w\subset d_v\cap F(n,j)\cap O_j$. Its mark satisfies the test, and the smaller loss proof would contradict the induction hypothesis. Therefore density of the union prevents blockage. This argument also works for the stronger table requiring certification for *all* data in $d_w$ and parameters in $\overline b_j$.

**From 1 to 2.** Put $A=\bigcap_n U_{nt}$ and let $S_i$ be the projection of $A\cap(M\times b_i)$. For any $Z\subset M$, set
$$
 H(Z)=\{x:\ Z\cap V\ \text{is nonmeagre for every open } V\ni x\}.
$$
It is closed, and $Z\setminus H(Z)$ is meagre. One proof of the latter fact in arbitrary metric spaces is given below. Moreover if a Baire measurable set $L$ contains $Z$ modulo a meagre set, it contains $H(Z)$ modulo a meagre set. Indeed replace $L$ by its open representative, then take the closure.

Use $O_i=\operatorname{int}H(S_i)$. Their union is dense by 1 and the meagre exceptions. For fixed $n,i$, any actual witness in $b_i$ can be enclosed in a smaller basic set as in the definition of $Q$, with its closure inside the parameter part of an open product neighborhood in $U_{nt}$. Thus modulo a meagre set, $S_i$ is contained in the union of $F(n,j)\cap H(S_j)$ over those $j$. This union is Baire measurable. It therefore contains $H(S_i)$ modulo a meagre set. Replacing the closed sets by their interiors costs only meagre sets, which proves 2 by the Baire property of the space.

The same proof gives the Baire property of $S$ without assuming 1. In fact, modulo a meagre set it agrees with the union of the $H(S_i)$ by the nested-parameter argument. This works on the total data space too, without second countability of that space. The Lean proof of the projection lemma does not even require the metrizable first factor to be Baire.

## 3. Passing between classes

Here are the details needed when the full space is nonseparable. In each metric space well-order the centers and, at each rational radius $q$, use the open pieces obtained by deleting from each ball the closure of the union of all earlier balls at radius $q$. They are disjoint at the same radius and together form a basis. Indeed take the first center in the ball of half the desired radius about the point. Choose $q$ strictly between its distance to the point and that half radius. The point has a neighborhood missing all earlier balls of radius $q$.

The local meagreness statement above follows by grouping the exceptional sets on these disjoint pieces. On one level, the nowhere dense terms in each piece can be combined at each countable index. Every nonempty open set either misses the whole level or intersects a single piece in a nonempty open set, which can then be shrunk to avoid that piece's term. Combining over the countably many levels proves the assertion.

For an open continuous $p:X\to T$ with separable fibers, a dense open $D\subset X$ restricts to a dense open on residual fibers. To see this, work at fixed levels in $X$ and $T$. For each nonempty base piece $V$ at the selected level in $T$, list the pieces $L$ at the selected level in $X$ with $V\subset p(L)$. These are countable since they all meet one separable fiber in pairwise disjoint nonempty opens. For each such $L$, the image $p(L\cap D)$ is open and dense in $V$ after restriction. At each list index impose this test simultaneously on all disjoint $V$, ignoring missing indices. As above this takes only a meagre exception. Vary levels and indices countably. For a remaining $t$ and any total-space basic piece meeting its fiber, choose the base piece containing $t$ inside its open image. The corresponding hit is the required point of $D$ on the fiber.

It follows that residual sets restrict to residual sets on residual fibers. Conversely, for a set with the Baire property this condition implies residuality when $T$ and the fibers are Baire. Pass to an open representative and apply the forward restriction to the agreement set. The representative has to be dense since the image of every nonempty open data patch is open and nonempty. The base is Baire here by pulling dense open sets back from it to $X$. Notice that no countable dense family of leading classes is used.

Apply these facts to the projection of the open tests. It is contained in the successful set of the original claim, because a single parameter passes every finite predicate. It equals that set on $X$ under the two additional menu hypotheses. The integer-length equivalence is in AffineTrials and ReferenceRule. The unrestricted initial claim is equivalent to residual success on $X$ since $X$ is open dense. Failure gives an open $V$ where the projected set is meagre by the Baire property. The forward restriction applies once to the assertion of failure on $V$. A position without a loss proof would give residual success on its own patch by the local form of 3 to 2 to 1. This contradicts residual failure on the nonempty open intersection with $V$ in that fiber. The quantification over all bases and marks comes after this single restriction.

## 4. Tests against false simplifications

These examples concern the logical reductions. They are not counterexamples to vacuum censorship.

* **Every mark can pass all lengths without generic success.** Take $M=\mathbb R$ with marks rational, discrete $Y=\mathbb N$, and an enumeration $q_i$ of the rationals. Let $U_n=\{(x,i):|x-q_i|<1/(n+1)\}$. These are decreasing open tests, and every finite length is available for every real $x$. All rational marks pass all lengths with one parameter at each mark. The projection of the intersection is only the rationals. The obstruction permits a challenge inside a region avoiding the particular rational currently selected. Thus it cannot be replaced by checking completeness of the marks.
* **Testing individual reference values rather than neighborhoods can give false positives.** Use a one-point data space and $Y=[0,1]$ with $U_n$ given by $0<y<1/(n+1)$. A sequence of individually successful points can stay in nested basic neighborhoods of $0$ with diameter tending to zero. The common limit fails even the first test. Controlling the closures in (1) prohibits this.
* **No universal finite rank suffices, even for decreasing clopen trials.** Take a one-point data space and $Y=\mathbb N^{\mathbb N}$ with the complete ultrametric given by $2^{-l}$ at the first differing index $l$, starting at zero. Use all prefix cylinders. Fix a nonzero countable ordinal $\alpha$. Encode below the root the tree of finite strictly decreasing sequences of ordinals below $\omega\alpha$ using natural numbers. Require the prefix of length $n+1$ to be in this tree for $U_n$. Every finite trial is attainable. All positions are lost since no point passes every trial, and this is the single nonempty data patch. Define the loss rank by
$$
                \min_{v,n}\ \sup_{\text{replies }w,j}
                      \big(\operatorname{rank}(w,j)+1\big)
$$
where the minimum uses challenges with all replies lost and the empty supremum is zero. This rank is well-defined by the transfinite construction of the least loss set, or by taking the least height among well-founded proofs. For each prefix of tree rank at least $\omega\beta$, its cylinder has loss rank at least $\beta$. Induct on $\beta$. After any challenge and for each $\xi<\beta$, extend the prefix a finite number of places sufficient both for the requested test and the diameter bound, leaving tree rank at least $\omega\xi$. This is possible since $\omega\xi+l<\omega\beta$ for every finite $l$. The extension gives a reply of loss rank at least $\xi$ by induction. Thus the root has rank at least $\alpha$. Countable branching allows arbitrarily large countable ranks. No assertion that such ranks are realized by the vacuum evolution is made.

## 5. Scope of the formal proof

The Lean modules DisjointBase, OpenFibers and FiberCategory prove the restriction and converse without assuming separability of either large space. TailProjection and TailCategory apply this to the actual marked data, with exterior lifting kept explicit. TailNorm and JetLifting identify the quotient norm with the uniform bound at infinity and prove exactLift_iff_jetGluing. In one direction one can change a representative by a vanishing term to approach the quotient norm. In the other, clip a field radially in its target to a ball slightly larger than an eventual uniform bound. This changes the field only on a compact set. Finite maxima give a common strict bound through the required derivative order. Replacing the finite maximum by a finite sum only changes tolerances by a factor bounded by twice the number of orders. BaireHull, PolishWitness and ReferencePatches prove the projection, local success and patch equivalence. NestedTrials and SparseTrials attach the actual length predicates and permit arbitrary countable pools of compact changes. TrialGame and AffineGame give the point table, the inductive loss test, the theorems claim_of_playable and claim_iff_playable, and the uniform failure patch losing_patch. The arbitrary-rank example above is a paper argument.

For the intended geometric input, take $X$ to be the timelike data and $Y$ the smooth regular defining functions for reference domains on bounded balls as in [critical-ends.md](critical-ends.md), §8. The paper argument there uses existence and marked uniqueness of maximal developments to use one physical domain, normalizing its metric normal separately at each datum. At a complete choice, taking extra length gives a strict margin for each finite test. The compact Cauchy comparison, absence of an earlier cut and transversality at the crossing give the second menu hypothesis. Openness and density of the timelike data are discussed in [gauge-tests.md](gauge-tests.md). Exact lifting is the analytic assertion in [critical-ends.md](critical-ends.md), Theorem 1. These geometric inputs are **not** proved in the Lean files.

In particular the obstruction is a requirement on future developments. Openness of the initial data projection, separability of each fiber and the existence of stable examples in each fiber do not show that any of the tables are unblocked. The unproved goal remains the residual class estimate for (1), or a stronger sufficient evolution statement implying it.
