# Choosing one reference for all affine experiments

**Scope.** The categorical implications in §§1–3 are Lean results on the unchanged draft at [3dd0deae0](https://github.com/autonomy414941/truth-mines/blob/3dd0deae0e0b35eb6d4beb056ba453212b2854a8/TruthMines/Results/WeakCosmicCensorship/Statement.lean). See the research branch [wcc-constraint-exterior-59e1](https://github.com/autonomy414941/truth-mines/tree/wcc-constraint-exterior-59e1/WCCResearch) for all sources and the replay script. The short-time argument in §4 is a paper argument using the smooth vacuum Cauchy theorem. No generic evolution assertion is made.

## 1. The two requirements

Let $X$ be the marked smooth vacuum data of the draft, $W\subset X$ the censored data. A trial of order $n\ge0$ on a maximal development uses one smooth outgoing reference rim and requires both of the following.

* Every outward unit-normal null ray stays on the actual outgoing front through $0<t<n+1$ in its initial affine parameter.
* There is one smooth enclosing rim whose **every** incoming normal crosses the outgoing front and stays on the actual incoming front up to the crossing and for $n+1$ more affine units. We use the draft's half-open convention at the terminal point.

The enclosing cut may depend on the order, the datum and the development. All generator tests, including at the crossing, use the draft's full maximal geodesic interval and causal boundaries. In particular the incoming interval is measured **after** the crossing in the original normalization. No control of generator cut time is silently replaced by continuation of a geodesic.

A profile at $x\in X$ assigns a reference cut to each development of $x$. The values at nonmaximal developments are immaterial. Let $P_n(x,p)$ mean that a maximal development exists and the trial of order $n$ holds for the reference assigned by $p$ to every maximal representative. Write
$$
 A_n(x)\iff\exists p\ P_n(x,p),\qquad
 M_n(x,p)\iff \forall j\le n,\ (A_j(x)\Rightarrow P_j(x,p)).
$$
Here $P_n$ is decreasing in $n$. Directly from the full quantifiers,
$$
                        x\in W\quad\Longleftrightarrow\quad
                         \exists p\ \forall n\ P_n(x,p).              \tag{1}
$$
For the implication to the right use choice on developments at the single fixed datum. To obtain the real-length assertions from integer tests choose an integer strictly larger than the desired length. This is [AffineTrials.lean](AffineTrials.lean) and the initial part of [ReferenceRule.lean](ReferenceRule.lean). It does not assume a separately proved existence or uniqueness theorem. The formulas include existence and quantify over all representatives exactly as in the specification.

**Theorem (claim_iff_rule).** The full claim that $W$ contains a dense $G_\delta$ is equivalent to the conjunction
$$
\begin{split}
 &\text{for each }n,\ \{x:A_n(x)\}\text{ is residual in }X,\\
 &\text{there is one rule }R:x\mapsto p_x\text{ such that for every }n,\\
 &\hspace{38mm}\operatorname{int}_X\{x:M_n(x,R(x))\}\text{ is dense in }X .
\end{split}                                                         \tag{2}
$$
The rule may choose a different reference for different data or different developments. It **never receives $n$**. The interior in (2) is ambient. Nearby data use the values of the very same rule. No continuity, regular parametrization or preferred enumeration of all possible smooth rims is stipulated.

For the forward implication take a dense $G=\bigcap_i U_i\subset W$ with $U_i$ open. At $x\in G$ choose by (1). At $x\notin G$ pick a violated index $i$ with $x\notin U_i$, and choose a profile matching all attainable lengths through $i$. This is possible by taking a witness for the largest attainable index up to $i$. If none exists use any cut, supplied in Lean by a coordinate ball. At each $x\in\bigcap_{i\le n} U_i$ the chosen profile matches through $n$. This finite intersection is open dense. The other implication takes the countable intersection of the residual sets in the first line and the open dense sets in the second. At its points the selected profile succeeds at every order. [DataBaire.lean](DataBaire.lean) gives the Baire theorem in precisely this topology.

This extension argument is existential. Its forward construction uses a dense $G_\delta$ of good data and so cannot be used by itself to construct the missing rule. It proves that the neighborhood formulation in (2) loses nothing, even without regularity of a space of all witnesses.

## 2. Restricting centers to exact exteriors

For $S\subset X$ let $Z(S)$ be the union of the sets of data agreeing with some $b\in S$ outside a compact set. If $Z(S)$ is dense, the second condition of (2) can be replaced by
$$
  \exists R\ \forall n,\quad
   \overline{ Z(S)\cap\operatorname{int}_X\{x:M_n(x,R(x))\}}=X.          \tag{3}
$$
Indeed intersecting any open set with a dense set preserves its closure. If $A_n(x)$ holds for every datum and order, the same equivalence holds with $P_n$ in place of $M_n$ and the first line of (2) deleted. These are the Lean theorems claim_iff_rule_byEnd and claim_iff_achieved_byEnd. The latter is particularly simple to apply if one has both the short-time argument in §4 and the prescribed-end density result in [critical-ends.md](critical-ends.md). By [charge-closure.md](charge-closure.md), §8, one may take one exact end per timelike leading-tail class. The assertion that this particular pool is dense uses those **paper** arguments. One can always take $S=X$, with no gluing input.

For the formal interface, SameEnd means equality of both fields eventually in the cocompact filter. SameTail means that the differences of all the weighted jet coordinates tend to zero at infinity. [TailSpaces.lean](TailSpaces.lean) and [TailClass.lean](TailClass.lean) prove that a fixed class is closed and Polish in the topology of the original data, using the isometric extension of vanishing coordinate functions by zero on the one-point compactification of $\mathbb R^3$. The Lean proof includes that exact agreement off a compact set implies membership in the class, hence so does any limit of such data. The converse approximation is the nonlinear gluing task. Theorem dense_exactPool_of_gluing records its use as a hypothesis. One cannot replace the ambient interior in (3) by interior inside the exact-end set.

## 3. A consequence of failure for any countable collection of rules

For a more explicit sufficient condition let $R_i$ be any countable family of rules assigning a cut at each datum, common to its representatives. Let $F_{in}$ be the **interior** of the set of data passing the trial of order $n$ with this reference in every maximal development, again with existence included. Define
$$
            V_i=\operatorname{int}\bigcap_n \overline{F_{in}} .
$$
Each $V_i$ is the largest open set where every $F_{in}$ for this particular $i$ is dense. Residuality of $\bigcup_i\bigcap_n F_{in}$ is equivalent to density of $\bigcup_i V_i$. This is an exact equivalence for the countable family, and a sufficient condition for the full claim. Without further work one cannot infer that all successful data admit a reference from a chosen countable family.

The proof of sufficiency uses the countably many open dense sets $(\overline{V_i})^c\cup F_{in}$. A point in $V_i$ in their intersection passes every order with this $i$. Necessity follows by also testing the open dense sets $V_i\cup(\bigcap_n\overline{F_{in}})^c$. The proof does not require the full data space to be separable. Inserting $Z(S)\cap F_{in}$ in place of $F_{in}$ in the formula for $V_i$ gives the same sets if $Z(S)$ is dense. Even without that hypothesis, density of the resulting union still suffices.

**Obstruction.** If the full claim fails then for *every* such countable family there is a nonempty open $O$ with the following property. In every nonempty open challenge $U\subset O$, for each finite set $I$ of indices, there exist a nonempty open $V\subset U$ and an integer $N$ such that
$$
        V\cap\overline{F_{in}}=\varnothing
              \qquad (i\in I,\ n\ge N).                               \tag{4}
$$
Indeed take $O=(\overline{\bigcup_i V_i})^c$. For a single $i$, if the whole challenge were in every $\overline{F_{in}}$ it would be in $V_i$. Thus a nonempty subopen misses one of these closed sets, hence all its successors. Iterate for the finite list. In Lean this is OpenTests.obstruction and obstruction_of_failure. [RoundCuts.lean](RoundCuts.lean) realizes the list of coordinate balls of radii $i+1$ with the **normalized metric dual** of the Euclidean radial covector as spatial normal. No roundness of the enclosing rim is required.

The obstruction excludes nearby **robust** witnesses. To turn it into exclusion of an individual witness requires stability of the relevant finite test, for example by using strict generator margins. The bound in (4) can depend both on the challenge and on the list. The list is fixed before shrinking. In particular (4) says nothing about a single upper bound independent of the reference radius.

## 4. Finite availability far out, with no late-time input

Here is a paper proof of the elementary but important quantifier $\forall x\ \forall n\ A_n(x)$. In fact there are a universal $d>0$ and, for each finite bound $M$ on $p_{16,1}(g-e,k)$, a radius threshold $R_M$ such that for every $R\ge R_M$ the reference $B_R$ and enclosing ball $B_{(1+2d)R}$ pass the two finite tests of any length $A\le dR$. There is slack in the generator lengths, uniformly over these data.

Write $y=x/R$, and work in the marked annulus $1/2<|y|<2$. The reduced initial data $(g(Ry),Rk(Ry))$ are $O(M/R)$ from flat through order 16. The smooth vacuum Cauchy theorem with harmonic initial lapse one and shift zero gives a common scaled neighborhood with metric $C^3$ close to flat, tending uniformly to flat as $M/R\to0$. One may extend the reduced initial data by cutoff, apply local quasilinear wave estimates about the constant solution, and restrict by finite propagation and propagation of the gauge constraints. By geometric uniqueness this neighborhood, shrunk within the local domain of dependence, is present in the MGHD. In particular take $d>0$ so small that the open spacetime chart contains
$$
             |z|\le 5d,\qquad 3/4\le|y|\le 5/4
$$
in scaled time $z$, with $|dy/dz|\le2$ for causal curves. Require $20d<1/8$. In these coordinates the past to the marked slice of a point with $0<z\le 4d$ and $1-6d\le |y|\le 1+6d$ stays within the chart. It cannot exit laterally by the speed bound, and a past-inextendible curve has to reach $z=0$ because finite coordinate time and the same bound give a spatial limit. Its intersection with the full initial Cauchy surface is unique. Thus a signal arriving at such a point cannot bypass the controlled annulus.

The outgoing and incoming normal fronts from the stated scaled spheres have spatial position at time $z$ converging in $C^1$ on $0\le z\le 4d$ and all directions $\omega$ to
$$
          (1+z)\omega,\qquad (1+2d-z)\omega
$$
respectively. The affine parameters in units of $R$ have derivative $1+o(1)$ with respect to $z$. These facts follow from the normalizations and the geodesic ODE with its first variations. Use e.g. $0\le z\le 3d$ for the following comparisons, so there is a fixed margin in the annular chart. The sections are embedded radial spheres by projection to directions, whose derivative is close to the identity and whose degree is one.

For each of these two flows the corresponding causal trace in the open annulus $1-6d<|y|<1+6d$ at fixed $0<z\le3d$ has frontier contained in the indicated sphere. This follows by compactness of the initial shadow, causal closedness from a closed starting side and the null first variation at its edge, as in §2 of [stable-fillings.md](stable-fillings.md). To distinguish the two sides here use radial positions near $1\pm 6d$. For large $R/M$ the chart speed can be taken $<11/10$, so on the inner side near $1-6d$ the incoming source has not arrived, and on the outer side near $1+6d$ the outgoing source has not arrived. Vertical timelike lines verify inclusion on the opposite sides. By connectedness of the sides in the annulus and closedness, the frontier is the entire sphere. Its points are therefore on the true causal boundary in the spacetime. This also excludes earlier loss of generation by push-up. The outward domain and its closure have the same lateral boundary.

On each incoming ray, subtract the outgoing radial graph at the instantaneous angular direction from the incoming radius. This difference converges in $C^1$ to $2d-2z$. The unique crossing lies at $z=d+o(1)$ uniformly. By $z=3d$ each incoming generator has strictly more than $dR$ of affine length beyond that crossing and the outgoing rim has strictly more than $dR$ as well. Length scales by $R$ because the data have been dilated, with the original unit-normal convention used on each slice. Taking $R$ an integer arbitrarily large proves the assertion. The finite threshold is uniform on a neighborhood of each datum by bounding a fixed weighted norm there. No assertion of completeness of a reference chosen at a fixed finite radius follows by letting $R$ tend to infinity.

## 5. Tests against wrong interchanges

* In Minkowski spacetime with the closed causal future of $(\tau,0)$ removed, $\tau>0$, the initial plane at time zero is Cauchy and all the annular tests in §4 still work. For a fixed reference contained in $|x|\le C$, take a point $Rn$ of maximal Euclidean radius on any smooth enclosing rim. Its future incoming ray is $(t,(R-t)n)$. It cannot generate past $t=R$ because $-Rn$ is on the closed exterior side and can arrive sooner. For $t\le R$ existence requires $2t<R+\tau$. The crossing at $s$ requires $R-s\le C+s$. Consequently $A\le(C+\tau)/2$. There is no reference for the infinite family of tests. This is the check in main-statement.md. This example is not an MGHD, and is not a counterexample to cosmic censorship.
* At the level of quantifiers put $P_n(x,p)\iff p\ge n$ for $p\in\mathbb N$ on any nonempty Baire space. Every order is attainable everywhere. If a rule $x\mapsto p_x$ made the interiors of all $\{x:p_x\ge n\}$ dense, the Baire intersection would give a point with $p_x\ge n$ for every $n$, which is impossible. Thus a dense set of centers selected separately at each length cannot in general be assembled into the rule of (2).
* The countable menu in §3 is sufficient, with no claim of necessity for arbitrary prescribed menus. For instance in the abstract trial problem $P_n(x,p)\iff x=p$ on $X=\mathbb R$ with $p\in\mathbb R$, the rule $p_x=x$ works everywhere, whereas any countable collection of constant rules misses a residual set. A finite test that is open in a parameter can lead to the same obstruction by using $|x-p|<1/(n+1)$. The intersection over $n$ is decisive.

The open problem in this reduction is to prove the second line of (2) for the vacuum evolution. A sufficient option is the density of the union of zones in §3 for the round references and the chosen end pool. That would require unbounded post-crossing lengths for a fixed choice on an open patch at a time. The short annular argument supplies no such density.
