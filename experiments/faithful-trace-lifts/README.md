# Which ordered K-theory states lift to faithful traces?

A nonzero projection can have strictly positive value under every ordered $K_0$-state even though some of those states admit no faithful tracial lift. We classify the possible sets of states admitting faithful lifts when the ordered state space is a finite simplex. Every admissible set occurs among unital approximately subhomogeneous algebras with the same Elliott invariant, primitive ideal space, and isomorphism types of simple fibers. This gives, at a fixed invariant, the exact possible failures of injectivity when prescribing the $K_0$-map of an embedding into the universal UHF algebra $\mathcal Q$.

## Reusable core & next barrier

A branch of a mapping cylinder can carry positive trace mass precisely when the support of the prescribed state meets its set of attaching labels. Branches thus impose a conjunction of hitting conditions. Balancing the total number of occurrences of each label makes the tracial simplices and their pairings identical across all constructions. The incidence map from extreme traces to primitive ideals recovers the missing information. The results concern prescribed maps from nonsimple nuclear algebras already known to be quasidiagonal. The Blackadar–Kirchberg quasidiagonality problem for general stably finite nuclear algebras remains open.

## The range theorem

Write $\pi_A:T(A)\to S(K_0(A),[1])$ for the map from tracial states to normalized positive additive functionals on ordered $K_0$. A *faithful lift* of $w$ is a faithful $\tau\in T(A)$ with $\pi_A(\tau)=w$. For $w\in\Delta_{r-1}$ put $S(w)=\{j:w_j>0\}$. An upper family of supports contains every superset in $[r]=\{1,\ldots,r\}$ of any of its members. The empty set is never a support.

**Theorem.** Suppose $\pi_A$ is onto, its target is affinely identified with $\Delta_{r-1}$, and $A$ has a faithful tracial state. The states with faithful lifts have the form
$$
\{w:S(w)\in\mathcal F\}
$$
for a nonempty upper family $\mathcal F$. Conversely, for each fixed $r\ge1$, every such family occurs, with all of the following data fixed:

- The algebras are separable unital ASH algebras (hence nuclear, quasidiagonal and in the UCT class).
- Their ordered $K_0$ with unit is $(\mathbb Q^r,\{0\}\cup\mathbb Q_{>0}^r,\mathbf1)$, and $K_1=0$. The isomorphisms of Elliott invariants preserve the entire tracial simplex and its pairing with these *labelled* coordinates.
- They are homotopy equivalent to the same simple AF algebra. Their primitive spectra are the same finite topological star, with the same simple AF fiber at the root and the same simple AF fiber at every other point. Every nonzero matrix projection is full.

In particular all unital positive maps from these ordered groups into $\mathbb Q$ are strictly positive on nonzero positive classes. Such a map is $x\mapsto w\cdot x$ for a unique rational probability vector $w$. Each is induced by a unital homomorphism to $\mathcal Q$. It is induced by a **unital embedding** precisely when $S(w)\in\mathcal F$.

For the necessity, let $w$ have a faithful lift and let $v$ be positive on $S(w)$. Choose $0<\epsilon<1$ small enough that $v-\epsilon w\ge0$. Lift $(v-\epsilon w)/(1-\epsilon)$ to a trace. Its convex combination with weight $\epsilon$ on the faithful lift of $w$ lifts $v$ faithfully. This argument also shows that the existence of a faithful lift is constant on the relative interior of each face. Surjectivity of $\pi_A$ holds in particular for unital exact algebras in the setting considered here (Moutzouris, equation (2.5)). The case without any faithful tracial state has empty profile.

## Simple AF fibers

We give finite-dimensional models to specify the attaching maps. Let $P_k$ be the $k$-by-$k$ matrix with all entries $1/k$ and let
$$
 B_n^k=P_k+(1+1/n)(I-P_k),\qquad n\ge1.
$$
Choose matrix sizes $d_{k,n}$ divisible by $kn\,n!$ so that $d_{k,n}\mid d_{k,n+1}$ and $(d_{k,n+1}/d_{k,n}) B_{n+1}^k(B_n^k)^{-1}$ is integral. These are finitely many divisibility conditions at each step. The latter matrix is the multiplicity matrix for a unital inclusion between sums of $k$ matrix algebras of respective equal sizes $d_{k,n}$ and $d_{k,n+1}$. Indeed the unscaled matrix is $P_k+c(I-P_k)$ with $0<c=(1+1/(n+1))/(1+1/n)<1$ and is strictly positive with row sums one. The resulting limit $D_k$ is simple because every summand reaches every summand at the next level.

Identify the normalized rank vector $v\in d_{k,n}^{-1}\mathbb Z^k$ with $(B_n^k)^{-1}v$ in the limit. These coordinates commute with the inclusions. Every $x\in\mathbb Q^k$ occurs, since the denominators of $B_n^kx$ divide $kn$ times a fixed denominator of $x$. The inverse of $B_n^k$ has strictly positive entries; hence a nonzero positive vector at a finite level yields a strictly positive $x$. Conversely $B_n^kx\to x$, so every strictly positive rational vector occurs as a positive class. The unit is $\mathbf1$, and $K_1(D_k)=0$ by continuity. Every state on this group has the form $w\cdot x$: additivity gives rational linearity, and positivity on $e_j+\epsilon\mathbf1$ for rational $\epsilon\downarrow0$ gives $w_j\ge0$. Conversely each such normalized functional is a state. Compatible finite-stage traces identify $T(D_k)$ with this simplex, since normalized ranks determine traces on matrix summands. Its coordinate traces are faithful by simplicity. $D_1$ is the universal UHF algebra by divisibility of the matrix sizes.

For a rational row-stochastic $l$-by-$k$ matrix $R$, there is a unital embedding $D_k\to D_l$ inducing $R$. For each source stage $n$, the normalized multiplicities at a sufficiently late target stage $m$ are
$$
 C_{m,n}=B_m^l R(B_n^k)^{-1}.
$$
They are strictly positive for all large $m$ because $R(B_n^k)^{-1}$ is strictly positive, and have row sums one. They give integer multiplicities after scaling by $d_{l,m}/d_{k,n}$: the entries of $C_{m,n}/d_{k,n}$ have denominators dividing $lm$ times a fixed integer, which divides $lm\,m!$ eventually. Choose increasing such $m$ recursively. The two maps from the preceding source stage to this target stage have the same multiplicities by matrix multiplication, so a unitary in the target stage conjugates the new map to agree with the preceding one there. The compatible unital limit map is injective by simplicity. In particular the construction respects finite-dimensional filtrations.

## Realizing a family with fixed incidence counts

Regard the empty subset as forbidden. Take the complements $C_1,\ldots,C_m$ of the maximal forbidden subsets. They are nonempty because $[r]$ is allowed. A nonempty subset is allowed if and only if it meets all $C_i$. This includes the case where the only forbidden set is empty.

Set $N=2r\,2^r$. Make $N$ rows of $2r$ labels in $[r]$. In each of the first $m$ rows list all members of $C_i$ and fill any free slots with a member of $C_i$. Denote the resulting total count of label $j$ by $a_j$. In each of the remaining $p=N-m$ rows first put one copy of every label. The deficit to the target count $2N$ of label $j$ is
$$
 2N-p-a_j=N+m-a_j\ \ge 0,
$$
since $a_j\le2rm$ and $m\le2^r$. These deficits sum to $rp$, the number of unfilled slots. Fill them in any order. Each added row has full label set and therefore preserves the hitting condition. Write $\ell_i(b)$ for the label at position $b$ in row $i$.

Let $D=D_r$, $E=D_{2r}$, and take $\phi_i:D\to E$ given by the coordinate selection $x\mapsto (x_{\ell_i(b)})_{b=1}^{2r}$. Form the unital algebra
$$
 A=\{(d,f_1,\ldots,f_N)\in D\oplus C([0,1],E)^N:f_i(0)=\phi_i(d)\}.
$$
Evaluation at the root has a unital section $j$ with constant arm functions. The homotopy $f_i(t)\mapsto f_i(st)$, $0\le s\le1$, joins $j\circ\mathrm{ev}_0$ to the identity. This proves the ordered $K$-theory and homotopy assertions. A nonzero matrix projection has nonzero root projection: its norm along an arm is continuous with values in $\{0,1\}$. Its root projection is full in the matrix algebra over $D$, and its image under the unital section is full in the matrix algebra over $A$. Homotopic projections generate the same ideal (norm distance less than one suffices), proving fullness.

The finite-stage pullbacks are subhomogeneous: the root quotient is finite dimensional and the ideal of sections vanishing there is a finite sum of continuous functions vanishing at zero with finite-dimensional values. Their union is dense. Indeed choose a common source stage approximating the root and a common target stage containing the images of this stage on every arm and approximating the values on a sufficiently fine finite partition. Linearly interpolate these values, using the image of the approximating root at zero. This gives the uniform approximation and proves the ASH assertion.

The central scalar functions on the $N$-armed star $Y$ act in each irreducible representation by evaluation at a point. Sections zero at that point are norm limits of their products with scalar functions vanishing there, by continuity of the section norm (at the root use injectivity of $\phi_i$). The representation factors through the evaluation fiber, which is simple and onto at each point. Thus its kernel is the evaluation kernel. These kernels give a homeomorphism from $Y$ to the primitive space: the inverse images of the basic open supports of sections are open by norm continuity, and scalar functions realize the topology of $Y$.

## Tracial simplex and faithfulness

Make a second graph $Z$, a disjoint union of $r$ stars. Its vertices at the roots are the labels $j$. Its rays, each a copy of $(0,1]$, are the occurrences $(i,b)$, attached to root $\ell_i(b)$. Every labelled root has exactly $2N$ rays. A root represents the corresponding coordinate trace on $D$ after evaluation; $(i,b,t)$ represents coordinate trace $b$ of $E$ after evaluation at $(i,t)$. This map is continuous even as $t\downarrow0$ by the attaching matrix. All these traces are extreme and they exhaust the extreme tracial states. Indeed an extreme trace has factorial GNS representation, so the central copy of $C(Y)$ acts by a character. The same cutoff argument as above yields a fiber trace. The traces supported at a given base point form a face (restrict to the central scalar functions), and the extreme fiber traces are exactly its coordinate traces.

Integration identifies $T(A)$ with the probability measures on $Z$. Surjectivity follows by Krein–Milman and compactness of the probability measures. For uniqueness, on an open ray of the base test sections supported on that arm of the form $h(t)e$, $h\in C_c((0,1])$, $e\in E_{\rm sa}$. The vectors of coordinate-trace values of such $e$ span $\mathbb R^{2r}$. Indeed $K_0(E)=\mathbb Q^{2r}$ and a difference of two matrix projections has the trace values of the difference of their diagonal sums in $E$. These tests recover the measure on each occurrence ray separately. The constant sections from $D$ then determine the residual masses at the labelled roots by the same argument. If $\mu$ is the representing measure and $w_j$ its total mass on star $j$, its pairing with $x\in K_0(A)$ is $\sum_j w_j x_j$, by the constant section. Both the simplex and its pairing are therefore independent of $\mathcal F$. The projection $Z\to Y$ recording the base points of traces is additional data; it can vary.

For each base arm $i$, sum the restrictions of $\mu$ on its $2r$ occurrence rays as measures on $(0,1]$. The trace is faithful exactly when each such sum has full support. A missed open interval supports a nonzero positive scalar section killed by the trace. In the opposite direction, every nonzero positive section is nonzero on an open subinterval of some arm, also when it is positive at the root. On that interval all the finitely many coordinate traces are strictly positive on its values because $E$ is simple. Full support of the sum gives a strictly positive integral (one can first shrink to an interval where the minimum of the coordinate values has a positive lower bound).

If the support of $w$ misses a row, its entire arm must have zero mass. If it hits all rows, choose one occurrence in each row whose label belongs to $S(w)$. Give each chosen ray Lebesgue mass $\min_{j\in S(w)}w_j/(2N)$ and fill the remaining prescribed masses at the labelled roots. The resulting measure induces $w$ and has full support on every base arm. This proves the range theorem for faithful traces.

## Prescribed embeddings and singular classes

Every rational $w$ gives a unital homomorphism $A\to D\to\mathcal Q$ inducing $x\mapsto w\cdot x$. For any unital embedding the pullback of the unique trace of $\mathcal Q$ is faithful. Conversely, for an allowed $w$, the faithful lift constructed above is amenable by nuclearity, and the map to $K_0(\mathcal Q)=\mathbb Q$ is unital and compatible with the two trace pairings. Schafhauser's existence theorem, Corollary 5.4(1), gives the desired embedding. This application uses the UCT and establishes realizability for the specified target and the specified map. [Schafhauser](https://arxiv.org/pdf/1807.07381)

For a nonempty proper $S\subset[r]$, set $x_S=\mathbf1_{[r]\setminus S}$. It is nonzero and $\mathbb Z x_S\cap K_0(A)^+=\{0\}$ by the strict positive cone. Some faithful trace kills $x_S$ exactly when $S\in\mathcal F$: a state killing it is supported inside $S$, and the family is upper. If $S$ is allowed, the uniform rational vector on $S$ also gives an embedding into $\mathcal Q$ killing $x_S$ on $K_0$. If $S$ is forbidden, no such embedding exists. For example, with $r=2$, taking all nonempty supports or taking only the full support reverses the answer for $x_{\{1\}}$ without changing the indicated invariants. Embeddings into arbitrary quasidiagonal targets have a different range: Moutzouris' Proposition 6.13 gives the $K_0$-embedding property for every separable ASH algebra. Our construction gives the full finite-simplex range for the faithful-trace obstruction asked about after Corollary 4.5 of that paper. [Moutzouris](https://arxiv.org/pdf/2112.03224)

More generally, a faithful trace annihilates a given $x\in\mathbb Q^r$ if and only if some $S\in\mathcal F$ satisfies either $x_j=0$ for every $j\in S$, or $\min_{j\in S} x_j<0<\max_{j\in S}x_j$. Indeed the values obtained from strictly positive weights on $S$ form the relative interior of the convex hull of the coordinates indexed by $S$. Whenever zero occurs it occurs at rational weights: solve the rational linear equations $\sum_{j\in S}w_j=1$, $\sum_{j\in S}w_jx_j=0$ by elimination and approximate free parameters by rationals while preserving strict positivity. Thus precisely the same test decides annihilation by some unital embedding into $\mathcal Q$.

## The semigroup separation condition

The proposed weakening following Moutzouris' Proposition 5.6 is equivalent to the original faithful-lift condition. Work in the unital stably finite setting of that proposition, with nonempty normalized ordered state space. Let $G=K_0(A\otimes\mathcal Q)$ denote the rationalized ordered group, with unit $u$. The proposed condition asks that for every singular subgroup $H_1$ and subsemigroup $H_2$ containing it, with $H_2\cap(-G^+)=\{0\}$ and $H_2\cap(-H_2)=H_1$, there is a faithful trace inducing a state zero on $H_1$ and nonnegative on $H_2$. If all states have faithful lifts, the condition follows from the separating-state Lemma 2.12 in the same paper.

Conversely, for *each* state $s$ take $H_1=\{0\}$ and $H_2=\{0\}\cup\{x:s(x)>0\}$. These satisfy both intersection tests. If $t$ is any normalized state nonnegative on $H_2$, then $t(x)\ge q$ for every rational $q<s(x)$, by applying nonnegativity to $x-qu$. Applying this argument to $-x$ supplies the reverse bound. Thus $t=s$, and the condition produces a faithful lift of $s$. This applies to the full quantified condition, including the zero subgroup and subsemigroups that need not be finitely generated, even when the values of $s$ are dense. Passing to $A\otimes\mathcal Q$ preserves the all-states faithful-lift property: states extend uniquely on rationalizing the ordered group, and traces extend uniquely by tensoring with the unique UHF trace, as is seen by restriction to the unital matrix stages. For faithfulness, realize $\mathcal Q$ as an infinite tensor product of matrices. The partial traces over the tails are positive conditional expectations onto the finite matrix stages over $A$. They preserve the product trace and converge pointwise in norm to the identity by density. A positive element with zero product trace therefore has zero expectation at every stage when the original trace is faithful, and hence vanishes. The reverse implication follows by restriction to $A$. This proves the equivalence in the setting of the question. [Moutzouris, §5](https://arxiv.org/pdf/2112.03224)

The [exact finite checks](verify.py) exercise the combinatorial and finite-stage parts of the proof. The [source notes](sources.md) distinguish the range statement from earlier existence and nonexistence results.
