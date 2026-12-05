# Which entropies does maximum-entropy completion determine?

Two finite distributions can have the same entropy for every marginal, including the full joint law, yet yield different entropy profiles after maximum-entropy completion. Csirmaz asked for an example following Lemma 40 of *Exploring the entropic region*. The dyadic and triadic distributions of James and Crutchfield already answer the existence question. We classify the set of attainable differences for every finite family of marginals covering the variables and, simultaneously, for every order of connected information. For four variables with all six pair marginals prescribed the ambiguity has five independent directions. With all four triple marginals prescribed, the full joint entropy is the only ambiguous quantity, and its difference can be any real number as the common input profile varies. Explicit quaternary inputs of total entropy 5 fit to total entropies 5 and 6 bits. [James and Crutchfield, Tables 1–2 and Fig. 3](https://doi.org/10.3390/e19100531), [Csirmaz, §7, p. 42](https://arxiv.org/pdf/2509.12439v2#page=42)

## The classification

Fix a nonempty finite vertex set $V$. Let $\Delta$ be a downward-closed family of subsets covering $V$. Its maximal sets are the prescribed marginals. Its graph $G$ joins two vertices when their pair belongs to $\Delta$. A face below always means a **nonempty** member of $\Delta$, unless the empty set is explicitly allowed. Write $h(P)_J=H_P(X_J)$ in bits, with empty coordinate zero. On a fixed finite product alphabet define $M(P)$ as the maximizer of $H(X_V)$ among laws with **the same marginal distributions as $P$** on all faces. Compactness and strict concavity give a unique law, including when some probabilities vanish. Because the family covers the vertices, every singleton marginal is fixed. A symbol of zero marginal probability therefore has zero probability in every feasible law, so enlarging the ambient alphabet with unused symbols has no effect. An uncovered vertex, if present, contributes an independent uniform symbol in the fit and may be discarded when taking differences on common alphabets. Two different inputs may prescribe different probabilities on the same faces.

For each nonempty $A\subseteq V$, put $u_A(J)=\mathbf1_{A\cap J\ne\varnothing}$. These vectors form the signed information-atom basis. Let
$$
 W=\left\{g=\sum_{G[A]\ {\rm connected}}a_A u_A:
                          g(J)=0\text{ for every face }J\right\}.
$$

**Theorem 1 (attainable differences).** As $P,Q$ range over finite laws on common product alphabets with $h(P)=h(Q)$, the set of differences $h(M(P))-h(M(Q))$ is exactly $W$. Its dimension is the number of nonempty connected nonfaces of $\Delta$. The following statements specify the strength of attainability.

* Uniform binary linear inputs (each symbol can consist of several bits) give exactly the integer lattice $W\cap\mathbb Z^{2^{|V|}-1}$. Each vector of one integral basis has a pair of witnesses with at most four values per vertex.
* Even if both inputs must be strictly positive and **every marginal has the same multiset of probabilities** in the two inputs, the set of differences is all of $W$. The inputs and alphabets may depend on the difference.
* There exist a single input entropy profile and a single finite product alphabet for which fitted profiles contain a translate of a full-dimensional parallelotope in $W$. Here boundary distributions are allowed and the fixed data are Shannon entropies.

**Theorem 2 (a coordinate test).** For $J\subseteq V$, the value $h(M(P))_J$ is a function of $h(P)$ for all finite inputs if and only if both conditions hold.

1. The complex induced on $J$ is acyclic in the join-tree sense. Equivalently, $G[J]$ is chordal and every clique of $G[J]$ belongs to $\Delta$.
2. For each connected component $C$ of $G[V\setminus J]$, its neighbors in $J$ form a member of $\Delta$, possibly empty.

In the determined case the function is the sum of the input entropies of the maximal faces of the induced complex on $J$, minus one separator entropy for each edge of its join tree, with repetitions counted. In the other cases two quaternary linear inputs with identical profiles give a one-bit discrepancy at $J$. In particular the fitted **total entropy** is determined precisely for acyclic families. The **entire fitted profile** is determined precisely when the maximal prescribed sets are disjoint.

These are results about the entropy method used to study the almost-entropic cone. They classify differences between *true distributional fits*. The inequalities describing the full four-variable almost-entropic cone $\overline{\Gamma_4^*}$ and the feasible set of fits at an arbitrary specified profile remain open.

## One bit from three bits

We use the dyadic–triadic pair of James and Crutchfield, up to local bit relabeling. They identified its equal entropy diagrams and its distinct pairwise maximum-entropy fits, and described dependency diffusion to encode a symbol across several others. Their example supplies the initial case for our proofs on arbitrary marginal families. [James and Crutchfield, §§3–4](https://doi.org/10.3390/e19100531)

Take independent fair bits $x,y,z$. Consider the two ordered triples of two-bit symbols
$$
 L=((x,y),(y,z),(z,x)),\qquad R=((z,x),(z,y),(z,x+y)),
$$
where addition is modulo two. Both have single-symbol entropy 2, every two-symbol entropy 3, and total entropy 3. Prescribe all three pairs. For $L$, the pair marginals force the repeated bits to agree. The eight source words already attain the support bound. For $R$, the pair marginals require one common bit and pairwise independent private bits. Making the three private bits mutually independent attains the support bound of sixteen. Thus the total fitted entropies are 3 and 4.

Prescribe only pairs 12 and 23. For $L$ the two edge constraints identify two pairs of bit positions, leaving four free bits. Symbols 1 and 3 are independent in the fit. For $R$ all three common bits are still identified, and all private bits are free. The input profiles still agree. The fitted profiles now differ only on pair 13, with entropies 4 for $L$ and 3 for $R$. In both examples every input marginal is uniform on a support of the same size in the two laws.

## The necessary equalities

For any profile $g$ vanishing at the empty set put
$$
 c_B(g)=\sum_{\varnothing\ne J\subseteq B}(-1)^{|J|+1}g(J),
 \qquad c_B\left(\sum_A a_A u_A\right)=\sum_{A\supseteq B}a_A.
$$
The second identity follows by inclusion-exclusion. Both transforms are invertible over the integers by triangular substitution. In particular $g|_\Delta=0$ amounts to $c_B=0$ on faces. Set the atoms at disconnected sets to zero. Each remaining face atom is determined integrally by the atoms at its strict supersets, in order of decreasing cardinality. The free coordinates are precisely the atoms at connected nonfaces.

Write $q=M(P)$. Let $A=X\sqcup Y$ be disconnected with $X,Y$ nonempty and no crossing edge, and put $D=V\setminus A$. Given $D$, couple the $X$- and $Y$-marginals of $q$ independently, using only positive-mass fibers. This keeps all prescribed marginals because each lies in $XD$ or $YD$. Entropy increases by $I_q(X;Y\mid D)$, which must therefore vanish. In atom coordinates this quantity sums $a_B$ over $B\subseteq A$ meeting both $X,Y$. Each such $B$ is disconnected. Induction on cardinality, starting at a disconnected pair, gives $a_A=0$. Thus each fitted entropy profile has vanishing disconnected atoms and two fits with equal input profiles differ by a member of $W$. The separation and vanishing-atom statements are classical. [Csirmaz, Claim 39](https://arxiv.org/abs/2509.12439v2), [Yeung et al., information-theoretic characterizations of Markov fields](https://arxiv.org/abs/1608.03697)

## An integral witness at every connected nonface

If the source is uniform on a binary linear space $D$ of words, its fit is uniform on the linear space
$$
 D^+=\{x:x_F\in\operatorname{pr}_F D\text{ for every prescribed }F\}.
$$
Every feasible law is supported there, the projection of $D^+$ on each prescribed set is exactly that of $D$, and the uniform measure on a linear space projects uniformly. This proves attainment of the support bound. We use this support bound to compute the maximizing distribution for each binary linear witness below. Csirmaz’s Problem 5 asks whether the class of linear polymatroids is closed under MAXE. [Csirmaz, §9.5, Problem 5](https://arxiv.org/pdf/2509.12439v2#page=53)

Fix a connected nonface $A$. Work on its induced complex; constant symbols outside $A$ extend every source and every fit. We construct two equal-profile inputs whose fitted difference has top atom $a_A=\pm1$. Two reductions suffice.

**Duplicate equal symbols along an edge.** For an edge $uv$, contract $u,v$ to a single vertex and take the images of all faces, with their subsets. A distribution on the quotient lifts by copying one symbol, with the same alphabet at both endpoints. The quotient graph is the ordinary edge contraction. In any fit of the lifted law the edge marginal forces that same equality. Feasible laws on the two systems therefore correspond and have equal total entropies. In a profile difference each atom $u_B$ lifts to the atom indexed by the full inverse image of $B$. In particular the top atom is preserved.

On a current connected nonface with vertex set $K$, call $v$ eligible if $K\setminus\{v\}\notin\Delta$. Contract an edge with both ends eligible whenever possible. The image of $K$ is still a nonface: a face mapping onto all new vertices would contain a co-singleton missing one of the two ends or would be $K$. The graph remains connected, so the procedure cannot reach two vertices. At termination the eligible vertices form an independent set. If all vertices were eligible there would still be an eligible edge. For any ineligible $w$, the face $K\setminus\{w\}$ contains every eligible vertex, making them a clique. Thus there are zero or one eligible vertices. The final complex consists of the full simplex boundary or that boundary with exactly one facet deleted (all codimension-two faces are present). Write $e$ for the omitted vertex of the missing facet, when one is missing.

**Split a symbol into two additive shares.** On either type of boundary choose an ordinary vertex $i$ whose opposite facet is present. Replace $X_i$ by $U,U+X_i$, where $U$ is independent and uniform on the two-bit alphabet. Prescribe the same type of boundary with one more vertex, retaining $e$ in the punctured case. In the support join the facets omitting one share impose exactly the old constraint omitting $i$, with a free share. Each other prescribed facet contains both shares and imposes exactly the corresponding old constraint on their sum and the other old symbols. Consequently the new support join is precisely the preimage of the old join under the map that adds the shares. Its uniform law is obtained by splitting the old fit.

For a subset $J$ of the unsplit vertices, both source and fit now have entropies $h(J)$ with zero shares, $2+h(J)$ with one, and $2+h(J\cup\{i\})$ with both. Hence equal input profiles remain equal. At three vertices the full boundary has fitted difference $+1$ exclusively at the total set and the punctured boundary has difference $-1$ exclusively at the missing facet (use the vertex opposite that facet as the middle of the path). In each case the exceptional set contains the ordinary vertex being split. The entropy formulas move the discrepancy to exactly the new exceptional set containing both shares. Iteration treats every terminal size without enlarging any one symbol. A signed unit difference supported at just the total set or at just one co-singleton has $a_K=c_K=\pm1$.

Reverse the contractions and adjoin constant symbols outside $A$. The resulting fitted difference $g_A$ has atoms only on subsets of $A$, with $a_A=\pm1$. On the free connected-nonface coordinates the matrix with columns $g_A$ is triangular in a size ordering, with units on its diagonal. Hence these differences form an integral basis.

Finally $M$ commutes with independent products, where each vertex reports the tuple of its component symbols. Any feasible joint law projects to feasible component laws. Its total entropy is bounded by the sum of their maximal entropies, attained by the independent product of the individual fits. Taking products of witness pairs and exchanging the two sources realizes arbitrary integer combinations. Conversely every fitted entropy of a uniform binary linear source is integral.

## Positive inputs and one fixed input profile

**Strict positivity.** On the coordinates of a witness support $A$, mix each linear source with the same uniform law on the entire quaternary product, with mixing weight $\delta$. For any marginal, if its ambient alphabet has size $m$ and the projected linear support has size $s$, the mixture has mass $(1-\delta)/s+\delta/m$ at $s$ points and $\delta/m$ at the other $m-s$. Thus the two sources have identical sorted probability lists for every marginal, for every $\delta$. They are positive for $\delta>0$. Outside $A$ use singleton alphabets or append independent uniform symbols. Fits factor there by the entropy bound for independent products, since the source marginal on each face is the product of the active marginal and the independent outside symbols.

The fitted law varies continuously along this segment, including its endpoints. Indeed any convergent subsequence of fits at parameters tending to $\delta_0$ has a feasible limit there. Starting from the fit at $\delta_0$, interpolate toward the source at the appropriate endpoint 0 or 1 to get feasible competitors at the nearby parameters, converging to that fit. Continuity of entropy and uniqueness identify the subsequential limit. Hence the top atom of the paired difference varies continuously from $\pm1$ at 0 to 0 at 1. Each target magnitude strictly between zero and one differs from the initial magnitude, so an interpolating parameter is strictly positive. In particular positive inputs realize every top coefficient between 0 and $1/2$, with either sign by exchanging the pair. All other nonzero atoms remain supported on subsets of $A$.

Given $g\in W$, match its connected-nonface atoms in **decreasing** order of size. At each $A$ use sufficiently many independent copies of a positive pair to realize exactly the remaining real coefficient at $A$. A zero residual needs no new copy. This leaves previously matched coefficients unchanged. After finitely many steps the free coordinates agree, hence all coordinates agree. The products remain positive, and their marginal probability multisets still agree. This proves exact real attainability without taking a closure.

**Explicit positive witnesses on all proper marginals.** For every $k\ge3$ prescribe the full simplex boundary. Split the first symbol of the triple into $k-2$ additive shares (the first $k-3$ are independent uniform, the last makes their sum equal the original symbol). The two resulting code sources have dimension $2k-3$ in $2k$ bits. For the first source the three repeated-bit equalities of the original triangle become three independent parity checks after summing the shares. Each is visible on a proper marginal: the first two involve the shares and at most one other symbol, and the third involves only the two other symbols. For the second source the fitted dimension is $2k-2$ by the splitting argument.

Mix each source with uniform noise of weight $\delta=1/32$. Both inputs are strictly positive rational laws with identical marginal probability multisets. In any fit of the first, each of the three parity checks now has failure probability $1/64$. Taking these three syndrome bits and $2k-3$ complementary linear coordinates bounds the total entropy above by $2k-3+3H_2(1/64)$. Mixing the original second fit with the uniform law gives a feasible entropy of at least $2k-2+2\delta$ by concavity. The integer comparison $64^{64}<2^8 63^{63}$ gives $H_2(1/64)<1/8$. Thus the second fitted total entropy exceeds the first by **more than $11/16$ bit** in every arity, with all proper fitted entropies equal.

**A parallelotope in one fiber.** Attach the same flag $(F,D)$ to the symbols at each vertex of a connected witness $A$. Take $F$ Bernoulli with parameter $t\in[0,1]$ and $D$ independent Bernoulli with entropy $1-H(F)$, which exists by continuity. Given the flag, use the first source of the pair for $F=0$ and the second for $F=1$. Every input entropy on a set meeting $A$ equals its original common entropy plus one bit; the input profile is constant in $t$. Every fit must have matching flags along edges in $A$, hence throughout $A$. Its conditional laws on the positive-probability flag values satisfy the corresponding original marginal constraints, and the flagged mixture of their fits attains the sum of the conditional upper bounds. Thus the output traces the entire segment between the two fitted profiles with one common flag bit added on sets meeting $A$. This argument includes deterministic $F$.

Independently combining one such flagged component for each basis vector gives, at one fixed profile, a parallelotope with those basis vectors as edges. If the dimension is zero take the trivial singleton. In this fixed-profile statement the output set is bounded by the sum of the fixed singleton entropies. The unbounded set $W$ in Theorem 1 is obtained as the input profile varies. Fixing the entire multiset of joint probabilities on one finite alphabet would leave only finitely many relabelings of its cells and hence finitely many fits. The spectral matching in the positive-input assertion is between the two inputs of each pair.

**Corollary (all universal linear equalities).** In the space of pairs $(h,k)$ the affine hull of $\{(h(P),h(M(P)))\}$ is given by $k|_\Delta=h|_\Delta$ and by the vanishing of the disconnected atoms of $k$. Indeed the span of actual pairs contains $\{0\}\times W$ by subtraction. Its projection to the input space is surjective, since one common bit on any nonempty $A$, with constants elsewhere, realizes $u_A$. The displayed conditions have kernel $W$ over that projection. The zero pair is realized.

## Which individual coordinates survive?

A join tree on the maximal faces is a tree in which the faces containing each vertex form a connected subtree. Trees for disjoint components may be linked by empty separators. We use the classical equivalence with chordality of the primal graph and conformality (every clique is a face). [Beeri, Fagin, Maier and Yannakakis, *On the Desirability of Acyclic Database Schemes*](https://doi.org/10.1145/2402.322389)

Condition 2 in Theorem 2 is the classical Asmussen–Edwards criterion for collapsibility of a hierarchical log-linear model onto a margin. Join-tree fits are also classical for decomposable models. We give the entropy proofs, including zero cells, and then prove necessity for determination from the entropy profile using equal-profile witnesses. [Asmussen and Edwards, *Collapsibility and response variables in contingency tables*](https://doi.org/10.1093/biomet/70.3.567), [Darroch, Lauritzen and Speed, *Markov fields and log-linear interaction models for contingency tables*](https://doi.org/10.1214/aos/1176345006)

Suppose the boundary condition in Theorem 2 holds and let $q=M(P)$. For each outside component $C$ let $B_C\subseteq J$ be its neighbor set. Any feasible replacement law on $J$ for the induced problem has the same marginal on $B_C$ as $q$, including when $B_C$ is empty. Extend the replacement by independently drawing each $C$ conditionally on $B_C$ from the kernel of $q$. A face meeting the outside touches only one such component and its part in $J$ is contained in $B_C$. Thus the extension preserves all face marginals. Its entropy is the replacement entropy plus $\sum_C H_q(C\mid B_C)$. The chain rule and conditioning bound give $H_q(V)\le H_q(J)+\sum_C H_q(C\mid B_C)$. Maximality therefore forces $q_J$ to be the induced maximum-entropy fit.

For a join tree on $J$, root the tree at one face and attach each new face $F$ to its previously attached parent by conditional independence given its separator $S=F\cap F_{\rm parent}$. Running intersection identifies $S$ with its intersection with the entire previously attached set. The chain rule gives the upper bound obtained by adding $H_P(F)-H_P(S)$, and the conditional product attains it at every step. Therefore
$$
 H_q(J)=\sum_F H_P(F)-\sum_{FF'\ {\rm tree\ edge}}H_P(F\cap F').
$$
For $J=\varnothing$ the empty sum is zero.

For necessity, in each construction below all unused vertices are constant, so the feasible laws restrict exactly to the indicated complex.

* If a clique of $G[J]$ is not a face, take one minimal under inclusion. Its induced complex is the full simplex boundary. The full-boundary witnesses differ by one bit at its total entropy, hence at $J$.
* If $G[J]$ has an induced cycle of length at least four, its induced complex has just the cycle edges as maximal faces. Partition the cycle into three nonempty consecutive blocks, duplicate one triangle symbol throughout each block, and use the full triangle witnesses. The edge equalities within blocks force identical symbols and the three crossing edges prescribe all three pairs. Again $J$ sees all active symbols.
* If the first condition holds and $B_C\notin\Delta$, conformality gives nonadjacent $u,v\in B_C$. Join them by a path with all internal vertices in $C$. Give $u,v$ the two endpoint symbols of the three-symbol path and duplicate the middle symbol throughout its interior. Each group of adjacent copies is forced equal and both endpoint–middle marginals are prescribed. No face sees both endpoints. Chords among the internal vertices or additional edges from an endpoint to the interior give the same constraints after duplication. Thus the true fit is exactly the path fit with duplications, and $J$ observes just its endpoints.

These three cases prove Theorem 2. For determination of the entire profile, Theorem 1 says that each connected subset must be a face. This is equivalent to each component of $G$ being a face, or to the maximal faces being pairwise disjoint.

## Simultaneous ambiguity of connected information

Write $n=|V|\ge3$, $K_j(P)=H(M_j(P))$ for the total fitted entropy using all marginals of size $j$, and $I_j(P)=K_{j-1}(P)-K_j(P)$ for $2\le j\le n$. These are the connected informations of Schneidman, Still, Berry and Bialek. They are nonnegative and sum to $\sum_i H(X_i)-H(X_V)$. [Schneidman et al., *Network Information and Connected Correlations*](https://doi.org/10.1103/PhysRevLett.91.238701)

**Theorem 3.** The possible simultaneous differences $(I_j(P)-I_j(Q))_{j=2}^n$ at equal complete input entropy profiles are exactly the zero-sum hyperplane. Uniform binary linear inputs realize its entire integer lattice. Strictly positive inputs having identical marginal probability multisets realize the entire real hyperplane. There exists a single Shannon profile for which the intermediate fitted total entropies $(K_2,\ldots,K_{n-1})$ contain a translate of the entire unit cube.

To change just $K_j$, use the full-boundary pair on $k=j+1$ active vertices, splitting one original symbol into $k-2$ shares as in the explicit positive construction. Outside symbols use singleton alphabets. Orders at least $k$ prescribe the entire active law. At order $k-1$ the discrepancy is one bit. At each order $i<k-1$ a marginal missing a share consists of independent uniform shares independent of its observed unsplit symbols. A marginal containing all shares at such an order contains no unsplit symbol and is uniform. Thus the lower-order marginals of the two inputs agree up to relabeling the unsplit pair's individual symbols: those two symbols in either law are two fair two-bit symbols sharing one bit. Their fitted total entropies agree. The same relabeling works after mixing each active source with uniform noise, since relabeling preserves the uniform law. Along this strictly positive interpolation the only possible discrepancy is at $j$, where continuity gives every magnitude in $(0,1)$ and zero. Independent products and exchanging a pair realize every real difference of the intermediate $K_j$, and the unperturbed pairs give the integer lattice. The passage to the $I_j$ is the integral first-difference isomorphism onto the zero-sum hyperplane, since the two endpoint entropies $K_1,K_n$ are fixed by the input profile.

For the unit cube use one compensated common flag on each active witness, as in the fixed-profile construction above. At every intermediate order the constrained graph on the active vertices is complete, so the fit decomposes conditionally on that flag. The difference of endpoints is exactly the $j$th unit vector. Independent products give the claimed cube. Each assertion concerns differences or a bounded translate; individual connected informations remain nonnegative.

## Sources and verification

Csirmaz's Claim 39 and Lemma 40 give the necessary conditional independences. For the facet family $\mathcal F$ and source $P$, the maximizing law $\hat\eta$ in his feasible set $\Upsilon_{\mathcal F}$ is precisely $M(P)$. After Lemma 40 he asks for “two distributions with the same entropy profile” whose fitted profiles differ. Theorem 1 gives the exact range of differences for these actual fits. Optimization over almost-entropic vectors subject only to marginal *entropies* is a distinct operation described by Boege. The status of inequalities obtainable by iterating MAXE versus the copy lemma is independent of the conclusions here. [Csirmaz](https://arxiv.org/abs/2509.12439v2), [Boege, *Maximum entropy principle, Copy lemma and information inequalities*](https://tboege.de/blog/2025/09/Maximum-entropy-principle--Copy-lemma-and-information-inequalities/)

The Markov-field atom equations and the join-tree identity provide the upper restrictions. The paired finite distributions show their sharpness even after fixing every input entropy. The theorem concerns both probability laws and entropy vectors, without requiring a description of the nonlinear boundary of the entropy region. [Yeung et al.](https://arxiv.org/abs/1608.03697), [Beeri et al.](https://doi.org/10.1145/2402.322389)

Martin et al. proposed estimating the order decomposition using marginal entropies and proved exact agreement for certain parity systems. Theorem 3 describes the ambiguity in recovering the distribution-based order decomposition even with all subset entropies available. [Martin et al., Eqs. (8)–(10)](https://doi.org/10.1038/s41598-017-06208-w)

The proofs apply in all finite arities. The accompanying standard-library scripts check the finite witnesses by binary elimination and by direct enumeration, respectively. To reproduce them, run the following commands in this directory.

    python3 -E -B -O verify.py
    python3 -E -B -O independent.py
