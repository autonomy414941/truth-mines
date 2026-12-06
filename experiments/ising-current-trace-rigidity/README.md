# What Ising spins determine about double-current connectivity

Let a finite zero-field ferromagnetic Ising model be observed on labeled vertices. We ask which connection probabilities of two independent random currents are fixed by the joint spin distribution on those vertices, even if the graph has hidden vertices. There are two different answers. For a *given pair-interaction spin law*, its whole sourceless current partition is identifiable exactly when its interaction graph is triangle-free. Across *all terminal spin laws*, the identifiable expectations are exactly the linear combinations given by source switching. Both assertions concern actual positive ferromagnetic realizations and allow arbitrary nonlinear reconstruction from the full marginal.

## Reusable core & next barrier

Replacing a three-edge star by its spin-equivalent triangle changes an arbitrary exterior partition observable by one explicit third difference, supported on three distinct exterior components. The coefficient is strictly positive. In particular every one-cluster probability increases weakly, and the two-point probabilities stay fixed for every admissible source set. The formula identifies the precise three-arm probability that a macroscopic estimate would have to control. In a homogeneous critical cubic box, observing every spin gives rigidity, while omitting one corner spin permits an exact ambiguity with a size-independent lower bound. A finite decoration at a bulk site gives an ambiguity proportional to the squared two-point function at every distance, with divergent spatial sum at the three-dimensional critical point. The latter uses two marked decoration vertices. With three independent rooted cubic boxes attached to the ports, all three probes can instead be taken far from the defect. Estimating the three-arm event for macroscopically separated probes in a single homogeneous cubic geometry, the three-dimensional critical exponents, and conformal invariance of the bulk scaling limit remain open here.

## Current notation and switching

All graphs are finite, with free boundary and finite positive couplings \(J_e\) (zero couplings are omitted, inverse temperature is absorbed in \(J_e\)). Disconnected graphs are allowed. The spin weight is \(\exp(\sum_{uv}J_{uv}\sigma_u\sigma_v)\). A current \(n\) assigns an integer \(n_e\ge0\) to each edge, has odd-degree set \(\partial n\), and weight \(w(n)=\prod_e J_e^{n_e}/n_e!\). Write \(Z_G(S)=\sum_{\partial n=S}w(n)\) and \(r_G(S)=Z_G(S)/Z_G(\varnothing)=\langle\prod_{x\in S}\sigma_x\rangle_G\). The last identity follows by expanding the exponential and summing each spin. The even moments together with the vanishing odd moments determine the entire spin law on the marked set by Fourier inversion.

Fix an even set \(F\) of visible vertices with \(Z_G(F)>0\). Write \(\mathbf P_G^{F,0}\) for the independent pair with sources \(F,\varnothing\). Its partition is connectivity in the support of \(n_1+n_2\), restricted to the indicated vertices. For a partition \(\pi\), let \(e_D(\pi)\) be 1 if each block meets \(D\) evenly, and 0 otherwise. Write \(\triangle\) for symmetric difference of sets. The unnormalized law of the union with sources \((S\triangle D,D)\) is the unnormalized law with sources \((S,\varnothing)\) multiplied by \(e_D\), for any observable of the union. Indeed, fix the sum and label its edge copies. Allocating copies to the second current gives the binomial factors in the product weight. Flipping allocation along a subgraph with boundary \(D\) bijects allocations in which the second current has boundary zero with allocations in which it has boundary \(D\). Such a subgraph exists precisely when \(e_D=1\), by pairing vertices along paths in the components. In particular
\[
  \mathbf E_G^{F,0} e_D=\frac{r_G(D)r_G(F\triangle D)}{r_G(F)}.                 \tag{1}
\]

## The star–triangle difference

Take three ports \(a,b,c\). On the triangle write \(x,y,z\in(0,1)\) for the hyperbolic tangents of the couplings on \(ab,bc,ca\), respectively. Put \(h=1+xyz\). The normalized source weight \(r_{ab}=(x+yz)/h\), and cyclically, follows by summing odd-edge subsets with that boundary. Use a star with edge tanhs \(u_a=\sqrt{r_{ab}r_{ca}/r_{bc}}\), and cyclically. These lie in \((0,1)\), since \(r_{bc}-r_{ab}r_{ca}=y(1-x^2)(1-z^2)/h^2>0\). Both pieces have the same source ratios \(r_D\) on the ports. Their boundary spin weights are proportional pointwise. Either replacement therefore preserves the entire exterior spin law.

Define the signed measure \(L\) on the five port partitions. Its masses are \(1\) on the indiscrete partition, \(-1\) on each pair-plus-singleton, and \(2\) on the discrete partition. The difference in the normalized sourceless partition laws, triangle minus star, is \(\delta L\), where
\[
 \delta=\frac{xyz(1-x^2)(1-y^2)(1-z^2)}{(1+xyz)^3}>0.                         \tag{2}
\]
Indeed, by (1) their three pair-connection probabilities agree. These and total mass leave only the multiple of \(L\) determined by the all-connected event. On the star all edges have even multiplicity in each current. The three union edges are independently occupied with probabilities \(1-\operatorname{sech}^2 J_i=u_i^2\), so the triple probability is \(r_{ab}r_{bc}r_{ca}\). Each triangle current has all edges odd with probability \(xyz/h\), otherwise all even. If either current is odd, the triple is connected. Given that both are even, the three edges are independently occupied with probabilities \(x^2,y^2,z^2\). The triple probability is thus
\[
 1-\frac{1-x^2y^2-y^2z^2-z^2x^2+2x^2y^2z^2}{h^2}.
\]
Subtracting the star product gives (2). At \(x=y=z=1/2\) the probabilities are \(1/3\) and \(8/27\).

**Theorem (surgery with an arbitrary exterior).** Glue either piece \(K\) to a common exterior \(E\) at precisely the three ports. All sources and observed vertices lie in \(E\), possibly at the ports. Let
\[
 z_S=\sum_{D\subseteq\{a,b,c\},\, |D|\ {\rm even}} r_D Z_E(S\triangle D)
      = Z_{E\cup K}(S)/Z_K(\varnothing).
\]
Let \(\rho\) be the exterior partition including the ports and observations. When the port blocks are distinct, write \(\rho^{ij}\) for merging blocks \(i,j\) and \(\rho^{abc}\) for merging all three. Evaluate any real observable \(f\) after restriction to its observation set. Define
\[
 {\cal D}f(\rho)= f(\rho^{abc})-\sum_{ij=ab,bc,ca}f(\rho^{ij})+2f(\rho)
\]
there, and define it to be zero when any ports already communicate. With \(z_F>0\),
\[
 \mathbf E_{E\cup K_\triangle}^{F,0} f-\mathbf E_{E\cup K_Y}^{F,0} f
 =\frac{\delta}{z_F z_\varnothing}
 \sum_{\substack{\partial n=F,\ \partial m=\varnothing\\ n,m\text{ on }E}}
          w(n)w(m)\,{\cal D}f(\rho(n+m)).                                      \tag{3}
\]
The sum is zero if \(F\) cannot be sourced in the exterior alone.

*Proof.* Split the two currents at the interface, with piece sources \(B,D\) and exterior sources \(F\triangle B,D\). Divide the piece weights by \(Z_K(\varnothing)^2\). For \(B\triangle D=S\ne\varnothing\), \(S\) is a pair. With sources \((S,0)\) that pair must be connected. There are only two possible port partitions, and the probability of joining the third port is fixed by (1) applied to a cross pair. Thus the entire normalized port measure for sources \((S,0)\), including its mass \(r_S\) under our normalization, agrees. Switching with \(e_D\) gives agreement for \((B,D)\) as well. These sectors cancel separately for any exterior.

For \(B=D\), switch both the piece and the exterior. The resulting signed sum on piece partition \(\pi\), at fixed exterior partition \(\rho\) of an \((F,0)\) double current, acts on \(f\) as
\[
 \delta\sum_{\pi} L(\pi) f(\rho\vee\pi)
             \sum_{D=\varnothing,ab,bc,ca} e_D(\rho)e_D(\pi).
\]
Here \(\rho\vee\pi\) joins the port blocks as prescribed by \(\pi\). For three distinct exterior blocks only \(D=\varnothing\) remains. If precisely \(a,b\) are joined, the multiplier is \(1+e_{ab}(\pi)\). The coefficient at the unchanged partition is \(2-2=0\), and at the fully joined partition it is \(2-1-1=0\). With all ports joined, the observable is constant and \(L\) annihilates both constants and each \(e_D\). Division by the common normalization gives (3). \(\square\)

For the event that a nonempty set \(U\) is all in one cluster, \({\cal D}f\) is the indicator that *the blocks meeting \(U\) are exactly the three distinct port blocks*. Indeed fewer than three occupied port blocks give cancellation, and a further occupied block prevents all three mergers from succeeding (if \(U\) already lies in one block the difference is zero). Thus the surgery increases every one-cluster probability weakly for the same fixed source set. For the three ports themselves and \(F=\varnothing\) the increase is strict, since both exterior currents can be empty. This comparison concerns one-cluster probabilities; the all-separated event on the three ports increases by twice the change for the all-connected event, since its third difference is two on distinct port blocks.

There is also a formula entirely in terms of the triangle network. Let \(p=xyz\) and let \(S\) be the event that the three ports are separated in the union. On the triangle side \(S\) forces all three edges to carry zero in both currents, so its unnormalized configurations are exactly the exterior configurations surviving in (3). Since \(Z_{K_\triangle}(\varnothing)=(1+p)\prod_e\cosh J_e\), equation (2) gives \(\delta Z_{K_\triangle}(\varnothing)^2=p/(1+p)\). Consequently
\[
 \mathbf E_{E\cup K_\triangle}^{F,0}f-\mathbf E_{E\cup K_Y}^{F,0}f
 =\frac{p}{1+p}\,\mathbf E_{E\cup K_\triangle}^{F,0}
       [\mathbf 1_S\,{\cal D}f].
\]
In particular the increase in the all-connected port probability equals \(p/(1-p)\) times the **star-side** probability of \(S\), by applying the formula first to the all-connected event and then to \(S\) itself. In the corner application below this gives the change using just one partition probability of the original homogeneous box.

For any admissible \(F\), the increase for a one-cluster event is at most \(\delta\): its third difference is an indicator, and \(z_S\ge Z_E(S)\) for \(S=F,\varnothing\) by the empty-interface term. The sharp uniform upper bound over all exterior graphs, source sets, one-cluster events and positive triangle couplings is \(1/27\). Indeed, for \(s=(xyz)^{1/3}\), strict concavity of \(u\mapsto\log(1-e^{2u})\) on \(u<0\) gives \(\prod(1-x^2)\le(1-s^2)^3\), the product running over \(x,y,z\). Thus \(\delta^{1/3}\le s(1-s)/(1-s+s^2)\le1/3\), since \(s(1-s)\le1/4\). The isolated equal triangle with \(s=1/2\) attains the bound.

## Exact rigidity at a given pair-interaction law

**Theorem.** Let the visible spin law be the zero-field Ising model on the entire vertex set \(T\) of a simple graph \(H\), with a strictly positive finite interaction on each edge. Among *all* finite zero-field ferromagnetic graphs inducing that same visible law, the sourceless double-current partition of \(T\) has a unique distribution if and only if \(H\) has no triangle. In the triangle-free case the partition law is unique also for every admissible visible source set \(F\).

*Proof.* First identify the neighbors on the visible boundary of a hidden connected component. For two visible vertices \(i,j\), condition on all the other visible spins. In the graph obtained by deleting \(T\setminus\{i,j\}\), the conditional covariance of \(i,j\) is positive exactly when they are connected. To see this for any fixed pinning, use two independent replicas \(\sigma,\sigma'\). Given their disagreement set \(D\) and the common spins off \(D\), the first spins in \(D\) have the zero-field Ising law on \(D\) with doubled interactions. All fields and interactions across the cut cancel in the product weight. Half the conditional mean of \((\sigma_i-\sigma'_i)(\sigma_j-\sigma'_j)\), given \(D\) and the common spins, is therefore nonnegative, and is positive when \(i,j\) are connected in \(D\). This last assertion follows from the positive path term in the high-temperature expansion. The event that all remaining vertices disagree has positive probability. Taking expectations gives the covariance criterion, including its zero direction. This is also a special case of ferromagnetic faithfulness.

In the prescribed pair model this criterion is precisely adjacency in \(H\). Each hidden component's visible neighborhood is consequently a clique of \(H\); the same applies to each direct visible edge. If \(H\) is triangle-free these pieces have at most two ports. Collect all pieces with the same pair, including any direct bond, into one two-port network. One-port or detached pieces contribute only constants and cannot link different visible vertices.

For a two-port network \(Q\) its boundary spin weight is proportional to a single bond with \(\tanh J=r_Q(ij)\), by spin flip. This reduction also preserves the double-current trace in *every* exterior: the relative single-current sector masses at the ports are \(1,r_Q(ij)\). If either current has the pair as sources on \(Q\), a connecting path is forced. If both are sourceless the connection has probability \(r_Q(ij)^2\) by (1), just as on a single bond. These are the complete two-port partition laws in every sector. Gluing by summing matching sectors therefore preserves the visible partition for all \(F\). The reduced bond couplings coincide with the prescribed ones because the coefficients of \(\sigma_i\sigma_j\) in the log spin weight are unique. Conversely, if \(H\) contains a triangle, remove its three edges and use the equivalent star. Formula (3) gives a strict difference for the three vertices of that triangle with no sources. \(\square\)

## Which observables admit a universal spin formula?

Now release the hypothesis that the marginal on \(T\) is itself a pair-interaction model. Fix \(k=|T|\ge2\), even \(F\subseteq T\), and let \(\mathcal P_F\) consist of the partitions of \(T\) whose blocks each meet \(F\) evenly.

**Theorem.** For \(f:\mathcal P_F\to\mathbb R\), the following are equivalent.

1. Every two finite ferromagnetic networks with the same joint spin law on \(T\) and \(r(F)>0\) have the same \(\mathbf E^{F,0} f\).
2. For every admissible partition and every three distinct blocks of it, the third difference \({\cal D}f\) on those blocks vanishes.
3. \(f\) is a linear combination of \(e_A\) for even \(A\subseteq T\), with one basis function per class \(A\bmod\langle F\rangle\).

The dimension is \(2^{k-1}\) for \(F=\varnothing\) and \(2^{k-2}\) otherwise. In particular every universal recovery rule, however nonlinear, agrees on realizable data with a linear combination of the ratios (1).

*Proof.* For necessity take one unmarked hub for each block of an admissible \(\rho\), with separate labeled leaves for its members. Join three selected hubs by the star or triangle above at the benchmark \(x=y=z=1/2\). All pendant edges have \(\tanh J=t\in(0,1)\). Their parities for each current are fixed by their leaf sources. Since each block meets \(F\) evenly, both gadget currents are sourceless, independent of the pendants. The two networks have identical terminal spin laws at every \(t\). As \(t\uparrow1\), each pendant is occupied with probability tending to one: a sourced edge is forced and every other has probability \(t^2\). The signed difference of expectations tends to \({\cal D}f(\rho)/27\). This limit compares finite expectation differences that are identically zero under condition 1; no continuity of the reconstruction rule is assumed. In fact the difference is a polynomial of degree at most \(k-|F|\) in \(t^2\), so any violation has a witness in every open subinterval of \(0<t<1\).

In the vector space on formal admissible partitions, impose the relations \([\rho^{abc}]-\sum[\rho^{ij}]+2[\rho]=0\). Merging admissible blocks preserves their even source counts. By induction on the number of blocks, every class is spanned by partitions with at most two blocks. These are the cuts \(B\subseteq T\) with \(|B\cap F|\) even, taken modulo complement; the empty cut gives the indiscrete partition. Cut classes form the binary vector space \(F^\perp/\langle T\rangle\), identifying subsets with their indicator vectors. Its characters are \(\chi_A(B)=(-1)^{|A\cap B|}\) for even \(A\) modulo \(\langle F\rangle\): the parity pairing descends and has precisely these annihilators. On cuts, \(e_A=(1+\chi_A)/2\). These restrictions form a basis of all cut functions by character orthogonality and \(e_\varnothing=1\). By (1), every \(e_A\) has property 1, so it annihilates the relations. The spanning bound is attained, and any function satisfying 2 equals its unique expansion in this basis. Equation (1) completes the implications. \(\square\)

The physical witnesses in this necessity proof can even be finite *inhomogeneous nearest-neighbor subgraphs of the cubic lattice*. Replace each hub and its attached leaves by a tree of maximum degree three, with the gadget port at a leaf, and couple its edges with tanh \(t\). Bridge parities are fixed by the leaf sources on their far side; the two gadget parities remain empty. As before the trees coalesce in the limit. The triangle and star now have maximum degree three. To embed a subdivision in \(\mathbb Z^3\), put each vertex on a widely spaced horizontal line of sites \((10i,0,0)\), and give its incident edges distinct unit stubs in the directions \(+x,-x,-y\). The tips of all stubs have different \(x\)-coordinates. For each edge use its own positive height, rise vertically from the two tips and connect them via the row at \(y=2\) at that height. Paths intersect only at prescribed common vertices. Keep only the selected bonds. Replacing an edge of tanh \(s\) by a path of length \(\ell\) with tanhs \(s^{1/\ell}\) preserves its two-port response and trace, by the two-port proof above.

In particular the all-connected expectation is identifiable exactly when \(k-|F|/2\le2\). This is the maximum possible number of admissible blocks (pair the sources and isolate the others). If it exceeds two, merge to three blocks and the third difference equals one. The first sourceless ambiguity occurs at three marks, and the first all-source ambiguity at six. For six sourced leaves, two at each hub, all pendant bonds are forced: the triple gadget probabilities \(1/3\) and \(8/27\) are exact six-source all-connected probabilities already at finite couplings.

## Consequences at the three-dimensional critical point

**Deleting one observed spin.** Let \(H\) be a homogeneous nearest-neighbor free box \(\{0,\ldots,L\}^3\), \(L\ge1\), at any fixed inverse temperature \(0<\beta<\infty\), including \(\beta_c\), with unit bonds. Its full spin law determines its visible partition by triangle-free rigidity. Omit just the origin corner and replace its three incident edges by a triangle on their other endpoints. A unique \(v\in(0,1)\) satisfies \(v/(1-v+v^2)=\tanh^2\beta\), since the left side increases from zero to one with derivative \((1-v^2)/(1-v+v^2)^2\). Equation (3) applies with \(x=y=z=v\). Every spin correlation on the remaining box is preserved. The increase in the probability that the corner neighbors all communicate is at least
\[
                    \delta(v,v,v)\exp(-18\beta)/16>0
\]
uniformly in \(L\). Indeed \(z_\varnothing/Z_E(\varnothing)\le4\), since all correlations have modulus at most one. Each port has at most three neighbors after the corner is removed: two in the positive transverse directions and at most one farther along its axis. Deleting the at most nine exterior edges incident to the ports isolates all three. The probability both sourceless exterior currents vanish on these edges is the squared vacuum partition-function ratio of the deleted graph to \(E\); it is at least \(\exp(-2\cdot9\beta)\) by the spin sum with the same vertex set. The alternate realization is a finite defect of the homogeneous box.

**A spatially divergent ambiguity with identical critical bulk spins.** In a free cubic box with bulk root \(o\), attach one of the two benchmark gadgets by identifying \(a=o\), keeping \(b,c\) as auxiliary marks. On either graph the entire original bulk spin law is unchanged, since the normalized one-root spin weight of the decoration is constant. Even the joint law of the bulk and both auxiliary spins agrees across the two graphs. For each bulk vertex \(x\), including \(o\), the difference in the sourceless probability of a single cluster containing \(x,b,c\) is exactly
\[
             \frac{1}{27}\langle\sigma_o\sigma_x\rangle_{\rm box}^{\,2}.
\]
At a single attachment both currents restrict to independent sourceless currents on the two pieces, by parity and weight factorization. The event factors into \(x\leftrightarrow o\) in the box and triple connection in the gadget, giving the claim by (1). Along increasing free boxes the two-point function increases by the Griffiths inequalities and converges to its free-state value. The displayed formula thus passes to the limit of the finite-volume probabilities. In particular, at the nearest-neighbor critical point in \(d=3\) the discrepancy summed over \(x\) diverges. In that limit put \(G(0,x)=\langle\sigma_0\sigma_x\rangle_{\beta_c}\) in the unique critical state (Aizenman–Duminil-Copin–Sidoravicius, Theorem 1.2 and Corollary 1.4). The radius-\(R\) sum is exactly \(B_R/27\), where \(B_R=\sum_{\|x\|_\infty\le R} G(0,x)^2\) uses infinite-volume correlations. Duminil-Copin and Panis prove divergence in Theorem 1.8 and \(B_{16n}^2\ge c\log n\) for \(n\ge2\) in dimension three in Remark 1.9, equation (1.41). Taking \(n=\lfloor R/16\rfloor\) and using monotonicity in \(R\) gives a lower bound proportional to \(\sqrt{\log R}\) for large \(R\). This order of limits first exhausts the bulk box at fixed probe radius. Both statements concern currents with microscopic defect marks, and give no change of bulk spin exponents.

**Probes far from the defect.** More generally, glue three disjoint rooted free Ising graphs to the three ports of the benchmark, one root per port, and mark one vertex \(x_i\) in each graph. Write \(G_i\) for its isolated root-to-mark spin correlation. The spin laws on the union of all three graphs agree between the two realizations. Each rooted graph carries two independent sourceless currents, independently of the currents on the other graphs and on the gadget: the total number of odd vertices on each piece is even, and its only possible odd vertex is its root. The triple connection requires each probe to reach its root and the three ports to communicate. Its probability is \(G_1^2G_2^2G_3^2/3\) for the triangle and \(8G_1^2G_2^2G_3^2/27\) for the star. In particular the ratio is \(9/8\) whenever all three correlations are positive, even with the three probes arbitrarily far from the modification and one another in graph distance. For three copies of the critical cubic lattice, exhausting each box first, the sum of the differences over the Cartesian product of three radius-\(R\) boxes is exactly \(B_R^3/27\), with \(B_R=\sum_{\|x\|_\infty\le R}G(0,x)^2\). It grows at least as a constant times \((\log R)^{3/2}\). The joined graph has three cubic branches; this application concerns that geometry.

## Replay

Run each certificate with the standard Python interpreter.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O verify_cube.py
python3 -E -B -O independent.py
~~~

The cube check independently sums connected spanning weights on all induced subgraphs of the eight-site box. At squared bond tanh \(2/3\), it gives an exact corner gap of \(3703/55130625\) with identical pair probabilities.

Primary texts, the division of credit, and the scope of the literature search are recorded in [sources.md](sources.md) and [prior-work.md](prior-work.md). The independent derivations and objections are recorded in [audit.md](audit.md).
