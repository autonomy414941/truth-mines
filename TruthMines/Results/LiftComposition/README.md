# Locality and vertex space in quantum alphabet reduction by edge replacement

Can a quantum analogue of proof composition replace every two-variable predicate by local tests of two shared blocks and a private proof, retaining a constant decision gap? This is the incidence pattern in [Dinur's composition, Definitions 2.2 and 5.1 and Lemma 1.8](https://www.cs.toronto.edu/~toni/Courses/PCP/handouts/pcp-dinur.pdf#page=17). Generic alphabet reduction is discussed in [Bafna, Nguyen and Zhang, §2.6](https://arxiv.org/pdf/2610.04952#page=20).

We exhibit a pair of regular quantum constraint graphs. One has ground energy zero and the other has ground energy at least $1/88$. They have the same local port lists, size, degree $r$, alphabet and noncommuting exchange predicate. At constant qubit locality, a fixed replacement for this predicate fails as $r$ grows, **even at arbitrary block lengths**. Allowing a different replacement at every base edge changes the answer. At constant locality a linear number of vertex qubits is necessary in the worst case, and sufficient to distinguish these very examples. We give a tradeoff between locality and space that also covers the intermediate scales.

The lower bound assumes no encoding, decoding, consistency of prescribed marginals, efficiency or perfect completeness. It transfers any low-energy witness on the YES graph to a pure block product witness on the NO graph. The replacement at each base edge must be pulled back to both copies in both covers. A global compiler could recognize the two graphs. The result concerns a specific composition mechanism and leaves general quantum PCP, NLSS and the treatment of particular amplifier outputs open.

## The two covers

Let $r=2|R|$ for a nonempty finite set $R$. Take two copies of each vertex of $K_{r,r}$. Over each base edge $ij$ a bit $\tau_{ij}$ specifies whether its matching preserves or exchanges sheets. The edge from left vertex $i$ in sheet $s$ runs to right vertex $j$ in sheet $s\oplus\tau_{ij}$. All $2r^2$ edges have equal weight. Each endpoint has a $2r$-dimensional quantum alphabet. Every edge accepts antisymmetry, so rejection is the expectation of $(I+\mathrm{SWAP})/2$. These are noncommuting interactions. On powers of two this predicate uses the exchange of two blocks of $\log_2(2r)$ qubits.

The parallel cover has twist zero. The crossed cover splits each part in halves and twists exactly the edges from the first left half to the second right half. Its eight groups of $r/2$ vertices are arranged on a cycle, with all edges between consecutive groups. Passing to the crossed cover changes no local port list. Both are simple bipartite $r$-regular graphs. Disjoint repetitions can give arbitrarily large instances with each fixed choice of parameters.

## The finite theorem

Put a register at every vertex and another, private register at each lifted edge. Use $m$ qubits per register after padding. Each base edge $ij$ has a distribution of tests. A test is an arbitrary positive contraction on $k$ distinct qubits among its two vertex registers and its private register, tensored with identity elsewhere. Shorter tests can be padded with spectator qubits. Edge weights are uniform. Local tests entirely inside one vertex register can be distributed among its incident edges. Auxiliary systems shared among the ports of a vertex can reside inside that register.

The distribution of tests is specified using a common random index $t$ with a finite law. This permits unrelated distributions on the base edges by taking their product as a joint law. For each $t$, vertex $i$ has a list of $h\ge1$ possible wire addresses. Its list can depend on $i,t$. Each edge can select any of the listed wires at either endpoint and any private wires. The selection and the effect may depend on **both** ports. At $h=m$, identity lists allow completely arbitrary edge-dependent locations. A small $h$ means there exists a coupling of the tests with short lists. The lists can change completely from one $t$ to the next.

**Transfer.** Every unit vector $\psi$ on the physical parallel cover admits unit vectors $u_a$, one per vertex and private block, with

$$
 H_{\rm crossed}\Big(\bigotimes_a u_a\Big)
 \le H_{\rm parallel}(\psi)
   + 4\cdot 3^k \sqrt{\frac{h\log 6}{r}} .                         \tag{1}
$$

Here $H(\cdot)$ denotes normalized energy. There can be arbitrary entanglement within a block. All logs without a base are natural. This also covers a mixed input by choosing a pure component with no higher energy.

**Attainment.** For integers $a,b\ge1$, let $r=2ab$ and $2^q=4b$. The very same covers admit an edge-dependent replacement with

$$
         m=h=aq,\qquad k=2q
$$

whose parallel energy is zero on some unit vector and whose crossed energy is at least $1/88$ on every unit vector. One test per edge suffices.

Both statements and the logical separation are in [`Claim.liftGap`](Statement.lean), proved by [`liftGap`](Solution.lean). The definitions of [the covers and the exchange energies](Statement/Graphs.lean) and [the physical qubit effects and global matrix elements](Statement/Local.lean) are independent of the proof. The results below about rates and the limits of the model interpret these finite inequalities.

### Consequences and limitations

If the ground energy on the physical NO instance exceeds that on the YES instance by $\gamma>0$, then

$$
            r\gamma^2 \le 16\cdot 9^k h\log 6.                   \tag{2}
$$

This argument allows any completeness threshold. In particular, for each fixed positive gap the following consequences hold.

* If a fixed predicate has a single replacement repeated across edges, couple its term index identically. Then $h=k$ suffices for $k\ge1$, however many wires are used across all terms or how large the private proof. Thus $k=\Omega(\log r)$. On powers of two the original exchange, the case $a=1$ of attainment, meets this order. The same lower bound holds when the endpoint locations vary with the vertex and term alone.
* With arbitrary port dependence, take $h$ to be an upper bound on the active vertex length, padding only the registers to accommodate larger private systems. Constant locality requires $h=\Omega(r)$. This rules out even vertex length polynomial in the original $\log_2(2r)$ qubit count at constant locality. Attainment with $b=1$ uses $r$ qubits per vertex and 4-local interactions of physical degree two.
* More generally $k\ge\log_9(r/h)-O_\gamma(1)$. The attained ratios $r/h=2^{q-1}/q$ grow exponentially in $k=2q$. Thus locality has the right logarithmic order as a function of this ratio as it grows along the construction. We do not determine optimal constants.

The sign matters. A classical diagonal test can ask that the XOR of the vertex bits equal the crossed twist of the base edge. The sheet bits pass all tests on the crossed cover. The parallel optimum is $1/4$, since each rectangle with a vertex in each half of each part has odd parity and the all-zero assignment meets that bound. A two-sided assertion about the absolute difference of energies would be false.

## Logical proof

For the parallel cover, use a totally antisymmetric state on each sheet, taking the determinant of the matrix of basis rows and normalizing. Each exchange within a sheet changes sign.

On $N=4r$ registers of dimension $d=2r$, fix a unit vector $\psi$. Write $e_{ab}=\|(I+S_{ab})\psi\|^2/4$ for distinct vertices, and separately define $e_{aa}=0$. Write $C_{ij}=\sum_a |i\rangle\langle j|_a$. Direct expansion gives

$$
 Nd+\sum_{a\ne b}\langle S_{ab}\rangle
    =\sum_{i,j}\|C_{ij}\psi\|^2\ \ge\ N.
$$

Indeed each diagonal $C_{ii}$ counts occurrences of letter $i$, so its square dominates itself. Consequently $2\sum_{a,b} e_{ab}\ge N(N-d)$.

For a route through $b$, the word $S_{ab}S_{bc}S_{ab}=S_{ac}$ on distinct vertices gives $e_{ac}\le6e_{ab}+3e_{bc}$ by telescoping with alternating signs and using Cauchy. The inequality also holds with coincident vertices by the diagonal convention. Average independently inside each of the eight groups and average over initial group. Write $D_j$ for the resulting rejection at directed cyclic offset $j$. The crossed cost is $D_1$. Symmetry gives $D_{-j}=D_j$. The route inequality gives

$$
     D_0,D_2\le 9D_1,\qquad
     D_3\le 6D_1+3D_2,\qquad D_4\le 9D_2.
$$

Thus $\tfrac14\le N^{-2}\sum e_{ab}=\frac18\sum_{j=0}^7D_j\le22D_1$.

## A replacement attaining the tradeoff

Index the vertices of each part by a half, a group in a set $I$ of size $a$, and an internal label in a set $R$ of size $b$. Put $a$ lanes of $q$ qubits at each vertex. All lists are the identity. For an edge from left group $i$ to right group $j$, use lane $j$ on the left and lane $i$ on the right. Check antisymmetry between them. The same rule applies on either sheet in either graph. Ignore the private registers.

For each pair $(i,j)$ the selected lanes form a full copy of the corresponding smaller cover of degree $2b$ with alphabet $2^q=4b$. The $a^2$ copies partition both the active lanes and the edges, preserving all twists. Each active physical qubit has degree $2b$. Take the tensor product of the smaller YES witnesses. For NO, fix the computational basis indices of all registers outside one cell. Apply the homogeneous lower bound for that smaller cover to the remaining vector, with the right side scaled by its squared norm. Summing over the fixed indices proves the bound for the cell, even for a witness entangled across the cells. The overall energy is the average over cells.

## From physical effects to readout costs

Write each physical block in coordinates of a fixed rank-one measurement. Concretely, the analysis matrix of the measurement is an isometry $W$ with rows the measurement bras. Its range $S\subseteq\mathbb C^X$ is the physical Hilbert space in these coordinates. The alphabet $X$ can be padded. The global wavefunction lies in the tensor product of the block subspaces. The slice condition in the auxiliary definition is equivalent since the orthogonal range projections on different factors commute and their product is the tensor product projection.

For local measurement outcomes $x,y,z$ at the two vertices and their private block, write the edge energy as the expectation of the real score

$$
  h_{ij}(x,y,z)=\mathbb E_{t\sim\mu}
  f_{ijt}\big(A_{it}(x),B_{jt}(y),z\big),\qquad
  |f_{ijt}|\le M,\quad A_{it},B_{jt}:X\to U .
$$

This specifies the operator by compressing the diagonal score to the block subspaces. Scores can have either sign. Compressions of different diagonal matrices to one subspace need not commute. The readout maps for one vertex at fixed $t$ are shared by its incident edges. Identity readouts always work with $U=X$. Take $|U|\ge2,\ M>0$.

Use the six-outcome measurement of a uniformly random single-qubit Pauli axis and its sign on each physical qubit. Its row for the eigenstate $v$ is $\langle v|/\sqrt3$. The dual matrix is $D_v=3|v\rangle\langle v|-I$, of trace one and trace norm three. The identity

$$
       \sum_v \tfrac13\langle v|\rho|v\rangle D_v=\rho
$$

follows by checking $I,X,Y,Z$. Tensor it over the measured qubits. By linearity on matrix units this works for arbitrary entangled inputs. For a term $0\preceq F\preceq I$ on at most $k$ qubits, use $\operatorname{Tr}(F\bigotimes D_v)$ on its support. The score has absolute value at most $3^k$. Spectators disappear by trace one. Thus these coordinates describe actual local effects, including non-Pauli effects, term by term.

Taking $A_{it}$ and $B_{jt}$ to report the outcomes at the listed addresses gives $|U|=6^h$ and $M=3^k$. We prove transfer with error $4M\sqrt{\log|U|/r}$ in these coordinates.

## Why private auxiliary registers do not restore the gap

Perform the fixed block measurements in thought. This produces an ordinary joint distribution on outcomes. Any marginal on one block after fixing outcomes on other blocks is a mixture of the outcome laws of legal unit vectors. Fixing the entire complement gives the normalized slice, and fixing less gives the weighted mixture. In particular, the minimum over legal vectors of any one-block linear cost is at most its conditional expectation. This fact avoids using measurement outcomes themselves as physical assignments.

Here is the basic estimate. For $A$ a finite readout, $Y$ an arbitrary other observation, a score $|f|\le M$, and $\delta>0$, let $A'$ be an independent copy of $A$. Then

$$
 \delta\big(\mathbb E f(A',Y)-\mathbb E f(A,Y)\big)
 \le H(A)-H(A\mid Y)+\delta^2 M^2.                    \tag{3}
$$

For each positive-probability outcome of $Y$, put $p=P(A=a\mid Y)$, $q=P(A=a)$. For each $a$ use

$$
 \begin{split}
 \delta f(q-p)&\le(\sqrt p-\sqrt q)^2+\tfrac12\delta^2 M^2(p+q),\\
 (\sqrt p-\sqrt q)^2&\le p\log(p/q)-p+q .
 \end{split}
$$

The second line follows from $\log x\le x-1$ applied to $\sqrt{q/p}$ for $p>0$, with the usual zero-mass convention. Now sum and average. Neither estimate depends on the alphabet of $Y$.

Choose the cheaper sheet, keeping the marginal induced by the original joint state. Name the left outcomes $X_i$, right outcomes $Y_j$ and private outcomes $Z_{ij}$. At stage $j$, separate the entire column

$$
       C_j=(Y_j,(Z_{ij})_i)
$$

from all the left systems. Use the potential $\sum_i\mathbb E_t H(A_{it}(X_i))$ under the current conditional law. By (3) applied for each $i,t$, the increase in the sum of costs in the column after taking it independent of the left, multiplied by $\delta$, is bounded by the expected drop of this potential on observing $C_j$, plus $r\delta^2M^2$.

To implement that independent column, hold the current left marginals fixed and integrate them into the scores. Inside the column run the same argument with centre $Y_j$, readouts $B_{jt}$ and successive leaves $Z_{ij}$. Before revealing each leaf, choose a legal vector for it minimizing its linear cost against the current right marginal, or just doing no worse than its own present marginal. Its cost is now unary in $Y_j$. Reveal the leaf and retain a positive-probability branch doing at least as well as the average of the **whole** new cost times $\delta$ plus the new right potential. Include the previously fixed unary costs in this average. They are preserved in expectation by conditioning. After all leaves, select a legal right vector for their total cost. The initial right potential is at most $\log |U|$ and the final potential is nonnegative. The extra price on the scale multiplied by $\delta$ is at most $\log |U|+r\delta^2M^2$.

Now freeze those column vectors. Their contribution is unary in the left variables. Observe the original column $C_j$ in the current distribution and keep a positive-probability branch for which the whole new scaled cost plus left potential is no larger than its average. The column vectors are chosen **before** this observation. The inner procedure used only the current column law for its existence proof, so its selected outcomes place no restrictions on the outer branch. Iterate. Finally minimize all unary left costs separately by choosing legal left vectors. The two potential budgets and the two sums of quadratic errors give total increase at most

$$
      \frac{2r\log |U|+2r^2\delta^2 M^2}{\delta}.
$$

Divide by $r^2$ and take $\delta=\sqrt{\log |U|/r}/M$. Place the selected vector for each vertex or private block on both its lifts. The resulting product assignment has exactly the same average on every matching of the base edges. This gives the claimed error of $4M\sqrt{\log|U|/r}$, proving (1) for the Pauli measurement.

## Relation to prior results

* [Dinur](https://www.cs.toronto.edu/~toni/Courses/PCP/handouts/pcp-dinur.pdf#page=17) applies a tester to each robustized predicate and takes the union of equally sized edge gadgets. Definition 2.2 also asks for an extension of every satisfying assignment. Here the uniform obstruction uses only that the same predicate receives the same gadget. It drops the extension guarantee and allows fully quantum proofs and tests. Even the more flexible port-dependent rule has a quantitative lower bound.
* [Bafna, Nguyen and Zhang, §2.6 and footnote 15](https://arxiv.org/pdf/2610.04952#page=20) describe the difficulty of generic alphabet reduction using a product of GHZ states. They also note that in their amplification the alphabet is at least exponential in the degree, avoiding a direct high-degree product approximation. Our pair has logical alphabet $2r$. We compare the two ground values after replacement, allowing arbitrary physical states in both cases. No distinguished entangled state has to survive. For the related amplification program see also [Bergamaschi, Metger, Vidick and Zhang](https://doi.org/10.4230/LIPIcs.CCC.2026.15). Neither paper requires that its amplified outputs include these covers.
* [Brandão and Harrow, product-state approximation](https://arxiv.org/abs/1310.0017), Theorems 3, 6 and 8, treat pair marginals. At the block level our tests are on triples and the private blocks have degree one. Even grouping the private registers into their right column leaves a two-body bound depending on the full column dimension. The factors in Theorems 3 and 8 include $d^2\log d$ and $d^4\log d$ respectively, with $d$ the local dimension. At the qubit level the tests may have higher arity and need no lower bound on qubit degree. Corollary 11 concerns a computationally efficient degree-increasing map under specific dimension and energy hypotheses. The present tradeoff is unconditional for a local substitution rule. Our conditioning step is closely related to their bipartite self-decoupling lemma (Lemma 21).
* [Brandão and Harrow, local-measurement de Finetti theorem](https://arxiv.org/abs/1210.6367), Theorem 1(1), already provides a short route to a **uniform** decision obstruction once the logical pair is given. Symmetrize the columns of the cheaper sheet. The marginal of all left systems and a single column is then $r$-extendible. Use the channels sampling $i,t$ externally and reporting $A_{it}$ on the left, and the entire fixed column measurement on the right. A separable state across this cut approximates the average score to $M\sqrt{2\log|U|/r}$. A good component can be repeated on both covers, retaining each right column as one block. This argument requires column symmetry of the objective. For arbitrary ports even a unary term can demand a different bit from each named column. Symmetrization then changes the cost. The tradeoff proved here allows arbitrary base-edge matrices and wire choices from the lists, retains every edge with its given weight, separates the private systems as well, and matches the dependence on vertex space at fixed locality by a construction on the same graphs.
* [Anshu and Nirkhe's four-local example](https://anuraganshu.seas.harvard.edu/sites/g/files/omnuum6156/files/anshu/files/bh_4local.pdf) uses the square of a sparse pair Hamiltonian. Its overlapping products can involve several pairs of vertex blocks, reusing the same pair in many products. High qubit degree alone would not justify the estimate here. Our product is over entire blocks. For a simple limit on the conclusion, put a dedicated Bell pair at each base edge on each sheet and test the corresponding two qubits. This uses $h=r$. The unrestricted cost is zero and any vertex product costs at least $1/2$, on either graph.
* The [local Pauli shadow formula](https://arxiv.org/abs/2002.08953) and the [qudit exchange predicate of Quantum Max d-Cut](https://igorklep.codeberg.page/files/d-QMC.pdf), up to normalization, are standard. The complete-graph values are known. The logical proof here includes the needed finite estimate and the comparison on the cycle.

The theorem leaves open rules that depend on the global twist, link several private proofs, involve more than two vertex blocks, or change the graph altogether. It also leaves open an a priori constant outer degree independent of the alphabet. In a family of amplification steps with growing degree it constrains a uniform locality bound across the family. A step with locality growing with the degree followed by a different locality reduction is outside this obstruction.

## Proof map

The determinant witnesses are in `Parallel`. The complete-graph estimate and the cycle comparison use `Pair`, `Casimir`, `Cycle` and `Connected`. The readout proof starts at `Readout`, uses the finite entropy API of `TruthMines.Core` in the two selections, and ends at `Transfer`. The Pauli reconstruction, spectator identities and passage back to a literal product of qubit blocks are in `Frame`, `Analysis`, `Shadow`, `Wires`, `Compile` and `Qubits`. For attainment, `Exchange`, `Packing`, `Panel` and `Grid` implement the physical checks. `Sections`, `Assemble` and `Attain` decompose their energy and apply the same logical bounds to each cell.
