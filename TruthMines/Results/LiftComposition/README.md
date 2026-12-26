# A decision obstruction to quantum alphabet reduction by edge replacement

A pair of regular quantum constraint graphs has the same alphabet, same degree, same number of vertices, same port labels and the same two-variable predicate. One has zero energy. The other has normalized energy at least \(1/88\). Replacing the edges by the same local tests of vertex blocks with private auxiliary systems makes their decision gap tend to zero.

This applies to the incidence pattern of the composition in [Dinur, Definitions 2.2 and 5.1 and Lemma 1.8](https://www.cs.toronto.edu/~toni/Courses/PCP/handouts/pcp-dinur.pdf#page=17), with quantum variables, quantum proofs and noncommuting tests. There is **no assumption about the encoding of a satisfying assignment**. A single low-energy witness on the entire YES instance suffices. Its entanglement and all the sizes of the private systems are unrestricted. Even a compiler with unlimited computation in designing its replacement can fail the decision requirement. This is a structural obstruction to generic quantum proof composition of this form. It leaves open the quantum PCP conjecture and reductions exploiting particular amplifier outputs.

## The two covers

Let \(r=2|R|\) for a nonempty finite set \(R\). Take two copies of each vertex of \(K_{r,r}\). Over each base edge \(ij\) a bit \(\tau_{ij}\) specifies whether its matching preserves or exchanges sheets. The edge from left vertex \(i\) in sheet \(s\) runs to right vertex \(j\) in sheet \(s\oplus\tau_{ij}\). All \(2r^2\) edges have equal weight. Each endpoint has a \(2r\)-dimensional quantum alphabet. Every edge accepts antisymmetry, so rejection is the expectation of \((I+\mathrm{SWAP})/2\). These are noncommuting interactions. On powers of two this predicate uses the exchange of two blocks of \(\log_2(2r)\) qubits.

The parallel cover has twist zero. The crossed cover splits each part in halves and twists exactly the edges from the first left half to the second right half. Its eight groups of \(r/2\) vertices are arranged on a cycle, with all edges between consecutive groups. Passing to the crossed cover changes no local port list. Both are simple bipartite \(r\)-regular graphs. Disjoint repetitions can give arbitrarily large instances with each fixed choice of parameters.

## Replacement and bound

Put a physical register at every vertex, including any local auxiliary space, and give each lifted edge its own further register. An edge may inspect both endpoints and its private register jointly. The same gadget on a given base edge is used on both sheets and in both covers. Different base edges may have different gadgets. Supports, numbers of terms, weights within a gadget, degrees, and internal entanglement of the physical blocks are unrestricted. Local checks within a vertex can be included in its incident gadgets. Ancillas for separate occurrences and consistency checks internal to a vertex can all reside in the vertex block.

Write each physical block in coordinates of a fixed rank-one measurement. Concretely, the analysis matrix of the measurement is an isometry \(W\) with rows the measurement bras. Its range \(S\subseteq\mathbb C^X\) is the physical Hilbert space in these coordinates. The alphabet \(X\) can be padded. The global wavefunction lies in the tensor product of the block subspaces. The slice condition in the formal definition is equivalent since the orthogonal range projections on different factors commute and their product is the tensor product projection.

For local measurement outcomes \(x,y,z\) at the two vertices and their private block, write the edge energy as the expectation of the real score
\[
  h_{ij}(x,y,z)=\mathbb E_{t\sim\mu}
  f_{ijt}\big(A_{it}(x),B_{jt}(y),z\big),\qquad
  |f_{ijt}|\le M,\quad A_{it},B_{jt}:X\to U .
\]
This specifies the operator by compressing the diagonal score to the block subspaces. Scores can have either sign. Compressions of different diagonal matrices to one subspace need not commute. The common law of \(t\) only couples the descriptions, for example by taking the product of all the term distributions. The readout maps for one vertex at fixed \(t\) are shared by its incident edges. Identity readouts always work with \(U=X\). Take \(|U|\ge2,\ M>0\).

**Theorem.** For any physical state of energy \(c\) on the parallel cover there is a single pure product assignment to all the blocks on the crossed cover of energy at most
\[
                  c+4M\sqrt{\frac{\log |U|}{r}}.            \tag{1}
\]
Here and throughout, log without a base denotes the natural logarithm. The complete claim in Lean specifies both covers through a common pair of twists witnessing the logical separation and the transfer for every physical replacement. The logical energies, physical witness and product cost all use the same normalization. The proof only needs pure input states. The same conclusion for mixed input follows by selecting a pure member of an ensemble with no larger cost.

### Ordinary qubit Hamiltonians

Use the six-outcome measurement of a uniformly random single-qubit Pauli axis and its sign on each physical qubit. Its row for the eigenstate \(v\) is \(\langle v|/\sqrt3\). The dual matrix is \(D_v=3|v\rangle\langle v|-I\), of trace one and trace norm three. The identity
\[
       \sum_v \tfrac13\langle v|\rho|v\rangle D_v=\rho
\]
follows by checking \(I,X,Y,Z\). Tensor it over the measured qubits. By linearity on matrix units this works for arbitrary entangled inputs. For a term \(0\preceq F\preceq I\) on at most \(k\) qubits, use \(\operatorname{Tr}(F\bigotimes D_v)\) on its support. The score has absolute value at most \(3^k\). Spectators disappear by trace one. Thus the preceding coordinates describe actual local effects, including non-Pauli effects, term by term.

* For a fixed predicate replacement repeated at each edge, use the same term index across all edges. Only outcomes on its support at each endpoint are needed. Then \(|U|\le 6^k\), with padding for \(k\ge1\). A decision gap \(\gamma>0\) entails \(r\gamma^2\le16\cdot9^k k\log6\). This forces \(k=\Omega(\log r)\) even with unbounded block lengths, arbitrarily entangled auxiliary systems and imperfect completeness. The same conclusion holds when the readout locations vary with the vertex and term but do not depend on the opposite port.
* For arbitrary port-dependent local terms and at most \(m\ge1\) qubits in each vertex block, return its entire outcome, padded to \(6^m\). The bound becomes \(r\gamma^2\le16\cdot9^k m\log6\), with **no bound** on private block length. Constant locality and constant gap therefore require \(\Omega(r)\) qubits per vertex in the worst case. In particular any vertex length polynomial in the number of original qubits still requires logarithmic locality in \(r\).

Both are applications of (1). The operator reconstruction just given and the asymptotic corollaries are paper calculations. The formal score theorem quantifies over all the subspaces, maps, laws and bounded scores themselves.

## Logical proof

For the parallel cover, use a totally antisymmetric state on each sheet, taking the determinant of the matrix of basis rows and normalizing. Each exchange within a sheet changes sign.

On \(N=4r\) registers of dimension \(d=2r\), fix a unit vector \(\psi\). Write \(e_{ab}=\|(I+S_{ab})\psi\|^2/4\) for distinct vertices, and separately define \(e_{aa}=0\). Write \(C_{ij}=\sum_a |i\rangle\langle j|_a\). Direct expansion gives
\[
 Nd+\sum_{a\ne b}\langle S_{ab}\rangle
    =\sum_{i,j}\|C_{ij}\psi\|^2\ \ge\ N.
\]
Indeed each diagonal \(C_{ii}\) counts occurrences of letter \(i\), so its square dominates itself. Consequently \(2\sum_{a,b} e_{ab}\ge N(N-d)\).

For a route through \(b\), the word \(S_{ab}S_{bc}S_{ab}=S_{ac}\) on distinct vertices gives \(e_{ac}\le6e_{ab}+3e_{bc}\) by telescoping with alternating signs and using Cauchy. The inequality also holds with coincident vertices by the diagonal convention. Average independently inside each of the eight groups and average over initial group. Write \(D_j\) for the resulting rejection at directed cyclic offset \(j\). The crossed cost is \(D_1\). Symmetry gives \(D_{-j}=D_j\). The route inequality gives
\[
     D_0,D_2\le 9D_1,\qquad
     D_3\le 6D_1+3D_2,\qquad D_4\le 9D_2.
\]
Thus \(\tfrac14\le N^{-2}\sum e_{ab}=\frac18\sum_{j=0}^7D_j\le22D_1\).

## Why private auxiliary registers do not restore the gap

Perform the fixed block measurements in thought. This produces an ordinary joint distribution on outcomes. Any marginal on one block after fixing outcomes on other blocks is a mixture of the outcome laws of legal unit vectors. Fixing the entire complement gives the normalized slice, and fixing less gives the weighted mixture. In particular, the minimum over legal vectors of any one-block linear cost is at most its conditional expectation. This fact avoids using measurement outcomes themselves as physical assignments.

Here is the basic estimate. For \(A\) a finite readout, \(Y\) an arbitrary other observation, a score \(|f|\le M\), and \(\delta>0\), let \(A'\) be an independent copy of \(A\). Then
\[
 \delta\big(\mathbb E f(A',Y)-\mathbb E f(A,Y)\big)
 \le H(A)-H(A\mid Y)+\delta^2 M^2.                    \tag{2}
\]
For each positive-probability outcome of \(Y\), put \(p=P(A=a\mid Y)\), \(q=P(A=a)\). For each \(a\) use
\[
 \begin{split}
 \delta f(q-p)&\le(\sqrt p-\sqrt q)^2+\tfrac12\delta^2 M^2(p+q),\\
 (\sqrt p-\sqrt q)^2&\le p\log(p/q)-p+q .
 \end{split}
\]
The second line follows from \(\log x\le x-1\) applied to \(\sqrt{q/p}\) for \(p>0\), with the usual zero-mass convention. Now sum and average. Neither estimate depends on the alphabet of \(Y\).

Choose the cheaper sheet, keeping the marginal induced by the original joint state. Name the left outcomes \(X_i\), right outcomes \(Y_j\) and private outcomes \(Z_{ij}\). At stage \(j\), separate the entire column
\[
       C_j=(Y_j,(Z_{ij})_i)
\]
from all the left systems. Use the potential \(\sum_i\mathbb E_t H(A_{it}(X_i))\) under the current conditional law. By (2) applied for each \(i,t\), the increase in the sum of costs in the column after taking it independent of the left, multiplied by \(\delta\), is bounded by the expected drop of this potential on observing \(C_j\), plus \(r\delta^2M^2\).

To implement that independent column, hold the current left marginals fixed and integrate them into the scores. Inside the column run the same argument with centre \(Y_j\), readouts \(B_{jt}\) and successive leaves \(Z_{ij}\). Before revealing each leaf, choose a legal vector for it minimizing its linear cost against the current right marginal, or just doing no worse than its own present marginal. Its cost is now unary in \(Y_j\). Reveal the leaf and retain a positive-probability branch doing at least as well as the average of the **whole** new cost times \(\delta\) plus the new right potential. Include the previously fixed unary costs in this average. They are preserved in expectation by conditioning. After all leaves, select a legal right vector for their total cost. The initial right potential is at most \(\log |U|\) and the final potential is nonnegative. The extra price on the scale multiplied by \(\delta\) is at most \(\log |U|+r\delta^2M^2\).

Now freeze those column vectors. Their contribution is unary in the left variables. Observe the original column \(C_j\) in the current distribution and keep a positive-probability branch for which the whole new scaled cost plus left potential is no larger than its average. The column vectors are chosen **before** this observation. The inner procedure used only the current column law for its existence proof, so its selected outcomes place no restrictions on the outer branch. Iterate. Finally minimize all unary left costs separately by choosing legal left vectors. The two potential budgets and the two sums of quadratic errors give total increase at most
\[
      \frac{2r\log |U|+2r^2\delta^2 M^2}{\delta}.
\]
Divide by \(r^2\) and take \(\delta=\sqrt{\log |U|/r}/M\). Place the selected vector for each vertex or private block on both its lifts. The resulting product assignment has exactly the same average on every matching of the base edges. This proves (1).

## Scope and comparison with the literature

* [Dinur, The PCP theorem by gap amplification](https://www.cs.toronto.edu/~toni/Courses/PCP/handouts/pcp-dinur.pdf#page=17), Definition 5.1, replaces each variable by a shared block, applies a tester to the robustized predicate at each edge, and takes their union with equal edge-gadget sizes. Definition 2.2 imposes an extension guarantee for every satisfying assignment. Here even this last condition has been dropped. For the repeated antisymmetry predicate the uniform replacement is exactly the analogous incidence rule. The vertex and proof systems are quantum, and we ask only for a normalized decision gap. The port-dependent version permits more variation. The result is unconditional and does not invoke computational efficiency or separation of complexity classes.
* [Bafna, Nguyen and Zhang, §2.6](https://arxiv.org/pdf/2610.04952#page=20) describe generic alphabet reduction as difficult and give the example of products of GHZ states. The obstruction here concerns the minimum over **all** physical states, even if no GHZ state, codeword, marginal, entanglement or local assignment is required to survive the replacement. It uses a pair of graphs and a decision test. A mere change of basis or hidden entanglement can defeat an argument based on invisibility of phase between two particular codewords. [Bergamaschi, Metger, Vidick and Zhang](https://doi.org/10.4230/LIPIcs.CCC.2026.15) discuss locality reduction in the amplification template. Neither paper requires that its particular amplified outputs include these covers.
* [Brandão and Harrow](https://arxiv.org/abs/1310.0017), Theorems 3, 6, 8 and §2.1.4, use conditioning to obtain product approximations and explain the implications for degree-increasing maps. Here the block dimension can be arbitrarily large, private blocks have degree one in the block hypergraph, and no high physical degree of every participating qubit is assumed. Applying a dimension-dependent two-body bound to the entire blocks would also lose the uniform-gadget consequence. Related [local-measurement de Finetti bounds](https://arxiv.org/abs/1210.6367) motivate tracking only readouts. The proof uses two successive conditionings which charge only the entropy of an endpoint readout, retain every edge, and give one assignment surviving a change of matching. The [local Pauli shadow formula](https://arxiv.org/abs/2002.08953) is standard.
* The logical predicate is the one from [Klep, Štrekelj and Volčič, Quantum Max d-Cut via qudit swap operators](https://igorklep.codeberg.page/files/d-QMC.pdf), up to normalization and passing from reward to rejection. Optimal complete-graph values are known. Neither the complete-graph estimate nor the deterministic comparison on the cycle is claimed as a separate result.
* The theorem does not exclude replacement depending on the global twist, terms linking different private registers or more than two vertex blocks, or reductions using a different constraint graph. An arbitrary global algorithm can tell these two examples apart. The port-dependent conclusion loses force for long vertex blocks with disjoint locations devoted to many ports. The outer degree grows with the alphabet. This is no obstruction to an algorithm restricted from the outset to outer degree bounded independently of the alphabet. It does not solve general quantum PCP or NLSS.
