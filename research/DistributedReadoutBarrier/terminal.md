# Open decoder inputs force YES and NO energies into the same interval

## Main theorem

An unconditional obstruction applies to a family of distributed, filtered Choi Hamiltonians. It concerns the spectral amplification problem raised in [Bafna, Nguyen and Zhang, v1](https://arxiv.org/abs/2610.04952), §2.6. The incidence of each incoming Bell pair is essential.

Consider the following architecture on a regular undirected multigraph.

1. A vertex parent tests the initializations and local gate Choi tensors at that vertex. An edge parent tests both endpoints' computations and the transmission Choi tensors on that edge. A witness register is free. In raw coordinates the good projector is the product of the specified disjoint tensor projectors. Each physical term is the **support projector** of the raw rejection projector sandwiched by the appropriate inverse filters.
2. Each vertex has a terminal reversible decoder for its public reports. Its incoming shares come from distinct players in each code block. The gray Bell box connecting a transmission's output to the first local receiving gate is in the **corresponding edge group**. The only inverse filters in a vertex term are its own vertex filter and an optional readout filter. In an edge term the only group inverses are those for its endpoints and the tested edge. Thus for either kind of term, at the selected endpoint, the decoder inputs from every sender outside the test are **open**. The decoder input index on each such leg is untouched by the inverse filters of this term. The tensor itself is tested.
3. The simplest implementation uses the product of the terminal decoding unitaries as one gate, or as disjoint gates with all work outputs retained. For every fixed syndrome and work string, the inverse decoder encodes the public word in a code correcting erasure of the other input legs, those coming from the endpoint and at most one tested neighbor. Distance-three stabilizer decoding suffices. Below we prove this, discuss decomposed gates and give an alternative via logical flips.
4. Use half the weight on propagation checks and half on public output checks. The propagation distribution is half uniform vertices and half uniform edges. Sample a uniformly random endpoint for an edge. The induced distribution on output sites is uniform. More generally the theorem works with **any** pairing of propagation checks with output sites on which the stated conditions hold, with matching output marginal.

Write \(S_v\) for the set of passing public words at a site. Let \(d_y\ne0\) be the amplitude applied to word \(y\) in the **kernel** by this particular term's readout tilt. Unmodified terms have \(d_y=1\). Suppose that for every paired check
\[
                   \frac{\sum_{y\in S_v}|d_y|^2}
                        {\sum_y |d_y|^2}\le\epsilon^2,\qquad \epsilon>0.
\]
Assume there is a computational string on which every output test passes. There is no assumption that such a string is a legal execution. Then the full normalized Hamiltonian satisfies
\[
           \boxed{\quad \frac{1-\epsilon}{2}\le\lambda_{\min}(H)
                                      \le\frac12 .\quad}             \tag{12}
\]

Here \(H=(H_{\rm TN}+\mathbb E_v O_v)/2\) is normalized to total term weight one. For the sum displayed in Step 6 of §9 of the reference, multiply both bounds by two.

This holds on **every input**, including satisfiable ones. It is independent of the sizes and condition numbers of the invertible filters. They may vary from term to term, between edges and vertices, with the input, and between promise cases. The proof uses no claim about honest histories or fault tolerance against an adversary.

* For the OR check the sole passing word is zero. For \(s\) binary reports and \(|d_y|\ge|d_0|\) one can take \(\epsilon=2^{-s/2}\). This includes all positive vertex and edge amplitudes in (109)–(110) and the optional tilt (52) with \(0<\eta\le1/2\).
* For a threshold accepting at most \(\tau s\) ones with \(\tau\le1/2-\kappa\), \(\kappa>0\), the fair passing fraction is at most \(e^{-2\kappa^2s}\). A tilt proportional to \(a^{|y|}\), \(a\ge1\), only decreases it. Indeed the tilt weights on passing words are at most the weights on failing words. The fair bound follows by applying the exponential Markov inequality to the centered bits and using \(\cosh(t/2)\le e^{t^2/8}\), obtained from the power series, with \(t=4\kappa\). Thus \(\epsilon=e^{-\kappa^2s}\) suffices.

Consequently, as the minimum number of OR reports grows, or \(\kappa^2s\to\infty\) for the threshold version, **no two fixed spectral thresholds** \(0\le a<b\le1\) work. This conclusion persists with positive completeness error and arbitrary independent tuning. For the OR test with \(s\ge2k\) at every YES site, the NO minimum is at most the YES minimum plus \(2^{-(k+1)}\). The NO upper bound only needs the existence of a common passing public string and propagation effects bounded by identity.

## Exact local calculation

Fix one propagation term and one endpoint. Write the input to its terminal unitary \(U\) as \((h,x)\), with \(x\) the open received inputs. Write its output as \(y\), including the syndrome and all junk. Let \(l(y)\) denote the public word. Write \(z\) for the remaining tensor coordinates. All systems are finite. Let \(H_0,I_0\) be the dimensions of the two input registers.

### From the raw projector to a boundary vector

In the order \((h,z,y,x)\) define the rectangular matrix
\[
                 J_{(h,z,y,x),z'}={\bf1}_{z=z'}U_{y,(h,x)} .
\]
Unitarity gives \(J^\dagger J=H_0 I_0\,I\). If \(R\) is any orthogonal projector on the remaining registers, the raw acceptance projector is
\[
                   P=(H_0 I_0)^{-1}J R J^\dagger .
\]
This includes all tested initializations, all other gate tensors, any checked transmission tensors and identity on unused registers.

Let \(\Lambda\) be any invertible operator on \((h,z)\), extended by identity on \((y,x)\). Let \(D\) multiply each basis coordinate by \(d_{l(y)}\). Set
\[
           C=(I-P)\Lambda D^{-1},\qquad L=I-\Pi_{\ker(C^\dagger C)} .
\]
Because \(I-P\) is an orthogonal projector, \(C^\dagger C\) is the inverse sandwich. Its support is exactly the physical rejection term. Applying a further invertible output sandwich after a first support projection gives the same kernel as the combined expression, since the support projector of a positive matrix has exactly its kernel.

For \(v\in\ker L\), one has \(Cv=0\). Therefore \(\Lambda D^{-1}v=Jc\) for some \(c\). Inverting \(\Lambda\) and collecting coefficients gives
\[
     v(h_0,z_0,y,x)=d_{l(y)}\sum_h b(h;h_0,z_0) U_{y,(h,x)},        \tag{13}
\]
where \(b(h;h_0,z_0)=\sum_z(\Lambda^{-1})_{(h_0,z_0),(h,z)}c_z\).
This is why the open inputs matter. A filter touching \(x\) could make the boundary coefficients depend on \(x\). The selected output \(y\) must be terminal except for the displayed tilt.

### Why every public word has the same mass before the tilt

Index \(y=(a,t)\) by the public word \(a\) and the remaining outputs \(t\). For fixed \(t\), put \(V_t|a\rangle=U^\dagger|a,t\rangle\). The ordinary erasure condition for the \(h\) subsystem is
\[
       V_t^\dagger(M_h\otimes I_x)V_t=\lambda_t(M_h) I
                          \quad\text{for every matrix }M_h .        \tag{14}
\]
At each fixed boundary \((h_0,z_0)\), put \(M_h=|b\rangle\langle b|\). The diagonal of (14) reads
\[
       \sum_x\left|\sum_h b_h U_{(a,t),(h,x)}\right|^2
                                   =\lambda_t(|b\rangle\langle b|).
\]
It is independent of \(a\). Summing over \(t,h_0,z_0\) in (13) proves that the mass of each public word on **every** kernel vector is proportional to \(|d_a|^2\). In particular if \(O\) is the output reject projector, then
\[
                \|(I-O)v\|^2\le\epsilon^2\|v\|^2
                              \qquad (v\in\ker L).                \tag{15}
\]
This argument allows the remaining registers to be entangled with the inputs and with one another.

### Passing from a kernel to the full spectrum

For any physical \(\psi\) set \(v=(I-L)\psi\). Let \(g\) be the passing indicator at one coordinate. At that coordinate with values \(z=\psi_j\), \(u=v_j\), one has
\[
 \epsilon^2|u|^2-g|u|^2
 \le \epsilon(1+\epsilon)\big(|z-u|^2+(1-g)|z|^2-(1-\epsilon)|z|^2\big).
\]
Replace \(|z-u|\) by \(\big||z|-|u|\big|\) on the right. After subtraction the difference is \((1+\epsilon)(\epsilon|z|-|u|)^2\) for \(g=1\) and \(\epsilon((1+\epsilon)|z|-|u|)^2\) for \(g=0\). Both are nonnegative. Sum over coordinates. By (15) the left sum is nonnegative, and \(\|\psi-v\|^2=\langle\psi,L\psi\rangle\). Thus \(L+O\succeq(1-\epsilon)I\). Pairing and averaging proves the lower bound in (12). For the upper bound take any basis string with all reports zero, or the stipulated passing string. Every \(L\) has norm at most one.

## Decoder hypotheses from first principles

Let a stabilizer code of distance at least three hold one qubit at each player. It can encode one or more logical qubits. Let \(H\) be a set of at most two held shares. The other shares enter untouched, as \(x\). To see (14) on the code, expand any \(M_H\) in the Pauli basis. A Pauli anticommuting with a stabilizer has zero compression, since conjugation by that stabilizer negates the compression. A Pauli commuting with every stabilizer has weight below distance, hence acts as a scalar on the code. Linearity proves (14). The same proof covers any held sets smaller than distance.

**Every syndrome matters.** In the reversible decoder of Definition 3.13, equation (10) of the reference, the inverse on \(|a,t\rangle\) applies the inverse syndrome correction to an encoded state. Indeed a Pauli correction with syndrome \(t\) takes the whole \(t\) sector onto the codespace. Inverting its restriction gives precisely that sector. Such a Pauli is a tensor product on \(H,H^c\). Conjugating \(M_H\otimes I\) by it still gives an operator on \(H\) alone. Hence (14) holds at *each* \(t\), even where the correction would have returned a wrong logical value on some corrupted input. The argument requires no bound on the probability of those syndromes. It allows arbitrary orthonormal logical bases in a syndrome sector.

For independent blocks, expand a joint matrix on held shares in tensor products of matrix units and use the single-block identity on each factor. A fixed value of any ignored logical outputs is allowed, since a scalar matrix restricts to a scalar on every subspace. Extra first-stage unweighting unitaries, one per sender, are also harmless. In reverse, first encode into the central code, append the fixed unweighting work indices, then apply the inverse unweighting unitaries. At a tested sender put **all** its input lines in \(h\), even if only one parallel micro-edge was checked. At an external sender put all its received lines in \(x\). The inverse unweighting acts separately on these two sides. Conjugate \(M_h\otimes I_x\) by those unitaries and take the indicated work matrix element. This produces a matrix on the held central shares tensored with identity on the others. Apply (14). This uses full reversible unweighting gates with their work outputs retained. A decoder using measured, reset or specially initialized internal resources needs its own check.

### An equivalent sufficient test for stabilizer readout

One can also use logical flips. Work with Paulis modulo phase and their nondegenerate binary symplectic pairing. Let \(L\) be a logical \(X\), and let \(S\) be the stabilizer subspace. The restriction of \(L\) to \(H\) belongs to the restriction of \(S\) to \(H\). Otherwise there would be a linear functional zero on the latter and one on the former. Represent that functional by a Pauli on \(H\). This gives a Pauli commuting with every stabilizer and anticommuting with \(L\), contradicting distance. Multiplying \(L\) by a stabilizer therefore removes its support from \(H\).

On each syndrome the cleaned operator passes the correction up to a phase and flips the specified logical output. Tensoring these representatives implements any public XOR mask on \(x\) alone. Equivalently, the rows for any two words correspond by an isometry in the \(x\) index, a permutation preserving work indices and phases of modulus one. Taking norms in (13) proves the mass identity directly. The general isometry test only needs the resulting row covariance. It can hold without a quantum code protecting all logical operators.

### When there are several local decoding gates

Here is a sufficient extension of the calculation. Let the vertex group operator **in the kernel** be \(Q_v=rI+(1-r)\Pi_v\), where \(\Pi_v\) contracts all Bell links of the vertex group and \(r>0\). Other filters in the kernel act on disjoint groups. Before the public tilt, write the vector as \(Q_v w\) after those other filters. For every public word projector \(P_a\) one has
\[
     \|P_a Q_v w\|^2=r^2\|P_a w\|^2+(1-r^2)\|P_a\Pi_v w\|^2 .       \tag{16}
\]
The two terms on the right have equalities across words separately under the following conditions.

* Before contracting the vertex links, the final report gates are full square unitary Choi tensors, with their inputs and outputs untouched by the other filters. Their output marginals are maximally mixed. Thus \(\|P_a w\|^2\) is independent of \(a\). If an aggregate gate itself touches the tested edge at a held input, one may instead use (13)–(14) for that part.
* Contracting all the vertex links yields the full aggregate decoder with open external inputs \(x\), terminal outputs, and arbitrary coefficients on the other legs as in (13) before tilt. This holds for a decomposition into unitary gates with all internal wiring in \(\Pi_v\), no other input from \(x\) to the rest of the network, and with unfiltered boundary inputs from external senders. Each contraction follows from \(\langle\Phi|(|b\rangle\otimes|\Phi_U\rangle)=U|b\rangle/d\) for a gate on dimension \(d\). Contract the internal wires first, leaving all external indices free. The fixed projected Bell ket factors have norm one. Applying (14) gives equality across \(a\) in the second term.

Thus (16) proves the same conclusion even for \(r>1\). These are sufficient conditions on the decomposition. The aggregate version already gives the counterexample family. The two-sector version does not cover every choice of internal filters or preprocessing of the incoming qubits.

## Explicit connected finite counterexamples

Take \(P\ge9\) players indexed by residues modulo \(P\). Join each \(v\) to \(v+1,\ldots,v+4\) by undirected edges. The graph is connected and 8-regular. Give \(v\) a register of \(r\ge1\) input qubits. For each bit \(b\) make two diagonal projectors, counting repetitions with their multiplicities.

* On YES both are \(|1\rangle\langle1|_b\). The all-zero witness has energy zero.
* On NO they are \(|1\rangle\langle1|_b\) and \(|0\rangle\langle0|_b\). Their sum is identity. The average over all \(2rP\) constraints is \(I/2\).

The input overlap is one. Its local set is fixed. Copy the two rejection bits coherently to fresh zero targets by CNOTs and a possible bit flip, leaving the original witness intact. Encode each target by the five-qubit stabilizer code with four fresh auxiliaries. Retain the first share and send one to each of the next four players. Each recipient relays its share back through a local identity gate. Use a transmission Choi pair for each directed crossing and put both Bell boxes incident to that transmission in the corresponding edge group. The remaining Bell boxes belong to their local vertices. Each edge carries actual shares in both directions. Use the full reversible syndrome decoder for the five received or retained shares, independently for each report. Keep all the syndrome outputs. The OR check rejects if any of the \(2r\) decoded bits is one. The ideal decoded run passes on the zero YES witness. On NO each computational string has exactly \(r\) rejections at every player, so the ideal OR check always rejects.

Test all local initializations and computations in a vertex term. An edge term additionally tests the neighbor's local computation and the transmission Choi pairs in both directions on this edge. Use the indicated inverse vertex filters in both kinds of term and only the tested inverse edge filter in the latter. These operators act on at most two players when each crossing Choi pair has its two halves at the two endpoints. At a selected endpoint, a vertex term holds one share per block. An edge term holds at most two. All other incoming shares of the terminal decoder are open. The preceding proof applies for all positive vertex and edge parameters, even if chosen separately on the two instances. In particular
\[
          \lambda_{\min}(H_{\rm NO})-\lambda_{\min}(H_{\rm YES})
                                    \le 2^{-r-1}.                  \tag{17}
\]
The upper bound does not assert an ordering of these energies.

For fixed \(r\) this is an infinite family of constant degree and constant alphabet with a specified bound. For a prescribed target separation, choose \(r\) large enough to beat it. For a single growing family take \(r=\lceil\log_2 P\rceil\). There are \(O(r)\) physical qubits per player and the alphabet is polynomial in \(P\). Large matrices need not be diagonalized. The bound at any *one* fixed \(r\) alone does not exclude all smaller positive separations at that width. This example is deliberately a simple implementation of the terminal architecture. Fault-tolerant preparation of the shares, or arbitrarily more complicated computation before readout, cannot improve its lower bound as long as the checked terminal interface has the stated form.

## Relation to the distributed protocol and the repeated schedule

The relevant references are [Bafna, Nguyen and Zhang, v1](https://arxiv.org/pdf/2610.04952v1), Definition 3.13, Claim 3.15, the last steps of Protocols 10 and 13, Definition 7.2, equations (105)–(114) and (144)–(149), and Steps 2–6 of §9. The final collection step brings a block to one player and unencodes it. In a distance-three or better implementation with the above reversible gates, (14) follows block by block. The extra noise preparation in Protocol 13 is upstream of this interface. In (146) only the vertex term is tilted. Leave \(d_y=1\) for the edges. The proof handles this difference.

More explicitly, for a crossing transmission represented by a Choi pair, take the receiving gray Bell box to belong to (106). The vertex term (112) has no inverse for that group. The edge term (111) has only its own edge inverse along with the two vertex inverses. This leaves the specified external incoming legs open. Grouping the receiving boxes with the vertex instead, adding all touching inverse filters, or replacing the local tests by supports of actual history marginals can change the kernels. The proof here makes no assertion that these different choices have the same problem. In particular (12) is a diagnostic for the stated realization of the formulas. Any simultaneous claim of an honest low-energy vector for that realization would contradict (12) on YES alone. This is a reason to check the incidence before importing a ground-space argument.

### Replication and the endpoint measure

In a regular \(d\)-uniform top-face complex with \(C\) top faces at each vertex, replacing an edge by its number of incident top faces gives multidegree \((d-1)C\). This follows by counting pairs of a top face and a second vertex in it, with the first vertex fixed. Uniform choice of an endpoint of a uniform multiedge gives the uniform vertex measure, as required in (12). In particular one can use isomorphic links as in Theorem 3.4. Only this count and a walk estimate are needed here.

Suppose a layer assigns a measurement to every top face, sending at least one report to each of its vertices. Then \(s\ge C\) at each site. This replication is necessarily large for a small upper nontrivial eigenvalue \(\lambda\) of the top-face walk. For a fixed face \(S\) of size \(d\), the walk starting anywhere in \(S\) chooses that same face with probability \(1/C\) and then stays in \(S\). With \(p=d/|V|\), take the normalized inner product of its transition matrix \(W\) against \(1_S\). Center the indicator and use the Rayleigh upper bound on the mean-zero space to obtain
\[
          p/C\le\langle1_S,W1_S\rangle
                           \le p^2+\lambda p(1-p).
\]
Consequently \(C\to\infty\) whenever \(\lambda\to0\) and \(d=o(|V|)\). Under this schedule the loss of fixed separation follows for the OR check without relying on any upper estimate for the link size. For thresholds one must also check the stated margin condition.

### Verification and limits

The closed propositions `Claim.choi_barrier`, `Claim.report_collapse`, `Claim.or_collapse` and `Claim.open_decoder` give successive forms of the finite calculation. The first constructs the sandwiched projectors, proves the exact raw and dressed projection identities, and bounds all vectors and a passing trial vector. The second handles general word pairing. The third supplies the OR cardinality estimate. The last gives a weaker constant lower bound from vertex checks alone under a complement-pairing condition, allowing arbitrary positive edge effects. The translation of circuit wiring, the stabilizer argument, the walk estimate and the specific connected construction above are mathematical arguments separate from these matrix proofs.

[Exact finite checks](decoder_checks.py) use the five-qubit stabilizers \(XZZXI,IXZZX,XIXZZ,ZXIXZ\), with logical \(X^{\otimes5}\). They verify all 16 syndromes, every choice of one or two held shares, 11,520 erasure matrix elements, and the dressed Gram identities. A 14-qubit edge test keeps the transmission Choi pair, two tested Bell attachments, a local Bell link, a fixed zero and an arbitrary input qubit. Both kernel columns are checked, including off-diagonal entries, at four independent choices of scales and tilt. These are exact local checks, separate from the proof for all circuit sizes.

For other incidence conventions see [coded outgoing ports](ports.md), [the filter-scale tradeoff](scales.md), [packet widths](widths.md) and [the noisy hidden-record obstruction](noisy.md). The conclusions there have different hypotheses. None of these results rules out general constant-gap quantum PCP, a general reduction from locally testable codes, or a method that changes the terminal checks to escape the hypotheses.
