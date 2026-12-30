# Why rescaling the Bell filters cannot restore near-perfect spectral amplification

## Result and scope

Consider reversible distributed verification circuits with the player-local grouping in [Redundant transmissions](ports.md). Compare YES and NO layouts using a common positive amplitude \(\rho\) for each nonidentity Bell label and amplitude one at identity. Both the number of Bell pairs and \(\rho\) may vary with size. Assume deterministic readout and no output tilt. Write \(D\) for the number of Bell labels per player including identity.

There are sparse four-qubit NO instances with ground energy at least \(1/16\) for which the output energies satisfy
\[
 E_{\mathrm{NO}}^2\ \le\ 36(1+3D\tau\mu)^2 E_{\mathrm{YES}}.                 \tag{3}
\]
Both energies are minima on the entire physical Hilbert space of the respective output. In fact the left hand side can use the energy of one fixed vector and the right hand side the cost of **any** YES vector. The parameters \(\tau,\mu\) describe the dimensions of the transmitted code and the remaining Bell indices, as specified below. They are determined before choosing \(\rho\).

For example, let each endpoint of each checked edge send \(\ell\) encoded logical qubits to untested destinations on \(L\) physical wires, with no other untested outgoing wires. Suppose this profile is balanced across tested pairs. Then one may take
\[
 \tau=2^{\ell-L},\qquad \mu=2^{L+\ell}/D,\qquad D\tau\mu=4^\ell .
\]
Require \(\mu\le1/8\). This holds as soon as there are enough interior wires, and always for \(L\ge\ell+3\) since \(D\ge4^L\). For bounded \(\ell\), no choice of the common amplitude gives vanishing YES energy and constant NO energy. This includes holding fixed the amplitude per label, holding fixed the total odds, and every intermediate scaling. More generally to achieve soundness \(b>0\) one must allow YES energy at least \(b^2/[36(1+3D\tau\mu)^2]\).

This is a structural obstruction to a local grouping of the distributed amplification method discussed in [Bafna, Nguyen and Zhang](https://arxiv.org/abs/2610.04952), §§2.6 and 6–9. It concerns the attempted *spectral* upgrade with near-perfect completeness. It does not refute the stated combinatorial lower bound, the possibility of a separation at two fixed positive thresholds, or the constant-gap Quantum PCP conjecture. A different injection schedule on each side of the promise would not be a common scale. The assertion for arbitrary scales requires the displayed dimension control. In particular bounded logical traffic is not inferred for an arbitrary HDX.

## The family of tests

At a site \(u\), let \(Z_u\) be the projector onto the identity label of the entire local Bell group. Put \(Q_u=Z_u+\rho(I-Z_u)\). The raw reject projector \(G_T\) tests the product of all local initializations and gate Choi vectors on \(T\), and specified transmission Choi tensors internal to \(T\). Free witness registers remain unconstrained. The physical reject term is the orthogonal projector onto the complement of
\[
    \left(\prod_{u\in T}Q_u\right)\ker G_T .
\]
It is equally the range projector of \(Q_T^{-1}G_TQ_T^{-1}\). Tensors of a transmission have one half at each endpoint. The two attachments to local gates are Bell bonds of the corresponding players. All filters outside \(T\) commute with \(G_T\) and are invertible. Consequently the kernel equation on the full filtered state is exact. A vertex term may be extended by a second identity player. In that case any suitable outgoing packet of the added player can be used.

For clarity use the output Hamiltonian
\[
 H=(\mathbb E_v L_v+\mathbb E_e L_e+\mathbb E_v O_v)/3
\]
on a regular graph with uniform edge and vertex measures. Here \(O_v\) rejects any nonzero local report. One can instead take the edge measure with its induced endpoint measure. Constants change for different relative term weights. For example the average of the two separately normalized parts in Eq. (113) and Step 6 weights edge, vertex and output terms by \(1/4,1/4,1/2\). That operator is at least \(3/4\) of the one above, and the NO estimate below still holds for its weights. Thus replace 36 in (3) by 48 for those weights.

## NO side

Choose the input before the circuit, as in the [finite source proof](readout.md). A term sees at most \(\lfloor n/8192\rfloor\) distinct active rows. The remaining private output must correct erasures of the tested players. The fixed trial vector \(\Omega\) has every Bell label and every report zero, together with the retained private output of a reference input. Choose an auxiliary basis input for this term satisfying its inspected rows. Its fault-free output \(u\) with zero labels has exactly the same expectation on that term as \(\Omega\). Public reports on the inspected sites are all zero by construction. On private qubits the equality follows by erasure correction.

For each of two players select unchecked outgoing packets of joint occupied fraction at most \(\tau\). Apply the projections \(R_i,R_j\) derived in the [open-port proof](ports.md) to the *raw* tensor. They touch only the untested input halves of transmission Choi states. They preserve the raw kernel and the clean label slices. One further fact is used here. Open both families of packets before performing the projections. At fixed remaining Bell labels, the joint marginal of the inserted basis symbols is flat. For every fixed list of inserted symbols the remaining circuit has Pauli insertions on closed bonds, measurements on the cut outputs, and those fixed inputs on the cut wires. Summing the squares over the measurement outcomes gives one in causal order. The same open-leg normalization factor multiplies every list. Thus after retaining the second player's code subspace and summing its label, the first player's open marginal is still flat. This is exactly `Port.flatAfter`.

After conditioning the exterior labels to zero, each single-fault slice has unweighted squared norm at most \(D\tau\), and the full two-label table has squared norm at most \((D\tau)^2\). The first estimate uses preservation of the other player's zero slice. The second uses the just-proved joint uniformity. Multiplying by the appropriate squared coefficients, the nonzero-label tail is at most \(2z+z^2\) for \(z=D\tau\rho^2\). The dressed kernel contains \(u\) plus this orthogonal tail. By the kernel identity in the first note,
\[
  e=\langle\Omega|H_{\mathrm{NO}}|\Omega\rangle
  \le \min(1,2z+z^2)\le\min(1,3z).
\]
The same inequality holds for every eligible distribution of terms. It does not compare only histories of genuine inputs.

## YES side

The following calculation is local to one edge. It holds regardless of the input problem's status. Each endpoint has a final reported bit that is an output of a full unitary gate tested by \(G_T\). Write \(O\) for rejection of a chosen one of those bits. For every raw vector \(w\in\ker G_T\),
\(\|Ow\|^2=\|w\|^2/2\), since a unitary Choi vector has maximally mixed outputs and factors from the other raw tensors. Initializations are separate, even for gates that use auxiliary inputs.

### Which Bell probabilities are small?

Let \(S\) be either one of the endpoints or both. Before imposing the zero labels on \(S\), expose the two halves of *all* its untested outgoing bonds in matching conjugate bases. Do not assume those bonds are uniform. The receiving halves of untested transmission tensors are free raw variables and can be arbitrarily entangled with the rest of the free system.

Use \(\alpha=2^{L|S|}\) for the dimension of the exposed outgoing system, \(r=2^{\ell|S|}\) for its code dimension, and \(M=D^{|S|}/\alpha^2\) for the number of remaining label strings. In these coordinates write \(w_{t,x,y,z}\), where \(x,y\) index the outgoing and far halves, \(t\) is the remaining Bell index, and \(z\) comprises all spectators.

* The \(t\) marginal is flat on every raw kernel vector. Every still-contracted bond feeds a tested Choi input. Contract them in causal order, treating any uncontracted input as a spectator boundary. For each fixed outcome a single \(q\)-dimensional normalized Bell contraction into a normalized unitary Choi state has factor \(1/q\) and applies a unitary to the incoming data, retaining any reference. If only some of a gate's input legs are contracted, its remaining inputs start as normalized maximally entangled pairs. The same factor is obtained. Multiplying along the acyclic circuit gives squared norm \(\|w\|^2/M\) for every \(t\). A transmission between the two endpoints is a tested identity Choi gate. When only one endpoint is contracted its other half stays open. This is why an internal transmission does not count as a free outgoing port.
* At \(t=0\), all emitted packets are in their code spaces, even on an arbitrary incoming state. The required encoder acts on fresh initializations and the payload. Thus \(w_{0,x,y,z}=0\) for \(x\) outside a set \(K\) of \(r\) coordinates. This argument requires fresh encoding, including after any relaying operation.

The exact identity-label probability satisfies
\[
 \left\|\prod_{i\in S} Z_i w\right\|^2
 =\alpha^{-1}\sum_z\left|\sum_{x\in K} w_{0,x,x,z}\right|^2
 \le \frac{r}{\alpha M}\|w\|^2 = \mu^{|S|}\|w\|^2 .                  \tag{4}
\]
Cauchy–Schwarz proves the inequality. The formal predicate `openChart` requires the coordinate change, its contraction identity on the full space, flatness of the interior indices, and the outgoing support condition. The proof derives (4).

### From the kernel to arbitrary physical states

Number the endpoints 1 and 2 and set \(v=Q_1Q_2w\). Pointwise, each squared filter is at most \(\rho^2 I+Z_i\). The factors commute and (4) yields
\[
 \|v\|^2\le(\rho^2+\mu)^2\|w\|^2 .
\]
Keep just the sector in which **neither** label is zero. On it the squared multiplier is \(\rho^4\). Since \(O\) acts on the output and commutes with the labels,
\[
 \|Ov\|^2\ge\rho^4(1/2-2\mu)\|w\|^2
 \ge\tfrac14\left(\frac{\rho^2}{\rho^2+\mu}\right)^2\|v\|^2.
\]
For an arbitrary physical unit vector \(\psi\), take \(v=(I-L_e)\psi\). Put \(a=\|L_e\psi\|^2\), \(b=\|O\psi\|^2\), and \(p=(\rho^2/(\rho^2+\mu))^2\). Then
\(p(1-a)\le4\|Ov\|^2\le8(a+b)\). As \(p\le1\), this gives \(p\le9(a+b)\). The checked statement uses the slightly looser \(p\le12(a+b)\). Average over oriented edges and use the endpoint distribution. The output OR dominates each chosen single-bit projector, and all dropped terms are positive. Hence \(p\le36 E_{\mathrm{YES}}\) on every YES state.

Finally \(e\le1\) and \(e\le3D\tau\rho^2\) imply \(e(\rho^2+\mu)\le(1+3D\tau\mu)\rho^2\). Squaring proves (3).

## Realization on the sparse inputs

Here is a concrete implementation on the infinite NO family in §1 of the [first note](readout.md). It establishes nonvacuity without assuming an HDX, a qLTC conjecture, or fault tolerance of a black box. The comparison YES instance uses the very same supports with every right hand side zero.

1. Use \(16n\) sites, one per row. The first \(8n\) sites each host one input wire. From the host of every data bit coherently copy its computational-basis value to the rows containing it. A row computes its rejection bit into a fresh zero, returns the copies, and the hosts uncompute them. This is a reversible parity measurement. There is no operation copying an arbitrary quantum state.
2. Each host encodes the remaining input into a five-qubit distance-three code, distributing its shares to the next five sites cyclically. Each individual block thus loses at most two shares in every two-site view. The final visible report of a site is its one rejection bit. The private data on a basis input are encoded witness blocks and fixed auxiliary systems, so the local erasure identities hold. The two-share identities for this particular code can also be checked by direct multiplication, as in [the finite checks](readout_checks.py).
3. Ignore self-messages. The simple interaction graph has degree at most \(16+4+5+5=30\). There are at most three logical messages in any one direction between sites, including returns and share distribution. Enlarge the simple graph to a 32-regular graph on the same vertices. A direct proof for sufficiently many vertices starts by adding edges between nonadjacent deficient vertices. If this stalls, the deficient set is a clique of size at most 32. The remaining total deficit is even. Pick two units of deficit, allowing the same vertex twice. Outside their closed neighborhoods choose an added edge, remove it, and join its two endpoints to the chosen vertices. Such an edge exists because every saturated vertex has at least two added incidences while at most \(66\cdot32\) edges meet the excluded set. This reduces deficit by two without deleting any original edge. Repeat.
4. Fill unused directed slots with transmissions of a fresh zero so there are exactly three packets per direction of each link. Each packet encodes one qubit onto \(k\) physical wires, with a fresh auxiliary block. In the absence of faults its inverse recovers that qubit and fixed junk. All work is kept. The encoding may be any unitary extension of a qubit-to-block isometry. The proof is independent of distance and decoder efficiency. Using the reversible repetition circuit gives an explicit finite gate choice. Terminal reports are outputs of full unitary gates. Add local identity gates as needed to equalize the group widths.
5. Test every local computation and, in the edge term, all transmission tensors on that edge. Each endpoint has \(\ell=31\cdot3=93\) outgoing packets outside the edge, each using \(k\) wires. For a vertex check enlarge by an identity player and choose the same number of unchecked packets. Both players' label widths are equal. For every \(n\ge16384\) the sufficient condition on the number of inspected rows holds. Each chosen packet is re-encoded even when the previous message arrived corrupted, and the returning measurements were uncomputed before the private encoding. The proof therefore applies with \(D\tau\mu=4^{93}\), uniformly in \(n,k,\rho\) when \(\mu\le1/8\). The constant is large. Its independence of size, packet width and injection schedule is what matters.

There is an actual near-perfect YES regime. A basis input satisfying all rows has a parent history of zero propagation cost. Its normalized identity-label probability is \((1+(D-1)\rho^2)^{-|V|}\). In a deterministic YES run the output checks accept that entire sector, giving an error tending to zero for \(|V|(D-1)\rho^2\to0\). The tradeoff shows that even other choices of the common scale and other physical witnesses cannot combine vanishing YES cost and constant NO cost.

### Parallel microedges

One can also test one of the \(k\) parallel microedges at a time. Suppose a player sends \(m_0\) logical packets in all, and this edge tests one physical wire in each of \(p_0\) of them. Leave the tested wires contracted and expose every other outgoing wire. On a partially exposed packet of one logical qubit the support of the untested coordinates has dimension at most four. Indeed, apply the two computational bras on the tested wire to each of the two encoding columns. The four resulting vectors span the required space even with arbitrary reference systems and contractions on the tested wire. Thus a basis change on the untested coordinates suffices. Taking the product over packets gives an exposed dimension \(\alpha=2^{km_0-p_0}\) and a support bound \(r=2^{m_0+p_0}\), capped by \(\alpha\) if necessary. The same argument applies to vertex terms by exposing a correspondingly chosen subset. On a balanced layout this gives \(D\tau\mu\le4^{m_0+p_0}\). The bound remains uniform over all scales for bounded \(m_0,p_0\). This argument still groups the endpoint attachments at their players. Adding separate edge filters would change the kernel calculation.

## An explicit three-player circuit

The following smaller example uses every directed transmission for a payload. It has the local-solvability property directly, without needing the large-size bound in the existence theorem. The input is two qubits with three equally weighted diagonal tests. They reject on \(u\), \(v\), and \(u\oplus v\oplus r_0\) respectively. The YES and NO signs are \(r_0=0,1\), giving minima zero and \(1/3\). Any two tests can be satisfied even on the NO side.

* Initially B holds \(u\) and C holds \(v\). They send their inputs to A.
* A computes the parity report and sends \(u\) to C and \(v\) to B.
* B sends the received \(v\) to C and C sends the received \(u\) to B. B and C retain their returned inputs as their reports.

Encode each message by controlled NOTs onto \(k-1\) fresh zeros. Decode by the inverse permutation and keep the auxiliary bits. Use one aggregate local unitary at A, and separate initial, relay and final unitaries at B and C. An encoder or relay never reuses the incoming syndrome as its fresh auxiliary block. At each site there are \(2k\) received and \(2k\) transmitted physical wires and \(2k-1\) local initial or witness attachments. Thus \(D=4^{6k-1}\). Including the final reports and the retained auxiliary bits gives \(3(14k-3)\) physical qubits. Test the three raw vertices and three raw edges as above and add the three single-report checks, each with weight \(1/9\).

For every \(\rho>0\), all propagation kernels intersect exactly in the filtered raw histories. Inverting the common product filter proves this because all initialization, gate and transmission tensors are checked. In the identity-label sector the map on a NO input has image supported entirely on odd-parity reports. It is an isometry up to a nonzero scalar. Thus no nonzero common zero-energy vector satisfies the output checks too. This proves strictly positive ground energy. There is also a simpler combinatorial observation in this convention. A vertex propagation kernel cannot contain a nonzero vector also satisfying its own terminal rejection check, since \(Q_v\) commutes with the check and the raw final Choi wire is maximally mixed. Every physical vector consequently violates at least three out of nine terms. This observation also applies on the YES side, where the desired completeness is small ordinary energy.

For this circuit the tail can be counted without floating point computations. At a message of length \(k\), let \(X_0,\ldots,X_{k-1}\) denote the outgoing bit-flip labels and \(A_1,\ldots,A_{k-1}\) the fresh auxiliary flips. Retaining the transmitted code is exactly the set of equations
\[
 A_j\oplus X_j\oplus X_0=0,\qquad 1\le j<k .
\]
The payload cancels. Phase labels change only signs of computational-basis branches. The equations are independent, even across different outgoing packets. In the Bell basis the projection follows by summing the phase characters, which picks precisely the received symbol \(x\oplus X\). Set \(T=2^{k-1}\), \(s_1=\rho^2(D/T-1)\), and \(s_2=\rho^2(D/T^2-1)\). For a vertex both packets can be restricted. For an edge one packet at each endpoint can be restricted. After normalization the squared overlaps with the corresponding clean vector are \(1/(1+s_2)\) and \(1/(1+s_1)^2\). For a positive contraction killing a unit vector \(w\), its expectation on \(u\) is at most \(1-|\langle u,w\rangle|^2\) for unit \(u\), by subtracting its projection on \(w\). Consequently
\[
 E_{\mathrm{NO}}\le\frac{2-(1+s_2)^{-1}-(1+s_1)^{-2}}{3}.
\]
At unit odds \((D-1)\rho^2=1\) this is less than \(1/T\) for \(k\ge2\). The all-schedule bound (3) holds here with \(\mu=4T/D\), \(\tau=1/T\). Its circuit proof uses just direct two-row solvability. The formal statement chooses the large sparse family instead.

**Reproduction.** [The packet calculation](packet_checks.py) tracks every wire as an affine form over the binary fault variables. It verifies the exact rank of every selected packet's equations, including the two-packet case, the clean outputs and routing, and exact Bell character identities for \(1\le k\le6\). It checks the size and rational inequalities at widths \(2,3,4,8,16,32,64,128\) and nine choices of odds per width. These are exact symbolic circuit checks. They do not diagonalize the exponentially large matrix. The finite 512-dimensional example in the first note is a separate exhaustive matrix test.

## Formal scope

**Lean.** `Claim.all_scales_barrier` in `Statement/Scales.lean` is proved by `scales_verified` in `ScaleProof.lean`, including the existence of the sparse source, the fixed candidate, the occupied-fraction comparison and the transfer from kernel vectors to arbitrary physical YES states. The proof depends only on `propext`, `Classical.choice` and `Quot.sound` at checkpoint `948535d4b077bae043af89749991be105392b094`. Its right side uses the averaged edge-plus-one-endpoint contribution divided by three, which is dominated by the displayed full YES Hamiltonian. The network-to-coordinate translations, the regular layout, and the three-player implementation above are mathematical arguments. The result is independent of any claim about the exact tensor incidence of a different compiler.
