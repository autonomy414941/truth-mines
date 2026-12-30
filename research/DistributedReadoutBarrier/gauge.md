# Coded returns make opposite parity programs spectrally indistinguishable

## Result

Consider a reversible distributed parity measurement compiled into the grouped Choi Hamiltonian specified below. At each player, filter all its local Bell links together, **including** both incoming and outgoing attachments at that player. Each transmission is tested on an edge. In this convention every propagation kernel contains the fully filtered raw history for every witness when common commuting filters are used. The following obstruction survives this property.

Suppose the bit carried by each return message is freshly encoded into \(w\) qubits and edge tests check entire messages. Use at least two distinct hosts per parity row. The program may have any number of rows and wire hosts. Let \(H_Y\) and \(H_N\) be the Hamiltonians for **any two** lists of parity signs on the same layout. Pair corresponding terms with the same weights and use the same filter parameters on each paired test.

**There is one physical unitary \(U\) giving, simultaneously for every test \(j\),**
\[
                  \|U^\dagger L^N_j U-L^Y_j\|
                    \le \sqrt{8\,2^{1-w}}.                       \tag{18}
\]
The unitary is independent of the filter parameters and of the test weights. The bound holds term by term. All vertex terms and all output checks match exactly. It follows for every normalized positive combination of the tests. With \(w=2k+4\) and eigenvalues in increasing order,
\[
  \boxed{\qquad |\lambda_i(H_N)-\lambda_i(H_Y)|\le 2^{-k}
                         \quad\text{for every }i.\qquad}           \tag{19}
\]
Indeed apply (18) to normalized vectors in each variational subspace in the finite-dimensional min-max formula. The two matrices act on the same space. In particular the bound holds on their true ground energies, irrespective of where the ground vectors lie.

No condition on the sizes of the positive filter amplitudes is needed. They may vary by player, by width, and even by term. There is no independence assumption on a physical witness. The estimate is independent of the degree, number of signs and dimension of the unused space. It also permits arbitrary earlier computation at the hosts that respects the final receipt conditions below.

### A connected family with a fixed input gap

For \(n\ge3\) give host \(i\in\mathbb Z/n\mathbb Z\) a witness bit \(x_i\). Use two distinct row players for each consecutive pair \(i,i+1\). Both measure the parity of these bits, with a sign added to determine rejection. On YES set both signs to zero. On NO set one sign of each pair to zero and the other to one. The two NO projectors on each pair sum to identity. Thus \(H_{\rm in}^N=I/2\) while \(H_{\rm in}^Y|0^n\rangle=0\). The input terms are drawn from a fixed pair of diagonal two-qubit projectors, and each term meets at most five others. The bipartite communication graph is connected, with row degree two and host degree four. The program really measures the input. In the ideal run each NO basis string rejects exactly half the rows, and so does every witness in expectation.

Every fixed pair of distinct target thresholds is excluded for sufficiently large fixed \(w\). The family with that fixed \(w\) has constant degree and constant alphabet. For a single family that loses **every** fixed separation as it grows, one may take \(k=\lceil\log_2 n\rceil\). The energy difference is at most \(1/n\), the interaction remains two-local, and each player needs \(O(\log n)\) physical qubits, hence polynomial alphabet. The conclusion for a fixed width is quantitative. Smaller separations than the bound at that particular width are not excluded.

The source can instead be the [bounded-degree four-bit systems](readout.md) with ground energy at least \(1/16\) and no inconsistent small subset of rows. Each row has four different wire hosts. The same estimate applies to rows of any size at least two. One may repeat equations arbitrarily in new rows or use any normalized distribution on the tested terms. Extra padding with always-accepting constraints on new registers can dilute the input to any required inverse-polynomial scale. Padding terms must be independent of the changed program and commute with the local unitaries, as they do on disjoint registers.

## The physical circuit

1. Each host uses controlled NOTs from its witness bit into fresh auxiliaries to send computational-basis copies to all its incident rows. It retains the witness. Each copy may be encoded before transmission. This is a unitary computation on arbitrary superpositions.
2. Each row receives its packets. Unpack each through a full unitary giving a payload bit and work outputs. Add the payload bits modulo two to a target initialized to the sign. Keep the report and all work. Encode each payload afresh and return it to the **same** host it came from. Use separate fresh inputs for this last encoding, even when the incoming packet has a nonzero syndrome.
3. At the hosts, the returning inputs feed a final full unitary with all outputs retained. One can decode, uncompute the copies, and keep the auxiliary syndrome outputs. There is no further outgoing message depending on the returning inputs. The final unitary may act jointly on the host's returns, its retained witness and the other private registers.

An explicit choice of encoding takes a bit with \(w-1\) fresh zeros and applies controlled NOTs from it to all the zeros. Inverse decoding retains their resulting values. The proof also allows arbitrary qubit-to-block isometries with full reversible extensions. For whole-packet tests it needs no distance assumption. For a correcting code, a reversible syndrome decoder can be used in place of the inverse extension, with the prescribed clean action. The proof does not assume correct decoding of a corrupted packet.

Represent a gate on dimension \(d\) by its normalized Choi vector \(d^{-1/2}\sum_z|z\rangle|Vz\rangle\). Put a normalized transmission identity Choi pair on each physical wire crossing a link, one half at each endpoint. Attachments to local gates at either end are local Bell links. Let \(P_v\) be the projector onto zero Bell labels at **all** local links of player \(v\). Use \(Q_v=P_v+\rho_v(I-P_v)\), with \(\rho_v>0\) arbitrary. A raw vertex projector requires all that player's initializations and local gate Choi tensors, leaving the witness and the free transmission halves alone. A raw edge projector requires both endpoints' local tests and the tested transmission tensors in both directions. All these raw conditions are on disjoint tensor factors.

For a tested set \(T\) consisting of one vertex or the two endpoints of one edge, let \(G_T\) be the raw reject projector. Take the physical propagation test to be the orthogonal projector onto the complement of
\[
                       \left(\prod_{v\in T}Q_v\right)\ker G_T.
\]
This is the support of the inverse sandwich by those filters. Every omitted player filter commutes with the raw test. With common parameters the propagation ground space is precisely the product-filter image of the simultaneous raw kernel, by invertibility. This includes the actual computed histories on both signs, with no omitted inverse at the player boundary. Optionally apply an additional nonsingular diagonal readout multiplier to the displayed kernel. One may use different multipliers on the vertex and edge tests. Equation (18) allows them as long as the matched programs use the same multiplier for that test. If these choices vary from term to term, there need not be a common filtered history. The proof below does not require one.

Measure rejection of each public bit by its computational-basis projector, or use any common diagonal check on the reports. For example one can put half the total weight on propagation and half on the average row rejection. The upper bound for the difference of the Hamiltonians then improves by the total weight of the edges where (18) is inexact.

## The local change of basis

Change one row's sign from zero to one. Reverse changes will use the same unitary. Keep the spectator systems explicit throughout. In a raw vector satisfying the row test, let \(\xi\) denote the free indices, including all the input and output crossing halves at the row and everything elsewhere. Write \(W_0,W_1\) for the isometries adjoining the two possible raw Choi and initialization products there. Write \(P=P_v\) and \(Z\) for the report phase \(\operatorname{diag}(1,-1)\). These commuting operators are a projection and a Hermitian involution. The raw identities are
\[
       W_a^\dagger W_b={\bf1}_{a=b} I,\qquad W_a^\dagger ZW_b=0.
                                                                    \tag{20}
\]
The different sign initializations give orthogonal raw factors. The last gate emitting the report is represented by the Choi vector of a square unitary, so that the output bit is maximally mixed in raw coordinates. The other player registers are arbitrary.

Choose two ports \(A,B\) leading to two different hosts. On the free transmission input half of an outgoing return let \(C_j\) be the projector onto the **conjugate** of its transmitted code. Conjugation comes from the Bell contraction in the computational basis. Contracting every local Bell pair gives
\[
       PW_b C_j=PW_b,\qquad PW_1 S_j=PW_0,\quad j\in\{A,B\}.        \tag{21}
\]
Here is the verification. The Bell identity on a pair gives
\(\langle\Phi|(u\otimes v)=d^{-1/2}\sum_x u_x v_x\).
Contracting all internal links therefore executes the unitaries in circuit order up to a common scalar and leaves a bilinear contraction at the outgoing links. Fresh encoding puts the emitted vector in the code for every payload and every incoming work state. This proves the first equality. On the corresponding incoming free leg apply the inverse decoder conjugate of payload \(X\), namely \(D^\dagger(X\otimes I)D\) for unpacking unitary \(D\). On the outgoing free half apply the complex conjugate of a unitary that flips the encoded payload on the returned code and fixes its orthogonal complement. Call the simultaneous operation \(S_j\). The incoming flip cancels the change of the sign target and leaves the incoming work unchanged. The outgoing flip cancels the resulting change in the re-encoded payload under the bilinear contraction. This proves the second equality on all basis columns, hence by linearity. Both flips are involutions preserving the code flags. Choose input bases pulled back from the unpacked bits and use the conjugated encoding basis on output. In these coordinates they are permutations.

### One switch for all terms

Use the first marked port in order \(A,B\), where marked means the return half is in its code. Do nothing if neither is marked. This defines the free unitary
\[
          T=C_A S_A+(I-C_A)C_B S_B+(I-C_A)(I-C_B).
\]
For an edge testing \(A\), omit that port and use \(T_A=C_B S_B+(I-C_B)\). Define \(T_B\) symmetrically. For all other incident tests, including the row's own vertex term, write \(T_e=T\). All these maps are involutions since they preserve the flags. By (21),
\[
 PW_1 T=PW_1 T_e=PW_0,\qquad
 \|(T-T_e)\xi\|\le 2\|C_e\xi\|,                                   \tag{22}
\]
where \(C_e=0\) for a test omitting neither port. Indeed the two choices agree off the checked code. When the tested port is omitted, the replacement \(T_e\) acts only on unchecked transmission halves, so it preserves every raw and filtered condition at the host and on the tested transmissions. This last fact would fail for a flip indiscriminately using the checked link.

### An explicit unitary on physical qubits

Set
\[
        D=W_0-W_1T,\qquad
        U_{\rm row}=I-DD^\dagger-ZDD^\dagger Z.                            \tag{23}
\]
Equations (20)–(22) give \(D^\dagger D=2I,\ D^\dagger ZD=0,\ PD=0\). Thus \(DD^\dagger/2\) and \(ZDD^\dagger Z/2\) are mutually orthogonal projections, and \(U_{\rm row}\) is a Hermitian involution. It commutes with \(Z\), fixes the range of \(P\) pointwise, and
\[
                         U_{\rm row} W_0=W_1 T.                             \tag{24}
\]
The last identity follows by multiplying (23) by \(W_0\) and using \(D^\dagger W_0=I,\ D^\dagger ZW_0=0\). This gives a formula on the full physical space. The spectator identity in \(W_b\) and in \(T\) factors out of \(U_{\rm row}\), so it acts at the changed row alone.

For a particular term the optional diagonal multiplier on its report, up to one nonzero overall scalar, is \(A=sI+tZ\), \(|s|^2+|t|^2=1\). Put \(J_b=AW_b\). Then \(J_a^\dagger J_b={\bf1}_{a=b}I\) by (20). Equations (22) and (24) remain true with \(W_b\) replaced by \(J_b\). Use \(Q=P+\rho(I-P)\) for the filter at this row.

### The checked return is maximally mixed

For a term touching the changed row its two physical kernels are
\[
              \{QJ_b\xi:\xi\in K\},\qquad b=0,1,                  \tag{25}
\]
where \(K\) imposes the remaining raw conditions including any tested transmission Choi tensors, followed by the filter at the other endpoint, if present. The row raw isometry does not constrain those free halves. The preceding construction gives \(T_eK=K\).

For a tested port the key estimate is
\[
              \|C_e\xi\|^2\le\tau\|\xi\|^2\quad(\xi\in K),
                   \qquad \tau=2^{1-w}.                            \tag{26}
\]
In the whole-packet case equality holds. Before the host filter, the input half of the return transmission at the row is maximally mixed and independent of the systems outside that transmission. This is true for every raw boundary vector because the *whole pair* is tested. Thus any rank-two subspace has fraction \(2/2^w\). We must verify the same statement after the host filter.

Write \(\xi=Q_h z\) for a raw vector \(z\) satisfying the other conditions. The two projections \(C_e,P_h\) commute. With \(r\) the host's filter amplitude,
\[
 \|C_e Q_h z\|^2
   =r^2\|C_e z\|^2+(1-r^2)\|C_eP_h z\|^2.                         \tag{27}
\]
There is an identical formula without \(C_e\). Consider \(P_h z\). Contract the earlier local gates first, leaving the returning Choi pairs untouched. Any outgoing boundary conditions or contractions at this stage may affect the other registers arbitrarily. Each tested return half still sits in its own normalized maximally entangled pair. The remaining contractions feed the other halves into the host terminal unitary, along with its other inputs. Every output of that unitary remains in the norm. Tracing them out has the same effect as tracing its inputs out. More explicitly, up to common scalar and fixed Bell kets, the last operation is
\[
         (I\otimes V_{\rm last})
          (|\Phi\rangle_{B\,R}\otimes|\theta\rangle),
\]
where \(B\) consists of the checked return halves at the row, \(R\) of their partners entering the host, and \(V_{\rm last}\) does not touch \(B\). Registers in \(\theta\) can be entangled with other row halves. Thus the reduced matrix on \(B\) is \(I/\dim B\) times the squared norm. It is also a product with any other unacted-on return halves after tracing out the terminal systems. The zero-vector case is immediate. Substitution in (27) proves (26) even for \(r>1\).

An equivalent counting argument uses the disjoint translates of the code in an encoding basis. There are \(2^{w-1}\) two-dimensional cells. Each has the same mass before the host filter and in the host's clean projection, so each has the same mass after (27). In particular the estimate does not presume that an *untested* transmission carries uniform symbols.

### Distance of the two kernels

For \(u=QJ_0\xi\) use \(v=QJ_1T_e\xi\) in the other kernel. Then
\[
 \begin{aligned}
   \|u\|^2=\|v\|^2
      &=|\rho|^2(\|\xi\|^2-\|PJ_0\xi\|^2)+\|PJ_0\xi\|^2,\\
   \|U_{\rm row}u-v\|^2
      &=|\rho|^2\|(T-T_e)\xi\|^2
        \le 4|\rho|^2\tau\|\xi\|^2 .
 \end{aligned}                                                     \tag{28}
\]
In the second line \(U_{\rm row}\) denotes the physical row unitary from (23). The clean parts cancel exactly. For the denominator, \(J_0\xi\) and \(J_1T_e\xi\) are orthogonal and have the same projection under \(P\). Project their sum to get \(4\|PJ_0\xi\|^2\le2\|\xi\|^2\). Consequently \(\|u\|^2\ge|\rho|^2\|\xi\|^2/2\). Equations (28) give
\[
                         \|U_{\rm row}u-v\|\le\sqrt{8\tau}\|u\|.
\]
This is symmetric, since the omitted-port operation is a bijection of \(K\). With \(T_e=T\) the distance is zero. The constants do not involve a condition number. This is the benefit of matching the fully contracted contributions exactly before estimating the rest.

### From kernel distance to operator norm

Here is a short proof of the sharp comparison used in (18). Suppose each \(u\in\ker G\) has a point of \(\ker L\) within \(\delta\|u\|\), where \(G,L\) are orthogonal reject projectors. For an arbitrary \(x\), set \(a=(I-G)x\), \(b=Lx\), and \(S=\|a\|^2+\|b\|^2\). Since \(b\) is orthogonal to \(\ker L\),
\[
      2\operatorname{Re}\langle a,b\rangle
           \le 2\delta\|a\|\|b\|\le\delta S.
\]
Thus \(\|a+b\|^2\le(1+\delta)S\). Also \(\langle x,a+b\rangle=S\), so Cauchy–Schwarz gives \(S\le(1+\delta)\|x\|^2\), including \(S=0\). This says \(\langle x,(L-G)x\rangle\le\delta\|x\|^2\). Reverse the comparison for the absolute value. Apply this to the first parent and the second conjugated by \(U_{\rm row}\). Every other term commutes with \(U_{\rm row}\) if it avoids this row or tests its report.

Change the signs one at a time. Each tested edge sees at most one of the changed rows. Its comparison error is therefore charged at most once. Composing the row unitaries gives a unitary on the entire physical space and proves (18). This argument explains why the estimate applies to the full spectrum, including entangled eigenvectors, without a factor equal to the number of altered rows.

## When each term checks only one parallel wire

Suppose an original link carries \(m\) separate encoded logical messages in each direction. A tested microedge checks one physical wire from each return packet. Treat all these returns as belonging to one port. A marked port means **every** returned block lies in its code, a condition still necessary in (21) on arbitrary incoming data. The omitted-port operation never touches any half of this port. The proof of (27) leaves the \(m\) tested return halves maximally mixed and independent of the remaining return halves. No distributional assumption is placed on the latter.

Let the encoding correct erasure of that one qubit and let its single-qubit reduction be \(I/2\) for every logical input. In the code, the compression of each nontrivial Pauli on the checked qubit is then zero, by polarization. The four translates by \(I,X,Y,Z\) of that qubit are pairwise orthogonal, since each cross product is a phase times another nontrivial Pauli. For \(m\) blocks one has \(4^m\) orthogonal translates of the joint code. All have the same mass before and after the host's clean contraction, by the independent maximally mixed marginal. Thus (26) holds with \(\tau=4^{-m}\), giving the norm bound \(\sqrt8\,2^{-m}\) on such terms. For a repetition encoding with \(w\ge2\), use only \(I,X\). A single flip maps either constant string outside the code, giving \(\tau=2^{-m}\). No quantum erasure property is needed for that latter assertion.

The basis used for the switch can be chosen separately on the code and its orthogonal complement. In particular choose bases for the orthogonal translates and complete them arbitrarily. On the outgoing complement the flip can be identity. For repetition of a row measurement one can derive each transmitted input coherently from the same data bit and compute the parity from a designated payload. The flip need only act on this payload and its return. All the other returns are still freshly encoded and all the marks are necessary for the fully contracted term. Alternatively, for a host sending an odd number of copies the row may add **all** these bits into the sign target. This uses every logical input in the parity, preserves the ideal report, and a designated payload flip again implements (21). These examples concern the indicated packet incidence. A single physical qubit of a single block does not by itself give a vanishing estimate in the microedge calculation.

## A genuine ideal amplifier and its fault bound

Take an odd cycle of \(L=2d+1\) qubits with constraints
\[
                         x_i\oplus x_{i+1}\oplus r_i=0 .
\]
The Hamiltonian is the uniform average of the diagonal rejection projectors. Use all zero signs on YES and one nonzero sign on NO. The input minima are zero and \(1/L\). Indeed the XOR of all residual bits is the parity of the signs, so every NO assignment violates at least one row. The zero assignment attains the bound, and diagonality gives the same lower bound on every superposition.

For each \(i\), take the two simple paths from \(i\) to \(i+d\), of lengths \(d\) and \(d+1\). Give each path its own row player. XORing the original checks along a path cancels every internal variable. Its report is the parity of the two endpoint bits plus the XOR of that path's signs. This is a sign-independent schedule of two-local path checks. The two path signs at \(i\) differ precisely when the full cycle has odd parity. Thus on NO the ideal output Hamiltonian on the witness is **exactly** \(I/2\), while on YES the zero witness is accepted. This is amplification from \(1/L\) to \(1/2\) in the ideal computation. Since \(d\) and \(2d+1\) are coprime, the new endpoint pairs themselves form a single cycle. Its two-copy incidence graph has \(3L\) players, \(4L\) links and maximum degree four, as in the initial example after relabeling.

This computation is robust against corrupt locations in the following explicit sense. The honest hosts first prepare and send their copies, before receiving any data. All pairs of paths with both hosts, both row players and their four links uncorrupted will still give complementary reports on NO. To see this even on entangled states, after the first host stage the two copies of each host value for an untouched pair are supported on the span of the two equal strings, in the prescribed encodings. Operations on other systems cannot enlarge this support. The two ideal row unitaries send it into the subspace of complementary reports. Later operations on systems other than those reports preserve that subspace. This reasoning allows arbitrary correlated operations on the corrupted locations with reference systems. Corruption that acts on a supposedly untouched register must be counted as touching that location.

Each bad host can spoil at most two pairs, each bad row or bad link at most one. For \(b\) corrupted players and \(e\) corrupted links, at least \(L-2b-e\) pairs remain. Hence the ideal mean rejection is at least
\[
             \frac{1-6\epsilon_v-4\epsilon_e}{2},\qquad
             \epsilon_v=b/(3L),\quad \epsilon_e=e/(4L).
\]
This statement concerns an execution with a specified faulty set. It does not assume that every state of small ordinary Hamiltonian energy describes such an execution. That implication is precisely what fails as a route to two fixed spectral thresholds in this family. Equation (19) applies with one changed row in each pair for the two chosen inputs. Taking \(k=\lceil\log_2 L\rceil\) bounds even the largest displacement of a sorted eigenvalue by the original input gap \(1/L\).

## Reproducibility and context

[The exact script](gauge_checks.py) expands the local permutations, individual Choi column supports and Bell bras, and verifies the two raw signs, the switch and (23) on every active basis coordinate up to \(w=2\). The two-wire row has 25 qubits and 65,536 nonzero raw column entries. The script also checks the host contraction with both transmission tensors and the free host input. The two-wire edge has 32 boundary columns in this one-host, one-row test. The raw, clean, and difference Gram matrices are compared on every pair of columns and tested by exact rational elimination at four scale and tilt triples. A separate disjoint-support calculation covers all 8,192 boundary columns per port for \(w=6\), including a direct elimination cross-check on eight of them. This last calculation exploits orthogonality of the traced indices and the common XOR change of coordinates in the raw host sector. The local checks do not diagonalize a large graph.

The finite matrix results `Claim.packet_gauge` and `Claim.return_packets` are proved by `gauge_verified` and `return_packets_verified`. They include the controlled permutation, explicit unitary, normalization at every scale, two-way kernel and projector comparison, translate count, and composition with an arbitrary graph-size sequence of changes. The physical hypotheses are raw isometries, contraction identities, membership of the free boundary in the appropriate test kernel, invariance under the switch omitting the tested port, and equal masses of the indicated translates in two sectors. The circuit arguments above verify those hypotheses. The graph statement is in quadratic form on all vectors, which gives (19) by the usual finite-dimensional min-max theorem.

The external motivation is the spectral soundness question for distributed verification in [Bafna, Nguyen and Zhang](https://arxiv.org/pdf/2610.04952v1), §2.6 and §§8–9, building on [Anshu, Breuckmann and Nguyen](https://arxiv.org/abs/2309.16475). The present family uses **player-local attachments**, including the receiving attachments at each player. See the [open decoder calculation](terminal.md) for the different case in which an untested receiving attachment is absent from the inverse filters of a parent. Unlike the [multiple-width estimate](widths.md), the new result needs only one packet width and allows arbitrary different amplitudes at different players. It compares all eigenvalues with the same physical unitary.

The program signs may vary arbitrarily, while the paired layouts and matched parameters must be the same. The theorem does not apply to unrestricted input-dependent compilation, to all ways of checking a distributed fault-tolerant execution, or to crossed wires that share the very port used for the alternative flip. In particular it does not rule out general constant-gap quantum PCP or a different amplification procedure. It identifies the failure of a spectral inference from the fault guarantee, even at nonzero completeness thresholds, for this explicit family of locally grouped, inverse-sandwiched Choi projectors.

### Formal scope of the cycle and the two notions of soundness

The closed statement `Claim.cycle_barrier` is proved by `cycle_verified`. This includes cancellation along the two arcs, the sharp input bound on all vectors, the exact ideal NO energy, the count of lost pairs for a word unchanged outside corrupted locations, and the compiled comparison under `ParityCycle.localSigns`. The support argument explaining when a coherent execution has this property and the verification of the physical tensor hypotheses are given above.

For equal weighting of all \(3L\) vertex, \(4L\) edge and \(2L\) row output terms, every nonzero state violates terms of total weight at least \(2/9\). Each raw row vertex kernel has equal mass on its two report values by (20). The invertible filter and any invertible diagonal multiplier preserve the fact that both components of every nonzero kernel vector are nonzero. Hence the row's vertex and its own output projector cannot both annihilate the state. Conversely on the zero YES input with common per-player filters and no multiplier, apply the filters to the raw history and normalize. As the amplitudes tend to zero this converges to the normalized all-Bell contraction, which executes the circuit and accepts. All propagation terms annihilate the filtered vector at every positive amplitude. Thus ordinary YES energy can be arbitrarily small. Equation (19) then gives correspondingly small NO energy for growing packet width.

A different argument in [the distance theorem](distance.md) applies when the row sends back the actual incoming shares after copying a decoded report and undoing the decoder. It allows a single bare qubit per tested return and has no assumption on the receiving host's clean marginal.
