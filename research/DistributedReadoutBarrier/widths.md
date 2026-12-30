# A fixed family of distributed circuits rules out two constant spectral thresholds

## The bound

For every \(r\ge1\) there is a **single pair** of layouts, made of \(r\) components, with the following properties.

* The input YES instance is satisfiable. The NO instance is a bounded-degree four-local parity Hamiltonian with normalized energy at least \(1/16\) on **every** physical state. The two inputs use the same supports.
* The output parent checks are orthogonal reject projectors on one or two players, grouped by player as in [the packet construction](scales.md). There is no measurement noise or tilt in this result. Each player has the same number \(D\) of Bell labels. Every nonidentity label receives the same positive amplitude \(\rho\) relative to identity. This includes every common choice of the group odds \((D-1)\rho^2\).
* For every \(\rho>0\) and **every** unit vector \(\psi\) on the YES physical space, there is a unit vector \(\phi\) on the NO physical space with
\[
 \langle\phi,H_N(\rho)\phi\rangle
 \ \le\ \langle\psi,H_Y(\rho)\psi\rangle+\frac{2}{r}.                 \tag{5}
\]
The output averages give each component weight \(1/r\). Within a component use any normalized nonnegative weights on the indicated terms, matched between the two sides. There is no requirement of product structure on \(\psi\).

In particular no fixed \(0\le a<b\le1\) can serve as spectral completeness and soundness thresholds for all such layouts. Take \(r>2/(b-a)\). If a YES state costs at most \(a\), the paired NO minimum is less than \(b\). This argument also treats positive completeness error. The layouts and inputs precede the choice of \(\rho\). Even a choice depending on the entire common layout fails.

The result concerns an open spectral upgrade of the distributed, filtered verification method of [Bafna, Nguyen and Zhang](https://arxiv.org/abs/2610.04952), §2.6. The precise convention here has one raw transmission Choi tensor per crossing wire, both attachments in their respective player groups, and no independent edge buffer filter. The argument concerns ordinary energy on the full space. It makes no claim against Theorem 9.3's combinatorial guarantee or the Quantum PCP conjecture itself.

## Local data and the construction

Use the [sparse source](readout.md) on \(8n\) bits with \(16n\) rows and at most 16 occurrences per bit. Any collection of at most \(\lfloor n/8192\rfloor\) rows is satisfiable. Set all signs to zero to form the YES partner. Repeat each input \(r\) times on disjoint systems and average. Each NO summand extended by the identity is at least \(I/16\), so the input retains its gap on the tensor product.

Use the 32-regular layout in [the circuit realization](scales.md) in each component. Each site has one public row. A host sends computational copies of a bit to its rows, the rows compute parity, return the copies and the hosts uncompute them. Each residual bit is then encoded into five shares at distinct sites by a distance-three code. The auxiliary systems end in fixed states. Each directed link carries three freshly encoded one-qubit messages including any unused zero slots. There are \(L=93\) unchecked outgoing logical messages at either endpoint of an edge test, and 96 at a lone vertex, between \(L\) and \(2L\). The edge term tests every transmission on that edge, and the raw local computation at each endpoint. The vertex term tests just that local computation. Output terms reject the nonzero report.

For a sign \(b_j\), initialize the parity target as \(|b_j\rangle\) and XOR the four bits into it. Alternatively implement the sign by a dedicated nonterminal \(X^{b_j}\) gate. Include every initialization and every such gate in the corresponding computation constraint. In the first implementation let \(U\) flip exactly the indicated **raw initialization qubits**. In the second let it flip the corresponding output halves of the nonterminal raw gate Choi tensors. The same \(U\) obeys
\[
        G_{N,a}U=UG_{Y,a}\quad\text{for every test }a .
\]
It acts before filtering, changes the specified tensors, leaves all other raw tests intact, and never flips a terminal report. It need not preserve the Bell labels. This simultaneous raw equivalence is `rawMatch`. A separate conjugacy for each test would not suffice.

In component \(i=0,\ldots,r-1\) encode each message onto
\[
                  k_i=48r\,4^i
\]
physical wires, inverting the isometry on receipt and retaining all auxiliary outputs. Fresh encoding is required also on relays. Reversible repetition is one explicit choice. The argument also allows other isometries with unitary extensions. Equalize the number of Bell bonds per site by inserting local identity gates before the terminal outputs. Equalize any remaining private dimensions with untouched spectators, initialized to a fixed state in honest histories. These choices retain the two-player support of the checks. The incoming and outgoing attachments alone ensure
\[
         D\ge 2^{4k_iL} .
\]
Take \(n\ge\max(16384,2^{k_{r-1}})\). Thus \(k_i\le\log_2 n\), and two inspected players see few enough active rows. Aggregate the bounded number of local stages into unitary gates on \(O(k_{r-1})\) qubits per site, with separate initialization and Choi tensors. There are \(O(\log n)\) qubits per site including Bell bonds, and the local dimension and the dense descriptions of one- and two-player matrices are polynomial in \(n\) for fixed degree. This last assertion counts matrix entries. It does not require arbitrary real \(\rho\) to have a finite exact bit representation. The source existence proof is nonuniform. For \(n=2^{k_{r-1}}\) the displayed loss is \(O(1/\log\log n)\).

The finite argument below only needs \(L\ge1\), an unchecked bundle of at least \(L\) complete messages per player on the NO side, and at most \(2L\) exposed messages per player for the kernel estimate. It uses
\[
      \tau_i=2^{-(k_i-1)L},\qquad
      \mu_i=\frac{2^{2(k_i+1)L}}{D},\qquad \epsilon=\frac1{24r}.
\]

## Two estimates on a single component

Drop \(i\) for the moment. For a checked player write \(Z\) for projection onto its clean Bell label and \(Q=Z+\rho(I-Z)\). An inactive factor is modeled by \(Z=0\), so that \(Q=\rho I\) only rescales a kernel. For vertex terms activate one factor, for edge terms both, and for output terms neither. The reject projector \(H\) corresponding to raw reject projector \(G\) satisfies \(\ker H=Q_1Q_2\ker G\).

**Small contribution from a locally satisfiable NO instance.** The fixed physical candidate has all labels clean, all reports zero and the private state of the reference input. For each test choose a different auxiliary input satisfying the inspected rows. Its clean output agrees locally with this candidate by erasure correction. As in the [open-port argument](ports.md), project the free halves of the unchecked outgoing transmission tensors onto their encoded subspaces. Both projections preserve the raw kernel and the clean slice. On each single-player fault sector the total unweighted squared norm is at most \(D\tau\). On the double-fault sector the bound is \((D\tau)^2\) by joint uniformity of both cut inputs, proved in [the tradeoff calculation](scales.md). A vertex term can use an additional player on which it acts by the identity. Output terms already vanish. Thus for \(z=D\tau\rho^2\),
\[
             e_N\le\min(1,2z+z^2)\le 3z.                           \tag{6}
\]

**Closeness to the raw reject projector.** For each propagation test on either side, and either one or both active factors, (4) of [the tradeoff proof](scales.md) gives
\[
 \|Z_j u\|^2\le\mu\|u\|^2,\qquad
 \|Z_1 Z_2 u\|^2\le\mu^2\|u\|^2\qquad (u\in\ker G).               \tag{7}
\]
Indeed, if \(l\le2L\) outgoing logical messages are unchecked, open their \(kl\) physical wires. There are \(2^{kl}\) possible symbols, of which only \(2^l\) occur at clean interior labels, and \(D/2^{2kl}\) remaining Bell labels. The latter are uniform for raw kernel vectors by unitary contraction in causal order. The unchecked outgoing halves themselves need not be uniform. Cauchy–Schwarz on the matching open indices gives \(2^{(k+1)l}/D\le\mu\) per active player. For a joint chart use the product of the dimensions and carry out the contractions together. An inactive factor satisfies (7) trivially.

Suppose \(\mu\le\epsilon^2\), \(\mu\le\epsilon^2\rho^2\), and \(0<6\epsilon\le1\). Normalize the filter by
\[
 F=\rho^{-2}Q_1Q_2=(I+tZ_1)(I+tZ_2),\qquad t=\rho^{-1}-1.
\]
Both \(\rho\le1\) and \(\rho\ge1\) give \(t^2\mu\le\epsilon^2\). Expand \(F-I\) into three summands and use (7). Then
\[
 \|(F-I)u\|^2\le3(2t^2\mu+t^4\mu^2)\|u\|^2
             \le9\epsilon^2\|u\|^2 .
\]
Also \(\|Fu\|\ge(1-3\epsilon)\|u\|\ge\|u\|/2\). Consequently in each direction every vector in one kernel has an approximant in the other within \(6\epsilon\) times its norm.

For clarity set \(\theta=6\epsilon\). Decompose any vector \(v\) as \(Gv+w\) with \(w\in\ker G\). Choose \(w'\in\ker H\) within \(\theta\|w\|\) of \(w\). Using the contraction \(H\) gives
\[
 \begin{aligned}
 \|Hv\|^2&\le\|Gv+(w-w')\|^2\\
 &\le(1+\theta)\|Gv\|^2+(\theta+\theta^2)\|w\|^2\\
 &\le\|Gv\|^2+2\theta\|v\|^2 .
 \end{aligned}
\]
The reverse bound follows by exchanging the projectors. Apply the estimate on both sides and conjugate the raw tests by the common \(U\). For every unit \(v\) and every normalized component average this proves
\[
               E_N(Uv)\le E_Y(v)+24\epsilon .                     \tag{8}
\]
At a large scale this proves a comparison even when both costs remain bounded away from zero.

## Combining the widths

More generally assume \(0<6\epsilon\le1\), \(0\le\mu_i\le\epsilon^2\), \(0\le\tau_i\), and
\[
                 D\tau_j\mu_i\le\epsilon^3\quad(i<j).
\]
If \(D\tau_i\rho^2\le\epsilon\), use (6) and nonnegativity of YES energy. If \(\mu_i\le\epsilon^2\rho^2\), use (8). There is at most one remaining index. Were \(i<j\) both exceptions, multiplication of \(\epsilon^2\rho^2<\mu_i\) by \(D\tau_j\rho^2>\epsilon\) would contradict the separation inequality. Charge the exceptional component at most one.

For the explicit integers above,
\[
 4k_iL-2(k_i+1)L\ \ge48r,\qquad
 (k_j-1)L-2(k_i+1)L\ \ge72r\quad(i<j).
\]
Since \(24r\le2^{24r}\), these imply both required inequalities with \(\epsilon=1/(24r)\).

Finally, given **any** YES state vector, split it at factor \(i\) and fix a basis in the other factors. Its \(i\)-th term expectation is the average of the expectations of the normalized nonzero slices with weights given by their squared norms. Choose a slice costing no more than this average. Apply the appropriate comparison to that slice. Tensor the chosen NO vectors over \(i\). Their normalized energy is the mean of their component energies. This proves a total loss \(24\epsilon+1/r=2/r\), as in (5). A density matrix on the YES side can be handled by first selecting one vector from its spectral decomposition.

## Restrictions and verification

This construction uses a common positive scale, also common across the two promise cases. A separate choice per component or traffic profile can defeat the step bounding the number of exceptional indices. The disjoint union is deliberate. If additional normalized positive terms of total weight \(\xi\) are mixed into both sides, the same argument gives loss at most \(2/r+\xi\). No assertion follows for arbitrary couplings of substantial weight. No independent edge filters, decoding guarantees, or universal reductions are assumed.

* **Lean.** `Claim.width_barrier` and `Claim.packet_family` in `Statement/Widths.lean` are proved by `widths_verified` and `packet_family_verified`. The source, normalized tensor-product energy on both sides, estimate on every raw kernel vector from `openChart`, projection comparison, exceptional index count and the integer schedule are included. The dependency audit at `305dbe0ad9a17889bf6451d169959c4f0aeb1d2c` returns `propext`, `Classical.choice` and `Quot.sound`.
* **Argument.** The translation from gates to the coordinate hypotheses, layout construction, size calculation and mixed-state extension are given in the notes. There is no formalization here of a complete distributed compiler.
* **Exact checks.** [Raw Choi calculations](choi_checks.py) build Gram entries for a two-site circuit with arbitrary free outgoing transmission inputs. They check flatness, the terminal half probability, the caps and the filter-distance bounds on all columns, including phase and off-diagonal checks. [Width checks](width_checks.py) verify the threshold intervals and the finite dimension inequalities with integer arithmetic. The [three-player circuit](packet_checks.py) tests actual payload routing separately.
