# The classical feedback cost of preparing low-energy NLTS states

Measuring all the checks of a quantum code and correcting their signs can prepare a ground state in constant quantum depth. How much classical information must influence the preparation? For the CSS Hamiltonians of Anshu, Breuckmann and Nirkhe, the answer at constant depth is linear in the number of qubits. This remains true if the controller measures arbitrarily many ancillas, compresses the results globally, randomizes its choices and changes the wiring. A heralded protocol can pay some or all of this cost through the negative logarithm of its success probability. Both endpoints and every intermediate split are attainable up to constant factors on the same codes.

## Reusable core & next barrier

Freeze the *choices of instruments*, leaving their outcomes random. On disjoint input light cones the frozen circuit gives independent check outcomes. The entropy required to bias these outcomes bounds the information used to choose a schedule. Theorem 1 gives the binary relative-entropy rate even for noncommuting Hamiltonian terms. Theorem 2 allows entangled input advice and uses a single readout common to every possible frozen circuit. Theorem 3 gives an exact feedback–heralding rate region for syndrome measurement followed by Pauli correction, including redundant checks. The constant in the linear lower bound for unrestricted adaptive preparations can differ from the optimal constant for syndrome correction. Neither a hardness reduction nor a lower bound on the time for classical decoding follows from these state-preparation theorems.

## Model

Use natural logarithms. Write \(d_2(x\|y)\) for binary relative entropy, \(h(x)\) for binary entropy, with their usual endpoint limits. Let
\[
 H=m^{-1}\sum_{i=1}^m E_i,\qquad 0\le E_i\le I,
\]
on qubits, with each term supported on at most \(k\) qubits and each qubit in at most \(\Delta\) supports. Take \(k,\Delta\ge1\). A local instrument is a finite family of completely positive maps whose sum preserves trace. Every wire, including each ancilla or fresh wire, is a qubit. A depth-\(d\) circuit has \(d\) layers of instruments on disjoint sets of at most \(g\) wires, with arbitrary connectivity, product ancillas, and unused outputs traced out. All fresh wires can be included as independent inputs at time zero, with identity gates until first use. Structural cones trace all inputs of each gate, including a reset or a joint state-preparation channel. Fresh local quantum randomness or environments are independent between operations. Data-dependent output selection or relabeling must be included in the schedule (an output injection for each frozen schedule suffices). All alphabets and circuits are finite, with no bound on their size.

An independent public classical seed \(S\) is available. Given the seed, past layer choices \(Y_{<j}\), and past raw readouts \(T_{<j}\), a classical kernel \(\pi_j\) chooses the entire next layer \(Y_j\), including all instruments and their locations. Its fresh randomness is independent of the quantum system given that history. Retained private coins can be put in the seed. Success \(A\) is any randomized classical predicate of the final history, with probability \(p>0\). There is no free measurement of a global quantum success effect. Write \(Y=(Y_1,\ldots,Y_d)\), pad halted circuits, and include any final controlled correction in the depth and schedule. The input is a product state conditional on \(S\) until Theorem 2.

An alternative accounting uses channel labels. A layer label can specify just a tensor product of bounded-arity trace-preserving channels and their wiring. Conditional on that label and the full past, allow any choice of instrument realizing that channel when its outcomes are summed. Record the refinement choice and its outcomes in the raw history. This includes randomized refinements, provided the conditional instrument summed over all its labels gives the declared channel. In a frozen schedule these refinements can still depend on the past: summing each new instrument applies the same linear channel to every previous subnormalized branch, so induction gives the same unconditioned frozen output. The refinement choice itself is free under this convention. A later channel choice that uses its record is charged through the feedback kernel. For the lower bounds only the declared unconditioned channel must factor across the disjoint gates. The same argument even permits a joint refinement of that product channel. The physical preparation below uses local instruments. Branches can be defined arbitrarily at histories of zero true probability, using an admissible refinement of the declared channel.

For \((s,y)\), the *frozen circuit* applies this fixed schedule, summing over each instrument's outcomes. Its output is \(\sigma_{sy}\). Suppose every such output has energy at least \(b\); it suffices to know this for schedules of positive probability on success. Write \(a\) for the mean energy conditioned on success. Set \(q=\min(m,k\Delta g^{2d})\). In every result one can instead use any common integer upper bound on the chromatic numbers of the following graphs. For each schedule put a vertex at each check and join checks whose backward input cones intersect. A cone has at most \(kg^d\) input wires, and each input wire influences at most \(g^d\) outputs incident on at most \(\Delta g^d\) checks. The closed neighborhood has size at most \(k\Delta g^{2d}\) for a nonempty support. An empty support gives an isolated vertex. Greedy coloring and padding by empty classes suffice.

## Theorem 1. The cost of adaptive preparation

For \(a<b\),
\[
 H(Y\mid S,A=1)+\log(1/p)
 \ \ge\ \frac m q\, d_2(a\|b)+D(P_{S|A=1}\|P_S).                 \tag{1}
\]
For deterministic success the potentially smaller quantity
\[
 J=\sum_{j=1}^d I(Y_j;T_{<j}\mid S,Y_{<j})
 \ \ge\ \frac m q\,d_2(a\|b)                                      \tag{2}
\]
suffices. In particular an arbitrary, fixed stochastic instrument can return many bits for free. Only their subsequent influence on the quantum operations can contribute to \(J\).

**Frozen measurements.** Measure any one color of checks on the frozen circuit with the binary POVMs \((I-E_i,E_i)\). The joint law is a product with means \(v_i=\operatorname{tr}(E_i\sigma_{sy})\). Indeed, pull a product of measured effects backwards through the unconditioned local channels. Outside the cones the adjoints preserve the identity. A gate meeting two cones would put its input wires into both backward cones. Thus the product stays separated at every layer, and its input expectation factors. The same argument covers discarded wires and arbitrary local mixed inputs. Different colors can be tested on separate mathematical copies of a state; no joint measurement across the colors is used here.

Let \(\alpha_{sy}=P(A=1,Y=y\mid S=s)>0\) and \(\rho_{sy}\) be the corresponding conditional output. Expanding the frozen state as a sum of positive subnormalized states over raw histories \(t\), its summand for \(t\) enters \(\alpha_{sy}\rho_{sy}\) multiplied by the product of the controller's decision probabilities and the final acceptance probability. Each multiplier is in \([0,1]\). Hence \(\alpha_{sy}\rho_{sy}\le\sigma_{sy}\). For any single color the measured law \(P\) of \(\rho_{sy}\) is pointwise dominated by \(Q/\alpha_{sy}\) for the frozen product law \(Q\). Therefore
\[
 -\log\alpha_{sy}\ \ge\ D(P\|Q)
 =D(P\|\textstyle\bigotimes_i P_i)+\sum_i d_2(u_i\|v_i)
\]
where \(u_i=\operatorname{tr}(E_i\rho_{sy})\) and the sum runs over this color. Sum over colors, divide by \(q\), and apply joint convexity of binary relative entropy first over the \(m\) checks and then over the conditional law of \((s,y)\) on success. The first argument becomes \(a\); the second is at least \(b\), and \(d_2(a\|v)\) increases for \(v>a\). Finally
\[
 \mathbb E[-\log\alpha_{SY}\mid A=1]
 = H(Y\mid S,A=1)+\log(1/p)-D(P_{S|A=1}\|P_S).
\]
These identities prove (1). More precisely, in the frozen experiment let \(K_{sy}(t)\) be its full raw-history law and let \(\eta_{sy}(t)\) multiply its raw branch in the successful protocol (including the acceptance coin probability). Comparing the true successful joint law to \(P(s,y\mid A=1)K_{sy}(t)\) gives the sharper budget
\[
 \mathbb E[\log(\eta_{SY}(T)/\alpha_{SY})\mid A=1]\ \ge\ (m/q)d_2(a\|b).
\]
Indeed this expectation is their classical relative entropy, and the conditional output kernels agree given \((s,y,t)\). Data processing to each color gives the preceding sum of marginal divergences. Dropping \(\log\eta\le0\) gives (1); for \(p=1\) the expression is exactly (2).

**Information used by a randomized controller.** For \(p=1\), let \(K_{sy}(t)\) be the frozen raw-history law. The true joint law is \(P_S(s)K_{sy}(t)\prod_j\pi_j(y_j\mid s,y_{<j},t_{<j})\). The law obtained by drawing the schedule in advance is \(P_S(s)P(y\mid s)K_{sy}(t)\). Their relative entropy is exactly \(J\), by factoring \(P(y\mid s)\) into its causal probabilities. Given \((s,y,t)\), the same quantum state and readout kernel are used in the two experiments. For each color index, data processing to \((s,y,\text{check outcomes})\) and the identical \((s,y)\) marginals give a conditional relative entropy bounded by \(J\). Within that color the frozen law factors as above. Summing and applying joint convexity proves (2). This charged information can be strictly smaller than the schedule entropy, for instance under independent random choices of gates.

The factor \(m/q\) can be exact in the frozen-circuit comparison. Prepare \(L\) independent fair classical qubits, record their values locally, use \(q\) copies of the bit-one check per qubit, and accept only the all-zero record. Then \(m=qL,\ b=1/2,\ a=0,\ -\log p=L\log2\); the actual cone graph is a union of \(q\)-cliques. This example tests (1) for the specified frozen circuit.

## Theorem 2. Entangled input advice

Now the conditional input may be an arbitrary state \(\omega_s\). Let
\[
 K=\mathbb E_s\inf_{\tau_s\ {\rm fully\ separable}}D(\omega_s\|\tau_s)
\]
with quantum relative entropy and separability across input wires. Assume the energy floor \(b\) holds for **every product input** for each frozen schedule used by the controller, including unsuccessful trials. Set \(u(x)=(x+(3^k-1)/2)/3^k\). For commuting projector checks one may take \(u(x)=x\). Then
\[
 K+J+h(p)\ \ge\ p\,\frac m q\,d_2(u(a)\|u(b))\qquad(a<b).         \tag{3}
\]
Here \(J\) is computed on all trials. At success probability one, linear relative entropy of entanglement in the input and linear feedback information are interchangeable terms in a necessary resource budget at constant depth.

**One measurement for every schedule.** Independently measure each output qubit in a uniformly random Pauli basis and keep both basis and sign. For outcome projector \(P\), use reconstruction matrix \(D_P=3P-I\). For a one-qubit state \(R\), the mean of \(D_P\) equals \(R\): on writing \(R=(I+v\cdot\sigma)/2\), dephasing along axis \(j\) keeps just the \(v_j\sigma_j\) component, so \(3\,\mathbb E[P]=R+I\). Linearity on the Pauli basis gives the tensor identity for entangled states. Thus the real score \(f_i=\operatorname{tr}(E_i\bigotimes_{v\in\mathrm{supp}(i)} D_{P_v})\), with the trace over that support, is unbiased. Each reconstruction matrix has trace one and trace norm three. Its tensor product on \(k_i\) sites has positive and negative parts of traces \((3^{k_i}+1)/2\) and \((3^{k_i}-1)/2\). Hence \(X_i=u(f_i)\) lies in \([0,1]\) and its mean is \(u(\operatorname{tr}(E_i\rho))\). For commuting projectors use their simultaneous spectral measurement and take \(X_i\) to be the measured bits. Each color's marginal is the simultaneous local measurement on disjoint supports, even when other colors overlap.

Let \(Z=\sum_i X_i\). For any frozen circuit on a product input, the scores are independent within each color. Hölder's inequality with \(q\) factors, the chord bound \(e^{tX}\le1-X+Xe^t\), and the arithmetic-geometric mean inequality give, for \(t<0\),
\[
 \mathbb E e^{tZ/q}
 \le\prod_i(1-\mathbb E X_i+e^t\mathbb E X_i)^{1/q}
 \le (1-u(b)+u(b)e^t)^{m/q}.                                     \tag{4}
\]
The last inequality uses the common lower energy floor and \(e^t<1\). The measured score is the same for every choice of coloring. Bound (4) is linear in the measured law on its left, so it also holds for arbitrary mixtures of product inputs and frozen schedules, even with different colorings. If \(P\) is the readout law of any state of energy \(a<b\), and \(Q\) is any such reference law, the entropy variational inequality applied to \(tZ/q\) and (4) gives
\[
 D(P\|Q)\ge (m/q)\sup_{t<0}\{t u(a)-\log(1-u(b)+u(b)e^t)\}
 =(m/q)d_2(u(a)\|u(b)).
\]
The variational inequality follows by subtracting the nonnegative relative entropy to the exponentially tilted law; endpoints follow by limits. For an operational form, fix \(u(a)<z<u(b)\) and accept when \(Z\le mz\). Under any state of energy at most \(a\), Markov's inequality gives acceptance at least \(1-u(a)/z\). Against every mixture of frozen product-input circuits, (4) and exponential Markov give acceptance at most \(\exp[-(m/q)d_2(z\|u(b))]\). For general effects this test uses one copy and single-qubit Pauli measurements; its threshold and readout are independent of the proposed circuit.

**Fractional coloring.** Equations (1)–(4) also hold with \(q\) equal to the largest fractional chromatic number of the cone graphs. To see this, use a \(B\)-fold coloring with \(A\) independent sets, each check appearing exactly \(B\) times, so \(q=A/B\). Such optimal colorings exist for finite graphs by rational linear programming; choose a common denominator across schedules, duplicate classes and pad with empty classes as needed, and delete excess occurrences. In the proofs of (1) and (2) each marginal divergence is then counted \(B\) times across \(A\) measurements. For (4) write \(e^{tZ/q}=\prod_{j=1}^A\exp[(t/A)\sum_{i\in I_j}X_i]\) and apply Hölder with \(A\) factors. Each check again occurs \(B\) times, giving (4) with exponent \(mB/A\).

**Charging the input and the feedback.** Compare the true experiment to one begun with a fully separable reference \(\tau_s\) and run with the feedback kernels replaced by \(P(y_j\mid s,y_{<j})\). Keep the entire history as a classical register. Initial relative entropy is \(\mathbb E_s D(\omega_s\|\tau_s)\). Attaching the next classical choice adds exactly \(I(Y_j;T_{<j}\mid S,Y_{<j})\): on each classical block the quantum state is unchanged and the new classical likelihood ratio factors out of its logarithm. Applying the same controlled instrument, keeping the raw readout, cannot increase quantum relative entropy. Induction, followed by the common acceptance kernel and common readout, bounds the final classical relative entropy by \(\mathbb E_s D(\omega_s\|\tau_s)+J\). Without its success mark, the reference readout \(Q\) is a mixture of frozen separable-input readouts, because its channel labels ignore \(T\) and summing the possibly history-dependent refinements applies the declared channel on each branch. For either mark, the subprobability \(Q(A=i,\cdot)\) is bounded by \(Q\). Expanding relative entropy over the two marks therefore gives the lower bound \(pD(P_{\rm success}\|Q)-h(p)\) (the failure conditional divergence to \(Q\) is nonnegative). Apply (4) and take the infimum over \(\tau_s\). This proves (3).

**An entangled equality case.** On each of \(L\) disjoint pairs take the check \(I-|\Phi_+\rangle\langle\Phi_+|\), where \(\Phi_\pm=(|00\rangle\pm|11\rangle)/\sqrt2\). At depth zero every product input has energy at least \(1/2\), by Cauchy–Schwarz on the two local amplitudes. The pair supports are disjoint, so the actual cone graph has chromatic number \(q=1\). Supply \(L\) copies of \((1-a)|\Phi_+\rangle\langle\Phi_+|+a|\Phi_-\rangle\langle\Phi_-|\) with \(0\le a<1/2\). They have energy \(a\). Comparison to the separable reference which gives each pair the equal classical mixture of \(00\) and \(11\) costs \(L(\log2-h(a))\) in relative entropy, by diagonalizing in the two Bell signs. Equation (3) gives exactly this lower bound. Thus the binary rate in the commuting, advice-assisted comparison can be attained throughout an interval.

## Sharp order on an NLTS family

Use the explicit CSS Hamiltonians of Anshu, Breuckmann and Nirkhe, normalizing by their \(m=\Theta(n)\) checks. Their Theorems 1 and 5 give constants \(b,c>0\) such that preparations by two-qubit unitaries of depth below \(c\log n\) have energy at least \(b\) for all sufficiently large family members. Their circuit model permits discarding purification qubits (see the proof of Fact 4). The same energy floor holds, with an adjusted \(c\), for frozen bounded-arity instruments. After omitting the classical record each local operation is a channel on bounded dimension. Its Stinespring dilation needs at most the product of input and output dimensions in environment dimension. Pad to a unitary and decompose that bounded-size unitary into a bounded number of two-qubit gates. Disjoint gates in a layer can be dilated in parallel with private ancillas. Mixed product inputs have local purifications as well. The cost is \(O_g(d+1)\), regardless of the number of raw outcomes. For fixed \(g\), every protocol of sufficiently small logarithmic depth achieving \(a\le b/2\) therefore obeys
\[
 H(Y\mid S,A=1)+\log(1/p)=\Omega(n/g^{2d}).
\]
At constant depth the cost is \(\Omega(n)\). At \(p=1\) it also costs \(\Omega(n)\) in \(J\) alone for product inputs, or in \(J+K\) with entangled inputs.

For the matching construction, let \(M_X\) be the binary matrix of the \(X\)-check supports, with image \(C\) and rank \(r\le n\). Initialize \(|0^n\rangle\) and measure all \(X\) checks. The \(Z\) checks commute with the measurements and retain sign \(+1\). One private \(|+\rangle\) control per row, controlled bit flips on its incident data qubits, and an \(X\) measurement of the control implement the commuting projectors. All controlled flips commute here. The bipartite incidence edges can be greedily colored in a constant number of colors since row and column weights are bounded; perform one color per layer. If \(W\) records the binary \(X\) syndrome, then
\[
 \mathbb E (-1)^{v\cdot W}
 = \langle0^n|X^{M_X^\top v}|0^n\rangle
 = {\bf1}_{M_X^\top v=0}.
\]
Character orthogonality gives the uniform law on \(C\), including when the rows are dependent. Applying \(Z^z\) adds \(M_X z\) to the measured syndrome and preserves all \(Z\) checks. Fix a linear right inverse on \(C\). One layer of single-qubit corrections suffices to reach zero energy. At \(p=1\) its schedule has entropy \(r\log 2\); injection holds since distinct syndromes require distinct correcting strings.

More generally choose linear coordinates on \(C\), herald on \(j\) of the \(r\) coordinate bits being zero, and correct with the right inverse using the remaining bits on success. This gives
\[
 p=2^{-j},\qquad H(Y\mid S,A=1)=(r-j)\log2,\qquad a=0
 \quad(0\le j\le r).
\]
When the choices of channels use no feedback, all random channel choices can be drawn in advance as part of the seed. Equation (1) then gives \(p\le \exp[-(m/q)d_2(a\|b)]\), even if the final herald uses all raw outcomes. This also covers \(J=0\) computed on the unconditioned law: each controller kernel then equals the history-independent kernel given the seed and preceding choices, almost surely, so replacing it by that kernel preserves the law by induction. In the construction with \(j=r\), the zero correction can be used on all trials. Write \(d_0\) for the constant depth of this construction. At every fixed depth \(d\ge d_0\), for each fixed target energy density \(0\le a_*<b\), the largest no-feedback success probability with conditional energy at most \(a_*\) is \(\exp[-\Theta(n)]\). The constants may depend on \(a_*,d,g\).

For intermediate \(j\) the law on failed trials can use any fixed correction. The lower bound with \(j=0\) also implies \(r=\Omega(n)\) on this family. This construction establishes the order of the optimum over general protocols on a growing NLTS family. The next result determines the asymptotic per-block rate region for many independent copies of a fixed block, within the syndrome correction scheme.

## Theorem 3. The syndrome correction rate region

Use \(L\) independent copies of a fixed CSS block prepared and measured as above. Permit arbitrary classical heralding and a Pauli \(Z\) correction on each block, jointly chosen from all readouts. Charge the entropy of the selected corrections conditional on success and on any independent shared seed. The distortion of a successful trial is the total number of residual violated \(X\) checks divided by \(L\); the normalized Hamiltonian energy per block is this distortion divided by its total number of checks. For \(D\ge0\) put
\[
 h_C(D)=\max\{H(V): V\in C,\ \mathbb E |V|\le D\},
\]
where the maximum ranges over laws on \(C\) and \(|\cdot|\) is Hamming weight in the original check coordinates. For successful *conditional mean* distortion at most \(D\), the closed region of nonnegative budgets \(R\) (correction entropy per block) and \(E\) (negative log success probability per block) is precisely
\[
                     R+E\ \ge\ \log |C|-h_C(D).                   \tag{5}
\]
Budgets are limsup upper bounds as \(L\to\infty\). Achievability even enforces the distortion bound on every accepted word. The rate is zero at and above the uniform mean weight. At \(D=0\) the sum rate is \(r\log2\).

**Converse.** Before heralding, \(W^L\) is uniform on \(C^L\) for each seed. Given seed \(s\) and success its maximum point mass is at most \(1/(|C|^Lp_s)\), where \(p_s=P(A=1\mid s)>0\). Entropy dominates minus log maximum mass. Averaging over successful seeds and using \(\mathbb E[\log p_S\mid A=1]=\log p+D(P_{S|A=1}\|P_S)\) gives a lower bound \(L\log|C|+\log p\) on the conditional entropy of the input word. A correction label and the residual word together recover this word. By entropy subadditivity and concavity of \(h_C\) (mix the feasible laws), the residual word has entropy at most \(Lh_C(D)\) on success. Conditioning on the seed only decreases the latter entropy. This proves the finite-block inequality underlying (5).

**Achievability.** Let \(V_L\) be the number of words in \(C^L\) of total weight at most \(LD\). Then \(L^{-1}\log V_L\to h_C(D)\). Indeed an empirical type \(\nu\) has between \(e^{LH(\nu)}/(L+1)^{|C|}\) and \(e^{LH(\nu)}\) words, by the multinomial type bounds (or Stirling's formula with \(O_C(\log(L+1))\) error). There are at most \((L+1)^{|C|}\) types. For \(D>0\), a feasible maximizer mixed slightly with the zero word has strict slack, or already has weight zero. Approximate this law by denominator-\(L\) types and let the mixing weight decrease to zero after the limit. For \(D=0\), \(V_L=1\).

Select \(M=\lceil e^{LR}\rceil\) independent uniform centers in \(C^L\). Translation in the subgroup preserves the sizes of the distortion balls. Their expected covered fraction is \(1-(1-V_L/|C|^L)^M\), at least \((1-e^{-1})\min(1,M V_L/|C|^L)\). Fix a realization at least as good as its mean. Accept exactly the covered syndromes and apply a right-inverse correction for the first covering center. The entropy is at most \(\log M\), and the limiting success exponent is at most \(\max(0,\log|C|-h_C(D)-R)\). Both boundary intercepts have the literal operational interpretation. A single center has zero correction entropy and accepts a fraction \(V_L/|C|^L\). Conversely, use \(M=\lceil(|C|^L/V_L)(L\log|C|+1)\rceil\) centers. The expected number of uncovered words is at most \(|C|^L\exp[-MV_L/|C|^L]<1\), so a deterministic full cover achieves the rate intercept with success probability exactly one. The construction is an existence proof for a deterministic codebook; its search complexity is unrestricted.

## Evidence and scope

The proof of the adaptive lower bound is uniform over nongeometric gates and over all finite classical controllers. The exact rate (5) specializes a uniform additive source-coding argument to the physical syndrome space; it charges the actual correction entropy and allows heralding. Equations (1)–(3) apply outside this restricted correction scheme. The decision complexity of approximating a general local Hamiltonian to constant energy density remains open.

The [sources and comparison](sources.md) give the literature boundary. Run the two finite checks locally:

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

The checks exercise finite instances and algebraic identities. The uniform conclusions in \(n,d,L\) follow from the proofs above.
