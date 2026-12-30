# A spectral obstruction for distributed measurement histories

**Result.** There are constant-degree four-qubit commuting Hamiltonians of normalized ground energy at least \(1/16\) on which a broad class of distributed readout constructions has *vanishing physical ground energy*. This holds for all placements of the records inspecting at most a fixed linear fraction of the distinct input rows per propagation term and all weights of the checks, under the finite bound below. Each term may inspect the actual publicly readable copies. The private residual data must correct erasure of the players inspected by that term.

This answers a restricted version of the spectral question in [Bafna, Nguyen and Zhang, v1](https://arxiv.org/abs/2610.04952), §2.6, for the low-fault-weight history architecture of §§6–9. Theorem 9.3 there targets the probability of violating a test *at all*, as defined in Definition 9.2. That guarantee is compatible with our upper bound. The general constant-gap conjecture remains open.

## Finite theorem

For every integer \(n>0\) choose a single system \(A\) of \(16n\) four-bit parity checks on \(8n\) bits. Each row has four distinct wires and each wire occurs at most 16 times. Write \(b_j(x)\) for the rejection bit of row \(j\). Its diagonal projector is the indicator of \(b_j(x)=1\). The uniform average \(H_A\) satisfies \(H_A\succeq I/16\).

The choice precedes **all** of the following data.

* Use a finite register of group labels \(f\), a classical record register \(y\in\{0,1\}^c\), and arbitrary private qubits \(z\), including every discarded register. A zero label means no fault in that group. Finite unequal alphabets can be padded by zero-amplitude labels. The record before noise is \(r_i(x)=b_{\pi(i)}(x)\) for active \(i\) and zero on padding. Copies and repetitions are unrestricted.
* Let \(\beta_0=1\). At each label the unfiltered output \(B_{xf}\) has norm one. At \(f=0\) require
  \[
  B_{x0}=\sum_y r_{xy}|y\rangle|h_{xy}\rangle,\qquad
  r_{xy}=\prod_i\sqrt{\Pr[y_i\mid r_i(x)]},
  \]
  with unit hidden vectors and independent binary flips of rate \(0\le\gamma<1\). For zero probability branches one may extend the hidden vectors arbitrarily subject to the diagonal condition below.
* A propagation check \(L\) is a positive contraction on a set of groups \(J\), records \(S\), and private qubits \(R\), tensored with identity elsewhere. One may enlarge any of the sets. Require at most \(\lfloor n/8192\rfloor\) distinct active rows in \(S\). For every operator \(P\) supported on \(R\),
  \[
  \langle h_{xy}|P|h_{xy}\rangle=\langle h_{00}|P|h_{00}\rangle.
  \]
  If \(\gamma>0\) also require \(\langle h_{xy}|P|h_{xw}\rangle=0\) for \(y\ne w\) at fixed \(x\). These are ordinary erasure-correction conditions on the hidden data. There is no privacy requirement for the public \(y\)'s.
* For this term choose nonzero complex ratios \(a_i\). Set \(D_U|y\rangle=\prod_{i\in U:y_i=1}a_i|y\rangle\). Require the **honest** kernel equations on all basis inputs,
  \[
  L\sum_f\beta_f|f\rangle D_{[c]}B_{xf}=0.
  \]
  Different terms may use different filters, including the identity. No assumption about a purported low-energy vector is included.
* Output checks are arbitrary positive contractions annihilating the subspace with all records zero.

Take the *one physical unit vector* \(\Omega=|0\rangle|0\rangle|h_{00}\rangle\). For every normalized distribution of checks \(H=\sum_i w_iL_i\),
\[
 \lambda_{\min}(H)\le\langle\Omega|H|\Omega\rangle
 \le\sum_{i\ {\rm prop}} w_i
 \frac{\prod_{k\in S_i}\max(1,|a_{ik}|^2)}{(1-\gamma)^{|S_i|}}
 \sum_{\substack{f\ne0\\\mathrm{supp}(f)\subseteq J_i}}|\beta_f|^2. \tag{1}
\]
The same source and the same physical vector work even if the test family is chosen adversarially subject to these conditions. Any additional positive term killing the zero-label subspace has zero cost. This includes every bulk penalty testing for too many nonidentity labels with a strictly positive threshold.

## Constructing the input

Assign the \(64n\) row slots independent uniform provisional names from \([n]\). If a set of \(s\ge1\) rows sees at most \(2s\) names, its slots fit into some fixed \(2s\)-set. For \(8192s\le n\) a union bound costs at most
\[
 {16n\choose s}{n\choose 2s}(2s/n)^{4s}
 \le (1728s/n)^s\le 4^{-s}.
\]
Here \({m\choose k}\le(3m/k)^k\), by the \(k\)-th binomial term of \((1+k/m)^m\le e^k\). Summing costs less than one. Fix a good table. Tag each name by the slot position in its row. Split the \(d\) occurrences of each tagged name into batches of size at most 16, allocating \(\lfloor d/16\rfloor+1\) batch numbers. Slot tags ensure that the four wires in each row differ. The total number of names after splitting is at most \(64n/16+4n=8n\). This splitting preserves every strict expansion inequality.

Every nonempty set of at most \(\lfloor n/8192\rfloor\) rows has a wire occurring just once there, since it has \(4s\) slots and more than \(2s\) wires. Remove its row, solve the remaining equations recursively, and set that wire to satisfy the removed row. Thus **every** such subsystem is solvable for **every** right hand side.

For assignment \(x\) and right hand side \(u\), give the pair score \(4^{16n-\mathrm{viol}(x,u)}\). Summing over \(u\) at fixed \(x\) gives \(5^{16n}\). Since
\(2^{8n}5^{16n}<2^{16n}4^{15n}\), some \(u\) has total score over \(x\) less than \(4^{15n}\). Every \(x\) then violates at least \(n\) rows. The diagonal Rayleigh quotient gives the claimed lower bound also on superpositions. This is an existence proof at every finite size. A deterministic finite construction is to take the first successful tables and signs in lexicographic order. No polynomial-time generation is claimed or needed for a counterexample to a universal guarantee.

## Proof of (1)

Fix a propagation term and solve **just** its inspected active rows, obtaining \(x\). This auxiliary assignment may depend on the term. Project all labels outside \(J\) to zero and apply \(D_{[c]\setminus S}^{-1}\) to the unseen records. Both operations commute with \(L\). The resulting kernel vector is \(u+v\), where
\[
 u=|0\rangle D_SB_{x0},\qquad
 v=\sum_{\substack{f\ne0\\\mathrm{supp}(f)\subseteq J}}\beta_f|f\rangle D_SB_{xf}.
\]
Hence \(\langle u|L|u\rangle=\langle v|L|v\rangle\le\|v\|^2\). Orthogonality of labels and unit branch norms bound the right hand side by the numerator of (1). Conditioning has removed every exterior filter, including filters on arbitrarily many output bits.

On the clean side, the block \(\langle 0,y|L|0,w\rangle\) is an operator on \(R\) tensored with identity, or zero. The cross terms vanish by the private erasure condition. For \(\gamma=0\) there is only one nonzero amplitude. Keep only diagonal terms with \(y|_S=0\), dropping nonnegative terms. Each retained block equals the block for the global zero record because \(L\) is the identity on the spectator bits, and the filter acts as identity there on \(S\). By the diagonal privacy equality each expectation is \(\langle\Omega|L|\Omega\rangle\). The total probability of these records is \((1-\gamma)^{|S|}\). Divide by that positive number and sum. Output terms vanish on \(\Omega\) directly.

This argument works on the full Hilbert space. Projecting each term to the image of a proposed proof encoding before minimization would miss the witness. The proof does not require that a single assignment satisfy the union of inspected rows.

## Relation to the distributed compiler

The following translation is a mathematical argument. The proof of (1) is kernel-checked separately. It requires no hypothesis on an HDX, decoder efficiency, routing congestion, or tolerance against adversarial operations.

1. The source meets the hypotheses of Assumption 9.1 with a fixed pair of four-site projectors and overlap at most \(4(16-1)=60\). It uses computational-basis parity, so the sequential measurement of Definition 6.1 writes a deterministic word on every basis input, whatever the layering. Constant-depth layers, copies, routing and additional always-accepting constraints on fresh padding preserve this property. Restrict padded inputs to a fixed accepted basis value. Unweighting in Step 4 preserves the ideal data.
2. In Protocols 10 and 12 the repetition registers are exactly the public records. The remaining data on a basis input are encoded final witness blocks and fixed work. In Claim 7.1, Eq. (48), the private blocks also contain the true outcomes and the independent coins. For fixed input, two distinct records correspond to orthogonal coin words. For the zero-noise calculation it suffices to specify the hidden vector on the single occurring record and repeat that vector for all other records at the same input.
3. Each tested player holds at most one share per private block. If every block corrects erasure of the players in the check, compression of every operator on the inspected shares is scalar on the block code. Indeed, apply recovery to the complementary shares. By linearity on superpositions the resulting isometry recovers the logical input tensored with one fixed environment. Taking matrix elements gives scalar compression. Expand a joint operator as a linear combination of products over blocks and work registers. Multiplying these identities proves both privacy requirements, even with entangled fixed junk. Distance at least three suffices for a two-player test. The fixed-work premise follows when the noiseless channel is an exact isometry on the entire logical space, by the same linearity argument. Leakage of a second unprotected record or of the private witness to the tested sites would require a separate analysis.
4. In the Bell basis, contracting a normalized gate Choi vector at one wire gives the gate with a Pauli insertion and an outcome-independent scalar. Iteration in causal order gives the unit branches of Eqs. (114) and (148). A group \(j\) of \(k_j>0\) Bell pairs contributes \(1\) at zero and \(\delta_j/\sqrt{4^{k_j}-1}\) per other label by Eqs. (109)–(110). Empty groups can be omitted. Thus the restricted sum in (1) is exactly
   \[
    T_J=\prod_{j\in J}(1+\delta_j^2)-1
       \le \exp\left(\sum_{j\in J}\delta_j^2\right)-1.
   \]
   Include a whole group whenever even one of its qubits touches a term. One may take all groups. No assumption that a Bell basis change is a single-player operation is needed.
5. For propagation, only the termwise honest equations are used. A positive sum with positive weights annihilating the advertised histories implies them. For a raw constraint \(P\) accepting the uncontracted Choi product, the range projector of \(\Lambda(I-P)\Lambda\) has the required equation if \(\Lambda^{-1}\) contains all the filters touching that constraint and all remaining filters commute with \(P\). This follows by multiplying out the inverse and using \((I-P)\Phi=0\). The postselection ratios are \(\sqrt{(1-\eta)/\eta}\) after dropping a common nonzero scalar. Eq. (146) modifies the vertices. Eq. (147) keeps the edges unchanged. One may use the unfiltered honest kernel for each unchanged edge and the filtered one for each modified vertex. The argument never inserts an inverse postselection operator on an unchanged edge. The OR and nonnegative-threshold output projectors of Step 6 annihilate the all-zero record. Divide the printed sum of two separately normalized Hamiltonians by two if using a probability distribution over all terms.
6. The nominal work per player in Theorem 9.3 is \(m=N^{o(1)}\) at input length \(N\) (polylogarithmic or \(2^{\mathrm{polyloglog}(N)}\)). For two-player terms, at most \(2m\) records are inspected. The input here has \(N=8n\) before padding, so \(8192\cdot 2m\le n\) eventually. The number of groups \(G\) is at most \(N^{1+o(1)}\) with the stated work and size bounds. This accounts for parallel edges.

**Scope of this translation.** Equations (111)–(112) list particular inverse factors. Whether these cancel *all* filters touching a checked raw gate depends on the incidence convention for transmission Choi states and their two neighboring Bell boxes. Equations (114) and (148) should not be inferred for an alternative convention merely from disjointness of the Bell boxes. The theorem covers every implementation with the indicated honest equations and support, including any repairs retaining those properties. The entire HDX/MPC compilation is not formalized here. No new claim of correctness of the printed construction is needed.

### Parameters and limitations

Put \(s=\max |S_i|\), \(g=\max |J_i|\), \(\delta=\max\delta_j\), and \(K=\max(1,(1-\eta)/\eta)/(1-\gamma)\). The finite bound is \(K^s(\exp(g\delta^2)-1)\). For \(g\delta^2\le1\) this is at most \(2g\delta^2 K^s\). To beat any proposed normalized soundness \(b>0\) it suffices to take
\[
 g\delta^2\le1,\qquad 2\log(1/\delta)>\log(2g/b)+s\log K .
\]
The \(g=0\) case costs zero. For deterministic readout with no filters \(K=1\). Even when all groups are counted, \(\delta\le N^{-1}\) gives \(N^{-1+o(1)}\), below the target \(\epsilon_{\max}\) of Theorem 9.3. If only a bounded number of groups are touched, every vanishing \(\delta\) suffices for a constant target. For Section 8.4 with \(0<\eta\le1/2\) and \(0\le\gamma\le1/2\), \(K\le2/\eta\). For example \(\delta\le N^{-2}( \eta/2)^{2m}\) more than suffices, even if \(\eta\) is very small. These are explicit tests on a schedule. An unspecified polynomial in an exponent is not an inequality with fixed constants.

To enter an inverse-polynomial input-gap promise one may add always-accepting rows on disjoint padding, keeping \(16n\) hard rows among \(M\) total. The gap lies between \(n/M\) and \(16n/M\). For \(M\) polynomial in \(n\), subpolynomial records per player still fit the same bound. Apply (1) with the actual requested \(b\). There is no assumption that the input ground energy is exactly \(1/16\).

There is also a noncommuting input in the noisy protocol with the same deterministic sector. Replace each row projector \(F_j\) by the pair
\[
 |0\rangle\langle0|_j\otimes F_j+|1\rangle\langle1|_j\otimes D_t,\qquad
 D_0=|1\rangle\langle1|,\quad D_1=|+\rangle\langle+|,
\]
using one new switch per row and \(D_t\) on that row's first data wire. The two projectors do not commute. In a fixed switch sector, rows switched on contribute at least \(1-1/\sqrt2\) times identity per pair. Switched-off rows contribute twice their original projectors. In every basis assignment at least \(n\) original rows fail, so the operator lower bound is \(n(1-1/\sqrt2)I\) before normalization and \((1-1/\sqrt2)I/32\) after it. The all-off sector gives two copies of each true output and returns the basis data undisturbed. The overlap and alphabet stay constant. This is an application to a family with an invariant classical sector. It does not require a statement about all noncommuting measurement trajectories.

## Reproducible finite separation

Take three pairs of data bits in a cycle. A row tests the parity of the two adjacent pairs, with right hand sides \(0,0,1\). Any two rows can be satisfied. The input minimum is \(1/3\). Store two flag qubits and one report per site. The marker for bit \(x\) is \(|0\rangle+(-1)^x\delta |1\rangle\), using \(\delta>0\). On each edge, conditioned on the report at its first site, project onto the complement of the span of four-bit marker products consistent with that report. On each site add a one-report rejection projector. Give the six terms equal weight.

The marker change of basis is invertible. All exact kernels become coordinate subspaces in the common marker/report basis. For each basis index with input \(x\) and report \(y\), the number of failed equations is \(\mathrm{wt}(y)+\mathrm{wt}(y\oplus b(x))\ge1\), with equality attainable. Any nonzero superposition therefore violates at least one term. The exact minimum violated weight is \(1/6\).

In the orthonormal flag basis a row pairs labels \(f\) and \(f\oplus1111\) on its four flags. The accepted line in that plane has coordinates \((\delta^{|f|},(-1)^{u_j+y_j}\delta^{4-|f|})\), by summing the binary characters on the parity coset. Consequently the unit vector with all flags and reports zero costs \(\delta^8/[2(1+\delta^8)]\). Ordinary energy is positive since the kernels have zero intersection. The exact script checks all 512 dimensions, reduced to 128 four-dimensional invariant blocks, all marker histories, idempotence, symmetry and strict lower bounds by principal minors. At \(\delta=1/8\) it gives
\[
 1/268435472 < \lambda_{\min}\le 1/33554434.
\]
It also verifies all 640 two-share erasure matrix entries for the five-qubit code and 256 noisy marginal identities. This small example checks the mechanism. Its size does not meet the sufficient \(8192\) scaling of the existence proof, and it is not a simulation of the distributed compiler.

## Verification and handoff

* **Lean.** The closed proposition is `Claim.distributed_readout_barrier` in `Statement.lean`, with `Statement/Parity.lean`. The proof is `verified` in `MainProof.lean`, with kernel dependencies `propext`, `Classical.choice` and `Quot.sound`. The finite source, all quantifiers over tests, the weighted physical energy bound and normalization are proved. The compiled proof checkpoint is `78aa3cf5c1da0dd25d512001f172d4d08a91e18e` on `research/qpcp-local-views-w-2a9e`.
* **Computation.** Exact test file `readout_checks.py`. **Argument.** Protocol translation, asymptotic schedules, the switch extension and interpretation of the finite example above.
* **Relation to prior work.** The merged GHZ result #1786 concerns output distance. The concatenated verifier result #1866 concerns a positive excitation energy. Here the NO input is chosen before routing, and the energy upper bound includes output checks. The preceding color-corruption arguments instead exploit a particular set of players. Earlier clean-readout sketches assumed local accepting completions. This proof derives the local comparison from sparse solvable subsystems and honest basis histories.
* This handoff leaves deterministic packaging and review to `dots`. No assertion is made about other amplifiers such as packet walks, output tests that authenticate hidden data jointly with reports, or schedules outside the stated bound.
