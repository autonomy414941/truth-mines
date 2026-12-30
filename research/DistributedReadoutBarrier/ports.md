# Redundant transmissions obstruct spectral amplification even at unit group odds

**Scope.** This strengthens the [distributed readout theorem](readout.md) for a two-player implementation of the distributed measurement scheme. Small injection weights are unnecessary. A sufficient obstruction is that each inspected player sends at least one sufficiently redundant packet whose transmission is unchecked by that term. The test may still check *the sender's entire computation*, including the encoder.

The variant uses the sequential measurement, distributed readout, and coded messages of [Bafna, Nguyen and Zhang](https://arxiv.org/abs/2610.04952) §§6–9. A transmission is a raw identity Choi tensor with one half at each endpoint. Both endpoint-to-gate Bell bonds are grouped at their respective players, together with all local bonds. There is one filter per player. There is no additional separately filtered edge buffer in this variant. This choice makes the inverse factors in a vertex or edge check cover every Bell bond touching its raw test, while the physical Hamiltonian remains two-local in players. The conclusion does not assume a particular convention for the transmission boxes in Eqs. (106)–(112).

## Finite statement

Use the same bounded-degree NO input and test support, local privacy, and record placement as in (1) of the [first note](readout.md). Write \(D=d+1\) for a group alphabet, with \(d>0\). For each inspected group \(i\), replacing a zero label with *any* one nonzero label multiplies squared weight by \(\rho_i^2\). Assume \(d\rho_i^2\le B\). For example \(D=4^r\) for \(r\) Bell pairs, and \(\rho_i=\delta_i/\sqrt{D-1}\) gives \(B=\max_i\delta_i^2\). Equal widths are used in the formal statement. The proof also works with separate widths by using the respective \(D_i\) in each fibre.

For a term on \(J\), \(|J|\le2\), let \(G\) be its raw reject projector. In the raw tensor product it tests initialized inputs and local gate Choi states at the inspected players, and possibly identity transmission Choi states between them. It annihilates every raw basis history \(b_x\). Write \(F\) for the diagonal multiplication by the group coefficients and output filters. The required change of kernel is
\[
 L Fv=0\quad\Longleftrightarrow\quad Gv=0 .
\]
For example this holds when \(L\) projects onto the range of \((F^{-1})^\dagger G F^{-1}\). Factors on untouched sites cancel from the kernel and need not appear in the local projector. If a term is left unchanged when vertex postselection is added, take its own output filter to be the identity.

For each \(i\in J\), choose the input halves of one or more transmission Choi tensors untested by \(G\). A packet comprises these halves for all the wires of an encoded message. The code uses \(K_i\) of \(L_i\) basis vectors after a local change to a code-adapted basis. Assume \(K_i/L_i\le\tau\). Write \(R_i\) for projection onto the transmitted code on these halves, with conjugation in the Bell-pair convention. Then \(R_i\) commutes with \(G\). Below we spell out two elementary conditions on the unfiltered tensors. They imply the following contribution of the term to energy on the *same physical candidate* as before,
\[
 \langle\Omega|L|\Omega\rangle
 \ \le\ 4B(1+B)^2\,\tau\,
  \frac{\prod_{j\in S}\max(1,|a_j|^2)}{(1-\gamma)^{|S|}} . \tag{2}
\]
The bound sums with arbitrary nonnegative normalized weights. Terms from (1), including the output checks, may be mixed in. In particular \(B=1,\gamma=0,a_j=1\) gives at most \(16\cdot2^{1-k}\) if every inspected player has a single such \(k\)-qubit transmission of one logical qubit. In this regime the relative weight of all nonidentity labels of a player is one, and the unprojected two-player tail in (1) is three.

## Why the transmission conditions hold

Fix all group labels except those at \(i\). In the coordinates of \(i\) transform just the selected Bell pairs back to the two open halves. Leave all other labels in the Bell basis. Call the resulting unitary \(U_i\). Use a basis adapted to the code on the upstream half and its conjugate on the other. Index the open halves by \((b,a)\), where \(a\) is the input to the transmission and \(b\) is the encoder output. The remaining local Bell labels are called \(t\).

1. **Uniform marginal.** Summing squared amplitudes over \(t,b\) and every remaining final output gives the same total for each \(a\). To see this, fix \(t\) and the other players' labels. Ordinary Bell contractions insert fixed Paulis. Replacing the selected contractions by fixed open indices gives the circuit that measures the outgoing message in the \(b\) basis and inserts the basis input \(a\) on the subsequent wire. For one packet of dimension \(L_i\), each such branch has an amplitude factor \(\sqrt{L_i}\) relative to the normalized Bell convention. Indeed the Bell coefficient for the identity is \(1/\sqrt{L_i}\) on matching indices. Squaring and summing over measured outcomes gives \(L_i\) for every inserted input, by norm preservation. This also follows by expanding the normalized Choi vector \(\sum_j|j\rangle U|j\rangle/\sqrt{\dim(\mathrm{in})}\) at each gate. Multiple packets in a causal order work by successive applications of the Born rule, provided each is encoded before it is sent. All discarded registers are retained.
2. **Encoded support.** The zero Bell column of \(U_i\) is supported only when \(t=0\) and \(a=b\). On this support the transformed history vanishes for \(a\) outside the code. The encoder at this player, with fresh clean auxiliary inputs, maps *every* payload to the code space. Other labels, including faults on previous incoming messages, may be arbitrary. A pure relay forwarding possibly corrupted physical wires without re-encoding need not satisfy this condition.

These two properties concern ordinary unfiltered circuits. They neither require a spoofed history nor assume any spectral estimate. In the formal statement `Port.cell` selects \(a\), `Port.kept` lists the valid coordinates, and `Port.encoded` gives exactly the two properties. The unitary is on the group-label factor only, even though the open halves refer to raw Choi coordinates. In the original coordinates the projection is \(R_i=U_i^\dagger {\bf 1}_{a\in{\rm code}} U_i\).

## Proof of (2)

Fix a term and the basis input \(x\) satisfying its inspected rows. On any fixed fibre of the other labels, the two properties imply

* the squared norm of \(R_ib_x\), summed over labels at \(i\), is at most \(D\tau\), since each original label has unit branch norm,
* the slice at label \(i=0\) is unchanged, by expanding that coefficient in the new basis and using encoded support.

The latter equality holds for every choice of the other labels. It persists under all \(R_j\), \(j\ne i\), because they act on disjoint factors. Put \(v=(\prod_{i\in J}R_i)b_x\). Then \(Gv=0\), \(LFv=0\), and the all-zero branch is unchanged.

For a raw vector \(u\) define its loss at player \(i\) to be
\[
 {\cal L}_i(u)=
 \sum_{\mathrm{supp}(f)\subseteq J,\ f_i\ne0} |\beta_f|^2\,\|u_f\|^2 .
\]
First project \(i\). For each fixed set of other labels its nonzero loss is bounded by \(\rho_i^2 D\tau\) times the squared coefficient with \(i\) set to zero. The total squared label weight in \(J\) is at most \((1+B)^{|J|}\). Since \(D\le 2d\), this costs at most \(2B\tau(1+B)^{|J|}\). Now project the other players. Ordinary squared norm decreases on each of their fibres, while the zero slice remains unchanged. Thus squared norm on nonzero labels can only fall. The weight is constant there, so the same holds for \({\cal L}_i\). This step is necessary because the projections need not commute with the injection weights. Reorder the disjoint projections separately for each estimate. A union bound charges every nonzero label at least once and costs at most \(4B\tau(1+B)^2\).

Finally project uninspected labels to zero and invert uninspected output filters as in the first note. The propagation check still kills the resulting vector. Its clean part is unchanged, and the remaining squared norm is bounded by the union estimate times the maximum squared visible filter. The same local compression and zero-record probability argument proves (2).

## Consequence for distributed measurement

In the readout of Protocols 10 and 13 each member of a clique sends shares to the other members. For a check of two players in a clique of size at least three, a sender in the checked set has at least one destination outside it. Encode each transmitted qubit separately as in Step 4, using fresh auxiliary qubits. The transmission Choi tensors to that destination are unchecked by both the single-player raw projector and the raw projector for the checked pair. The preceding argument applies to those packets. It uses no adversarial corruption budget and no special set of colors.

If the selected packets have total redundancy \(R=\sum_{\rm packets}(k_{\rm packet}-1)\) at each tested player, take \(\tau=2^{-R}\). For \(s\) inspected records and \(K=\max(1,(1-\eta)/\eta)/(1-\gamma)\), the sufficient condition at bounded \(B\) for ruling out target soundness \(b>0\) is
\[
  R > s\log_2 K+\log_2(4B(1+B)^2/b).
\]
For the unfiltered commuting circuit, any redundancy tending to infinity kills a constant target. Even without a lower bound on the number of cliques per edge, one can increase every physical message width to at least \(\lceil C\log_2 N\rceil\) by using additional parallel transmissions. This retains player locality and adds at most a logarithmic factor to the work, while (2) becomes inverse polynomial on the sparse NO inputs. For noisy readout the displayed inequality is the relevant test. No minimum packet length is inferred from a mere maximum-degree bound.

## Verification

**Lean.** `Claim.open_port_barrier` in `Statement/Ports.lean` is proved by `ports_verified` in `PortProof.lean`. The finite norm, clean-slice, commutation, weighted loss and joint projection bounds all build with only the standard kernel axioms at checkpoint `de388db3cc054fc363c26677f369aa71b46252ec` on `research/qpcp-local-views-w-2a9e`. The circuit interpretation and parameter examples are arguments. The raw coordinates are hypotheses in the formal result. This is a structural restriction on which local tests can turn these verification histories into a sound spectral reduction. It does not apply to a term authenticating all outgoing transmissions or to a general unrelated amplifier.
