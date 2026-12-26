# A linear locality obstruction to quantum alphabet reduction by proof composition

**Paper theorem.** Two amplified predicates, each a tensor product of the same fixed four-bit predicate up to pins and wiring, have normalized minimum rejection 1/2. Any two assignment testers for these predicates using *the same encoding of each variable*, with arbitrary private proofs, give a combined physical Hamiltonian with minimum at most

\[
  \left(\sqrt{a+\eta}+\sqrt{2\ln(q)/n}\right)^2,\qquad
  \eta=\sqrt{2}\,q\,2^{-n/2}.                                      \tag{1}
\]

Here the data variable has \(2n\) qubits. The number \(a\) is the mean honest rejection on a specified finite family of locally satisfying pure input pairs. A uniform local completeness bound suffices. The dimension \(q\) bounds the part of the encoded data block seen by a single tested effect. The verifier may see **all** other registers in that effect. In particular \(q=2^k\) suffices for any weighted \(k\)-qubit-local Hamiltonian. The theorem allows arbitrary shared entanglement as specified below. No decoder, code distance, code length, alphabet-independent constant in a hidden estimate, circuit assumption, or computational efficiency assumption is used.

Thus maintaining any positive constant separation from honest cost, including at imperfect completeness, requires \(\Omega(n)\) qubits in the data access. For zero honest cost and fixed locality the compiled minimum is \(O(1/n)\). The amplification by grouping the original bounded-degree constraints into two layers has lost its entire order of improvement. The conclusion concerns decision soundness on an explicit NO instance, even if the only promised lower bound is on the minimum over the whole physical space.

## Which route this rules out

See M. Bafna, Q. T. Nguyen and T. Zhang, [Gap Amplification for Local Hamiltonians with Combinatorial Soundness](https://arxiv.org/abs/2610.04952), §2, “Proof composition and alphabet reduction”, PDF p.20, and [Derandomised Tensor Product Gap Amplification for Quantum Hamiltonians](https://doi.org/10.4230/LIPIcs.CCC.2026.15), Def. 1.1 and §§1, 1.1. The former asks about proof composition after locality-preserving amplification. It discusses the obstacle for generic predicates and the possibility of using structure. The latter gives the Dinur template and identifies the difficulty with locality reduction even after amplification. Neither source states the following model as a necessary property of every QPCP.

Consider generic alphabet reduction by independently encoding the outer variables and replacing each relation by an assignment tester, possibly with its own unbounded auxiliary quantum proof. The local completeness property in use is that a satisfying pure product assignment to the variables of that relation admits such a proof of small mean energy on its replacement, with the prescribed encoded assignment. This is the completeness used by a black-box test of the relation on the encoded inputs. The output includes variable checks if desired, by allocating them among the tests. The two variable encoders may be designed jointly with knowledge of both predicates and their whole incidence pattern. They need not arise from a uniform construction. Private proofs may depend on both assignments and on the predicate. They are placed on separate private registers, so for the two different assignments with the same classical query, both corresponding private proofs can be placed in one common outside preparation. Purify locally and ignore the purification if needed.

The result excludes this generic form of proof composition even on two disjoint-within-layer products of a fixed finite relation. It also precludes a sound quantum prover of proximity for **both** relations with these common variable encoders and locally complete private tests, since decision soundness here is weaker. It does not rule out globally witness-dependent encodings, joint proof transformations without local completeness, restriction to a special family of amplified outputs, or a reduction that preserves only existence of some proof on global YES instances. There is no claim that either paper's particular amplifier necessarily outputs this pair. Classical proofs only have to accept basis assignments. Coherent inputs on the unconstrained suffix below are essential. This is no contradiction with classical PCP composition.

## Outer Hamiltonian

Write \(N=2n\) with \(n\ge1\). The variables are one data register \(z\) of \(N\) bits and one query register containing \(m,x\) of \(N\) bits each and \(u_1,\dots,u_{N-1}\), with endpoints \(u_0=1,\ u_N=0\). Regard all variables as quantum. Each elementary accepting projector is diagonal. At site \(i\in[1,N]\) of layer \(b\in\{0,1\}\), set \(v=u_{i-1+b}\) and test the same predicate
\[
  m_i=1:\ z_i=x_i\oplus v,\qquad
  m_i=0:\ v=0 .
\]
Within a layer all supports are disjoint. Let \(P_b\) be the tensor product of its accepting projectors, including the obvious endpoint pins. Each physical variable occurs at most twice before grouping. For every query there is a transition \(u_{i-1}=1,u_i=0\). There, the inactive case fails in layer 0 and the active case requires opposite bits. Thus \(P_0 P_1=0\) and the original mean of the \(2N\) elementary rejections is at least \(1/(2N)\) on all states. The amplified operator \(I-(P_0+P_1)/2\) is at least \(I/2\).

Choose \(t\) uniformly in \(1,\ldots,n\), a prefix \(p\) uniformly in \(\{0,1\}^{t-1}\) and a fair bit \(a_0\). Use \(m_i=[i\le t]\), \(u_i=[i<t]\), \(x_i=1\oplus p_i\) on \(i<t\), \(x_t=1\oplus a_0\), and arbitrary fixed \(x_i\) afterwards. For the same query, layer \(b\) accepts every data state
\[
  |\xi_{s,b}\rangle=|p,\ a_0\oplus b\rangle
                \otimes L^{-1/2}\sum_{z\in\{0,1\}^{N-t}} h_z|z\rangle,
  \qquad L=2^{N-t}.
\]
Take the \(h_z\) to be independent fair signs and let \(s=(t,p,a_0,h)\). The other layer rejects exactly one elementary test on the support. Both minima displayed above are attained. The signs are witness choices, never extra sites read by the data tester. The analysis works with any ensemble having the same off-diagonal second moments of the rank-one projector.

## General physical model

Let \(A\) be the encoded data block and \(B\) all other systems. Fix Schmidt weights \(\lambda_r>0,\ \sum_r\lambda_r=1\). A fixed isometry \(V\) maps logical data and one side of the shared state into \(A\). Unused environments can be retained without being tested. An arbitrary isometry \(W_s\) maps the other side into \(B\), separately for every label \(s\). The honest image of data \(\xi\) is
\[
  |\Omega_s(\xi)\rangle=\sum_r\sqrt{\lambda_r}\ V(|\xi\rangle|r\rangle)
                                                \otimes W_s|r\rangle.
\]
The same \(W_s\) is used for both \(b\) at that label. This allows the query encoding together with two arbitrary private proofs, one for each of the two **different** correct data inputs. In particular the proof itself can use the full list of signs. For product encoding take just one Schmidt index. With shared resources the condition is simultaneous local preparation, not a hypothesis of low energy on any common state.

Let \(H_b\) be a convex combination of effects \(0\le T\le I\) on a subsystem \(Q\) of \(A\), of dimension at most \(q\), and all of \(B\). The split \(A=Q\otimes E\) may vary arbitrarily from term to term. Equivalently, for each term first apply any fixed unitary on \(A\) and inspect \(Q\) together with \(B\). The weights and splits are fixed before \(s\). There is no constraint on their overlaps, signs of Pauli coefficients, degrees or commutators. Put \(a=\mathbb E_{s,b}\langle\Omega_s(\xi_{s,b})|H_b|\Omega_s(\xi_{s,b})\rangle\). We prove (1) for \((H_0+H_1)/2\). Both terms of the proof are uniform for each layer separately, so arbitrary fixed layer weights work with the corresponding honest mean.

If some \(c\) qubits are sent from the data side to the other side before the latter acts, group these with \(Q\) before that action, replacing \(q\) by \(2^c q\). Unused environment and arbitrary outside processing can be included by dilation. The theorem does not allow the outside to select the data split as a function of \(s\).

## Sign averaging despite arbitrary private proofs

Fix one term of a layer. Pull \(W_s\) back into the effect, obtaining \(0\le M_s\le I\) on \(Q\otimes R\), where \(R\) is the untouched half of the resource. Let \(\mathcal N\) be the resulting fixed channel from logical data to \(QR\) before \(W_s\), tracing out \(E\). Write \(f\) for any prefix and \(z\) for a suffix. The vectors \(w_{z,r}=V|fz,r\rangle\) form an orthonormal family in \(Q\otimes E\). Set
\[
  D_{zz'}=\mathcal N(|fz\rangle\langle fz'|),\qquad
  D_{zz'}[(i,r),(j,r')]=\sqrt{\lambda_r\lambda_{r'}}
       \sum_e w_{z,r}(i,e)\overline{w_{z',r'}(j,e)}.
\]
The mean on the prefix subspace is \(\rho_f=L^{-1}\sum_z D_{zz}\). The difference \(\Delta_h\) between the sign input output and \(\rho_f\) is \(L^{-1}\sum_{z\ne z'}h_z h_{z'} D_{zz'}\). Define \(\|X\|_*^2=\sum_{i,r,j,r'} |X[(i,r),(j,r')]|^2/\lambda_{r'}\) in this paragraph. By independence the only nonzero off-diagonal pairings are direct and reversed. The inequality \(2|uv|\le |u|^2+|v|^2\) therefore gives
\[
  \mathbb E_h\|\Delta_h\|_*^2\le {2\over L^2}
       \sum_{z,z'}\|D_{zz'}\|_*^2\le{2q\over L}.
\]
Indeed sum the squared overlaps over \(z',r'\) by Bessel against the vectors \(w_{z',r'}\). The vector being tested is \((|j\rangle\langle i|\otimes I)w_{z,r}\). Summing its squared norm over \(i,j\) costs \(\dim Q\). The remaining weights are \(\lambda_r\), summed over \(z,r\). Weighted Cauchy and \(\sum_{i,r,j,r'}\lambda_{r'} |M_s[(j,r'),(i,r)]|^2\le q\) show
\[
   \mathbb E_h|\mathrm{Tr} M_s\Delta_h|\le\sqrt{2}\,q/\sqrt L\le\eta.
\]
This bound permits the optimizing effect to know the full sign string. Consequently the mean after replacing the correct data by the uniform mixture on its prefix subspace, retaining the corresponding \(W_s\), is \(\le a+\eta\).


## Prefix averaging and one simultaneous cheat

For the same channel define \(\rho_p\) for every prefix as above, including the empty one. Then \(\rho_p=(\rho_{p0}+\rho_{p1})/2\). All have the same marginal \(\lambda=\operatorname{diag}(\lambda_r)\) on \(R\). Use the von Neumann entropy \(S\) in nats and put \(d(X,Y)^2=\|\sqrt{X}-\sqrt{Y}\|_F^2\). We need only two elementary entropy bounds. Here are direct proofs.

1. For a density matrix \(X\) with the indicated marginal, \(|S(X)-S(\lambda)|\le\ln q\). The upper bound follows from the scalar log inequality for the joint weights of the two eigenbases compared with \(\omega=I_Q/(\dim Q)\otimes\lambda\), namely \(0\le\mathrm{Tr}\,X(\log X-\log\omega)\). For the lower bound, \(X\le(\dim Q) I_Q\otimes\lambda\). To see this, split a test vector according to its \(Q\) coordinate, apply Cauchy to the sum after applying \(\sqrt X\), and use that each diagonal block is bounded by \(\lambda\). Hence
\[
 \mathrm{Tr}\,X^2\omega^{-1}
 =\mathrm{Tr}\, X^{1/2}(X^{1/2}\omega^{-1}X^{1/2})X^{1/2}\le (\dim Q)^2,
\]
where the middle factor has the same norm as \(\omega^{-1/2} X\omega^{-1/2}\). In eigenbases of \(X,\omega\), with eigenvalues \(x_i,y_j\), the weights \(x_i|\langle i|j\rangle|^2\) sum to 1. Jensen for the logarithm of \(x_i/y_j\) gives \(D(X\Vert\omega)\le\ln\mathrm{Tr}\, X^2\omega^{-1}\). Zero weights contribute zero. This proves the lower bound. Equivalently one may use subadditivity and Araki–Lieb.
2. If \(Y=(X_0+X_1)/2\), then
\[
 \tfrac12\sum_c d(X_c,Y)^2\le S(Y)-\tfrac12\sum_c S(X_c).
\]
In the two respective eigenbases apply \(x\ln(x/y)\ge 2x-2\sqrt{xy}\), times the squared overlap, then sum. In a zero eigenvector of \(Y\) both \(X_c\) vanish, so those terms cost zero. The two relative entropies average to the entropy difference.

Sum (2) over levels of the uniform binary tree up to \(n\), with uniform mass within every level. The sum telescopes to the entropy at the empty prefix minus the mean at depth \(n\), hence is at most \(2\ln q\). For each fixed physical term in layer \(b\), the label gives a uniform child \(f=p(a_0\oplus b)\) at a uniform level, so
\[
   \mathbb E_s\,d(\rho_f,\rho_p)^2\le 2\ln(q)/n .                 \tag{2}
\]
There is no union bound over the tests or the number of physical qubits. All terms are evaluated on one common new state. At label \(s\), take the uniform data mixture on prefix \(p\) **before** the disputed bit and prepare the same \(W_s\). This state is independent of the layer. A term has square-root rejection \(\|M_s^{1/2}\rho_p^{1/2}\|_F\), at most \(\|M_s^{1/2}\rho_f^{1/2}\|_F+d(\rho_f,\rho_p)\). Take the weighted Euclidean norm over labels, layers and terms. The triangle inequality, sign estimate and (2) give (1) for the resulting mixture. Some label and some basis extension of that label's prefix attain at most its mean on the combined Hamiltonian. This is a pure witness in the physical space. No decoding condition was used. In particular the formula holds when \(a\) is already positive.

## Scale and escape tests

For \(k\) fixed and perfect completeness the order cannot be improved in general. The identity encoding and the original elementary tests have minimum \(1/(2N)\). Grouping \(\ell\) consecutive sites per test when \(\ell\mid N\) uses data dimension \(2^\ell\) and gives \(\ell/(2N)\), by the same one-defect calculation.

A square-root term at constant imperfect completeness is also real with no length restriction. For every \(w\in\{-1,1\}^N\), have the basis encoder store the sign of \(\sum_i w_i(-1)^{z_i}\), with a fixed convention at zero. Retain \(z\) as well to get an isometry. The independent query encoder retains the query and stores for each \(w\) the inactive marker and predicted sign \(w_t(-1)^{x_t\oplus 1}\), with \(t\) the first falling transition. If active, layer 0 checks equality of the two signs, layer 1 inequality. If inactive, reject in layer 0 and accept in layer 1. The two physical rejections sum to the identity even away from the code. Each tester samples \(w\) uniformly and reads three bits total. On every active satisfying basis assignment each has acceptance \((1+\mathbb E|\sum_i w_i|/N)/2\), by coordinate symmetry. Since the tests are diagonal and encodings retain the input, the same upper bound on rejection applies to coherent satisfying inputs as well. Thus the gap above the common honest upper bound is of order \(N^{-1/2}\) by the elementary binomial estimate. This example has degree two and uses no proof. Constant-gap suppression therefore cannot in general be sharpened to a linear bound on the *additive* loss at positive baseline.

Two assumptions matter. First, a verifier that learns the transition position and is allowed to choose the actual data qubit to read afterwards simply inspects that position. Fixed locality of a sum of effects precludes this. Second, accepting only satisfying basis assignments with advice that may depend on the full basis string does not let one replace that string by its suffix mixture. Such advice can, for example, store suffix parity and correlate perfectly with a matching data parity bit. The analysis needs actual local completeness on coherent suffix witnesses. Without it no classical PCP barrier follows.

For orientation, this result is independent of the Schmidt-rank obstruction to blockwise recovery of an EPR alphabet. Here even decision-only soundness on contradictory predicates fails. Recovery constraints play no role. The method also differs from a dimension count over local operators, since even superexponential length is allowed, and the two physical testers may use unboundedly overlapping, incompatible measurements.

The accompanying checks/prefix_composition.py tests the predicate, the sign covariance identity, random complex isometries, label-dependent measurements and all steps of the information estimate, including zero eigenvalues and shared references. Finite computations check the proof and its boundary cases. The proof itself is the uniform argument above.

