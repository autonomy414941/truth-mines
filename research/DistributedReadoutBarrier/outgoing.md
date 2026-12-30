# Private outgoing programs lose spectral separation at quadratic order

## What fails

A player computes a bit, adds a program sign, encodes the result in a quantum erasure code and distributes its shares. Other players can verify, route, compute on, decode and retain them. Does fault tolerance of this protocol imply ordinary energy soundness of the corresponding two-player, grouped Choi Hamiltonian?

**No.** For the construction specified here, the more sending ports the encoding hides the program from, the closer the two ground energies must be. This holds at **arbitrary completeness error**. The proof compares the full physical Hilbert spaces. No receiving player needs to give back any decoded shares.

Let \(q\ge1\) be the number of correctable ports. In the simplest case a code of distance \(D\) sends one qubit to each of \(D\) or more distinct recipients and \(q=D-1\). In general count all the shares sent to one neighbor as one port. Correctability must include any held part of the changed block as well as any \(q\) such ports. A player may change any number of signs simultaneously. Other communication and all later processing can be independent of the sign choices but otherwise arbitrary.

Let \(L_i^Y,L_i^N\) be matched physical tests on the same layout. Use any common probability distribution \(p_i\), and put \(H_b=\sum_i p_i L_i^b\). At a changed player an active test can restrict one port in addition to all the other, unprotected registers. Let \(t_i\le2\) be the number of changed endpoints charged to test \(i\), zero for unaffected tests. The precise algebraic conditions are given below. Define
\[
 \delta_q=\left|e^{i\pi/(2q)}-1\right|=2\sin\frac{\pi}{4q},
 \qquad B=\sum_i p_i t_i\,\delta_q^2 .
\]

**Theorem 1.** In increasing eigenvalue order, for every \(k\) from 1 to the full dimension,
\[
 \boxed{\displaystyle
 \left|\frac{1}{k}\sum_{j=1}^k\lambda_j(H_N)
        -\frac{1}{k}\sum_{j=1}^k\lambda_j(H_Y)\right|
       \le B\le \frac{\pi^2}{2q^2}.}                              \tag{1}
\]
In particular this bounds the difference of the true ground energies. The same bound holds for means of the largest \(k\) eigenvalues. A separate, simultaneous estimate uses **one physical unitary** \(U\), independent of the test weights, with
\[
             \|U^\dagger L_i^N U-L_i^Y\|\le t_i\delta_q .           \tag{2}
\]
Thus each individual ordered eigenvalue moves by at most \(2\delta_q\). The quadratic estimate in (1) concerns the means of extremal eigenvalues. It uses a choice of phases that can depend on the variational subspace. It does not assert a quadratic displacement bound for every interior eigenvalue.

The proofs allow arbitrary positive Bell amplitudes varying by player and by test, and arbitrary matched diagonal readout weights at each player. The estimates are uniform even for ill-conditioned filters. We obtain the following concrete separation.

* On an odd cycle of length \(L\), the input ground energies are \(0\) and \(1/L\). Complementary paths give ideal energies \(0\) and \(1/2\). The ideal NO test is \(I/2\), even on entangled witnesses.
* A connected realization with \(3L\) players and \(6mL\) links has mean NO rejection at least \((1-198\epsilon_v-192\epsilon_e)/2\) under arbitrary correlated faults on fractions \(\epsilon_v,\epsilon_e\) of players and links.
* Its two-player Hamiltonians have ground energy difference at most \(\pi^2/(4(D-1)^2)\) for **every** matched parameter choice, with \(D>m/16\). On taking \(m=\Theta(\log L)\), the physical alphabet is polynomial and the difference is \(O(1/\log^2 L)\). For any proposed fixed separation there is also a sufficiently large **fixed** \(m\) giving a constant degree, constant alphabet family that misses it.
* The path signs can be inserted at the encoder or, for the stabilizer implementation given below, at the decoder. In the latter implementation a fixed universal encoder and unsigned transmissions precede the final sign. The receiver keeps the logical value and every syndrome qubit.

The proof has two ingredients of independent interest. A logical phase can be extended to the whole space so that, for any one checked port, there is an exact implementation avoiding that port within operator norm \(\delta_q\). This constant is best possible under the stated separation hypothesis. Two opposite phase choices then remove the linear contribution to the energy comparison.

## 1. A sharp extension lemma

Let \(\mathcal B\) be a finite-dimensional Hilbert space. It includes the protected outgoing halves at a changed player and **every** spectator. For sets \(F\) of ports let \(W_F\) be subspaces increasing with inclusion. Let \(W_+\) be another subspace with
\[
                 W_+\perp W_F\quad\text{if }|F|\le q.             \tag{3}
\]
We seek a unitary equal to \(+I\) on \(W_+\) and \(-I\) on \(W_\varnothing\). A Hermitian operator \(A\) can access the set \(T\) if it preserves \(W_F\) for every \(F\supseteq T\) with \(|F|\le q\). No commutativity among different operators is assumed. For example \(W_F\) can be the span of all errors on \(F\) and the spectator registers applied to a negative logical space.

**Lemma 2.** There is a unitary \(f\) implementing these signs and commuting with all operators accessing the empty set. For every \(T\) of size at most one there is a unitary \(g_T\) implementing the same signs, commuting with all operators accessing \(T\), and satisfying
\[
              f g_T=g_T f,\qquad \|f-g_T\|\le\delta_q .           \tag{4}
\]
For \(T=\varnothing\) one may take \(g_T=f\). For a tensor-product boundary with arbitrary operators on \(T\) and the spectators, commutation says \(g_T\) acts only on the other ports.

**Proof.** For \(j\ge0\) set
\[
       S_j=\sum_{|F|\le j}W_F,\qquad
       T_j=\sum_{|F|\le j}W_{F\cup T}.
\]
These are sums of subspaces. For fixed \(T\) the whole sequence interleaves,
\(S_j\subseteq T_j\subseteq S_{j+1}\). All projections in this one sequence commute, even if the projections obtained by omitting *different* ports do not. Write \(z=e^{i\pi/(2q)}\).

Define \(f\) to act by \(-1\) on \(S_0\), by \(-z^{2j+1}\) on \(S_{j+1}\ominus S_j\) for \(0\le j<q\), and by \(1\) on \(S_q^\perp\). Define \(g_T\) to act by \(-1\) on \(T_0\), by \(-z^{2j}\) on \(T_j\ominus T_{j-1}\) for \(1\le j<q\), and by \(1\) on \(T_{q-1}^\perp\). Zero-dimensional differences present no difficulty. The operators are unitary. Equation (3) gives both required signs. The stated commutations follow because a Hermitian operator preserving a subspace commutes with its orthogonal projector.

On \(T_j\ominus S_j\), the two exponents are \(2j+1\) and \(2j\). On \(S_{j+1}\ominus T_j\), they are \(2j+1\) and \(2j+2\), using \(-z^{2q}=1\). On the two outside pieces the phases agree. Consequently
\[
 (f-g_T)^\dagger(f-g_T)=
                  \delta_q^2(\Pi_{S_q}-\Pi_{S_0}).                \tag{5}
\]
The proof uses one \(f\) fixed before choosing \(T\). Taking adjoints of both interpolations preserves every conclusion. \(\square\)

### Sharpness of the extension

Let the negative and positive vectors be \(|0^d\rangle\) and \(|1^d\rangle\) on \(d=q+1\) qubits. Take \(W_F\) to allow arbitrary changes on \(F\) to the first vector. Every operator on port \(i\) accesses \(\{i\}\). Write \(X_{[j]}\) for the bit flip on the first \(j\) qubits. For any admissible \(f,g_i\) with \(\|f-g_i\|\le\eta\le2\), consider the unit vectors
\[
                  v_j=X_{[j]} f X_{[j]} |0^d\rangle .
\]
The endpoints are antipodal. Between \(v_{j-1}\) and \(v_j\), replace \(f\) by \(g_j\) on both sides. The two replacement vectors coincide since \(g_j\) commutes with \(X_j\). Each of the two shorter steps has length at most \(\eta\), and the very first and very last shorter steps have length zero since the two signs are exact. On the real unit sphere of this complex space a step of length \(\eta\) subtends angle \(2\arcsin(\eta/2)\). The angular triangle inequality now gives
\(\pi\le2(d-1)\cdot2\arcsin(\eta/2)\), or \(\eta\ge\delta_q\). This is sharpness for (3)–(4). It does not require that these two product vectors span a quantum erasure code.

## 2. A precise class of physical Hamiltonians

For a square gate \(V\) in dimension \(s\), use its normalized Choi state
\(s^{-1/2}\sum_x |x\rangle V|x\rangle\). Put an identity Choi pair on every transmission wire. A raw vertex check requires the product of all initializations and local gate tensors at this player. Leave witness inputs and the transmission halves free. A raw edge check requires its two vertex conditions and every tested transmission pair, in either direction, on that edge. These raw conditions fix disjoint factors.

Group every Bell link at a player \(v\), including the local attachments to its incoming and outgoing transmissions, into the projector \(P_v\) onto all local Bell pairs. For a tested endpoint use \(Q_v=P_v+\rho_v(I-P_v)\), with \(\rho_v>0\). For a test with raw rejecting projector \(G\) and endpoints \(S\), take the orthogonal projector rejecting outside
\[
                           \left(\prod_{v\in S}Q_v\right)\ker G .   \tag{6}
\]
This is the support of the inverse sandwich by the indicated filters, by evaluating its quadratic form. Optional nonzero diagonal multipliers on the terminal public reports of each endpoint may be applied to this kernel, with a separate multiplier for each endpoint and test. Other terms can be common diagonal public checks. Use the same weights and parameters for the two sign programs.

With fixed amplitudes per player and no multipliers, the simultaneous propagation kernel is the image of the full raw kernel by the product of **all** the filters. Indeed the omitted filters at a term act away from the term, and all filters are invertible. Thus the architecture includes the ordinary honest filtered histories. If parameters are chosen separately for each term, no simultaneous-history premise is needed for the result.

### Raw orthogonal programs

Change the vector of signs at one player. In the basic implementation they are initializations of fresh bits. Add the unsigned payloads by controlled NOTs to those bits, apply an encoder with fresh work and distribute its outputs. No copy of the changed signs is retained outside the protected block. The unsigned controls may remain. Each changed payload may be entangled with all other registers. The later computation can receive, verify and process the encoded messages arbitrarily. This includes later messages to the same player. There is no additional trip after decoding in the example below.

Let \(W_b\) adjoin all fixed raw player factors for program \(b\in\{0,1\}\) to a free boundary vector, with identity on the spectators. Here \(b\) selects two **lists** of signs. At least one sign changes. For a joint local terminal word \(y\) let \(E_y\) be its projector and \(p_y\) its raw probability. Put \(B_{by}=E_yW_b/\sqrt{p_y}\). There may be just one slice if this player emits no public output. We use
\[
              B_{by}^\dagger B_{cz}={\bf1}_{b=c,\,y=z} I .        \tag{7}
\]
The two raw programs are orthogonal because of the changed initialization. Terminal bits are outputs of normalized square gate tensors, hence maximally mixed on those raw output wires. Disjoint such outputs have the required joint marginal. This proves (7) for the indicated circuit construction. We assume \(P=P_v\) commutes with the terminal projections, as it does for terminal wires.

### Privacy after contracting the local links

Write \(R_{by}=PB_{by}\). Let \(\mathcal A_F\) contain the matrices on the free boundary that act on the outgoing protected shares from ports \(F\) and arbitrarily on every spectator. In a tensor realization they act by identity on all other protected shares. The abstract argument only requires increasing families containing identity and closed under multiplication. Our essential condition is
\[
            (R_{0y}+R_{1y}) A(R_{0z}-R_{1z})^\dagger=0
               \quad(A\in\mathcal A_F,\ |F|\le q,\ y,z\text{ arbitrary}).
                                                                    \tag{8}
\]
An equivalent sufficient description uses the ordinary erasure equation. Let \(V_0,V_1\) be rectangular matrices into the free space and suppose
\[
 \begin{aligned}
 V_a^\dagger A V_b &= {\bf1}_{a=b} C_A
                          &&(A\in\mathcal A_F,\ |F|\le q),\\
 R_{by} &= L_y V_b^\dagger + M_y V_{1-b}^\dagger .
 \end{aligned}                                                       \tag{9}
\]
The common compression \(C_A\) may itself be a matrix. Multiplying out the cross term in (8) leaves a factor
\((V_0^\dagger+V_1^\dagger) A(V_0-V_1)=0\). No condition on \(L_y,M_y\) is needed.

Here is why (9) is the circuit contraction. A Bell bra on two legs evaluates to \(s^{-1/2}\sum_i u_i v_i\) on pure inputs with amplitudes \(u_i,v_i\). Contracting the internal links executes the gates in order up to fixed scalar factors. For a code column \(c_a\) emitted on the outgoing shares, the free transmission input half is therefore paired with \(c_a^T\). Take \(V_a=\overline{c_a}\otimes I_{\rm spectator}\). Expanding the unsigned bit in its two basis states gives exactly the second line of (9). Spectator dependence, earlier inputs, held data, the remaining legs and all signs common to the two programs are allowed in \(L_y,M_y\). Later computation on incoming data is just another tensor on the remaining legs. It must have no independent access to the changed sign. The argument requires the protected emitted block to have the stated encoded form in the clean contraction for **all** those open legs.

For a held share register, use the partial code columns on the emitted shares indexed also by every held basis value. The matrix element for two choices of the held index is a compression against a matrix unit on the held register tensored with an error on \(F\). The erasure condition for the held part **together with** those ports proves the first line of (9), including all off-diagonal entries. Conjugating the code causes no change since conjugation preserves error supports. One expands arbitrary spectator operators in matrix units.

For several changed outgoing blocks form the tensor code and group all their legs by neighbor. If each block corrects the same set of \(q\) ports, their tensor product does also, by expansion in tensor products. The nonzero XOR by the changed sign pattern is an involution without fixed words. Pair each word with its translate, and include the pair index in the common column label of \(V_a\). This proves (9) for arbitrarily many simultaneous changes at a single player without multiplying the cost by their number.

For a stabilizer code, a Pauli supported on fewer than \(D\) physical qubits either anticommutes with a stabilizer, giving zero compression, or belongs to the normalizer and acts as a scalar by distance. Expanding in Paulis verifies erasure. Thus for one share per external player per block and \(h\) held shares one can take \(q=D-h-1\). The general bound counts distinct ports, so a single neighbor carrying a large fraction of a block may lower \(q\).

### The two kinds of tests

A propagation test at this player has paired kernels
\[
       \ker G_b= Q J_b\ker A,\qquad
       J_b=\sum_y z_y B_{by},\quad \sum_y|z_y|^2=1,\quad
       Q=P+\rho(I-P),                                               \tag{10}
\]
where \(A=A^\dagger\in\mathcal A_T\) for some \(|T|\le1\). Indeed in (6) all remaining conditions are on the boundary. They include the other endpoint and the tested transmissions. They act on the protected halves of at most one port. The other endpoint's filter and multiplier act on spectators. Take \(A\) to be the orthogonal reject projector for this remaining subspace. On the other untested outgoing shares the subspace is a full tensor factor, so \(A\) has exactly the required support. The coefficients \(z_y\) are the diagonal readout multipliers times \(\sqrt{p_y}\), normalized. One can take \(T=\varnothing\) for a vertex test or for an edge not testing any protected output.

For a passive term \(G\) we use the same physical operator on both programs, Hermitian with \(G B_{by}=B_{by} A_y\) for \(A_y=A_y^\dagger\in\mathcal A_\varnothing\), independent of \(b\). Terms away from this player and diagonal output checks have this property. Thus the assumptions can be checked on the actual physical test operators. In particular we assume no closeness between their kernels, spectra or low-energy states.

## 3. Lifting the sign to the physical system

Let \(W_+\) be the span of the ranges of \((R_{0y}+R_{1y})^\dagger\). Let \(W_F\) be the span of the ranges of \(A(R_{0y}-R_{1y})^\dagger\) over \(A\in\mathcal A_F\) and all \(y\). Equation (8) gives (3). A Hermitian \(A\in\mathcal A_T\) preserves \(W_F\) whenever \(F\supseteq T\), by closure under multiplication. Thus Lemma 2 supplies the unitaries \(f,g=g_T\). All four \(a=f,g,f^\dagger,g^\dagger\) satisfy
\[
                         PB_{1y}a=PB_{0y} .                        \tag{11}
\]
Indeed the adjoints of these two clean maps have sum in the positive space and difference in the negative space. The unitary exchanges them. For a given test \(g,g^\dagger\) also preserve \(\ker A\) in (10).

For any such \(a\) define the physical operator
\[
      D_y(a)=B_{0y}-B_{1y}a,\qquad
      U(a)=I-\sum_y D_y(a)D_y(a)^\dagger .                         \tag{12}
\]
Equation (7) gives \(D_y(a)^\dagger D_z(a)=2{\bf1}_{y=z}I\). Hence \(U(a)\) is a Hermitian involution. It fixes \(P\) pointwise by (11), commutes with \(Q\), and satisfies
\[
          U(a)B_{0y}=B_{1y}a,\qquad U(a)B_{1y}=B_{0y}a^\dagger .    \tag{13}
\]
It is identity on the orthogonal complement of the raw report slices. For each passive term its intertwining relation and the commutation of \(a\) with every \(A_y\) imply that it commutes with \(U(a)\) whenever \(a=f,f^\dagger\). With all spectators available in the empty-set algebra, \(f\) acts on the protected outgoing halves alone. In that case the identity on the other players factors out in (12).

For an active test write \(G=G_0,H=G_1\), and abbreviate
\[
             U=U(f),\quad V=U(f^\dagger),\quad
             S=U(g),\quad T=U(g^\dagger).
\]
By (10) and (13), **both** \(S,T\) take \(\ker G\) onto \(\ker H\). For example \(S Q J_0 x=Q J_1 g x\), and \(g\ker A=\ker A\). Orthogonal projection gives
\[
                        H=SGS=TGT.                                \tag{14}
\]
This is an exact statement about each test, including its actual multipliers. It does not require a bound on its condition number.

The desired \(U,V\) work for the whole player. Write \(R=SU\). In the two raw slices of each \(y\), equation (13) makes \(R\) block diagonal with blocks \(g^\dagger f\) and \(g f^\dagger\), respectively. On the rest it is identity. Since \(f,g\) commute and \(\|f-g\|\le\delta_q\),
\[
                \|R-I\|\le\delta_q,\qquad TV=R^\dagger.            \tag{15}
\]
This proves (2) for a single change. In fact
\(\|UHU-G\|=\|R^\dagger G R-G\|=\|[G,R-I]\|\le\delta_q\),
since \(\|G-I/2\|\le 1/2\) and subtracting \(I/2\) does not change the commutator. A vertex has \(g=f\) and matches exactly.

### The quadratic comparison

For \(E_G(x)=\langle x,Gx\rangle\), equations (14)–(15) give
\[
                 E_H(Ux)+E_H(Vx)=E_G(Rx)+E_G(R^\dagger x).
\]
Set \(w=Gx\). Positivity gives
\(E_G(y)\ge2\operatorname{Re}\langle w,y\rangle-E_G(x)\)
by expanding \(E_G(y-x)\). Therefore
\[
 \begin{aligned}
 2E_G(x)-E_G(Rx)-E_G(R^\dagger x)
 &\le 2\operatorname{Re}\langle w,(2I-R-R^\dagger)x\rangle\\
 &=2\operatorname{Re}\langle (R-I)w,(R-I)x\rangle\\
 &\le 2\delta_q^2\|x\|^2 .
 \end{aligned}
\]
Here \(\|Gx\|\le\|x\|\) and \(R\) is unitary. Apply this also to \(I-G\), and reverse the two programs using (14). We conclude
\[
 \boxed{\displaystyle
   \left|\frac{E_H(Ux)+E_H(Vx)}2-E_G(x)\right|
                       \le\delta_q^2\|x\|^2 .}                    \tag{16}
\]
The same two unitaries work in the reverse direction. They are independent of the edge, even though its exact matching \(g\) may vary. The estimate is zero on the passive tests.

## 4. Passing to the whole graph

Change one player at a time. Group all changed signs at one player in **one** step. At each step only the terms incident with the changed player can pay the error in (16). For (2), take the first choice \(U\) at every step and telescope the conjugations in operator norm. This is one product unitary for all terms. The usual variational min-max formula applied to corresponding subspaces gives the claimed eigenvalue comparison.

For (1), fix an arbitrary finite list of vectors \(x_1,\ldots,x_k\). At a step sum (16) over the list and the terms, with weights \(p_i\). Choose the cheaper of \(U,V\) for this **entire list**. Its one-step increase in summed energy is at most
\[
       \delta_q^2
        \left(\sum_{i\ \mathrm{charged\ at\ this\ step}}p_i\right)
        \sum_j\|x_j\|^2.
\]
Both choices preserve all mutual inner products. Apply this choice to the list and proceed. The accumulated charge of any term is at most \(t_i\), giving one unitary \(W\) with
\[
           \sum_j E_{H_N}(W x_j)
           \le \sum_j E_{H_Y}(x_j)+ B\sum_j\|x_j\|^2 .             \tag{17}
\]
Run the same reasoning in reverse for the other inequality. In particular, take \(k\) orthonormal lowest eigenvectors of \(H_Y\). For any Hermitian matrix, the sum of energies on \(k\) orthonormal vectors is bounded below by the sum of its lowest \(k\) eigenvalues. Expand in an eigenbasis to see weights between zero and one of total \(k\), which proves the inequality directly. Apply it to the transported list, then reverse. This proves (1) including degeneracies. Choosing the more expensive option in (16) and using highest eigenvectors proves the assertion at the top of the spectrum.

Equivalently one may average over independent choices at each site. The ensemble proof only uses existence of one choice at each step. For an eigenvalue in the middle of the spectrum, subtracting two consecutive cumulative bounds does not give a uniform quadratic estimate. This is the reason for keeping (2) separate.

### Other test sizes and encoded program operations

If a test sees at most \(k\) protected ports of a block of distance \(D\), take a new port label for each allowed tested subset. Operators on the union of \(q=\lfloor(D-1)/k\rfloor\) such subsets act on at most \(D-1\) original ports. Apply (8) in this new family when \(q\ge1\). Disjointness of the subsets is immaterial. Likewise \(s\) changed endpoints per test give price \(s\delta_q^2\).

The argument is not limited to a one-bit copy instruction. Given a logical Hermitian involution on the entire outgoing register, decompose its logical input into its two eigenspaces. If the two clean actions differ by that involution right before encoding, the sum and difference in (8) pick out the conjugate encoded eigenspaces. Erasure makes the cross term zero. Their dimensions need not agree. In particular an encoded description of the instance can be a whole classical word. In a fixed distributed verifier that only sees its input through protected transmissions of that word, changing the entire word at a dealer is one step.

There is also an extension to arbitrary logical unitary changes at full encoding gates. Up to a scalar phase every finite unitary is a product of four Hermitian involutions. In an eigenbasis write the determinant-one diagonal as \(\operatorname{diag}(s_i)\). For the cyclic shift \(C\) choose a diagonal unitary \(D\) with \(d_i/d_{i-1}=s_i\). The product is \(D C D^\dagger C^\dagger\). Writing \(C\) as a product of two reflections of a cyclic index set gives the four involutions. Scalar phases can be dropped from a gate Choi projector. Provided each intermediate program has the same encoded interface and orthogonal raw factors at each change, use four steps for each player. Both bounds increase by at most a factor of four.

For example, use a full gate on the register with at least one fresh zero input. On alternating intermediate steps change that initialization to one and compensate by a bit flip on the corresponding gate input. The action on the clean inputs is unchanged by the compensation, and the raw products of consecutive steps are orthogonal. The first and last programs use the original initialization. This construction requires the two gates to apply the claimed encoded actions on all the clean open inputs. It places no restriction on their completions outside that subspace. An arbitrary pair of equal-size orthonormal output frames related by a unitary on the logical space can be treated the same way under these hypotheses.

## 5. A robust amplifier with ordinary retained decoding

Here are the finite instances for Theorem 1. They also show why fault tolerance of the ideal measurement is not enough for the required spectral lower bound. The [coded-return construction](distance.md) includes a proof of the code existence, deterministic construction, and the relay incidence count. We spell out the modified execution and the change of sign convention.

Use \(L=2\ell+1\), with the uniform average of the diagonal two-qubit tests rejecting \(x_i\oplus x_{i+1}\oplus r_i=1\), interpreted as a rejection indicator. All signs are zero on YES. On NO exactly one is one. The parity of the residuals is the parity of \(r\). This proves the lower bound \(1/L\) on NO for each assignment and hence every quantum state. The zero assignment attains it. XOR the original checks on the two complementary simple paths between \(i\) and \(i+\ell\), for each \(i\). Internal variables cancel, leaving two tests of the endpoint parity with the respective path signs. These signs are opposite on NO. The two projectors sum to identity, proving the ideal operator \(I/2\). The YES zero word passes all checks.

Take \(m\) odd with \(16<m<\ell\) and use a one-qubit binary stabilizer code of length \(m\) and guaranteed distance \(D=\lfloor m/16\rfloor+1\). One quick existence proof chooses an isotropic binary symplectic subspace of dimension \(m-1\) uniformly. Any nonzero label belongs to its normalizer with probability \((2^{m+1}-1)/(2^{2m}-1)<2^{2-m}\), by transitivity on nonzero vectors. The number of labels of weight at most \(m/16\) is at most \(48^{m/16}(17/16)^m<(3/2)^m\) by the weight enumerator at \(1/48\). The expected number of unwanted nonzero labels is less than one. Extending a partial isotropic subspace by conditional expectation gives a deterministic \(2^{O(m)}\)-time construction, with details in [the code argument](distance.md).

1. Give the \(L\) host players their witness bits. Each sends \(m\) computational-basis copies to each of its four path rows by controlled NOTs into fresh targets on separate parallel links. All sends occur before receiving data. Retain the witnesses.
2. Use one row player \(R_{i,b}\) per path. Reversibly compute a majority on each of the two bundles. Add the two majorities to a target initialized to the path sign. Use the **resulting bit** as the logical input to the code. No unprotected copy of the sign is kept.
3. Send one share each to \(H_{i+1},\ldots,H_{i+m}\), distinct hosts other than the endpoints. They relay the shares back independently on their respective links. Use a separate identity gate for each such wire at the host.
4. Receive and reversibly correct and decode the block. Keep the output bit as the public report. Keep all the work. **There is no transmission after the decoder.**

Each relay link is tested on both its trips. Each copy link has a single transmission. A vertex includes all its local attachments in \(P_v\). At a sign change, pair the outgoing halves of step 3 with the encoded columns in (9). The returning free halves that later enter step 4 are spectators in this calculation, even when they are checked on the same edge. In particular the proof does not require any distributional hypothesis on the untested halves.

The \(3L\) players have \(6mL\) links. A row has degree \(3m\). A host has \(4m\) copy links and \(2m\) relay links. Connectivity follows from \(\gcd(\ell,2\ell+1)=1\). All local systems have \(O(m)\) qubits including the Choi wires when entire register operations are allowed as square gates. The message storage and explicit local matrices are therefore of polynomial dimension in \(L\) for \(m=O(\log L)\). Decomposing those gates into a fixed gate set would require a separate size analysis.

### Soundness of the ideal computation with faults

Allow \(a\) faulty hosts, \(c\) faulty rows, \(f_P\) faulty copy links and \(f_R\) faulty relay links. They can use coherent correlated operations with reference systems. Acting on any other honest register must be counted as touching that location. The send and receive order is fixed. An honest relay's identity acts only on its own wire.

At most \(2a+c\) pairs have a faulty endpoint host or row. At most \(2f_P/m\) rows can lose a strict majority in either copy bundle. Each bad host has \(2m\) relay seats, so at most \(2(2ma+f_R)/D\) rows can have \(D/2\) or more bad seats. All remaining pairs have complementary reports. To see the quantum assertion, expand the initial coherent copies in the computational basis of the retained honest witnesses. On each component, the intact strict majorities fix the endpoint inputs. On each good row, arbitrary operations on the bad share positions expand in products of Paulis with external operators as coefficients. A minimum-weight syndrome correction restores the logical qubit on every summand, since the product of the error and correction has weight \(<D\) and commutes with the stabilizer. Therefore each component ends in the span of complementary report words at that pair. Linearity, purification, and no subsequent action on those reports prove the assertion for arbitrary inputs and correlated adversaries.

With \(\epsilon_v=(a+c)/(3L)\) and \(\epsilon_e=(f_P+f_R)/(6mL)\), the fraction of lost pairs is at most
\[
 \frac{2a+c+2f_P/m+2(2ma+f_R)/D}{L}
 \le (6+12m/D)\epsilon_v+(12m/D)\epsilon_e
 \le 198\epsilon_v+192\epsilon_e.
\]
Each surviving pair contributes one rejection. The ideal lower bound follows on dividing by \(2L\).

### Spectral consequence

Exactly one path sign in each pair changes. Only a row changes, so a link has at most one changed endpoint. Taking \(q=D-1\) gives
\[
        |\lambda_{\min}(H_N)-\lambda_{\min}(H_Y)|
          \le \delta_{D-1}^2\le \frac{\pi^2}{4(D-1)^2}.             \tag{18}
\]
For a vertex or copy edge one may take \(g=f\) and charge zero. Thus in the physical proof even this bound can be multiplied by the total weight of the affected relay edges. Every positive matched choice of the parameters obeys (18). If the amplitudes are fixed per player, the tilt is absent, and all amplitudes tend to zero at fixed size, the normalized honest filtered YES history tends to the executed accepting state times the fixed Bell kets. The clean component is nonzero. The YES energy can therefore be made arbitrarily small. The quadratic comparison holds equally when that argument is not used.

With total weights \(1/4,1/4,1/2\) on uniform vertices, links, and row outputs, respectively, **every** physical state strictly violates terms of weight at least \(1/6\), including on YES. Each row vertex kernel has nonzero components on both values of its report for every nonzero vector, by (7) and invertibility of the factors commuting with that report. The row vertex and its output check thus cannot both have zero expectation. Sum the smaller of their weights over all rows. This illustrates the difference between counting positive expectations and bounding their sum.

### Moving the sign to an ordinary terminal decoder

For this implementation one may put the sign only at the very end. Use two fresh targets, with initial values \(e\) at the encoder and \(b\) at the decoder. Add the endpoint parity into the first target as above. At the other end decode, add the logical bit to \(b\), and keep the decoded bit and the syndrome as work. This also works for a full gate presenting the XOR as the logical output and keeping the sign input as work. Compare \((e,b)=(1,0)\) with \((0,1)\).

Let \(X_L\) be a product Pauli implementing the logical bit flip. Use a full encoder \(E\) with \(E(X\otimes I)=X_L E\) on every input. For instance take one encoded zero vector in each syndrome space by a Pauli translate of the original zero. Use its image by \(X_L\) as the corresponding one vector. These form an orthonormal basis. For the actual correcting decoder \(D_{\rm dec}\), each syndrome is corrected by a product Pauli. Thus
\[
               D_{\rm dec} X_L=(X\otimes R)D_{\rm dec}
\]
on the **whole** physical input, where \(R\) is a diagonal sign on syndromes, given by the commutation signs of the corrections with \(X_L\). This includes syndromes produced by uncorrectable errors.

Flip the first initialization and its gate input. The XOR into that bit commutes with its flip. Pass the resulting \(X_L\) through all transmission identities and the independent relay gates. At the decoder also flip the second initialization and its gate input. The decoded flip and the second flip cancel on the public word. On the retained work the only action is a unitary, including \(R\). These transformations implement a physical unitary conjugacy of the two Hamiltonians. To check this directly, for a gate with \(V A=B V\), apply \(\overline A\) on its Choi input and \(B\) on its output. Its Choi vector is fixed. On a Bell link the actions \(A,\overline A\) fix the Bell vector. Thus every group filter commutes with the change, all the tested Choi conditions are preserved, the two initializations are changed as specified, and every report multiplier and output check is unchanged. This verification uses the chosen full encoder and decoder gates, or a decomposition with matching wire symmetries. Arbitrary decompositions need not have this property.

Consequently (18) applies to two programs with identical **unsigned** transmissions and all the sign differences at terminal retained decoders in this family. This last relocation uses the explicit Pauli path. It is not a statement that an arbitrary distributed procedure can move a late sign to an earlier encoded wire.

## 6. Scope, precedents and checks

This addresses the proposed spectral use of fault-tolerant distributed verification discussed in [Bafna, Nguyen and Zhang](https://arxiv.org/pdf/2610.04952v1), §2.6, including the motivation for terminal decoding in Protocols 10 and 13. Their Theorem 9.3 concerns combinatorial soundness. The physical grouping (6) includes all receiving and transmitting attachments at each player. It is important to specify it, since the [open-terminal calculation](terminal.md) has different hypotheses. The circuit-to-Hamiltonian background is [Anshu, Breuckmann and Nguyen](https://arxiv.org/abs/2309.16475). The present theorem compares two full spectra at arbitrary matched scales. A bound on output marginals, or a small first positive eigenvalue of a parent operator, would not imply (1).

The [earlier distance calculation](distance.md) proves a linear bound for nondemolition readout followed by sending the restored shares back. Its positive and negative columns are separated by Hamming distance on ports. In that basis (8) holds with \(q=d-1\), since a matrix supported on at most \(q\) ports cannot connect the two column sets. Hence (1) also strengthens that comparison. In contrast, [fresh return packets](gauge.md) use small mass in a checked subspace and do not automatically satisfy (8).

The assertion is about matched layouts with a private encoded interface, or the explicit retained decoder admitting the wire transformation above. It excludes an inference from a fault-fraction guarantee to a fixed spectral gap for this class. No hardness assumption is used. It does not rule out compilation with arbitrary instance-dependent changes, direct access to the sign elsewhere, tests inspecting many protected ports simultaneously, a different placement of the Bell filters, or general constant-gap quantum PCP. The cycle instances themselves are efficiently decidable.

### Exact finite checks

[The check script](outgoing_checks.py), using [the five-qubit decoder](decoder_checks.py), enumerates all \(4^5\) real Pauli labels modulo phase, constructs the nested error spaces, and verifies all five omitted-port unitaries. In the syndrome and logical \(X\) basis the dimensions of the four successive pieces are \(1,15,15,1\). The phase indices in eighth roots of unity give the exact squared cost \(2-\sqrt2\) on both middle pieces and zero outside. It verifies the gate transformation for all 4,096 matrix entries including the syndrome signs. A separate rational calculation gives noncommuting projections from distinct omitted ports, with global levels of dimensions \(1,9,23,31\). The two-word extremal angles are checked through 257 ports. [The relay script](relay_checks.py) constructs and verifies larger stabilizers and independently checks the fault counts.

### Formal boundary

The following finite statements and proofs are part of the accompanying development.

| Closed statement | Verified theorem | Content |
|---|---|---|
| `Claim.interlace` | `interlace_verified` | Unitary interpolation and the chord estimate from (3). `Interlace.flag_square` gives (5) and `Interlace.pair` includes commutation. |
| `Claim.private_change` | `private_change_verified` | One physical reflection for all matched active and passive terms, under (7)–(8) and (10). |
| `Claim.private_programs` | `private_programs_verified` | Simultaneous all-vector and weighted comparison, with the weaker coefficient \(\sqrt2\,t_i\delta_q\). |
| `Claim.outgoing_programs` | `outgoing_verified` | Derivation of (8) from (9), graph comparison and a square-root energy bound for projective terms. |
| `Claim.relay_amplifier` | `relay_amplifier_verified` | Exact input and ideal energies, fault count and comparison for the two paths per start. |
| `Claim.paired_change` | `paired_change_verified` | Two opposite choices, (14)–(16), both directions, no loss from conditioning. |
| `Claim.quadratic_programs` | `quadratic_programs_verified` | Equation (17) for every list of vectors, in both directions. |
| `Claim.quadratic_outgoing` | `quadratic_outgoing_verified` | The same estimate from the erasure compression in (9). |
| `Claim.quadratic_paths` | `quadratic_paths_verified` | Two-sided transfer with the one-endpoint bound in (18). |

In the formal data, `Frame.sends` is (9) with the raw Gram and projection hypotheses. `Frame.parent` uses the actual dressed kernel (10) and a boundary constraint, not a comparison of two projectors. `PortTests` records the permitted spectator and port operators. The physical circuit contraction, controlled wire relocation, code existence, coherent support argument for good pairs, sharpness of Lemma 2, variational interpretation of (17), and four-involution extension are mathematical arguments in this note. The general Lean transfer result uses the finite algebraic hypotheses and does not claim a formal compiler for distributed circuits.
